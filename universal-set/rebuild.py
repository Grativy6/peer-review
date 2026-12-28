"""Compile ordinary Lean modules against already prepared dependencies.
Use only on reviewed sources. Lean elaborates tactics with user privileges.
No repository build scripts, CI tools or network requests are used here.
"""
import argparse, concurrent.futures, hashlib, os, re, subprocess, time
from pathlib import Path

def imports(root, ends):
    deps, outside = {}, set()
    def go(mod):
        if mod in deps: return
        file=root/(mod.replace('.','/')+'.lean')
        if not file.is_file():
            if mod.split('.')[0] not in ('Mathlib','Lean','Init','Std','Batteries','Qq','Aesop'):
                raise ValueError(f"Missing source {mod}")
            outside.add(mod)
            return
        text=file.read_text(encoding='utf8')
        direct=re.findall(r'^(?:(?:public|private|meta) )*import +([\w.]+)',text,flags=re.M)
        deps[mod] = direct
        for dep in direct: go(dep)
    for m in ends: go(m)
    return {k:set(v)-outside for k,v in deps.items()},outside

def cli():
    p=argparse.ArgumentParser()
    p.add_argument('source',type=Path)
    p.add_argument('output',type=Path)
    p.add_argument('endpoints',nargs='+')
    p.add_argument('--jobs',type=int,default=2)
    p.add_argument('--trust-zero',action='store_true')
    p.add_argument('--strict-vars',action='store_true')
    p.add_argument('--inspect',action='store_true')
    a=p.parse_args()
    root=a.source.resolve(strict=True)
    out=a.output.resolve()
    deps,outside=imports(root,a.endpoints)
    paths=[Path(x).resolve() for x in os.getenv('LEAN_PATH','').split(os.pathsep) if x]
    missing=[m for m in sorted(outside) if m.startswith('Mathlib') and not any((x/(m.replace('.','/')+'.olean')).is_file() for x in paths)]
    if missing: raise SystemExit('Missing compiled dependencies: '+str(missing))
    print('Target',a.endpoints,'sources',len(deps),'external imports',len(outside),flush=True)
    if a.inspect: return
    out.mkdir(parents=True,exist_ok=False)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(out)]+[str(x) for x in paths]))
    v=subprocess.check_output(['lean','--version'],cwd=root,env=env,text=True).strip()
    print(v,flush=True)
    opts=['-j2']+(['--trust=0'] if a.trust_zero else [])+(['-DautoImplicit=false','-DrelaxedAutoImplicit=false'] if a.strict_vars else [])
    begin=time.monotonic()
    def build(m):
        rel=m.replace('.','/')
        dest=out/(rel+'.olean')
        dest.parent.mkdir(parents=True,exist_ok=True)
        src=root/(rel+'.lean')
        digest=hashlib.sha256(src.read_bytes()).hexdigest()
        q=subprocess.run(['lean',*opts,'-o',str(dest),rel+'.lean'],cwd=root,env=env,
              stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=460,text=True)
        if q.stdout.strip(): print(q.stdout,flush=True)
        if q.returncode or 'declaration uses' in q.stdout or not dest.exists(): raise RuntimeError(m)
        if hashlib.sha256(src.read_bytes()).hexdigest()!=digest: raise RuntimeError('Source changed '+m)
        return digest
    done={}; pending=set(deps);running={}
    with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:
        while pending or running:
            for m in sorted(pending):
                if len(running)>=a.jobs: break
                if deps[m]<=done.keys():
                    pending.remove(m);running[pool.submit(build,m)]=m
            if not running: raise RuntimeError('Import cycle')
            for job in concurrent.futures.wait(running,return_when=concurrent.futures.FIRST_COMPLETED).done:
                m=running.pop(job)
                done[m]=job.result()
                print(len(done),m,done[m],flush=True)
    print('COMPLETED',len(done),'elapsed',round(time.monotonic()-begin,1),flush=True)

if __name__=='__main__': cli()

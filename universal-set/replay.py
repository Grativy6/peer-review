"""Offline rebuild of the selected paths. Python 3.10+. See VERIFY.md.
Only run on reviewed Lean sources and dependencies. No archived binaries used.
"""
import argparse, hashlib, json, os, re, subprocess, sys, tempfile
from pathlib import Path
from rebuild import imports

here=Path(__file__).resolve().parent
spec=json.loads((here/'routes.json').read_text())
tracks={
    "typed":(["wilshaw"],["TypedCheck"]),
    "bridge":(["direct419","boffa419"],["Bridge","Names","Swaps","Reservoir","Diagonal","Matrix","Window","Controls","Check","Price"]),
    "external":(["zff"],["ExternalCheck"]),
    "coded":(["zc","numbered"],["CodedCheck"])}
augmented=["Ranked","Numbered","LogicalTests","NamedTranslation","FiniteWitness","Endpoint"]

def digest(root,modules):
    names=sorted(m.replace('.','/')+'.lean' for m in modules)
    body=''.join(p+' '+hashlib.sha256((root/p).read_bytes()).hexdigest()+'\n' for p in names)
    return hashlib.sha256(body.encode()).hexdigest()

def verify(root,label):
    s=spec[label]
    mods=augmented if label=="numbered" else sorted(imports(root,[s['endpoint']])[0])
    if len(mods)!=s["file_count"] or digest(root,mods)!=s["sources_sha256"]:
        raise SystemExit("Pinned source mismatch in "+label)
    return mods

def command(args,cwd,env):
    run=subprocess.run(args,cwd=cwd,env=env,text=True,stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT,timeout=1200)
    print(run.stdout,end='',flush=True)
    if run.returncode!=0: raise SystemExit(run.returncode)
    return run.stdout

def main():
    p=argparse.ArgumentParser()
    p.add_argument("track",choices=tracks)
    p.add_argument("root",type=Path,help="parent directory of the folders in routes.json")
    p.add_argument("--jobs",type=int,choices=range(1,5),default=2)
    a=p.parse_args()
    group,clients=tracks[a.track]
    version=subprocess.check_output(['lean','--version'],text=True).strip()
    print(version,flush=True)
    if ('version '+spec[group[0]]['toolchain']+',') not in version: raise SystemExit('Wrong Lean release')
    paths=[str(Path(t).resolve()) for t in os.getenv("LEAN_PATH","").split(os.pathsep) if t]
    if a.track in ("external","coded"): paths=[]
    with tempfile.TemporaryDirectory(prefix='nf-replay-') as tmp:
        tmp=Path(tmp)
        layers=[]
        def env():
            return dict(os.environ,LEAN_PATH=os.pathsep.join([str(z) for z in layers]+paths))
        def build(src,dst,mods,own=False):
            dst.mkdir()
            layers.insert(0,dst)
            flags=['-DwarningAsError=true'] if own else []
            for m in mods:
                cmd=['lean','--trust=0','-j2',*flags,'-o',str(dst/(m+'.olean')),m+'.lean']
                txt=command(cmd,src,env())
                if "declaration uses" in txt: raise SystemExit(m+' has a placeholder')
                if not own: continue
                expected=re.findall(r"^#print axioms (\S+)",(src/(m+'.lean')).read_text(),re.M)
                for name in expected:
                    match=re.search("'"+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",txt)
                    if not match or (match[1] and set(match[1].split(', '))-{'propext','Classical.choice','Quot.sound'}):
                        raise SystemExit('Missing or unexpected axiom report for '+name)
        for g in group:
            s=spec[g]
            root=(a.root/s['root']).resolve(strict=True)
            mods=verify(root,g)
            out=tmp/g
            if g=="numbered":
                build(root,out,mods)
            else:
                args=[sys.executable,'-B',str(here/'rebuild.py'),str(root),str(out),
                      s['endpoint'],'--jobs',str(a.jobs)]
                args+=['--strict-vars'] if g=="wilshaw" else ['--trust-zero']
                command(args,root,env())
                layers.insert(0,out)
            verify(root,g)
            print(g,len(mods),'source hashes matched before and after',flush=True)
        build(here,tmp/'client',clients,True)
    print('Verified track',a.track,flush=True)

if __name__=='__main__': main()

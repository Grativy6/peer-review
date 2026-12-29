"""Replay the unpacked local transfer packet. No external calls, fetches or builds of dependencies."""
from pathlib import Path
import hashlib, os, sys, re, subprocess, tempfile, argparse
root=Path(__file__).resolve().parent
modules={'TwoTimes':5,'ThirdTime':3,'FourStates':14,'HiddenExchange':7,'Window':5}

def execute(cmd,cwd,env):
    p=subprocess.run(cmd,cwd=cwd,env=env,capture_output=True,timeout=240)
    msg=(p.stdout+p.stderr).decode('utf-8','replace').replace('\r\n','\n')
    if p.returncode:
        raise RuntimeError(msg[:1800])
    return msg

def check():
    expected={k+'.lean'for k in modules}|{'README.md','MAP.md','TRANSFER.md','SOURCES.md',
              'The-Tenth-Room.html','VERIFY.md','check.py','verify.py','lean-toolchain','Every-Door.html'}
    done=set()
    for line in (root/'SHA256SUMS').read_text(encoding='utf8').splitlines():
        digest,n=line.split('  ',1)
        if n not in expected or n in done or hashlib.sha256((root/n).read_bytes()).hexdigest()!=digest:
            raise ValueError('Unexpected, duplicate or changed entry '+n)
        done.add(n)
    if done!=expected:
        raise ValueError('Incomplete manifest')
    print('Checked',len(done),'file hashes.',flush=True)
    print(execute([sys.executable,'-B','check.py'],root,dict(os.environ)),end='',flush=True)

def formal():
    with tempfile.TemporaryDirectory() as tmp:
        # Lake may pass relative paths. Resolve them in the caller's directory.
        paths=[str(Path(s).resolve()) for s in os.environ.get('LEAN_PATH','').split(os.pathsep) if s]
        env=dict(os.environ,LEAN_PATH=os.pathsep.join([tmp]+paths))
        version=execute(['lean','--version'],Path.cwd(),env)
        if not re.search(r'\bversion 4\.32\.1(?=[,\s)])', version):
            raise ValueError('Use the pinned toolchain. Observed '+version)
        names=set()
        for name,count in modules.items():
            # Invoke the tools from the caller's pinned environment and put outputs in tmp.
            out=execute(['lean','-j','2','-R',str(root),'-o',str(Path(tmp)/(name+'.olean')),
                         str(root/(name+'.lean'))],Path.cwd(),env)
            reports=re.findall(r"'((?:TwoTimes|Windows)\.[^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",out)
            if len(reports)!=count or 'sorryAx' in out or 'warning:' in out:
                raise ValueError('Unexpected output from '+name+'\n'+out[:900])
            for thm,axioms in reports:
                if thm in names or set(axioms.split(', '))-{'','Classical.choice','Quot.sound','propext'}:
                    raise ValueError('Unexpected declaration or dependency in '+thm)
                names.add(thm)
            result=execute(['leanchecker','--verbose',name],Path.cwd(),env)
            if 'replaying '+name not in result:
                raise ValueError('Replay missing for '+name)
            print(name,len(reports),'declarations and kernel replay passed.',flush=True)
        print(len(names),'distinct theorem reports.')

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lean',action='store_true')
    args=ap.parse_args()
    check()
    if args.lean:
        formal()


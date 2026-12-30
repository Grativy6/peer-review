"""Offline replay of All at Once. Use a pinned Lean 4.36.0 environment for --lean."""
import argparse,hashlib,json,os,re,subprocess,sys,tempfile
from pathlib import Path
root=Path(__file__).resolve().parent
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()

def require(ok,why):
    if not ok:raise ValueError(why)

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--lean',action='store_true')
    a.add_argument('--project',type=Path)
    a.add_argument('--tick',type=Path,default=root.parent/'one-more-tick')
    a.add_argument('--whisper',type=Path,default=root.parent/'the-cost-of-a-whisper')
    a.add_argument('--triangle',type=Path,default=root.parent/'the-other-triangle')
    a.add_argument('--six',type=Path,default=root.parent/'six-routes')
    a.add_argument('--clock',type=Path,default=root.parent/'the-long-clock')
    a.add_argument('--signal',type=Path,default=root.parent/'last-signal')
    a.add_argument('--turns',type=Path,default=root.parent/'both-turns')
    a.add_argument('--room',type=Path,default=root.parent/'standing-room')
    a.add_argument('--voice',type=Path,default=root.parent/'the-second-voice')
    args=a.parse_args()
    repo=args.project
    inventory=json.loads((root/'inventory.json').read_text(encoding='utf8'))
    checked=set()
    for line in (root/'SHA256SUMS').read_text(encoding='utf8').splitlines():
        h,n=line.split('  ',1)
        require(n not in checked and Path(n).name==n and sha(root/n)==h,n)
        checked.add(n)
    require({n+'.lean'for n in inventory['local']}=={n for n in checked if n.endswith('.lean')},'incomplete source check')
    subprocess.run([sys.executable,'-B',str(root/'check.py')],check=True)
    if not args.lean:return
    require(repo and repo.is_dir(),'Supply --project.')
    repo=repo.resolve()
    tick=args.tick.resolve()
    lib=repo/'.lake/build/lib/lean'
    require(sha(repo/'lake-manifest.json')==inventory['manifest'],'dependency pins')
    for m,h in inventory['release'].items():
        require(sha(repo/(m+'.lean'))==h and (lib/(m+'.olean')).is_file(),m)
    with tempfile.TemporaryDirectory()as td:
        paths=[td,str(lib)]+[str(Path(p).resolve())for p in os.environ.get('LEAN_PATH','').split(os.pathsep)if p]
        env={**os.environ,'LEAN_PATH':os.pathsep.join(paths),'LEAN_NUM_THREADS':'2'}
        def run(*cmd):
            p=subprocess.run(cmd,env=env,capture_output=True,timeout=600)
            out=(p.stdout+p.stderr).decode('utf8','replace')
            require(p.returncode==0 and 'warning:'not in out and 'sorryAx'not in out,out[-1700:])
            return out
        require(run('lean','--githash').strip()=='611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9','4.36.0 pin')
        total=0
        for group,d in [('tick',tick),('whisper',args.whisper.resolve()),('triangle',args.triangle.resolve()),('six',args.six.resolve()),('clock',args.clock.resolve()),('signal',args.signal.resolve()),('turns',args.turns.resolve()),('room',args.room.resolve()),('voice',args.voice.resolve()),('local',root)]:
            for m,v in inventory[group].items():
                f=d/(m+'.lean')
                require(sha(f)==v['sha256'],f.name)
                out=run('lean','-j2','-R',str(d),'-o',str(Path(td)/(m+'.olean')),str(f))
                pairs=re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",out)
                require([key for key,_ in pairs]==v['names'],m)
                for key,uses in pairs:
                    require(set(uses.split(', '))<={'','propext','Classical.choice','Quot.sound'},key)
                require(('replaying '+m)in run('leanchecker','--verbose',m),m)
                if group=='local':total+=len(pairs)
                print(group,m,len(pairs),'reports passed',flush=True)
        print('PASS',total,'new theorem reports')
if __name__=='__main__':main()


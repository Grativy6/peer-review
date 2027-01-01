"""Run under Python 3 in the pinned Lean/Mathlib and Rocq/Stdlib environment."""
import hashlib, os, re, subprocess, tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
expected = {
    'Tidal': 'jet mean_axes repair geometry collision split yaw response critical strip',
    'Nodes': 'shift zero_weights recover band',
    'Slot': 'cubic_jet quiet leak trade short_blind remove_second decode stability patch',
    'Tilt': 'signed interiors readable',
    'Finite': 'stencil product_rule vanishes total annihilates separates',
}
lean_ok = {'', 'propext', 'Classical.choice', 'Quot.sound'}
rocq_ok = {'Axioms', 'ClassicalDedekindReals.sig_forall_dec',
           'FunctionalExtensionality.functional_extensionality_dep'}

def check(ok, reason):
    if not ok:
        raise SystemExit(reason)

def run(*cmd):
    job = subprocess.run(cmd, cwd=out, env=env, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True, timeout=480)
    check(job.returncode == 0, job.stdout)
    return job.stdout

with tempfile.TemporaryDirectory(prefix='tide-') as td:
    out = Path(td)
    env = dict(os.environ, LEAN_PATH=td+os.pathsep+os.environ.get('LEAN_PATH',''))
    print(run('lean','--version'), run('rocq','--version'))
    check(run('lean','--githash').strip() == '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9','Lean version')
    for m, targets in expected.items():
        for ext in ['.lean','.v']:
            name = m + ext
            data = (here/name).read_bytes()
            check(not re.search(rb'\b(sorry|admit|axiom|unsafe|native_decide|Admitted|Axiom)\b',data),name)
            print(name,hashlib.sha256(data).hexdigest(),flush=True)
            (out/name).write_bytes(data)
        log = run('lean','-j2','--trust=0','-DwarningAsError=true','-o',m+'.olean',m+'.lean')
        print(log,flush=True)
        rows = re.findall(r"^'"+("Stencil" if m=="Finite" else m)+r"\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",log,re.M)
        check([k for k,_ in rows]==targets.split() and all(set(a.split(', '))<=lean_ok for k,a in rows),'Lean reports')
        checked = run('leanchecker','--verbose',m)
        check('replaying '+m in checked,checked)
        log = run('rocq','c',m+'.v')
        print(log,flush=True)
        names = re.findall(r'^Print Assumptions (\w+)\.',(out/(m+'.v')).read_text(),re.M)
        check(names==targets.split(),'Rocq order')
        check(log.count('Closed under the global context')+log.count('Axioms:')==len(names),'Rocq count')
        check(set(re.findall(r"^([\w.]+)\s*:",log,re.M))<=rocq_ok,'Rocq assumptions')
        print('PASS',m,len(names),flush=True)
    run('rocqchk','-silent',*expected)
    print('PASS leanchecker + rocqchk. 32 paired reports.')

"""Check the pinned sources, then rebuild both proof paths in an empty directory.
Run in a prepared Lean 4.34.1 environment. No dependency downloads or source edits.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

review = Path(__file__).resolve().parent
pins = json.loads((review / 'sources.json').read_text(encoding='utf8'))
original = """Statement Minimal.Blocks Minimal.Slots Minimal.Lemma1 Minimal.Lemma2Setup
Minimal.Lemma2Reach Minimal.Lemma2Split Minimal.Lemma2 Minimal.Tower Minimal.Construction
Minimal.Limit Minimal.Main Minimal Solution scripts.PrintAxioms""".split()
local = ['OneTail', 'Copies', 'Client', 'Check']


def verify(src):
    for name, expected in pins['git_blobs'].items():
        b = (src / name).read_bytes()
        if hashlib.sha1(b'blob %d\0' % len(b) + b).hexdigest() != expected:
            raise SystemExit(f'Blob mismatch at {name}. Use the pinned checkout with LF endings.')
    print('Source blobs matched', len(pins['git_blobs']), pins['revision'], flush=True)


def main():
    if len(sys.argv) != 2:
        raise SystemExit('Usage: python3 replay.py PATH_TO_ISP_HILBERT_SPACES')
    src = Path(sys.argv[1]).resolve(strict=True)
    verify(src)
    lean = shutil.which('lean')
    if not lean:
        raise SystemExit('Lean 4.34.1 required')
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    if 'version 4.34.1,' not in version:
        raise SystemExit('Unexpected Lean version ' + version)
    print(version, flush=True)
    deps = [str(Path(p).resolve()) for p in os.environ.get('LEAN_PATH', '').split(os.pathsep) if p]
    with TemporaryDirectory(prefix='which-copy-') as td:
        out = Path(td)
        # Isolate these proofs from any previous ISP build in the caller's environment.
        deps = [p for p in deps if not any((Path(p)/q).exists() for q in
                ('Minimal', 'Statement.olean', 'OneTail.olean', 'Solution.olean'))]
        if not any((Path(p)/'Mathlib.olean').is_file() for p in deps):
            raise SystemExit('Use lake env with the pinned Mathlib build available.')
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out)] + deps))
        axioms = {}
        for name in original + local:
            root = src if name in original else review
            rel = Path(*name.split('.'))
            dest = (out / rel).with_suffix('.olean')
            dest.parent.mkdir(parents=True, exist_ok=True)
            print('Checking', name, flush=True)
            cmd = [lean, '-j3', '-DautoImplicit=false', '-DwarningAsError=true',
                   '-o', str(dest), str(rel.with_suffix('.lean'))]
            p = subprocess.run(cmd, cwd=root, env=env, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(p.stdout, end='', flush=True)
            if p.returncode:
                raise SystemExit(p.returncode)
            for thm, names in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", p.stdout):
                got = set(names.split(', '))
                if got != {'propext','Classical.choice','Quot.sound'}:
                    raise SystemExit('Unexpected axioms for ' + thm)
                axioms[thm] = got
        wanted = {'Solution.onL2','Solution.not_ISP','Solution.hilbert_space_form',
                  'OneTail.onL2','OneTail.positive','OneTail.witness',
                  'Copies.exact_gap','Copies.product_bound'}
        if wanted.difference(axioms):
            raise SystemExit('Missing axiom reports: ' + str(wanted.difference(axioms)))
    verify(src)
    print('Both paths, dependency controls and axiom lists passed.')


if __name__ == '__main__':
    main()

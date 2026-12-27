"""Verify this edition and run the three independent review packets."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--finite-only', action='store_true', help='check hashes and run Python controls only')
    parser.add_argument('--apci', type=Path, help='path to the pinned external Interface.lean')
    parser.add_argument('--second', type=Path, help='path to Lean4Lean')
    args = parser.parse_args()
    if args.finite_only and (args.apci or args.second):
        parser.error('--apci and --second require a formal run')
    hashes = (ROOT / 'SHA256SUMS').read_text(encoding='utf-8').splitlines()
    if len(hashes) != 47:
        raise ValueError('Unexpected manifest size')
    for row in hashes:
        digest, name = row.split('  ', 1)
        file = (ROOT / name).resolve()
        if ROOT not in file.parents or sha256(file.read_bytes().replace(b'\r\n',b'\n')).hexdigest() != digest:
            raise ValueError('Check file '+name)
    print('PASS. Review files match the LF-normalized manifest.', flush=True)
    def run(file,*options):
        print('Running',file,flush=True)
        subprocess.run([sys.executable,'-B',str(ROOT / file),*options],check=True)
    parts=[('family','symbols.py'),('trace-window','check.py'),('erasure','check.py')]
    for folder,script in parts:
        run(folder+'/'+script)
    if args.finite_only:
        print('PASS. Finite checks only.')
        return
    for folder,_ in parts:
        opts=[]
        if args.second:
            opts.extend(['--second',str(args.second.resolve())])
        if folder=='erasure' and args.apci:
            opts.extend(['--apci',str(args.apci.resolve())])
        run(folder+'/replay.py',*opts)
    print('PASS. Three packets. External APCI client', 'included.' if args.apci else 'omitted.')

if __name__=='__main__':
    main()

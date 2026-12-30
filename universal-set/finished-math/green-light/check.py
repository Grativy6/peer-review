"""Compare exact arithmetic in the playable JS and an independent Fraction reader."""
import json
from fractions import Fraction
from pathlib import Path
import subprocess

page = Path(__file__).with_name("explore.html").read_text(encoding="utf-8")
js = page.split('<script id="arithmetic">', 1)[1].split('</script>', 1)[0]
rows = [(m, n, steady) for m in range(61) for n in range(97) for steady in (False, True)]
script = js + """
const rows = JSON.parse(require('node:fs').readFileSync(0,'utf8'));
console.log(JSON.stringify(rows.map(args => read(...args))));
"""
actual = json.loads(subprocess.check_output(
    ["node", "-e", script], input=json.dumps(rows), text=True, timeout=25))
for (m, n, steady), answer in zip(rows, actual, strict=True):
    value = Fraction(1)
    if not steady and n > m:
        value = Fraction(n, sum(2**i for i in range(n)))
    expected = (value, value > 0, value >= Fraction(1, 2))
    got = (Fraction(answer["fraction"]), answer["green"], answer["half"])
    if got != expected or not got[1] or (n == m + 3 and got[2] != steady):
        raise ValueError((m, n, steady, got, expected))
print(f"PASS {len(rows)} Python / JavaScript exact comparisons, including all 61 repair rows")

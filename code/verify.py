"""Replay every check listed in code/checks.tsv and compare with evidence/.

Run from the repository root: python -I code/verify.py
Prints one MATCH or DIFF line per check and exits nonzero on any DIFF.
"""
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
bad = 0
for line in (ROOT / "code" / "checks.tsv").read_text().splitlines():
    if not line.strip() or line.startswith("#"):
        continue
    script, args, log, _ = line.split("\t")
    cmd = [sys.executable, "-I", str(ROOT / "code" / script), *args.split()]
    out = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, check=True).stdout
    ok = out == (ROOT / "evidence" / log).read_text()
    bad += not ok
    print(f"{'MATCH' if ok else 'DIFF '} {script} {args}".rstrip())
print("ALL MATCH" if bad == 0 else f"{bad} DIFF")
sys.exit(1 if bad else 0)

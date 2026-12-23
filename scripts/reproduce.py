#!/usr/bin/env python3
"""Regenerate or compare the integer certificates in a temporary directory.

The optional stripes generator requires NumPy. Lean itself reads none of
the Python output when checking the committed project.
"""
from hashlib import sha256
from pathlib import Path
from shutil import copytree, ignore_patterns
from tempfile import TemporaryDirectory
from subprocess import run
import sys

if not __debug__:
    raise SystemExit("Certificate audits require Python assertions. Disable -O and PYTHONOPTIMIZE.")

root = Path(__file__).resolve().parents[1]

def snapshot(folder):
    return {p.name: sha256(p.read_bytes()).hexdigest() for p in folder.glob("*.lean")}

with TemporaryDirectory(prefix="arratia-") as temp:
    dest = Path(temp)
    for folder in ["scripts", "Arratia"]:
        copytree(root / folder, dest / folder, ignore=ignore_patterns("__pycache__"))
    before = snapshot(dest / "Arratia")
    jobs = [
        ["make_grid"], ["make_packed"], ["make_wheel"], ["make_stripes"],
        ["make_buchstab", "--write"], ["make_buchstab"], ["make_cheb"],
        ["product_certificates"], ["prime_cells", "--write"], ["prime_cells"],
        ["lower4", "--write"], ["lower4"], ["theta4mesh", "--write"], ["theta4mesh"]
    ]
    for name, *options in jobs:
        script = f"scripts/{name}.py"
        print("+ python3", script, *options, flush=True)
        run([sys.executable, script, *options], cwd=dest, check=True)
    after = snapshot(dest / "Arratia")
    delta = [f for f in sorted(before.keys() | after.keys()) if before.get(f) != after.get(f)]
    if delta:
        raise SystemExit(f"Source discrepancies in {delta}")
    print(f"PASS  All regenerated files agree byte for byte. Compared {len(before)} Lean modules.")

#!/usr/bin/env python3
"""Build the pinned project, check the public statement and audit proof dependencies."""
from pathlib import Path
import argparse
import os
import re
from graphlib import TopologicalSorter
from shutil import which
import subprocess
import sys

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--lake', default='lake', help='Lake executable (default: lake on PATH)')
parser.add_argument('--packages', help='Optional Lake package override manifest for local caches')
parser.add_argument('--serial', action='store_true',
                    help='Build project modules one by one to limit peak memory on a fresh build')
args = parser.parse_args()
os.environ.setdefault("LEAN_NUM_THREADS", "1")

project = Path(__file__).resolve().parents[1]
executable = which(args.lake)
if not executable:
    parser.error("Lake was not found. Install Elan, add lake to PATH or supply --lake PATH.")
# Preserve the 'lake' basename when the executable is an Elan proxy.
lake = [os.path.abspath(executable)]
if args.packages:
    lake.append('--packages=' + str(Path(args.packages).resolve()))
commands = []
if args.serial:
    graph = {}
    for source in sorted((project / "Arratia").glob("*.lean")):
        name = "Arratia." + source.stem
        graph[name] = re.findall(r"^(?:public )?import (Arratia\.\w+)", source.read_text(encoding="utf-8"), re.M)
    commands.extend([*lake, "build", name] for name in TopologicalSorter(graph).static_order())
commands.append([*lake, 'build', 'Arratia', 'Challenge', 'Solution'])
# The two correspondence checks deliberately share declaration names.
# Run each in a separate Lean process.
for source in (
    'tests/Statement.lean',
    'ArratiaEquivalence.lean',
    'ArratiaStatementCheck.lean',
    'tests/AxiomAudit.lean',
    'tests/Dependencies.lean',
):
    commands.append([*lake, 'env', 'lean', '-j1', '-DElab.async=false', '-DautoImplicit=false', source])
commands.append([sys.executable, 'scripts/audit_sources.py'])
commands.append([sys.executable, 'scripts/check-lean-sources.py'])
for command in commands:
    print('+ ' + ' '.join(command), flush=True)
    result = subprocess.run(command, cwd=project)
    if result.returncode:
        raise SystemExit(result.returncode)

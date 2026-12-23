#!/usr/bin/env python3
"""Optional second kernel pass over compiled modules, one module per process."""
from pathlib import Path
from argparse import ArgumentParser
import os
import subprocess

root = Path(__file__).resolve().parents[1]
args = ArgumentParser(description=__doc__)
args.add_argument('--lake', default='lake')
args.add_argument('--packages', help='Optional Lake package override manifest')
args.add_argument('names', metavar='MODULE', nargs='*',
                  help='Module basenames. Defaults to the new proof modules.')
options = args.parse_args()
os.environ.setdefault('LEAN_NUM_THREADS', '1')
cmd = [options.lake]
if options.packages:
    cmd.append('--packages=' + str(Path(options.packages).resolve()))
cmd += ['env', 'lean', '-j1', '--run', 'tests/Replay.lean']
modules = options.names or sorted(
    p.stem for p in (root / "Arratia").glob('*.lean')
    if p.stem.startswith(('Lower4','Theta4','Upper4','LastTwo')) or p.stem in ('JointLaw','OnePrime','SourceAtoms','Decode','RationalLift',
            'RationalCoupling','PrefixHall','PrefixAtoms','PrefixSampling',
            'JointWitness','PrefixDenominator','IntegralTransport','PrefixRoutes',
            'SparseNetwork','ArcFlow','SparseFlow'))
for name in modules:
    subprocess.run([*cmd, 'Arratia.' + name], check=True, cwd=root)
print(f'Passed replay for {len(modules)} modules.', flush=True)

#!/usr/bin/env python3
"""Replay full Lean module proofs, including private declarations, in separate processes."""
from argparse import ArgumentParser
import os
from pathlib import Path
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
cmd += ['env', 'lean', '-j1', '-DautoImplicit=false', '-DElab.async=false',
        '--run', 'tests/Replay.lean']
core_modules = {
    'JointLaw', 'OnePrime', 'SourceAtoms', 'Decode', 'RationalLift',
    'RationalCoupling', 'PrefixHall', 'PrefixAtoms', 'PrefixSampling',
    'JointWitness', 'PrefixDenominator', 'IntegralTransport', 'PrefixRoutes',
    'SparseNetwork', 'ArcFlow', 'SparseFlow',
}
modules = options.names or sorted(
    p.stem for p in (root / "Arratia").glob('*.lean')
    if p.stem.startswith(('Lower4', 'Theta4', 'Upper4', 'LastTwo'))
    or p.stem in core_modules
)
if not modules:
    args.error('No Arratia modules were found for replay.')
for name in modules:
    subprocess.run([*cmd, 'Arratia.' + name], check=True, cwd=root)
print(f'Passed replay for {len(modules)} modules.', flush=True)

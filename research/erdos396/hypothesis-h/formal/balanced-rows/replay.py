"""Replay the balanced-row results with the pinned compiler and a built parent certificate."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('formal_conjectures', type=Path)
parser.add_argument('lean', type=Path)
parser.add_argument('certificate_build', type=Path)
parser.add_argument('output', type=Path)
args = parser.parse_args()
formal, lean, certificate, output = [x.resolve() for x in
    (args.formal_conjectures, args.lean, args.certificate_build, args.output)]
source = Path(__file__).resolve().parent
pins = {formal: '9097e2f90e66d2f6244209cb1c07f7120d17ec53',
        formal/'.lake/packages/mathlib': '0df444a360eaa60ab8c11dca51a86af692955474'}
for repo, pin in pins.items():
    if subprocess.check_output(['git', '-C', repo, 'rev-parse', 'HEAD'], text=True).strip() != pin:
        parser.error(f'Unexpected library revision in {repo}.')
if not subprocess.check_output([lean, '--version'], text=True).startswith('Lean (version 4.33.1,'):
    parser.error('This proof uses Lean 4.33.1.')
if hashlib.sha256((certificate/'Certificate.lean').read_bytes()).hexdigest() != '6a09e36884aa3f6962d9d77a488d2173242ce47acc8a4d2d5396ea3fa4b3fe42':
    parser.error('The parent certificate differs from the verified source.')
for name in ('Certificate.olean', 'Originals.olean'):
    if not (certificate/name).is_file():
        parser.error(f'The parent build is missing {name}.')
if any(output == p or p in output.parents for p in (source, formal, certificate)):
    parser.error('Choose a separate output directory.')
output.mkdir(parents=True, exist_ok=True)
libraries = [output, certificate, formal/'.lake/build/lib/lean', *sorted(formal.glob('.lake/packages/*/.lake/build/lib/lean'))]
env = {**os.environ, 'LEAN_PATH': os.pathsep.join(map(str,libraries))}
audit = {
    'BalancedRowSupply': ['Erdos396.BalancedRows.marked_endpoint'],
    'RatioBoxes': ['Erdos396.BalancedRows.Box.eventually_mark'],
    'BoxFeasibility': ['Erdos396.BalancedRows.product_compatible_boxes'],
    'RowConstants': [],
    'PencilWitnesses': ['Erdos396.CertificateAssembly.pencil_boxes', 'Erdos396.CertificateAssembly.pencil_isPencil'],
    'BalancedConjectures': [f'Erdos396.BalancedRows.{n}' for n in ('boxed_of_schinzel','large_endpoints','aligned_descending','both_originals')],
    'IndependentSupply': [f'Erdos396.BalancedRows.{n}' for n in ('independent_of_schinzel','boxed_of_independent','aligned_of_independent','originals_of_independent')],
}
for module, expected in audit.items():
    filename = module+'.lean'
    shutil.copyfile(source/filename, output/filename)
    result = subprocess.run([lean,'-o',module+'.olean',filename],cwd=output,env=env,
                            text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if result.returncode:
        raise SystemExit(result.stdout)
    found = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", result.stdout)
    if set(n for n, _ in found) != set(expected):
        raise RuntimeError(f'Expected axiom reports for {expected} in {module}: {result.stdout}')
    for theorem, axioms in found:
        if set(map(str.strip, axioms.split(','))) - {'propext','Classical.choice','Quot.sound'}:
            raise RuntimeError(f'Unexpected axioms for {theorem}: {axioms}')
    print(f'{module} passed', flush=True)

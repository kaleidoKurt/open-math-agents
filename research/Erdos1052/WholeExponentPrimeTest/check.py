"""Rebuild the proof from its Lean sources in an environment containing the registered imports."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

here=Path(__file__).resolve().parent
manifest=json.loads((here/'manifest.json').read_text())
build=Path(sys.argv[1]).resolve()
build.mkdir(exist_ok=True,parents=True)
env={**os.environ,'LEAN_PATH':str(build)+os.pathsep+os.environ['LEAN_PATH']}
assert 'version 4.33.1,' in subprocess.check_output(['lean','--version'],text=True)
for name in manifest['modules']:
    source=name+'.lean'
    assert hashlib.sha256((here/source).read_bytes()).hexdigest()==manifest['sha256'][source]
    p=subprocess.run(['lean','-j1','-o',build/(name+'.olean'),source],cwd=here,env=env,
                     capture_output=True,text=True)
    if p.returncode or "declaration uses 'sorry'" in p.stdout:
        sys.exit(p.stdout+p.stderr)
    if name==manifest['modules'][-1]:
        for theorem in manifest['theorems']:
            m=re.search("'"+re.escape(theorem)+r"' depends on axioms: \[([^\]]*)\]",p.stdout,re.S)
            assert m and sorted(x.strip() for x in m[1].split(','))==manifest['axioms']
            print(theorem,'checked',flush=True)

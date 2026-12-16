"""Recheck the fixed obstruction and the abstract obstruction theorem."""
import os
import sys
import subprocess
import tempfile
from pathlib import Path
import shutil
import re

here = Path(__file__).resolve().parent
for cmd in [['graph.py'], ['check.py','5'], ['check.py','6']]:
    subprocess.run([sys.executable, '-E', *cmd], cwd=here, check=True)
if '--only-python' in sys.argv:
    raise SystemExit(0)
lean = shutil.which(os.environ.get('LEAN', 'lean'))
if not lean:
    raise SystemExit('Install Lean 4.24.0 or point LEAN to the executable')
with tempfile.TemporaryDirectory(prefix='grove-') as tmp:
    work = Path(tmp)
    (work / 'NinetyNine').mkdir()
    shutil.copyfile(here.parent / 'lean-toolchain', work / 'lean-toolchain')
    env = dict(os.environ, LEAN_PATH=str(work))
    ver = subprocess.check_output([lean,'--version'], cwd=work, env=env, text=True)
    print(ver.strip(), flush=True)
    if 'version 4.24.0,' not in ver:
        raise SystemExit('Expected Lean 4.24.0')
    for f in ['lean5.txt', 'lean6.txt', '99.edges']:
        shutil.copyfile(here/f, work/f)
    for name in ['Control', 'Bob5', 'Bob6', 'Formal', 'General']:
        source = Path('NinetyNine', name+'.lean')
        code = (here/source).read_text(encoding='utf-8')
        if re.search(r'\b(sorry|admit|axiom|unsafe)\b',code):
            raise RuntimeError(f'Unexpected declaration in {source}')
        shutil.copyfile(here/source, work/source)
        print('Checking', source, flush=True)
        subprocess.run([lean, '-j2', '-DwarningAsError=true', '-o',
                        str(source.with_suffix('.olean')), str(source)],
                       cwd=work, env=env, check=True)
print('All obstruction checks passed.')

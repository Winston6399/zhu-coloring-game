"""Run set checks and rebuild the four Lean modules away from stale build files."""
from pathlib import Path
import argparse
import os
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = ('Hybrid21', 'Orbit', 'Ordinary', 'HybridPair')

def rebuild():
    exe = shutil.which(os.environ.get('LEAN', 'lean'))
    if not exe:
        raise SystemExit('Set LEAN to a Lean 4.24.0 executable.')
    with tempfile.TemporaryDirectory(prefix='hybrid-check-') as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        subprocess.run([exe, '--version'], cwd=tmp, env=env, check=True)
        for module in MODULES:
            src = module+'.lean'
            shutil.copyfile(ROOT/src, Path(tmp)/src)
            print('Checking', src, flush=True)
            cmd = [exe, '-DwarningAsError=true', '-j', '4', '-o', module+'.olean', src]
            result = subprocess.run(cmd, cwd=tmp, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, encoding='utf-8', errors='replace')
            print(result.stdout, end='', flush=True)
            if result.returncode or 'sorryAx' in result.stdout:
                raise SystemExit('Lean check failed in '+src)
    print('All four modules rebuilt.', flush=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only',choices=['lean','python'])
    args = parser.parse_args()
    if args.only != 'lean':
        for source in ('check_single.py','check_pairs.py'):
            subprocess.run([sys.executable,'-I',str(ROOT/source)], cwd=ROOT, check=True)
    if args.only != 'python':
        rebuild()

if __name__=='__main__':
    main()

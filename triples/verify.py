"""Check both triple-and-pair constructions from a fresh directory."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
BASE = ROOT.parent
CORE = BASE / 'five' / '157'


def lean_check(work):
    lean = shutil.which(os.environ.get('LEAN', 'lean'))
    if not lean:
        raise SystemExit('Set LEAN to the Lean 4.24.0 executable.')
    env = dict(os.environ, LEAN_PATH=str(work))
    version = subprocess.check_output([lean, '--version'], cwd=work, env=env, text=True)
    print(version.strip(), flush=True)
    if 'version 4.24.0,' not in version:
        raise RuntimeError('Unexpected Lean version')
    built = set()

    def build(name):
        if name in built:
            return
        src = Path(*name.split('.')).with_suffix('.lean')
        path = ROOT / src
        if not path.exists():
            path = (CORE if name.startswith('Five.') else BASE/'exact') / src
        code = path.read_text(encoding='utf-8-sig')
        for dep in re.findall(r'^import ((?:Five|Join)\.\w+)$', code, re.M):
            build(dep)
        if re.search(r'\b(sorry|admit|axiom|unsafe)\b', code):
            raise RuntimeError(f'Review {src}')
        (work / src.parent).mkdir(exist_ok=True)
        shutil.copyfile(path, work / src)
        print('Checking', name, flush=True)
        res = subprocess.run([lean, '-j3', '-DwarningAsError=true', '-o', str(src.with_suffix('.olean')),
                              str(src)], cwd=work, env=env, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT)
        log = res.stdout.decode('utf8')
        print(log, end='', flush=True)
        res.check_returncode()
        if 'sorryAx' in log or (name == 'Join.Main' and 'Join.exactFive' not in log):
            raise RuntimeError(f'Unexpected axiom report from {src}')
        built.add(name)

    build('Five.Audit')
    build('Join.Main')
    build('Blocks')
    print('Checked', len(built), 'Lean modules.', flush=True)


def independent(work):
    for path, arguments in [
        (ROOT/'count.py',[]), (ROOT/'graph.py',[]), (ROOT/'independent.py',[]), (ROOT/'check.py',[]),
        (CORE/'replay.py',['3']), (BASE/'four'/'replay.py',[]),
        (CORE/'replay.py',['6']), (BASE/'exact'/'replay.py',[])
    ]:
        print("Checking",path.parent.name,path.name,*arguments,flush=True)
        shutil.copyfile(path,work/path.name)
        subprocess.run([sys.executable,'-E',path.name,*arguments], cwd=work, check=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only', choices=['lean','python'])
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='tri-') as tmp:
        work = Path(tmp)
        for path in [BASE/'exact'/'join.txt', CORE/'lean-toolchain', BASE/'four'/'four.txt',
                     CORE/'pol.txt', CORE/'search3.txt', ROOT/'141.edges', ROOT/'145.edges']:
            shutil.copyfile(path, work / path.name)
        if args.only != 'python':
            lean_check(work)
        if args.only != 'lean':
            independent(work)
    print('All requested checks passed.')

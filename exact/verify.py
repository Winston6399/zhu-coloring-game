"""Check the connected exact-five construction from a fresh directory."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
CORE = ROOT.parent / 'five' / '157'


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
        path = (CORE if name.startswith('Five.') else ROOT) / src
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

    build('Join.Main')
    print('Checked', len(built), 'Lean modules.', flush=True)


def independent(work):
    for script in ('check.py', 'replay.py'):
        shutil.copyfile(ROOT / script, work / script)
        subprocess.run([sys.executable, '-E', script], cwd=work, check=True)
    if (work / '161.edges').read_text() != (ROOT / '161.edges').read_text():
        raise RuntimeError('Edge list mismatch')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only', choices=['lean','python'])
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='join161-') as tmp:
        work = Path(tmp)
        for path in [ROOT / 'join.txt', ROOT / 'lean-toolchain', CORE / '157.edges']:
            shutil.copyfile(path, work / path.name)
        if args.only != 'python':
            shutil.copyfile(ROOT / '161.edges', work / '161.edges')
            lean_check(work)
        if args.only != 'lean':
            independent(work)
    print('All requested checks passed.')

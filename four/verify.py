"""Rebuild the graph and both winning sides in a separate directory per order."""
import argparse
import importlib.util
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def module(path):
    spec = importlib.util.spec_from_file_location(path.stem, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def check(n):
    base = module(HERE.parent / 'five' / n / 'verify.py')
    audit = module(HERE.parent / 'audit' / 'check.py')
    lean = shutil.which(os.environ.get('LEAN', 'lean'))
    if not lean:
        raise SystemExit('Set LEAN to the Lean 4.24.0 executable.')
    with tempfile.TemporaryDirectory(prefix='four-' + n + '-') as tmp:
        work = Path(tmp)
        print('Order', n, flush=True)
        for item in base.DATA + ['lean-toolchain']:
            shutil.copyfile(base.ROOT / item, work / item)
        base.run_lean(work)
        audit.check_rules(lean, work, n)
        for item in ['Four.lean', 'four.txt']:
            shutil.copyfile(HERE / item, work / item)
        if re.search(r'\b(sorry|admit|axiom|unsafe)\b', (work / 'Four.lean').read_text(encoding='utf8')):
            raise RuntimeError('Review Four.lean')
        res = subprocess.run([lean, '-j3', '-DwarningAsError=true', str(work / 'Four.lean')],
                             cwd=work, env=dict(os.environ, LEAN_PATH=tmp),
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = res.stdout.decode('utf8')
        print(log, end='', flush=True)
        res.check_returncode()
        if 'sorryAx' in log or 'Zhu.Audit.exactGame' not in log:
            raise RuntimeError('Unexpected proof report')
        print('Order', n, 'passed.', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('order', choices=['157', '1025', 'all'], nargs='?', default='all')
    n = parser.parse_args().order
    subprocess.run([sys.executable, '-E', HERE / 'replay.py'], check=True)
    for value in (['157', '1025'] if n == 'all' else [n]):
        check(value)

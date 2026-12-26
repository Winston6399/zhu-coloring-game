"""Recheck the certificate and all examples. Requires only Python and Lean Std."""
import argparse, os, shutil, subprocess, sys, tempfile, re
from pathlib import Path
root=Path(__file__).resolve().parent
def verify_lean():
    lean=shutil.which(os.environ.get('LEAN','lean'))
    if not lean: raise SystemExit('Set LEAN to the Lean 4.24.0 executable')
    print(subprocess.check_output([lean,'--version'],text=True).strip(),flush=True)
    with tempfile.TemporaryDirectory() as name:
        d=Path(name)
        (d/'Barrier').mkdir()
        for path in list(root.glob('*.edges'))+[root/'policy.txt',root/'armed.txt',root/'dual.txt']:
            shutil.copyfile(path,d/path.name)
        for path in (root/'Barrier').glob('*.lean'):
            shutil.copyfile(path,d/'Barrier'/path.name)
        done=set()
        def build(unit):
            if unit in done: return
            path=d/'Barrier'/(unit+'.lean')
            src=path.read_text(encoding='utf8')
            assert not re.search(r'\b(sorry|admit|axiom|unsafe|partial)\b',src)
            for dep in re.findall(r'^import Barrier\.(\w+)',src,re.M): build(dep)
            print('Checking',unit,flush=True)
            subprocess.run([lean,'-j3','-DwarningAsError=true','-o','Barrier/'+unit+'.olean',
                            'Barrier/'+unit+'.lean'],cwd=d,env=dict(os.environ,LEAN_PATH=str(d)),check=True)
            done.add(unit)
        build('General')
        assert done=={p.stem for p in (d/'Barrier').glob('*.lean')}
        print(len(done),'Lean modules checked')
if __name__=='__main__':
    assert __debug__
    parser=argparse.ArgumentParser()
    parser.add_argument('--only',choices=['python','lean'])
    mode=parser.parse_args().only
    if mode!='lean':
        for name in ['graphs.py','coverage.py','check_dual.py','replay.py']:
            subprocess.run([sys.executable,'-B',name],cwd=root,check=True)
    if mode!='python': verify_lean()

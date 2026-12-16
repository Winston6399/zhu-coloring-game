"""Verify the independent counts and compile all Lean proofs in a clean directory."""
from pathlib import Path
import os, re, shutil, subprocess, sys, tempfile

def main():
    root=Path(__file__).resolve().parent
    lean=shutil.which(os.environ.get('LEAN','lean'))
    if not lean:raise SystemExit('Set LEAN to your Lean 4.24.0 executable')
    with tempfile.TemporaryDirectory(prefix='ring-') as temp:
        work=Path(temp)
        env=dict(os.environ,LEAN_PATH=temp)
        (work/'Ring').mkdir()
        for f in ['check.py','lean-toolchain']:
            shutil.copyfile(root/f,work/f)
        subprocess.run([sys.executable,'-E','check.py'],cwd=work,check=True)
        version=subprocess.check_output([lean,'--version'],cwd=work,env=env,text=True)
        print(version.strip(),flush=True)
        if 'version 4.24.0,' not in version:raise SystemExit('Expected Lean 4.24.0')
        for n in ['Base','Reply','Main','Cycles','General']:
            f=Path('Ring')/(n+'.lean')
            code=(root/f).read_text(encoding='utf8')
            if re.search(r'\b(sorry|admit|axiom|unsafe)\b',code):raise RuntimeError(f)
            shutil.copyfile(root/f,work/f)
            print('Checking',f,flush=True)
            subprocess.run([lean,'-j3','-DwarningAsError=true','-o',str(f.with_suffix('.olean')),str(f)],
                           cwd=work,env=env,check=True)
        print('All five modules verified.')
if __name__=='__main__':main()

"""Optional exact regeneration of all four policy files with a C++17 compiler."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

here=Path(__file__).resolve().parent
compiler=os.environ.get('CXX') or shutil.which('c++') or shutil.which('clang++')
if not compiler:
    raise SystemExit('Set CXX to the path of a GCC-compatible C++ compiler')
with tempfile.TemporaryDirectory(prefix='split-regen-') as tmp:
    for name,k,extra in [('s3',3,0),('s4',4,0),('pol',6,0),('join',6,4)]:
        exe=Path(tmp)/(name+('.exe' if os.name=='nt' else ''))
        subprocess.run([compiler,'-std=c++17','-O3','-DPALETTE='+str(k),'-DEXTRA='+str(extra),
                        str(here/'solve.cpp'),'-o',str(exe)],check=True)
        raw=subprocess.check_output([str(exe)])
        if raw.splitlines()!=(here/(name+'.txt')).read_bytes().splitlines():
            raise RuntimeError('Policy differs: '+name)
        print(name,len(raw.splitlines()),'policy rows match',flush=True)

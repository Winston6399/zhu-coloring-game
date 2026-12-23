"""Compare policy search output with the four published inputs. Optional."""
from pathlib import Path
import tempfile, os, subprocess, shutil
root=Path(__file__).resolve().parent
compiler=shutil.which(os.environ.get("CXX","leanc"))
if not compiler:raise SystemExit("Set CXX to the path to leanc, clang++ or g++")
with tempfile.TemporaryDirectory() as tmp:
 exe=Path(tmp)/("solve.exe" if os.name=="nt" else "solve")
 subprocess.run([compiler,"-O3",str(root/"discover.cpp"),"-o",str(exe)],check=True)
 for k in [3,4,5,7]:
    out=subprocess.check_output([str(exe),str(k)],text=True)
    if out!=(root/f"exact{k}.txt").read_text():raise RuntimeError(k)
    print(k,len(out.splitlines()),"policy rows match")

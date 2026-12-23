"""Rebuild the graph, replay three policies and check the Lean proof."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import argparse
import shutil
import subprocess
import os
import tempfile
import sys
import re

here = Path(__file__).resolve().parent
data = ['105.edges','q3.txt','q4.txt','q6.txt','lean-toolchain']

def check_lean(work):
    lean = os.environ.get('LEAN') or shutil.which('lean')
    if not lean:
        raise RuntimeError('Set LEAN to the Lean 4.24.0 executable.')
    env = dict(os.environ, LEAN_PATH=str(work))
    version = subprocess.check_output([lean,'--version'],cwd=work,env=env,text=True)
    print(version.strip(),flush=True)
    if 'version 4.24.0,' not in version:
        raise RuntimeError('Expected Lean 4.24.0')
    built = set()
    def build(name):
        if name in built:
            return
        path = Path(*name.split('.')).with_suffix('.lean')
        code = (here/path).read_text(encoding='utf-8')
        if re.search(r'\b(sorry|admit|axiom|unsafe)\b',code):
            raise RuntimeError('Unexpected declaration in '+name)
        for dep in re.findall(r'^import (Five\.\w+)',code,re.M):
            build(dep)
        (work/path.parent).mkdir(exist_ok=True)
        shutil.copyfile(here/path,work/path)
        print('Checking',name,flush=True)
        p = subprocess.run([lean,'-j3','-DwarningAsError=true','-o',str(path.with_suffix('.olean')),str(path)],
                           cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        out = p.stdout.decode('utf-8')
        print(out,end='',flush=True)
        p.check_returncode()
        if 'sorryAx' in out:
            raise RuntimeError('Unproved statement in '+name)
        for target,entry in [('Five.Audit','Zhu.Audit.exactGame')]:
            if name==target and entry not in out:
                raise RuntimeError('Missing theorem report for '+target)
        built.add(name)
    with ThreadPoolExecutor(max_workers=2) as pool:
        first=pool.submit(build,'Five.Cert')
        build('Five.Alice')
        first.result()
    build('Five.Audit')
    print('Checked',len(built),'Lean modules.',flush=True)

def check_python(work):
    for name,args in [('audit',[]),('generate',[])]+[('replay99',[i]) for i in ['q3.txt','q4.txt','q6.txt']]:
        shutil.copyfile(here/(name+'.py'),work/(name+'.py'))
        subprocess.run([sys.executable,'-E',name+'.py',*args],cwd=work,check=True)
    for f in data[:1]:
        if (here/f).read_bytes().splitlines()!=(work/f).read_bytes().splitlines():
            raise RuntimeError('Graph mismatch '+f)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only',choices=['lean','python'])
    args=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='hybrid-') as tmp:
        work=Path(tmp)
        for f in data:
            shutil.copyfile(here/f,work/f)
        if args.only!='python':
            check_lean(work)
        if args.only!='lean':
            check_python(work)
    print('All requested checks passed.')

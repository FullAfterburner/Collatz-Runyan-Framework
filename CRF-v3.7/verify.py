"""CRF v3.7 verification. Standard library only."""
import argparse, hashlib, json, os, re, subprocess, tempfile, zipfile
from pathlib import Path
root=Path(__file__).resolve().parent

def require(ok,msg):
    if not ok:raise SystemExit('FAIL '+str(msg))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def reports(path,exp):
    s=path.read_text(encoding='utf8')
    rows=re.findall(r"'([^'\r\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",s)
    got={n: sorted(x.strip() for x in a.split(',') if x.strip()) for n,a in rows}
    require(len(rows)==len(got)==len(exp) and got==exp and 'sorryAx' not in s,path)
    print('PASS',path.name,len(got),'matched reports',flush=True)
def prepare(work):
    for line in (root/'SHA256SUMS.txt').read_text().splitlines():
        h,n=line.split('  ',1)
        require(sha(root/n)==h,n)
    mods=json.loads((root/'modules.json').read_text())
    exp=json.loads((root/'expected-axioms.json').read_text())
    require(len(set(mods))==len(mods)==148 and len(exp)==1685,'inventory')
    require(all(set(a)<={'propext','Classical.choice','Quot.sound'} for a in exp.values()),'axioms')
    src=work/'source'
    for m in mods+['Joint148','MeanCheck36']:
        path=m.replace('.','/')+'.lean'
        (src/path).parent.mkdir(parents=True,exist_ok=True)
        (src/path).write_bytes((root/'source'/path).read_bytes())
    j=(src/'Joint148.lean').read_text()
    require(sorted(re.findall('^#print axioms (.+)$',j,re.M))==sorted(exp),'audit names')
    reports(root/'Joint148.log',exp)
    print('PASS source integrity and archived audit')
    return mods,exp
def rebuild(work,mods,exp):
    lake=Path.cwd()
    lean=subprocess.check_output(['lean','--version'],text=True)
    require('4.19.0,' in lean and '6caaee842e94' in lean,lean)
    pkg=lake/'.lake/packages/mathlib'
    require((pkg/'.git').exists(),'Run from the pinned Lake project with Mathlib in .lake/packages/mathlib')
    rev=subprocess.check_output(['git','-C',str(pkg),'rev-parse','HEAD'],text=True).strip()
    require(rev=='c44e0c8ee63ca166450922a373c7409c5d26b00b',rev)
    src=work/'source'
    obj=work/'out';obj.mkdir()
    logs=Path(tempfile.mkdtemp(dir=root,prefix='rebuild-'))
    print('Writing logs in',logs,flush=True)
    env=os.environ.copy()
    paths=[(lake/p).resolve() for p in env.get('LEAN_PATH','').split(os.pathsep) if p]
    require(paths,'Run with lake env python')
    paths=[p for p in paths if not any((p/(m.replace('.','/')+'.olean')).exists() for m in mods)]
    env['LEAN_PATH']=os.pathsep.join([str(obj),*map(str,paths)])
    for i,m in enumerate(mods+['MeanCheck36','Joint148'],1):
        f=m.replace('.','/')
        out=obj/(f+'.olean');out.parent.mkdir(parents=True,exist_ok=True)
        log=logs/(m+'.log')
        cmd=['lean','--root='+str(src)]
        if m!='Joint148':cmd+=['-o',str(out)]
        with log.open('wb') as fp:
            proc=subprocess.run(cmd+[str(src/(f+'.lean'))],cwd=obj,env=env,stdout=fp,stderr=subprocess.STDOUT)
        s=log.read_text(encoding='utf8',errors='replace')
        require(proc.returncode==0 and 'sorryAx' not in s and "declaration uses 'sorry'" not in s,log)
        print(i,m,flush=True)
    reports(logs/'Joint148.log',exp)
    print('PASS fresh Lean rebuild, 148 proof modules and 1685 matched reports.')
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--rebuild',action='store_true')
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        work=Path(temp)
        mods,exp=prepare(work)
        if args.rebuild:rebuild(work,mods,exp)

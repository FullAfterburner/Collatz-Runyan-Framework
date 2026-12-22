"""Run with lake env python verify.py in this directory. Python 3.10+."""
from pathlib import Path
import hashlib,json,os,re,subprocess,sys,tempfile

def require(ok,msg):
    if not ok: raise SystemExit('FAIL '+msg)
def read(p): return Path(p).read_text(encoding='utf-8-sig')
def reports(s):
    rows=re.findall(r"'([^'\r\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",s)
    a={n:sorted(x.strip() for x in b.split(',') if x.strip()) for n,b in rows}
    require(len(rows)==len(a)==1382 and a==expected,'joint reports differ')
def main():
    for line in read('SHA256SUMS.txt').splitlines():
        h,n=line.split('  ',1)
        require(hashlib.sha256(Path(n).read_bytes()).hexdigest()==h,n)
    require(len(set(mods))==len(mods)==105 and len(expected)==1382,'counts')
    require(all(set(v)<={'propext','Quot.sound','Classical.choice'} for v in expected.values()),'axioms')
    joint=read('source/Joint105.lean')
    require(re.findall('^import (.+)$',joint,re.M)==mods and re.findall('^#print axioms (.+)$',joint,re.M)==sorted(expected),'audit source')
    print('PASS file integrity and inventory',flush=True)
    if sys.argv[1:]==['--files-only']:return
    require(len(sys.argv)==1,'arguments')
    v=subprocess.check_output(['lean','--version'],text=True)
    require('4.19.0,' in v and '6caaee842e94' in v,'Lean version')
    rev=subprocess.check_output(['git','-C','.lake/packages/mathlib','rev-parse','HEAD'],text=True).strip()
    require(rev=='c44e0c8ee63ca166450922a373c7409c5d26b00b','Mathlib revision')
    src=Path('source').resolve()
    env=os.environ.copy()
    paths=[Path(p).resolve() for p in env['LEAN_PATH'].split(os.pathsep) if p]
    paths=[p for p in paths if not any((p/(m.replace('.','/')+'.olean')).is_file() for m in mods)]
    with tempfile.TemporaryDirectory() as temp:
        env['LEAN_PATH']=os.pathsep.join([temp,*map(str,paths)])
        for i,m in enumerate(mods+['Joint105'],1):
            rel=m.replace('.','/')
            obj=Path(temp)/(rel+'.olean')
            obj.parent.mkdir(parents=True,exist_ok=True)
            cmd=['lean','--root='+str(src)]
            if m!='Joint105':cmd+=['-o',str(obj)]
            proc=subprocess.run(cmd+[str(src/(rel+'.lean'))],cwd=temp,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            s=proc.stdout.decode('utf8','replace')
            if proc.returncode or 'sorryAx' in s or "declaration uses 'sorry'" in s:
                print(s);raise SystemExit('FAIL '+m)
            if m=='Joint105':reports(s)
            else:print(i,'/105',m,flush=True)
    print('PASS 105 modules rebuilt and 1382 joint reports matched')
mods=json.loads(read('modules.json'))
expected=json.loads(read('expected-axioms.json'))
if __name__=='__main__':main()

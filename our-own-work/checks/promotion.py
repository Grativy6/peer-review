"""Small, local experiment on BRRRT §13.5. Every row is invented test data.
One authoritative SQLite database in a new temporary directory. No external effects.
"""
import os,sqlite3,json,sys,platform
from pathlib import Path
import multiprocessing as mp
from tempfile import TemporaryDirectory

def connect(p):
 c=sqlite3.connect(str(p),isolation_level=None,timeout=15)
 c.execute('pragma synchronous=FULL')
 return c
def initial(p,remaining):
 c=connect(p)
 assert c.execute('pragma journal_mode=delete').fetchone()==('delete',)
 c.executescript('''
 CREATE TABLE active(scope TEXT PRIMARY KEY, generation INTEGER NOT NULL, content TEXT NOT NULL);
 CREATE TABLE policy(scope TEXT PRIMARY KEY, version INTEGER, required TEXT, valid INTEGER);
 CREATE TABLE grant_limit(id TEXT PRIMARY KEY, left_count INTEGER CHECK(left_count>=0));
 CREATE TABLE grants(id TEXT PRIMARY KEY, who TEXT, action TEXT, scope TEXT, candidate TEXT,
  consequence TEXT, expires INTEGER, revoked INTEGER, pool TEXT);
 CREATE TABLE journal(seq INTEGER PRIMARY KEY, request TEXT UNIQUE, scope TEXT, expected INTEGER,
  observed INTEGER, prior TEXT, candidate TEXT, status TEXT, debit INTEGER, detail TEXT);
 INSERT INTO active VALUES('red',0,'A'),('blue',0,'A');
 INSERT INTO policy VALUES('red',1,'quality,scope',1),('blue',1,'quality,scope',1);
 ''')
 c.execute('insert into grant_limit values(?,?)',('demo',remaining))
 for key,scope,candidate in [('rB','red','B'),('rC','red','C'),('rA','red','A'),('bB','blue','B')]:
  c.execute('insert into grants values(?,?,?,?,?,?,?,?,?)',(key,'reviewer','promote',scope,candidate,'display',20,0,'demo'))
 c.close()
def proposal(ident,scope='red',v='B',g=0):
 return dict(request=ident,scope=scope,expected=g,candidate=v,principal='reviewer',action='promote',
   consequence='display',grant=scope[0]+v,policy=1,time=10,evidence=[(f,v,15,True) for f in ['quality','scope']])
def snapshot(p):
 c=connect(p)
 assert c.execute('pragma integrity_check').fetchall()==[('ok',)]
 ans=dict(active=c.execute('select * from active order by scope').fetchall(),
  fuel=c.execute('select left_count from grant_limit').fetchone()[0],
  journal=c.execute('select request,scope,expected,observed,prior,candidate,status,debit from journal order by seq').fetchall())
 c.close()
 return ans
def process(p,x,point=None,start=None):
 c=connect(p)
 if start:start.wait(15)
 def stop(name):
  if name==point:os._exit(73) # Only this fresh child exits. Parent reopens the database.
 c.execute('begin immediate')
 scope=x['scope'];t=x['time']
 g,prior=c.execute('select generation,content from active where scope=?',(scope,)).fetchone()
 version,names,valid=c.execute('select version,required,valid from policy where scope=?',(scope,)).fetchone()
 gr=c.execute('select who,action,scope,candidate,consequence,expires,revoked,pool from grants where id=?',(x['grant'],)).fetchone()
 labels=[i[0]for i in x['evidence']]
 def guard():
  if x['expected']!=g:return 'stale'
  if not valid or version!=x['policy']:return 'policy'
  if sorted(labels)!=sorted(names.split(',')):return 'gate-set'
  if any(v!=x['candidate'] for _,v,end,ok in x['evidence']):return 'candidate'
  if any(end<=t or ok is not True for _,v,end,ok in x['evidence']):return 'evidence'
  if not gr or gr[:5]!=(x['principal'],x['action'],scope,x['candidate'],x['consequence']):return 'grant'
  if gr[5]<=t or gr[6]:return 'expired-or-revoked'
  if c.execute('select left_count from grant_limit where id=?',(gr[7],)).fetchone()[0]<1:return 'spent'
  return 'applied'
 prev=c.execute('select status from journal where request=?',(x['request'],)).fetchone()
 if prev:
  c.execute('rollback');c.close();return 'repeat-declined'
 verdict=guard();ok=verdict=='applied'
 stop('checked')
 if ok:
  cur=c.execute('update active set generation=generation+1,content=? where scope=? and generation=?',(x['candidate'],scope,g))
  assert cur.rowcount==1
  stop('pointer')
  cur=c.execute('update grant_limit set left_count=left_count-1 where id=? and left_count>=1',(gr[7],))
  assert cur.rowcount==1
  stop('debit')
 detail=dict(input=x,policy=[version,names,valid],grant=gr,clock=t)
 c.execute('insert into journal(request,scope,expected,observed,prior,candidate,status,debit,detail)values(?,?,?,?,?,?,?,?,?)',
  (x['request'],scope,x['expected'],g,prior,x['candidate'],verdict,int(ok),json.dumps(detail,sort_keys=True)))
 stop('receipt');c.execute('commit');stop('committed')
 c.close();return verdict

def run():
 result={'environment':{'sqlite':sqlite3.sqlite_version,'python':platform.python_version(),'journal':'DELETE','sync':'FULL','clock':'fixed model tick 10','limits':'one local database, finite named scopes, no external side effects'},'races':[],'crashes':[],'mutations':[]}
 ctx=mp.get_context('spawn')
 with TemporaryDirectory(prefix='pal-bracket-')as root:
  def setup(name,count=1):
   p=Path(root)/(name+'.sqlite');assert not p.exists();initial(p,count);return p
  # A content-only comparison cannot distinguish a return from no intervening promotion.
  p=setup('returned',4);before=snapshot(p)
  old=proposal('old','red','C',0)
  assert process(p,proposal('B'))=='applied'
  assert process(p,proposal('A','red','A',1))=='applied'
  after=snapshot(p)
  assert before['active'][1][2]==after['active'][1][2] and after['active'][1][1]==2
  assert process(p,old)=='stale'
  assert snapshot(p)['fuel']==2
  result['same_content']={'before':before,'after':after,'with_stale_request':snapshot(p)}
  # Same content may be installed again. Excluding no-op commits is another possible scope rule.
  p=setup('same',2)
  assert process(p,proposal('again','red','A'))=='applied'
  assert process(p,old)=='stale'
  result['same_payload_generation']=snapshot(p)
  for i in range(6):
   for kind in ['stale','spent']:
    p=setup(kind+str(i),2 if kind=='stale' else 1)
    jobs=[proposal('first'),proposal('second','red','C')if kind=='stale'else proposal('second','blue','B')]
    start=ctx.Barrier(2,timeout=15)
    children=[ctx.Process(target=process,args=(p,x,None,start))for x in jobs]
    for ch in children:ch.start()
    for ch in children:ch.join(24);assert ch.exitcode==0
    last=snapshot(p)
    assert sorted(t[-2]for t in last['journal'])==['applied',kind]
    assert sum(t[1]for t in last['active'])==1 and last['fuel']==int(kind=='stale')
    assert sum(t[-1]for t in last['journal'])==1
    result['races'].append(dict(kind=kind,requests=jobs,actual=last))
  for k in ('checked','pointer','debit','receipt','committed'):
   p=setup(k);x=proposal('event');pre=snapshot(p)
   ch=ctx.Process(target=process,args=(p,x,k));ch.start();ch.join(22);assert ch.exitcode==73
   post=snapshot(p)
   if k!='committed':assert pre==post
   else:
    assert post['fuel']==0 and post['active'][1]==('red',1,'B') and len(post['journal'])==1 and post['journal'][0][-2:]==('applied',1)
    assert process(p,x)=='repeat-declined'and snapshot(p)==post
   result['crashes'].append(dict(after=k,child_exit=ch.exitcode,request=x,before=pre,recovered=post))
  for i,(expected,update,sql)in enumerate([
   ('grant',dict(grant='absent'),None),('grant',dict(principal='other'),None),
   ('grant',dict(consequence='other'),None),('grant',dict(grant='rC'),None),
   ('gate-set',dict(evidence=[('quality','B',15,True)]),None),
   ('gate-set',dict(evidence=[('quality','B',15,True)]*2),None),
   ('candidate',dict(evidence=[('quality','C',15,True),('scope','B',15,True)]),None),
   ('evidence',dict(time=15),None),('policy',{},'update policy set valid=0'),
   ('policy',dict(policy=2),None),('expired-or-revoked',{},'update grants set expires=10'),
   ('expired-or-revoked',{},'update grants set revoked=1')]):
   p=setup('bad'+str(i));x=proposal(str(i));x.update(update)
   if sql:
    c=connect(p);c.execute(sql);c.close()
   pre=snapshot(p);verdict=process(p,x);post=snapshot(p)
   assert verdict==expected and pre['active']==post['active']and pre['fuel']==post['fuel']
   assert len(post['journal'])==1 and post['journal'][0][-2:]==(expected,0)
   result['mutations'].append(dict(input=x,change=sql,expected=expected,recovered=post))
 print(len(result['races']),'races',len(result['crashes']),'child exits',len(result['mutations']),'rejections')
 Path(sys.argv[1]).write_text(json.dumps(result,indent=1))
if __name__=='__main__':run()

"""Pinned miniature implementations for three PAL 2.4 test purposes.
This is a reviewer's experiment. It grants no permission and issues no PAL receipt.
"""
from itertools import product
from collections import deque,Counter
from fractions import Fraction as F
from copy import deepcopy
import json,hashlib
from pathlib import Path
from sys import argv

YES,NO,UNK="yes","no","unknown"
def j(x):return json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=False)
def H(x):return hashlib.sha256(j(x).encode()).hexdigest()
results={}
def test(name,source,actual,expected):
 assert name not in results
 results[name]=dict(input=source,input_sha256=H(source),actual=actual,expected=expected)
 if actual!=expected:raise ValueError((name,actual,expected))
def emit():
 print(len(results),"matched cases",Counter(k.split('.')[0]for k in results))
 Path(argv[1]).write_text(json.dumps(results,ensure_ascii=False,indent=1))

# T73. Finite states are (done?, pending p?, resolve-enabled?). Observation is done?.
# Work projection excludes the answer, as in T ¶1449. A suffix includes the empty word.
def step(s,i):
 a,p,r=s
 if i=='resolve(p)':return (a or (p and r),False if r else p,r)
 if i=='queue(p)':return (a,True,r)
 if i=='idle':return s
 raise ValueError("out-of-aperture operation")
def walk(s,w):
 for token in w:s=step(s,token)
 return s
def separate(s,t,alphabet):
 # Search the reachable product graph, with an explicit shortest distinguishing suffix.
 todo=deque([(s,t,[])]);seen=set()
 while todo:
  a,b,h=todo.popleft()
  if (a,b)in seen:continue
  seen.add((a,b))
  if a[0]!=b[0]:return h
  for token in alphabet:todo.append((step(a,token),step(b,token),h+[token]))
 return None
def partition(states,alphabet):
 # Independent finite partition iteration. Stop on equality of equivalence relations.
 ids={s:s[0] for s in states}
 for _ in range(len(states)+1):
  keys={s:(s[0],tuple(ids[step(s,a)] for a in alphabet))for s in states}
  new={s:sorted(set(keys.values())).index(keys[s]) for s in states}
  if all((ids[s]==ids[t])==(new[s]==new[t])for s,t in product(states,repeat=2)):return new
  ids=new
 raise AssertionError
def what(s,t,A):
 # No silent coercion of a missing rule to a disabled one.
 cur=YES if s[0]==t[0]else NO
 if None in s[1:] or None in t[1:]:return [cur,UNK,UNK,None]
 w=separate(s,t,A)
 return [cur,YES if s[1:]==t[1:]else NO,YES if w is None else NO,w]
def t73():
 s=(False,True,True);drop=(False,False,True);off=(False,True,False)
 idle=['idle'];r='resolve(p)';A=['idle',r];B=A+['queue(p)']
 def check(label,source,restore,ap,expected):
  test('T73.'+label,[source,restore,ap],what(source,restore,ap),expected)
 check('exact',s,tuple(list(s)),B,[YES,YES,YES,None])
 check('drop',s,drop,A,[YES,NO,NO,[r]])
 check('drop-idle-only',s,drop,idle,[YES,NO,YES,None])
 check('disabled',s,off,A,[YES,NO,NO,[r]])
 check('missing-rule',s,(False,True,None),A,[YES,UNK,UNK,None])
 check('bad-decoder',s,(True,True,True),A,[NO,YES,NO,[]])
 check('two-steps',drop,(False,False,False),B,[YES,NO,NO,['queue(p)',r]])
 check('same-forever-different-state',(True,True,True),(True,False,False),B,[YES,NO,YES,None])
 test('T73.stale-aperture',[idle,A],set(A).issubset(idle),False)
 def supports(aperture,k_requested,probes):
  if k_requested is None:return False
  return all(w in probes for k in range(k_requested+1)for w in product(aperture,repeat=k))
 test('T73.finite-unbounded',[idle,None,[[],['idle']]],supports(idle,None,{(),('idle',)}),False)
 test('T73.finite-exact',[idle,1,[[],['idle']]],supports(idle,1,{(),('idle',)}),True)
 # A short finite probe cannot prove behavior on all words. The next distinguishing word is explicit.
 states=list(product([False,True],repeat=3))
 for name,alphabet in [('idle',idle),('resolve',A),('queue',B)]:
  blocks=partition(states,alphabet);pairs=0;histo=Counter()
  for a,b in product(states,repeat=2):
   w=separate(a,b,alphabet)
   assert (w is None)==(blocks[a]==blocks[b])
   if w is not None:
    assert walk(a,w)[0]!=walk(b,w)[0]
    assert all(walk(a,v)[0]==walk(b,v)[0]for k in range(len(w))for v in product(alphabet,repeat=k))
   histo['equivalent'if w is None else str(len(w))]+=1;pairs+=1
  test('T73.full-'+name,[states,alphabet],[pairs,len(set(blocks.values())),dict(histo)],
    {'idle':[64,2,{'equivalent':32,'0':32}],
     'resolve':[64,3,{'equivalent':26,'0':32,'1':6}],
     'queue':[64,4,{'equivalent':22,'0':32,'1':6,'2':4}]}[name])

# T74. Preserve a full predicate vector, with no precedence collapsing a no or unknown.
# A separate event oracle represents the stipulated source values. Each event is
# [event code, event ID, previous ID, input, value, output].
source={'id':'source-A','v':4,'channel':11,'map':{5:50,6:60},'events':[[50,2],[60,3]],'task':'task-A','out':19}
base={'id':'source-A','v':4,'channel':11,'target':['task-A',4,19],
      'events':[[5,50,None,0,2,2],[6,60,50,2,3,5]],'status':YES}
def validate(s,b):
 if b.get('status') not in [YES,NO,UNK,'unavailable','outside']:raise TypeError
 ev=b['events'];abi={};prev=None;last=0
 abi['source']=b['id']==s['id'];abi['version']=b['v']==s['v']
 abi['association']=b['channel']==s['channel'] and all(s['map'].get(a)==i for a,i,*_ in ev)
 abi['sequence']=[e[1] for e in ev]==list(dict(s['events']))
 abi['links']=True;abi['arithmetic']=True
 for code,uid,prior,x,n,y in ev:
  abi['links'] &= (prior==prev and x==last)
  abi['arithmetic'] &= y==x+n
  last=y;prev=uid
 abi['payload']=all(dict(s['events']).get(i)==n for _,i,_,_,n,_ in ev)if b.get('binding',True)else None
 abi['applicable']=b['target']==[s['task'],s['v'],s['out']]
 checks={k:UNK if v is None else YES if v else NO for k,v in abi.items()}
 checks['evidence']=b['status']
 return dict(checks=checks,admit=all(x==YES for x in checks.values()))
def t74():
 def check(label,change=None,fail=(),other=None):
  b=deepcopy(base)
  if change:change(b)
  wanted={k:NO if k in fail else YES for k in ('source','version','association','sequence','links','arithmetic','payload','applicable','evidence')}
  if other:wanted.update(other)
  test('T74.'+label,[source,b],validate(source,b),dict(checks=wanted,admit=not(fail or other)))
 check('original')
 check('replaced',lambda b:b.update(id='source-B'),['source'])
 check('stale-version',lambda b:b.update(v=3),['version'])
 check('reordered',lambda b:b['events'].reverse(),['sequence','links'])
 check('omitted',lambda b:b['events'].pop(),['sequence'])
 check('extra-duplicate',lambda b:b['events'].append(b['events'][1][:]),['sequence','links'])
 def mutate(i,k,v):return lambda b:b['events'][i].__setitem__(k,v)
 check('wrong-predecessor',mutate(1,2,51),['links'])
 check('changed-value',mutate(0,4,3),['arithmetic','payload'])
 check('wrong-code-consistent',mutate(0,0,6),['association'])
 check('inapplicable',lambda b:b.update(target=['task-B',4,19]),['applicable'])
 check('unknown',lambda b:b.update(status=UNK),other={'evidence':UNK})
 check('unavailable',lambda b:b.update(status='unavailable'),other={'evidence':'unavailable'})
 check('outside',lambda b:b.update(status='outside'),other={'evidence':'outside'})
 check('unknown-and-stale',lambda b:b.update(status=UNK,v=3),['version'],{'evidence':UNK})
 check('digest-without-binding',lambda b:b.update(binding=False,digest=H(b['events'])),other={'payload':UNK})
 for i in [0,1,3,4,5]:
  check('balanced-'+str(i),lambda b:b.update(events=[[5,50,None,0,i,i],[6,60,50,i,5-i,5]]),['payload'])
 # Compare an output with its original record, including a forged disposition.
 record={**base,'status':UNK}
 for replacement in (True,False,0,'no','yes',None,UNK):
  transmitted=validate(source,record)
  transmitted['checks']['evidence']=replacement
  transmitted['admit']=replacement in [YES,True]
  test('T74.forbid-coercion-'+repr(replacement),[record,transmitted],
       transmitted==validate(source,record),replacement==UNK)

# T75. Independent scope register, flat input graph and explicit ownership.
# Node row = [epoch,unit,child IDs,exclusive charge IDs]. Charges = [owner,quantity].
tree={'A':[1,'credit',['B','C'],[1]],'B':[1,'credit',[],[2]],'C':[1,'credit',[],[3]]}
costs={1:['A',3],2:['B',5],3:['C',7]}
policy={'scope':['A','B','C'],'excluded':['X'],'unit':'credit','epoch':1,'prior':0,
 'owners':{1:'A',2:'B',3:'C'},'links':{'A':['B','C'],'B':[],'C':[]},'rates':{'credit':[1,1]}}
def total(p,b):
 nodes=b['tree'];c=b['charges'];active=set();done=set();seen=set();owners={};unknown=[]
 class Fault(Exception):pass
 def need(condition,msg):
  if not condition:raise Fault(msg)
 def visit(u):
  need(u not in active,'cycle');need(u not in done,'shared-child')
  need(u in nodes,'missing-child');need(u in p['scope'],'unexpected-child')
  active.add(u)
  epoch,unit,subs,events=nodes[u]
  need(epoch==p['epoch'],'epoch')
  need(unit in p['rates'],'unit')
  rate=F(*p['rates'][unit]);need(rate>0,'conversion')
  local=0
  for i in events:
   need(i not in seen,'duplicate-event');seen.add(i);need(i in c,'missing-value')
   owner,v=c[i];need(u==owner,'overlap');owners[i]=u
   if v is None:unknown.append(i)
   else:need(type(v)is int and v>=0,'negative');local+=v
  acc=local*rate+sum(visit(child)for child in subs)
  need(sorted(subs)==sorted(p['links'][u]),'missing-child')
  active.remove(u);done.add(u)
  return acc
 try:
  need(not b.get('waiver'),'unadopted-exception')
  need(b.get('prior')==p['prior'] and b.get('epoch')==p['epoch'],'epoch')
  a=visit('A')
  need(done==set(p['scope']),'missing-child')
  need(owners==p['owners'],'owner-or-coverage')
  need(not(set(c)-seen-set(p.get('excluded_events',[]))),'extra-event')
  if unknown:return [UNK,'quantity',sorted(unknown)]
  # Independent event-based sum once per expected owner.
  alt=sum(F(*p['rates'][nodes[u][1]])*c[i][1] for i,u in p['owners'].items())
  need(a==alt,'sum')
  return [YES,str(a+p['prior'])]
 except Fault as e:return [NO,str(e)]
def t75():
 def check(name,expected,f=None):
  p=deepcopy(policy);b=dict(tree=deepcopy(tree),charges=deepcopy(costs),prior=0,epoch=1)
  if f:f(p,b)
  test('T75.'+name,[p,b],total(p,b),expected)
 check('original',[YES,'15'])
 def deeper(p,b):
  b['tree']['B'][2].append('D');p['links']['B'].append('D');p['links']['D']=[];p['scope'].append('D')
  b['tree']['D']=[1,'half',[],[4]];p['rates']['half']=[1,2];p['owners'][4]='D';b['charges'][4]=['D',5]
 check('three-level-rate',[YES,'35/2'],deeper)
 check('cycle',[NO,'cycle'],lambda p,b:b['tree']['C'][2].append('A'))
 check('dag',[NO,'shared-child'],lambda p,b:b['tree']['C'][2].append('B'))
 check('dup-id',[NO,'duplicate-event'],lambda p,b:b['tree']['C'][3].append(1))
 check('overlap',[NO,'overlap'],lambda p,b:b['charges'][2].__setitem__(0,'A'))
 def moved(p,b):
  b['tree']['A'][3].append(2);b['tree']['B'][3].clear();b['charges'][2][0]='A'
 check('same-flat-owner-change',[NO,'owner-or-coverage'],moved)
 check('unit',[NO,'unit'],lambda p,b:b['tree']['C'].__setitem__(1,'hour'))
 def wrongrate(p,b):deeper(p,b);p['rates']['half']=[-1,2]
 check('bad-rate',[NO,'conversion'],wrongrate)
 check('omitted',[NO,'missing-child'],lambda p,b:b['tree']['A'][2].pop())
 check('promised-missing',[NO,'missing-child'],lambda p,b:b['tree'].pop('C'))
 check('unknown',[UNK,'quantity',[3]],lambda p,b:b['charges'][3].__setitem__(1,None))
 check('negative',[NO,'negative'],lambda p,b:b['charges'][1].__setitem__(1,-2))
 check('zero',[YES,'8'],lambda p,b:b['charges'][3].__setitem__(1,0))
 check('waiver',[NO,'unadopted-exception'],lambda p,b:b.update(waiver=True))
 check('reset',[NO,'epoch'],lambda p,b:b.update(prior=8))
 check('topup',[NO,'epoch'],lambda p,b:b.update(epoch=2))
 def linked(p,b):
  p.update(prior=15,epoch=2);b.update(prior=15,epoch=2)
  for v in b['tree'].values():v[0]=2
 check('linked',[YES,'30'],linked)
 def excluded(p,b):
  p['excluded_events']=[99];b['charges'][99]=['X',None];b['tree']['X']=[1,'hour',[],[99]]
 check('outside',[YES,'15'],excluded)
 unresolved=dict(tree=tree,charges={**costs,3:['C',None]},prior=0,epoch=1)
 converted=deepcopy(unresolved);converted['charges'][3][1]=0
 test('T75.unknown-is-distinct',[unresolved,converted],total(policy,unresolved)==total(policy,converted),False)
 # Zero alone is legal. Only the independent prior record witnesses a change of status.
 def reasons_match(a,b):
  return all(i in b['charges'] and (v[1] is None)==(b['charges'][i][1] is None)
             for i,v in a['charges'].items())
 test('T75.coercion-detected',[unresolved,converted],reasons_match(unresolved,converted),False)
 # An explicit toy protected state with an observable contrasting successful transition.
 def attempt(fuel,work):
  if fuel<3:return ['denied',work]
  return ['complete',{**work,'cursor':work['cursor']+1}]
 work=dict(cursor=2,pending=['p'],version=4);frozen=deepcopy(work)
 test('T75.insufficient',[2,work],attempt(2,work),['denied',frozen])
 test('T75.sufficient',[3,work],attempt(3,work),['complete',{**frozen,'cursor':3}])
if __name__=='__main__':t73();t74();t75();emit()

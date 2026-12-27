"""Read-only inventory of the eight exact sources. No TeX execution.
Run: python3 -B audit.py /path/to/openai-math [--links references.tsv]
Requires pypdf. This checks targets, not the validity of a citation.
"""
from pathlib import Path
import argparse, hashlib, json, re
from collections import Counter

def numbered(ls):
 text='\n'.join(ls)
 types=dict(re.findall(r'\\newtheorem\{([A-Za-z]+)\}(?:\[\w+\])?\{([A-Za-z]+)\}',text))
 section=k=0
 items={}
 for n,l in enumerate(ls,1):
  l=re.split(r'(?<!\\)%',l)[0]
  if r'\addtocounter{section}{-1}' in l:section-=1
  for m in re.finditer(r'\\section(?=\s*[\{\[])|\\refstepcounter\{section\}|\\stepcounter\{theorem\}|\\begin\{(\w+)\}',l):
   if m[0].startswith((r'\section',r'\refstepcounter')):
    section+=1;k=0
   elif m[0].startswith(r'\stepcounter'):k+=1
   elif m[1] in types:
    k+=1;items[f'{section}.{k}']=(types[m[1]],n,l)
 return items

roman={'ArtinI':1,**{s:i for i,s in enumerate('0 I II III IV V VI VII VIII'.split()) if i}}
def cited(ls):
 text='\n'.join(ls)
 offset,line=0,1
 for m in re.finditer(r'\\cite\[([^\[\]]*)\]\{(I|II|III|IV|V|VI|VII|VIII|ArtinI)\}',text):
  line+=text.count('\n',offset,m.start());offset=m.start()
  meta=m[1]
  meta=re.sub(r'\\in\w+\{[^\}]+\}\{([0-9.]+)\}',r'\1',meta)
  for a in re.finditer(r'\b(Theorem|Lemma|Corollary|Proposition|Remark|Example|Definition|Construction|Convention|Notation|Assumption|Claim)s?[~\s]+(\d+\.\d+)',meta,re.I):
   yield (line,roman[m[2]],a[1].capitalize(),a[2],meta)


def require(ok,msg):
    if not ok:
        raise ValueError(msg)

def verified(path,blob):
    data=path.read_bytes()
    key=hashlib.sha1(b"blob %d\x00"%len(data)+data).hexdigest()
    require(key==blob, f"Different revision at {path}")
    return data

def inventory(papers):
    from pypdf import PdfReader
    contents={}
    for row in papers:
        n=row["n"]
        tex,pdf=row["tex_path"],row["pdf_path"]
        lines=verified(tex,row["tex"]).decode().splitlines()
        verified(pdf,row["pdf"])
        reader=PdfReader(pdf)
        dest={k:reader.get_destination_page_number(v)+1
              for k,v in reader.named_destinations.items() if v.page is not None}
        contents[n]=(lines,numbered(lines),dest,len(reader.pages))
    return contents

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('root',type=Path)
    cli.add_argument('--links',type=Path,help='New TSV, refuses overwrite')
    args=cli.parse_args()
    spec=json.loads(Path(__file__).with_name('sources.json').read_text(encoding='utf8'))
    papers=spec["sources"]
    for row in papers:
        folder=args.root/row["dir"]
        row.update(tex_path=folder/"build"/"main.tex",pdf_path=folder/"paper.pdf")
    all_docs=inventory(papers)
    links=[]
    counts=Counter()
    print("ID  pages  lines  proofs  numbered  linked  typed  label-targets")
    for i,(lines,book,anchors,pages) in all_docs.items():
        text="\n".join(lines)
        prefix="thm." if i==1 else "theorem."
        numbers={a[len(prefix):] for a in anchors if a.startswith(prefix)}
        require(numbers==set(book),(i,"numbering",sorted(numbers^set(book))[:3]))
        labels=Counter(re.findall(r'\\label\{([^{}]+)\}',text))
        refs={k.strip() for a in re.findall(r'\\(?:ref|eqref|Cref|cref|pageref|autoref|nameref|vref)\*?\{([^{}]+)\}',text) for k in a.split(',')}-{'#1'}
        require(not (refs-labels.keys()),(i,"reference",refs-labels.keys()))
        require(max(labels.values())==1,(i,"duplicate label"))
        macros={k:s['n'] for k,folder in re.findall(r'\\newcommand\{\\(\w+)\}\[2\]\{\\href\{\.\./(.*?)/paper\.pdf',text)
                for s in papers if s['dir']=='preprints/'+folder}
        linked=0
        for n,l in enumerate(lines,1):
            for key,kind,num in re.findall(r'\\(in[A-Z]\w+)\{([^}]+)\}\{([^}]+)\}',l):
                j=macros[key]
                target=kind+'.'+num
                page=all_docs[j][2].get(target)
                require(page is not None,(i,n,j,target))
                linked+=1
                links.append((i,n,j,"named",target,page))
        typed=0
        for n,j,kind,num,meta in cited(lines):
            dst=all_docs[j][1].get(num)
            require(dst and dst[0]==kind,(i,n,j,kind,num,dst))
            typed+=1
            anchor=('thm.' if j==1 else 'theorem.')+num
            links.append((i,n,j,"typed",kind+" "+num,all_docs[j][2][anchor]))
        proofs=text.count(r'\begin{proof}')
        print(i,pages,len(lines),proofs,len(book),linked,typed,len(refs))
        counts.update(pages=pages,lines=len(lines),proofs=proofs,numbered=len(book),
                      linked=linked,typed=typed,distinct_internal_targets=len(refs))
    print(dict(counts))
    print("Distinct named destinations",len({(j,key) for _,_,j,k,key,_ in links if k=="named"}))
    if args.links:
        with args.links.open('x',encoding='utf8',newline='') as out:
            print("source","line","target","method","item","page",sep="\t",file=out)
            for row in links:
                print(*row,sep="\t",file=out)

if __name__=="__main__":
    main()

"""Assemble the independent technical supplement and validate its links."""
from pathlib import Path
import os,re
import pymupdf as pdf

ROOT=Path(__file__).resolve().parent
TITLE='A Calculator for Twin-Prime Bounds'
URL='https://github.com/mingusb/twin-primes'
STUB='https://proof.invalid/'
dest=ROOT/'PrimeWindows-Appendix.pdf'
guide=pdf.open(ROOT/'Guide.pdf')
src=pdf.open(ROOT/'LeanAppendix.pdf')
assert len(guide)==90
GUIDES=['Cases','Inputs','Estimates','Trials','Resume','Sources','MathRefs','Tools','GapStudy','GapMath','GapMap','Candidate','Triple','PriceNote','NewRefs','RelayNote','WeightNote','CombinedNote','SpectrumNote','SharedNote','PowerNote','RectangleNote','StartNote','ProjectionNote','TargetNote','BlockNote','JointNote','BorderNote','BorderPrice','FrequencyNote','FrequencyLoss','FrequencyEnd','MeshNote','CRTNote','TraceNote','TraceFamily','SliceNote','FineNote','KnotNote','OriginalNote','SmoothNote','UnifiedNote','FourNote','EndNote','TiltNote','SelectNote','AfterNote','ReserveNote','IntegralNote','ReceiptNote','WideBlocks','WideFlow','ShiftNote','ShiftProducts','ShiftTail','ShiftMedium','ShiftLong','ShiftComplete','ShiftUse','ShiftCharge','ShiftSieve','ShiftIntegral','ShiftPool','ResolvedScores','SetScores','TiltFailure','OmittedNote','InsertNote','SchurNote','OutwardNote','FinalMass','OverlapPrice','OverlapDistribution','OverlapSix','OverlapCharge','OverlapLayer','OverlapCells','OverlapCap','OverlapPool','FlankSources','FlankGuard','FlankSquare','FlankMean','FlankWindow','FlankRate','FlankJoint','SiftedCount']
titles=['Benchmark comparisons','Brun calculation','Impostor bounds','Experiments and automation',
        'Research prompt','Benchmark references','Mathematical sources','Software and methods',
        'Gap experiment','Calculating the margin','Transferring the estimates','Twin-count ceiling',
        'Product estimates','Product transfer','Recent sieve papers','Which facts help with 154?','Selecting the smaller weight','Sieve combinations','Six recurring sizes','One bill for all positions','More prime bases','Two-test allowance','Where 156 must start','The two discarded functions','Updated 154 criterion','Every 78 even gap sizes','Counting classes and sizes together','One unrestricted square on 156 pairs','Keeping the cross terms','From weights to counts','Bounding large contributions','A frequency test for 154','Three sizes in each block','Counting starts without overlap','A cost floor for pair estimates','Adding marks to the sieve','Separating two sources of loss','Pricing shorter pieces','Comparing the two profiles together','Holding the original matrix fixed','Short smooth differences','Which rows affect 154?','The minimum number of exceptions','Ending remainders and starting primes','Two simultaneous conditions','Extracting 34 marks from 181 integers','Sizes after arbitrarily large gaps','Charging the preceding starts','Integrating the twin correction','The resulting allowance','Recovering a gap label','How many labels are required?','The marked estimate','Replacing primes by products','Rough and smooth divisors','A medium factor','One to three large factors','Completing the proof','A numerical comparison and sources','Counting marked factors','Converting the level into a sieve cost','The numerical comparison','Improved lower counts','A larger margin for two primes','The two failure sets','Two simultaneous conditions','The omitted coordinate','The cost of erasure','Changing the matrix','Ordinary rounding errors','The endpoint test','One price for prime products','Checking the distribution','Removing a duplicate charge','Bounding the residual','Pricing the triple','Certifying the integrals','Applying both changes','Explicit comparison','Reading the rows','An isolated cluster','Truncating the square','Residue collisions','Width of a neighborhood','Large preceding gaps','An isolated endpoint test','Sifting all 34 marks']
GUIDES.extend(['LabelCopies','WheelCount','SmoothPrice'])
titles.extend(['Repeating a label in a common interval','Small primes and finite boundary costs','The smooth price test'])
book=pdf.open()
assert len(titles)==len(guide)==len(GUIDES)
book.insert_pdf(guide,links=False)
target={'Main':0,'Lower':1,'Twins':4}
target.update({s:i for i,s in enumerate(GUIDES)})
for i in range(1,44):
    target['ref'+str(i)]=target['Sources' if i<=12 else 'MathRefs' if i<=24 else 'Tools' if i<=31 else 'NewRefs' if i<=36 else 'SharedNote' if i<=40 else 'StartNote' if i==41 else 'BlockNote' if i==42 else 'TraceFamily']
target['ref44']=target['SelectNote']
target['ref50']=target['FlankMean']
for i in range(45,48):target['ref'+str(i)]=target['ShiftUse']
for i in (48,49):target['ref'+str(i)]=target['ShiftCharge']
target['Directory']=len(book)
actual={}
for pg in src:
    h=re.findall(r'^([a-zA-Z0-9_.]+)\.lean$',pg.get_text(),re.M)
    if h:
        assert len(h)==1 and h[0] not in actual
        actual[h[0]]=pg.number
mods={p.stem for p in ROOT.glob('*.lean')}|{'Check','ApplySource','BrunResult','UpperResult','FineKernel','FineLog','FineCover','FinePart0','FinePart1','FinePart2','FineTotal','FineResult'}
assert mods==set(actual),mods^set(actual)
rows=34
capacity=3*rows
indices=(len(actual)+capacity-1)//capacity
stride=(len(actual)+indices-1)//indices
target['Listings']=target['Directory']+indices
target.update({n:target['Listings']+v for n,v in actual.items()})
navy=(.092,.22,.355)
ink=(.06,.06,.08)
gray=(.36,.43,.51)
links=[]
for index in range(indices):
    page=book.new_page(width=504,height=720)
    page.insert_text((39,31),TITLE,fontsize=9,color=navy)
    page.draw_line((39,41),(465,41),width=.53,color=ink)
    page.insert_text((39,72),'Proof index',fontsize=19,fontname='hebo',color=navy)
    page.insert_text((334,71),'DIRECTORY   %02d  /  %02d'%(index+1,indices),fontsize=9,color=navy)
    page.insert_text((39,94),'Select a module to open the Lean source. L numbers refer to the listing pages.',fontsize=10)
    links.append((page.number,pdf.Rect(36,18,360,39),'Main'))
    for k,key in enumerate(sorted(actual,key=str.lower)[index*stride:(index+1)*stride]):
        col,row=divmod(k,rows)
        x,y=39+145*col,121+row*15.6
        position=actual[key]+1
        f=min(8.9,108/pdf.get_text_length(key,fontname='helv',fontsize=1))
        page.insert_text((x,y),key,fontsize=f,color=navy)
        num='L'+str(position)
        page.insert_text((x+133-pdf.get_text_length(num,fontsize=8),y),num,fontsize=8,color=gray)
        links.append((page.number,pdf.Rect(x-1,y-10,x+134,y+3),key))
    page.draw_line((39,655),(465,655),width=.38,color=gray)
    page.insert_text((39,676),'Guide',fontsize=10,color=navy)
    links.append((page.number,pdf.Rect(37,664,78,681),'Main'))
    page.insert_text((92,676),'References',fontsize=10,color=navy)
    links.append((page.number,pdf.Rect(88,664,152,681),'Sources'))
    if index+1<indices:
        page.insert_text((183,676),'Next index page',fontsize=10,color=navy)
        links.append((page.number,pdf.Rect(181,664,280,681),page.number+1))
    elif index:
        page.insert_text((183,676),'First index page',fontsize=10,color=navy)
        links.append((page.number,pdf.Rect(181,664,280,681),'Directory'))
    page.insert_text((447,676),str(page.number+1),fontsize=10)
book.insert_pdf(src,links=False)
for doc,offset in [(guide,0),(src,target['Listings'])]:
    for pg in doc:
        idx=offset+pg.number
        if doc==src:
            links.append((idx,pdf.Rect(32,10,354,40),'Main'))
        for item in pg.get_links():
            uri=item.get('uri','')
            if uri.startswith(STUB):
                links.append((idx,item['from'],uri[len(STUB):]))
            elif uri:
                assert uri.startswith(('https://','http://','mailto:')),uri
                book[idx].insert_link({'kind':pdf.LINK_URI,'uri':uri,'from':item['from']})
            elif 'page' in item and item['page']>=0:
                links.append((idx,item['from'],offset+item['page']))
for idx,rect,key in links:
    where=key if isinstance(key,int) else target[key]
    assert 0<=where<len(book)
    book[idx].insert_link({'kind':pdf.LINK_GOTO,'from':rect,'page':where,'to':pdf.Point(0,0)})
toc=[[1,'Technical appendix',1]]
toc+=[[2,t,i+1] for i,t in enumerate(titles)]
toc+=[[1,'Proof index',target['Directory']+1],[1,'Lean listings',target['Listings']+1]]
toc+=[[2,n,target[n]+1] for n in actual]
book.set_toc(toc,collapse=1)
book.set_page_labels([{'startpage':0,'prefix':'','style':'D','firstpagenum':1},
                      {'startpage':target['Listings'],'prefix':'L','style':'D','firstpagenum':1}])
book.set_metadata({'title':TITLE+' – technical appendix','author':'Brian Mingus, Cognatory, LLC',
    'subject':'Twin prime research in Lean and a lower bound on Brun’s constant from published counts',
    'keywords':'twin prime conjecture, Brun, Lean, data mining, prime gaps'})
out=dest.with_suffix('.tmp.pdf')
book.save(out,garbage=4,deflate=True)
with pdf.open(out) as p:
    assert len(p)==len(book)
    assert 'How to read the comparisons' in p[0].get_text() and 'Sifting all' in p[86].get_text()
    reachable=set()
    for pg in p:
        assert pg.rect==pdf.Rect(0,0,504,720) and len(pg.get_text())>70
        for item in pg.get_links():
            assert STUB not in item.get('uri','')
            if item['kind']==pdf.LINK_GOTO:
                assert 0<=item['page']<len(p)
                if target['Directory']<=pg.number<target['Listings']:
                    reachable.add(item['page'])
    assert all(target[n] in reachable for n in actual)
os.replace(out,dest)
print(len(book),'pages,',len(actual),'listings,',len(links),'internal links')

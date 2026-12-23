"""Check the three-page reading copy independently of the source listings."""
from pathlib import Path
import os,shutil
import pymupdf as pdf

root=Path(__file__).resolve().parent
source=root/'note/TwinPrimeSieve.pdf'
out=root/'PrimeWindows-Research.pdf'
with pdf.open(source) as doc:
    assert len(doc)==3
    for i,page in enumerate(doc):
        assert page.rect==pdf.Rect(0,0,612,792)
        body=[b for b in page.get_text('blocks') if b[1]<730]
        assert all(47<b[0] and b[2]<565 and b[3]<716 for b in body)
        assert max(b[3] for b in body)>615
        for link in page.get_links():
            url=link.get('uri','')
            assert 'proof.invalid' not in url
            if url.startswith('https://github.com/mingusb/twin-primes/blob/main/'):
                assert (root/url.split('/main/')[1]).is_file()
            if link['kind']==pdf.LINK_GOTO:
                assert 0<=link['page']<len(doc)
        assert len(page.get_links())>16
        if i<2:
            assert any(l.get('page')==1-i for l in page.get_links())
    for p,words in enumerate([['1.84180169704896','2.0760116452','26.05109','3.1858547324','0.353001359','1.2881656798','007616538','26.01456','5,555','E28','Record?'],['I18','24.559608','325,231','330,785','591,463,116','1,182,850,955'],['References','0.353001359','224']]):
        for s in words: assert s in doc[p].get_text(),s
    assert any(l.get('uri')=='https://github.com/mingusb/twin-primes' for l in doc[0].get_links())
    print(len(doc),'pages,',sum(len(p.get_links()) for p in doc),'links, article checked')
tmp=out.with_suffix('.tmp.pdf')
shutil.copyfile(source,tmp)
os.replace(tmp,out)

"""Fetch a published data file, without executing code from its archive."""
import hashlib
import io
from pathlib import Path
import argparse
from urllib.request import Request,urlopen
from zipfile import ZipFile

NAME = 'Brun_Constant_v1_Lean.zip'
SOURCES = ['https://zenodo.org/records/24686577/files/'+NAME+'?download=1',
           'https://zenodo.org/api/records/24686577/files/'+NAME+'/content']
TABLE = 'verification/certificates/chaffin-twin-blocks.txt.xz'
ARCHIVE = 'dcf56eae66ef84a06b22814eba7919e7400e59ca4f081f6a091805c721a87b4a'
HASH = 'f4d044da832be3dff4b86b73972ff231c7a8a740c6f9dcc766ddb155892bb748'

def digest(blob):
    return hashlib.sha256(blob).hexdigest()

def download():
    for url in SOURCES:
        try:
            with urlopen(Request(url,headers={'User-Agent':'PrimeWindows-research/1.0'}),timeout=90) as f:
                data=f.read(20*1024*1024)
        except OSError as ex:
            print(str(ex),flush=True)
            continue
        if digest(data)==ARCHIVE:
            return data
        print('Unexpected download',digest(data),len(data),flush=True)
    raise RuntimeError('Supply the original file from doi.org/10.5281/zenodo.24686577 using --zip')

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('output',type=Path)
    parser.add_argument('--zip',type=Path)
    args=parser.parse_args()
    if not args.output.exists():
        data=args.zip.read_bytes() if args.zip else download()
        if digest(data)!=ARCHIVE:
            raise ValueError('wrong archive')
        with ZipFile(io.BytesIO(data)) as z:
            info=z.getinfo(TABLE)
            if info.file_size!=12711092:
                raise ValueError('wrong member size')
            table=z.read(info)
            if digest(table)!=HASH:
                raise ValueError('wrong block table')
        args.output.parent.mkdir(parents=True,exist_ok=True)
        with args.output.open('xb') as f:
            f.write(table)
    if digest(args.output.read_bytes())!=HASH:
        raise ValueError('wrong table already exists')
    print(HASH, args.output)

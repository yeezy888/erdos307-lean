"""Restore the two raw hit lists from the complete offline release.
Refuse to overwrite changed local data. No network access is involved.
"""
import gzip,hashlib,lzma,tempfile,os
from pathlib import Path
root=Path(__file__).resolve().parents[1]
out=root/'build'/'s61'
out.mkdir(exist_ok=True,parents=True)
def restore(p,opener,name,digest):
    if not p.is_file():
        raise SystemExit('Use the full v1.0.0 release to restore '+str(p.name)+'.')
    dst=out/name
    sha=hashlib.sha256()
    if dst.exists():
        with dst.open('rb') as src:
            for chunk in iter(lambda:src.read(2**20),b''):sha.update(chunk)
        if sha.hexdigest()!=digest:
            raise SystemExit(str(dst)+' differs from archived data. Keep it separately before restore.')
        print('already verified',name)
        return
    tmp=None
    try:
        with opener(p,'rb') as stream, tempfile.NamedTemporaryFile(dir=out,delete=False) as buf:
            tmp=Path(buf.name)
            for chunk in iter(lambda:stream.read(2**20),b''):
                buf.write(chunk)
                sha.update(chunk)
        if sha.hexdigest()!=digest:raise SystemExit('Digest mismatch for '+name)
        if dst.exists():raise SystemExit('Refusing to replace '+name)
        os.replace(tmp,dst)
        print('restored',name,digest)
    finally:
        if tmp is not None:tmp.unlink(missing_ok=True)
if __name__=='__main__':
    restore(root.parent/'data/u18.hit.xz',lzma.open,'u18.hit','04a51d71d86384ced4b9ebb4eda57d5aa7f678ed72c5d8aa43356fa9aececc0a')
    restore(root/'evidence/level61/u20.hit.gz',gzip.open,'u20.hit','85afca7d87ac6ade6a3a4855dc00407cccf1560b0f56db0ec1af453598c8460c')

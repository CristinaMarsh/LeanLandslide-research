"""Run from the source directory with the original embedded notebook previews present."""
from pathlib import Path
import shutil, hashlib, json, sys, runpy
from PIL import Image,ImageChops
import matplotlib as mpl
mpl.use('Agg')
import numpy as np
p=Path('art')
src=(p/'drive.py').read_text()
exec(compile(src,'art/drive.py','exec'))
def digest(f):return hashlib.sha256(f.read_bytes()).hexdigest()
log={}
for f in sorted(Path('art/saved').glob('*.png')):
 a,b=[Image.open(t).convert('RGBA') for t in (f,OUT/f.name)]
 assert a.size==b.size
 diff=sum(int(x.getbbox() is not None) for x in ImageChops.difference(a,b).split())
 log[f.stem]=dict(saved_png=digest(f),changed_channels=diff,dimensions=a.size)
 if diff:print('Check rendering environment',f.name)
 if f.stem!='Fig2':shutil.copyfile(OUT/(f.stem+'.pdf'),f.stem+'.pdf')
assert len(log)==7
# Retain the notebook originals. Add shear sign arrows and clarify the axis for the article.
s=src[src.index('sheet(65)'):src.index('sheet(33)')]
s=s.replace("group('C_Source_forces')","""group('Transverse_signs')
for x,txt in [(73,'$w_1$'),(90,'$w_2$')]:
    arrow(x,18,x,25.6,BLUE,1.0)
    label(x-3.9,21,txt,9.7,BLUE)
group('C_Source_forces')""")
s+=src[src.index('sheet(64)'):src.index('# %% Workflow')].replace("'Parallel force (kN)'","'Total parallel force (kN)'")
OUT=Path('art/annotated');OUT.mkdir(exist_ok=True)
exec(s)
for n in ('Fig1','Fig6'):shutil.copyfile(OUT/(n+'.pdf'),n+'.pdf')
Path('art/verification.json').write_text(json.dumps(dict(matplotlib=mpl.__version__,numpy=np.__version__,saved_previews=log),indent=2)+'\n')

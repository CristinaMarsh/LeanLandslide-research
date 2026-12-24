"""Typeset verbatim extracts from the LeanLandslide manuscript snapshot."""
import re,subprocess,json,hashlib
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor
from reportlab.lib.units import mm
for n,font in [('code','DejaVu Sans Mono'),('heavy','DejaVu Sans Mono:style=Bold'),('mark','Liberation Sans:style=Bold'),('aux','Liberation Sans')]:
    fm.registerFont(TTFont(n,subprocess.check_output(['fc-match','-f','%{file}',font],text=True)))
ink,blue,red,gray,line='#182431','#194E9A','#87341C','#425465','#b9c7cd'
root=Path('lean/LeanLandslide')
W=160*mm
trace={}
def tokenise(s):
    for t in re.findall(r'[a-zA-Z_][\w]*|[ ]+|.',s):
        if t in ['def','theorem','noncomputable','by','simpa','only','using','fun','have','rw','show','unfold','norm_num']:yield t,'heavy',blue
        elif t in ['usableReserve','IndependentAdmissible','independentAllocation_iff','remaining_shear_iff','forwardCap','magnitude_false_rejection']:yield t,'code',red
        elif t in ['ℝ','Prop','Type','Finset','∀','∃','↔','∧','∑','∈']:yield t,'code',blue
        else:yield t,'code',ink
def render(name,items,fs=8.45):
    lead=fs*1.34
    gap=10.8
    H=sum((z-a+1)*lead for f,a,z,tag in items)+gap*(len(items)-1)+6
    c=Canvas(name+'.pdf',pagesize=(W,H),invariant=1,initialFontName="code")
    c.setTitle('LeanLandslide | '+name+' | Source extracts')
    y=H-3-fs
    trace[name]=[]
    for k,(file,a,z,ref) in enumerate(items):
        p=root/(file+'.lean');block=p.read_text().splitlines()[a-1:z]
        trace[name].append(dict(path=str(p),lines=[a,z],sha256=hashlib.sha256(p.read_bytes()).hexdigest(),excerpt='\n'.join(block)))
        if k:
            c.setStrokeColor(HexColor(line));c.setLineWidth(.5);c.line(1,y+fs+gap/2,W-1,y+fs+gap/2)
        c.setFillColor(HexColor(ink));c.setFont('mark',10);c.drawString(1.7,y,'abc'[k])
        if ref:
            c.setFillColor(HexColor(gray));c.setFont('aux',8.2);c.drawRightString(W-1,y,ref)
        for j,s in enumerate(block):
            x=17
            tokens=list(tokenise(s))
            assert ''.join(t for t,_,_ in tokens)==s
            for t,font,col in tokens:
                assert all(ord(ch) in fm.getFont(font).face.charWidths for ch in t)
                c.setFont(font,fs);c.setFillColor(HexColor(col));c.drawString(x,y,t)
                x+=fm.stringWidth(t,font,fs)
            assert x<W-(fm.stringWidth(ref,'aux',8.2)+8 if ref and not j else 1),(x,s)
            y-=lead
        y-=gap
    c.showPage();c.save()
    print(name,round(W/mm,1),round(H/mm,1))
render('Fig2',[('AllocationStructure',8,9,'U'),('AllocationStructure',116,118,'Eq. (2)'),('AllocationStructure',121,126,'Eq. (3)')])
render('FigS2',[('HydraulicInterface',19,19,''),('InterfaceBounds',30,31,''),('ConditionalExclusion',102,109,'')],8.12)
Path('excerpts.json').write_text(json.dumps(trace,indent=2,ensure_ascii=False)+'\n')

from pathlib import Path
from hashlib import sha256
from tempfile import TemporaryDirectory
import os, shutil, subprocess, json, sys, zipfile
import matplotlib as mpl, matplotlib.pyplot as plt, numpy as np
from matplotlib import font_manager as fm
from matplotlib.patches import Rectangle, Polygon, Arc, FancyArrowPatch
from matplotlib.colors import LinearSegmentedColormap
SHOW = 'get_ipython' in globals()
ROOT=Path.cwd()
OUT=ROOT/'LeanLandslide_artwork'
OUT.mkdir(exist_ok=True)
FONTS=ROOT/'fonts'
FONTS.mkdir(exist_ok=True)
# Optional author-provided Arial. Supply matching, licensed regular and bold files.
USE_ARIAL=False
DPI=320
INK,BLUE,SOFT,GREY='#1d252a','#005e80','#e1ebef','#535f65'
W=160
def prepare_fonts():
    family='Arial' if USE_ARIAL else 'Liberation Sans'
    files=['arial.ttf','arialbd.ttf'] if USE_ARIAL else ['LiberationSans-Regular.ttf','LiberationSans-Bold.ttf']
    paths=[FONTS/f for f in files]
    if not all(f.exists() for f in paths):
        if USE_ARIAL: raise FileNotFoundError('Put arial.ttf and arialbd.ttf in ./fonts or disable USE_ARIAL.')
        url='https://deb.debian.org/debian/pool/main/f/fonts-liberation2/fonts-liberation2_2.1.5-1_all.deb'
        digest='35ffaa54f117e633e89a5da89af235a073b34dbe582726fbf6989568f7fd9bda'
        try:
            with TemporaryDirectory() as tmp:
                deb=Path(tmp)/'fonts.deb'
                subprocess.run(['wget','-nv','--timeout=20','--tries=2','-O',str(deb),url],check=True)
                if sha256(deb.read_bytes()).hexdigest()!=digest: raise ValueError('Unexpected font package checksum')
                subprocess.run(['dpkg-deb','-x',str(deb),tmp],check=True)
                share=Path(tmp)/'usr/share'
                for name in files: shutil.copy2(share/'fonts/truetype/liberation2'/name,FONTS)
                shutil.copy2(share/'doc/fonts-liberation2/copyright',FONTS/'LICENSE.txt')
        except (FileNotFoundError,subprocess.CalledProcessError):
            print("Network download unavailable. Using the bundled Liberation Sans files.")
            for filename,data in OFFLINE.items():
                (FONTS/filename).write_bytes(zlib.decompress(base64.b64decode(data)))
    for p in paths:
        if p.exists(): fm.fontManager.addfont(str(p))
    if all(p.exists() for p in paths):
        fm.fontManager.ttflist[:]=[f for f in fm.fontManager.ttflist if f.name!=family or Path(f.fname) in paths]
    for attr in ['normal','bold']:
        f=fm.findfont(fm.FontProperties(family=[family],weight=attr),fallback_to_default=False)
        print(attr,f)
    return family
family=prepare_fonts()
plt.rcParams.update({'font.family':[family],'font.size':8.6,'axes.labelsize':8.7,'axes.labelpad':3.2,
    'xtick.labelsize':8.3,'ytick.labelsize':8.3,'axes.linewidth':.65,'xtick.major.size':2.8,'ytick.major.size':2.8,
    'xtick.major.width':.6,'ytick.major.width':.6,'xtick.major.pad':2.5,'ytick.major.pad':2.5,
    'axes.spines.top':False,'axes.spines.right':False,'axes.edgecolor':INK,'text.color':INK,
    'axes.labelcolor':INK,'xtick.color':INK,'ytick.color':INK,'legend.frameon':False,'legend.fontsize':8.3,
    'figure.facecolor':'white','figure.dpi':145,'savefig.bbox':None,'svg.fonttype':'none','svg.hashsalt':'LL18',
    'pdf.fonttype':42,'ps.fonttype':42,'pdf.compression':6,'hatch.linewidth':.35})

# %% Mathematical typography
plt.rcParams.update({
    'text.usetex': False,
    'mathtext.fontset': 'cm',
    'mathtext.default': 'it',
    'mathtext.fallback': 'cm',
    'axes.unicode_minus': True,
    'pdf.fonttype': 42,
    'ps.fonttype': 42,
    'svg.fonttype': 'none',
    'svg.hashsalt': 'LeanLandslide_v20',
})
def case(h):
    # h is expressed in decimetres. Each decimetre costs 1 kN at the stated sensitivity.
    a,c,m=np.array([18,12,10])-h
    r=np.array([a,c]);cap=np.array([3,7]);b=np.minimum(r,cap)
    d=max(0,-m);U=b.sum();A=r.sum();P=min(A,cap.sum())
    assert sum(h)==27 and min(30-np.array(h))>0 and m+A==13 and d==7
    assert min(r)>=0 and sum(np.maximum(r-cap,0))==A-U
    return dict(head=np.array(h)/10,r=r,c=cap,b=b,d=d,U=U,A=A,P=P,lo=max(0,d-b[1]),hi=min(d,b[0]))
A,B=case([9,1,17]),case([1,9,17])
assert (A['U'],A['lo'],A['hi'])==(10,0,3) and (B['U'],B['lo'],B['hi'])==(6,4,3)
assert (B['P'],B['A'])==(10,20) and 2*A['hi']<A['d']
T,w,tau,trial=13,5,0,10
parallel=int(np.sqrt(T*T-w*w))
assert tau*tau+w*w<=T*T and parallel**2+w*w==T*T
assert T-abs(w)<trial<parallel<T and trial**2+w*w<T*T
for i in range(51):
    for j in range(51):
        for a,c in ((0,0),(8,3),(2,3)):
            assert min(a+i,c+j)-min(a,c)==min(i+max(a-c,0),j+max(c-a,0))
for t in range(11): assert min(8,3+t)-3==min(t,5)
for s in range(4): assert 2-min(2,3-s)==max(0,s-1)
print('Case A, q1 interval (kN): [0, 3]. Case B: empty (4 > 3). Disk projection (kN):',parallel)
def sheet(h):
    global H,fig,base,groups
    groups=[]
    H=h;fig=plt.figure(figsize=(W/25.4,H/25.4))
    base=fig.add_axes([0,0,1,1],xlim=(0,W),ylim=(0,H));base.axis('off')
def axes(x,y,width,height,name):
    ax=fig.add_axes([x/W,y/H,width/W,height/H]);ax.set_gid(name);return ax
def label(x,y,s,sz=8.6,col=INK,ha='center',b=False,**kwargs):
    return base.text(x,y,s,ha=ha,va='center',fontsize=sz,color=col,weight='bold' if b else 'normal',**kwargs)
def panel(x,s):label(x,H-2.55,s,10.4,ha='left',b=True)
def line(x,y,u,v,c=INK,lw=.75,ls='-',**kw):
    return base.plot([x,u],[y,v],c=c,lw=lw,ls=ls,solid_capstyle='butt',**kw)
def arrow(x,y,u,v,c=INK,lw=.9,style='-|>',scale=9):
    base.add_patch(FancyArrowPatch((x,y),(u,v),color=c,lw=lw,arrowstyle=style,mutation_scale=scale,shrinkA=0,shrinkB=0,zorder=3))
def box(x,y,u,v,fill='white',c=INK,lw=.7,**kwargs):
    base.add_patch(Rectangle((x,y),u-x,v-y,fc=fill,ec=c,lw=lw,**kwargs))
def poly(pts,fill,edge=INK,lw=.7,**kwargs):
    base.add_patch(Polygon(pts,fc=fill,ec=edge,lw=lw,**kwargs))
def dot(x,y,c=BLUE,s=3.3):
    base.plot(x,y,'o',color=c,ms=s,markeredgewidth=0,zorder=5)
def group(name):
    groups.append((len(base.get_lines())+len(base.texts)+len(base.patches),name))
def layers(svg):
    import xml.etree.ElementTree as ET
    for prefix,uri in [('','http://www.w3.org/2000/svg'),('xlink','http://www.w3.org/1999/xlink'),('inkscape','http://www.inkscape.org/namespaces/inkscape')]:
        ET.register_namespace(prefix,uri)
    doc=ET.parse(svg); root=doc.getroot()
    baseg=root.find(".//*[@id='axes_1']")
    if baseg is None: return
    parts=list(baseg)
    groupnames=list(dict.fromkeys([n for _,n in groups]))
    tags={n:ET.SubElement(baseg,'{http://www.w3.org/2000/svg}g',{'id':n}) for n in groupnames}
    for el in parts:
        key=el.get('id','').split('__')[0]
        if key in tags:
            baseg.remove(el);tags[key].append(el)
    doc.write(svg,encoding='utf-8',xml_declaration=True)
def save(name):
    if groups:
        children=base.get_children()
        for ix,(start,tag) in enumerate(groups):
            stop=groups[ix+1][0] if ix+1<len(groups) else len(base.get_lines())+len(base.texts)+len(base.patches)
            for j,artist in enumerate(children[start:stop]):artist.set_gid(tag+'__'+str(j))

    for ext in ('pdf','svg','png'):
        meta={'CreationDate':None,'ModDate':None} if ext=='pdf' else {'Date':None} if ext=='svg' else {}
        fig.savefig(OUT/(name+'.'+ext),dpi=DPI,metadata=meta)
    if groups: layers(OUT/(name+'.svg'))
    if SHOW:
        from IPython.display import display,Image
        display(Image(filename=str(OUT/(name+'.png')),width=1000))
    plt.close(fig)
sheet(65)
group('Panel_letters')
panel(.6,'a');panel(51,'b');panel(110,'c')
group('A_Profile')
# Downslope profile. n is normal to the base, x is parallel to it.
vec=np.array([2.,-1.])/np.sqrt(5);normal=np.array([1.,2.])/np.sqrt(5)
o=np.array([2.5,37.]);end=o+vec*43
poly([o,end,end-4*normal,o-4*normal],'#f1f2f2',GREY,.5,hatch='///')
poly([o,end,end+11*normal,o+11*normal],SOFT)
line(*o,*end,BLUE,1.3)
label(24.3,32.3,'Slide mass',8.6,rotation=-26.565)
label(14,57,'Ground surface')
line(14,54.7,10.5,45.3,lw=.55)
p=o+vec*18
line(*p,16,17,lw=.6);label(15.6,14.6,'Basal contact')
top=o+normal*11
line(*top,31,top[1],GREY,.6,'--')
base.add_patch(Arc(top,24,24,theta1=-26.565,theta2=0,lw=.65,color=INK))
label(24,42.9,'θ')
origin=np.array([36,42])
arrow(*origin,*(origin+vec*11));arrow(*origin,*(origin+normal*11))
label(47,34.6,'x',style='italic');label(41.8,54.7,'n',style='italic')
label(24.5,5.6,'Downslope',8.2);arrow(34,7,43,2.5)
group('B_Plan')
# Plan and transverse section share exactly the same interface abscissae.
x0,x1,x2,x3=59,73,90,104
box(x0,33,x3,55);box(x1,33,x2,55,SOFT)
for x,txt in zip([66,81.5,97],['R₁','S','R₂']):label(x,48.5,txt,9,b=True)
line(55,40,108,40,GREY,.65,'-.')
label(55.5,43.3,'A');label(107,43.3,'A′')
arrow(60,60,69,60);label(71.3,60,'y',style='italic')
arrow(55,55,55,47.5);label(55,57.5,'x',style='italic')
for x,t in [(x1,'Π₁'),(x2,'Π₂')]:label(x,29.9,t)
group('B_Transverse_section')
box(x0,6,x3,10,'#f1f2f2',GREY,.55,hatch='///');box(x0,10,x3,23);box(x1,10,x2,23,SOFT)
label(55.5,23,'A');label(107,23,'A′')
for x,txt in [(66,'u₁'),(81.5,'u₀'),(97,'u₂')]:dot(x,10);label(x,13.1,txt,8.5,BLUE)
for x,txt in [(x1,'p₁'),(x2,'p₂')]:dot(x,18);label(x+3.6,18,txt,8.5,BLUE)
label(81.5,2.9,'Transverse section',8.2)
group('C_Source_forces')
# Selected forces on S. All normal lines pass through O in this sketch.
xl,xr,xm=120,150,135
box(xl,12,xr,48,SOFT);label(124,44,'S',9,b=True)
line(xm,12,xm,56,GREY,.55,'--')
for x in (xl,xr):line(x,48,x,56,GREY,.55)
for left,right,t in [(xl,xm,'y₁'),(xm,xr,'y₂')]:
    arrow(left,53,right,53,INK,.6,'<->',7);label((left+right)/2,56.5,t)
for x,dx,q,N in [(xl,-1,'q₁','N₁'),(xr,1,'q₂','N₂')]:
    arrow(x,30,x,43,BLUE,1.3);label(x+dx*3.5,40,q,9,BLUE)
    arrow(x+dx*9,30,x,30,INK,1);label(x+dx*5.5,26.6,N,8.5)
dot(xm,30,INK);label(138.2,32.3,'O');arrow(xm,30,xm,15,BLUE,1.3);label(138.1,18.7,'d',9,BLUE,style='italic')
line(xl,30,xr,30,GREY,.5,':');label(135,5.5,'Source in plan',8.2)
save('Fig1')
sheet(33)
box(1,11,41,30)
label(21,24.6,'aᵢ, Cᵢ, d ≥ 0');label(21,16.5,'U = ∑ min(aᵢ, Cᵢ)')
arrow(41,20.5,48,20.5)
box(48,11,95,30,SOFT)
label(71.5,24.6,'Lean equivalence',8.6,b=True)
label(71.5,16.5,'Split exists  ⇔  d ≤ U',8.5)
line(95,20.5,101,20.5);line(101,14.5,101,26.5)
for y,t in [(26.5,'d ≤ U'),(14.5,'d > U')]:
    arrow(101,y,108,y);label(111,y,t,8.5,BLUE,'left',True)
label(126,26.5,'Exact split',8.6,ha='left');label(126,14.5,'Shortfall  d − U',8.6,ha='left')
line(1,8,159,8,GREY,.55)
label(1,3.7,'Python checks',8.4,ha='left',b=True)
label(49,3.7,'A    (3, 4) kN',8.4,ha='left')
label(107,3.7,'B    1 kN shortfall',8.4,ha='left')
save('Fig2')
sheet(49)
panel(.5,'a');panel(67,'b')
ax=axes(9,11.8,51,28,'Receiver_bounds')
for j,(key,dy,col,fill) in enumerate([('r',.14,BLUE,BLUE),('c',-.14,INK,'white')]):
    for k,amount in enumerate(B[key]):
        y=1-k+dy;ax.barh(y,amount,height=.235,fc=fill,ec=col,lw=.8)
        ax.text(amount+.55,y,str(amount),va='center',fontsize=8.3)
    x=[11,37][j];box(x,44,x+5,46.3,fill,col,.75);label(x+6.4,45.2,['Reserve','Cap'][j],8.3,ha='left')
ax.set(yticks=[0,1],yticklabels=['R₂','R₁'],xlim=(0,20),ylim=(-.47,1.47),xticks=[0,5,10,15,20],xlabel='Force (kN)')
ax.tick_params(axis='y',length=0,pad=4)
ax=axes(90,11.8,65,28,'Deficit_intervals')
ax.spines['left'].set_visible(False);ax.tick_params(axis='y',length=0,pad=4)
ax.set(xlim=(-.75,20.65),ylim=(-.55,2.65),yticks=[2,1,0],yticklabels=['Feasible','Pairing','Total cap'],xticks=[0,6,10,15,20],xlabel='Source deficit d (kN)')
U,P,total,d=map(B.get,('U','P','A','d'))
for x,name in [(U,'U'),(P,'P'),(total,'A')]:
    ax.axvline(x,color=GREY,ls=':',lw=.7,zorder=0)
    ax.text(x,2.88,name,va='bottom',ha='center',style='italic')
for a,z,y,col in [(0,U,2,INK),(U,P,1,BLUE),(P,total,0,BLUE)]:
    ax.plot([a,z],[y,y],lw=1.5,c=col,solid_capstyle='butt')
    for x in [a,z]:ax.plot(x,y,'o',ms=5,mec=col,mfc='white' if x==a and a else col,mew=1)
ax.plot(d,1,'v',ms=5.5,color=INK,zorder=6)
ax.annotate('d = 7',(d,1.13),(11.4,1.75),fontsize=8.5,va='center',arrowprops=dict(arrowstyle='-',color=INK,lw=.65))
save('Fig3')
sheet(56)
for j,(x0,X,Y,s,ylabel) in enumerate([(10,10,10,'Cap increase t (kN)','Gain (kN)'),(64,3,3,'Cap reduction s (kN)','Loss (kN)'),(118,5,5,'Reserve increase r (kN)','Cap increase t (kN)')]):
    panel(x0-9.5,'abc'[j])
    ax=axes(x0+1.6,12,37.3,37.3,['Increment','Reduction','Joint_gain'][j])
    ax.set(xlim=(0,X),ylim=(0,Y),xlabel=s,ylabel=ylabel)
    ticks=[[0,2,4,6,8,10],[0,1,2,3],[0,1,2,3,4,5]][j];ax.set_xticks(ticks);ax.set_yticks(ticks)
    if j<2:
        cut=[5,1][j]
        ax.plot([0,X],[0,X],ls=':',lw=1,color=GREY,zorder=3)
        ax.axvline(cut,ls='--',lw=.8,color=GREY)
        values=np.array([0,cut,X]);z=np.minimum(values,cut) if j==0 else np.maximum(0,values-cut)
        ax.plot(values,z,lw=2,color=BLUE,zorder=2,clip_on=False,solid_capstyle='butt')
        ax.plot(cut,z[1],'o',ms=4.3,mfc=BLUE,mec=BLUE,clip_on=False)
        ax.text(cut+X*.07,Y*.86,['t = 5','s = 1'][j],fontsize=8.3)
    else:
        # Contours of min(r,t) are exact right angles.
        for k in range(1,5):
            ax.plot([k,k,5],[5,k,k],lw=1.1,color=BLUE)
            ax.text(4.65,k+.28,str(k),ha='center',va='center',color=BLUE,fontsize=8.2)
        ax.plot([0,5],[0,5],lw=.7,ls='--',c=INK)
        ax.plot(1,1,'o',ms=5,mec=INK,mfc='white')
        ax.text(2.15,.48,'(1, 1)',ha='center',va='center',fontsize=8.1)
save('Fig4')
sheet(59)
for j,x0 in enumerate([11.6,65.4,119.2]):
    panel(x0-11,'abc'[j]);ax=axes(x0,12,38,38,['Heads','Case_A','Case_B'][j])
    if not j:
        for i,(data,marker,name,color) in enumerate([(A,'o','Case A',BLUE),(B,'s','Case B',INK)]):
            fill=color if i==0 else 'white'
            xx=np.arange(3)+(.11 if i else -.11)
            ax.plot(xx,data['head'],marker,ms=4.6,mew=1.1,mec=color,mfc=fill)
            for x,y in zip(xx[:2],data['head'][:2]):ax.text(x,y+.09,str(y),ha='center',fontsize=8.1)
            xx0=13+i*19;base.plot(xx0,55,marker,ms=4.5,mec=color,mfc=fill,mew=1)
            label(xx0+2.6,55,name,8.2,ha='left')
        ax.text(2,1.8,'1.7',ha='center',fontsize=8.1)
        ax.set(xlim=(-.5,2.5),ylim=(0,2),xticks=[0,1,2],xticklabels=['R₁','R₂','S'],yticks=np.arange(0,2.1,.5),xlabel='Zone',ylabel='Head increment (m)')
    else:
        k=[A,B][j-1];b1,b2=k['b'];d=k['d']
        ax.set(xlim=(0,8),ylim=(0,8),xlabel='q₁ (kN)',ylabel='q₂ (kN)',xticks=range(9),yticks=range(9))
        ax.add_patch(Rectangle((0,0),b1,b2,fc=SOFT,ec=INK,lw=.95))
        ax.plot([0,d],[d,0],ls='--',lw=.8,c=INK)
        ax.text(4.94,3.08,'q₁ + q₂ = 7',ha='center',va='center',rotation=-45,fontsize=8.1)
        ax.text(7.9,7.5,'Case '+'AB'[j-1],ha='right',weight='bold')
        ax.text(7.9,6.55,'U = %d kN'%k['U'],ha='right',fontsize=8.3)
        if k['lo']<=k['hi']:
            xx=np.array([k['lo'],k['hi']]);ax.plot(xx,d-xx,'o-',c=BLUE,ms=3.7,lw=2.2,clip_on=False,zorder=5)
            ax.plot(d/2,d/2,'x',mew=1.2,ms=5.2,c=INK)
        else:ax.plot(b1,b2,'s',mfc='white',mec=INK,mew=1.2,ms=4.8)
save('Fig5')
sheet(64)
base.set_gid('Panel_letters')
panel(.5,'a');panel(74,'b')
ax=axes(15,12,46,46,'Shear_plane')
ax.set(xlim=(0,14),ylim=(0,14),xticks=[0,5,10,12,14],yticks=[0,5,10,13],xlabel='Parallel force (kN)',ylabel='Transverse force (kN)')
ang=np.linspace(0,np.pi/2,401)
ax.fill_between(T*np.cos(ang),0,T*np.sin(ang),fc=SOFT)
ax.plot(T*np.cos(ang),T*np.sin(ang),c=INK,lw=1)
ax.plot([0,parallel],[w,w],c=BLUE,lw=1.5)
ax.plot([parallel,parallel],[0,w],c=GREY,ls='--',lw=.75)
ax.plot([0,parallel],[0,w],c=GREY,lw=.8,ls='--')
ax.text(5.6,1.54,'T = 13',rotation=22.62,ha='center',va='center',fontsize=8.4)
ax.text(2.9,5.57,'w = 5',ha='center',color=BLUE)
ax.plot(trial,w,'o',ms=4.8,color=BLUE)
ax.plot(parallel,w,'o',ms=5.1,mfc='white',mec=INK,mew=1)
ax.annotate('Trial',(trial,w+.27),(7.65,8.6),ha='center',arrowprops=dict(arrowstyle='-',lw=.65))
ax.annotate('Limit',(parallel,w+.27),(13.7,8.6),ha='center',arrowprops=dict(arrowstyle='-',lw=.65))
ax=axes(105,12,51.5,46,'Parallel_limits')
ax.set(xlim=(0,14.5),ylim=(-.55,2.82),xticks=[0,2,4,6,8,10,12,14],yticks=[2,1,0],yticklabels=['Magnitude\nsubtraction','Fixed w','Any w'],xlabel='Parallel force (kN)')
ax.spines['left'].set_visible(False);ax.tick_params(axis='y',length=0,pad=5)
ax.axvline(trial,color=GREY,ls='--',lw=.8,zorder=0)
ax.text(trial,2.65,'Trial',ha='center',fontsize=8.4,bbox=dict(fc='white',ec='none',pad=.6))
for i,(y,v,marker) in enumerate([(2,T-w,'x'),(1,parallel,'o'),(0,T,'s')]):
    cc=BLUE if y==1 else INK
    ax.plot([0,v],[y,y],lw=1.4 if y==1 else .9,color=cc)
    ax.plot(v,y,marker,ms=5,mec=cc,mfc=cc if y==1 else 'white',mew=1.2)
    ax.text(v,y+.24,str(v),ha='center',va='bottom',color=cc)
save('Fig6')
# %% Workflow | Formal verification and numerical checks
sheet(37)

# Input quantities
box(1,12,43,34)
label(22,28.1,r'$a_i\geq0,\quad C_i\geq0,\quad d\geq0$',9.0)
label(22,18.8,r'$U=\sum_i\min(a_i,C_i)$',10.2)

# Machine-checked equivalence
arrow(43,23,49,23)
box(49,12,97,34,SOFT)
label(73,28.2,'Lean equivalence',8.8,b=True)
label(73,18.8,r'$\exists\,\mathbf{q}\ \mathrm{admissible}\ \Longleftrightarrow\ d\leq U$',9.2)

# Decision branches
line(97,23,103,23)
line(103,16.5,103,29.5)

for y,condition,result in [
    (29.5,r'$d\leq U$','Exact split'),
    (16.5,r'$d>U$',r'Shortfall  $d-U$')
]:
    arrow(103,y,109,y)
    label(112,y,condition,9.4,BLUE,'left')
    label(128,y,result,8.6,ha='left')

# Independent numerical checks
line(1,8.6,159,8.6,GREY,.55)
label(1,4.0,'Python checks',8.5,ha='left',b=True)
label(46,4.0,r'A    $\mathbf{q}=(3,4)\ \mathrm{kN}$',8.6,ha='left')
label(104,4.0,r'B    $d-U=1\ \mathrm{kN}$',8.6,ha='left')

save('Workflow')

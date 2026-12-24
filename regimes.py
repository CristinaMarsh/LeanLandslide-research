"""Fig. S3. Exact boundary lines sampled only for rendering."""
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
plt.rcParams.update({'font.family':'Liberation Sans','font.size':10,'pdf.fonttype':42,'svg.fonttype':'none','svg.hashsalt':'LL19'})
x=np.linspace(7/16,1,201)
edge=9+8*x
a=(27+40*x)/3
b=13+16*x
fig,ax=plt.subplots(figsize=(6.86,3.25))
fig.subplots_adjust(left=.115,right=.982,top=.96,bottom=.17)
for lo,hi,c in [(10,edge,'#e6e6e6'),(edge,a,'#fffaf1'),(a,b,'#c7e2ef'),(b,31,'#f5fbfc')]:
    ax.fill_between(x,lo,hi,fc=c)
for y,c,ls in [(edge,'#605749','--'),(a,'#125479','-'),(b,'#193948','-.')]:
    ax.plot(x,y,c=c,lw=1.25,ls=ls)
ax.set(xlim=(x[0],1),ylim=(10,31),xlabel='Imposed interpolation weight  λ',ylabel='Total flank normal stress  s  (kPa)',yticks=[10,13,16,19,22,25,28,31])
ax.set_xticks([7/16,.5,.6,.7,.75,.8,.9,1],['7/16','0.50','0.60','0.70','0.75','0.80','0.90','1.00'])
for xx,yy,t in [(.55,28,'Both cover 7 kN'),(.885,23.5,'A only'),(.89,18.5,'Neither'),(.79,12,'Compression condition violated')]:
    ax.text(xx,yy,t,ha='center',va='center',color='#143245')
for xx,yy,t in [(.5,18,'Unfitted example'),(.75,23,'Matched to A')]:
    ax.plot(xx,yy,'o',ms=5.5,mec='white',mfc='#112e43',mew=.8)
    ax.annotate(t,(xx,yy),xytext=(xx+.017,yy+.35),ha='left',va='center',fontsize=9,arrowprops=dict(arrowstyle='-',color='#143245',lw=.75))
for fmt in ['pdf','png','svg']:
    fig.savefig('FigS3.'+fmt,dpi=240,metadata={'Date':None} if fmt=='svg' else {'CreationDate':None} if fmt=='pdf' else {})

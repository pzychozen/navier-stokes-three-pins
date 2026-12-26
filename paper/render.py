"""Build the vector PDF from the adjacent manuscript. Figures use only local data."""
from pathlib import Path
from math import sin, cos, pi, log, exp
import argparse
import re
import os
import matplotlib as mpl
from matplotlib.textpath import TextPath
from matplotlib.path import Path as Shape
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from reportlab.lib.utils import simpleSplit
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfbase import pdfmetrics
from pypdf import PdfReader

ROOT = Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
mode=parser.add_mutually_exclusive_group()
mode.add_argument("--spin", action="store_true", help="Build Paper II with its simulation figures.")
mode.add_argument("--sweep", action="store_true", help="Build Paper III with the moving-pin tests.")
args=parser.parse_args()
spin,sweep=args.spin,args.sweep
dest = ROOT / ('sweep.pdf' if sweep else 'spin.pdf' if spin else 'three-pins.pdf')
src = (ROOT / ('sweep.md' if sweep else 'spin.md' if spin else 'paper.md')).read_text(encoding='utf-8').strip()
W, H = A4
L = 49
R = W - L
A = R - L
ink, teal, rust, muted = map(HexColor, ['#112f3d', '#08766b', '#aa4427', '#405864'])
light, mint = map(HexColor, ['#e7efed', '#e6f5ef'])
mpl.rcParams['mathtext.fontset'] = 'stix'
for face, path in [('S','DejaVuSans'),('B','DejaVuSans-Bold'),('F','DejaVuSerif'),('I','DejaVuSerif-Italic')]:
    pdfmetrics.registerFont(TTFont(face,str(Path(mpl.get_data_path())/'fonts/ttf'/(path+'.ttf'))))
os.environ["SOURCE_DATE_EPOCH"] = "1798243200"  # manuscript edition, 2026-12-26 UTC
c = Canvas(str(dest), pagesize=A4, invariant=1, pageCompression=1)
c.setCreator('Three Pins / paper/render.py')
c.setTitle('Moving pins in a changing flow' if sweep else 'Spin, compression and return flow' if spin else 'Local velocity gradients from three pins')
c.setAuthor('Hilmir (pzychozen), with ChatGPT and Codex')
c.setSubject('Local spin, measurement time and hidden concentration' if sweep else 'Dynamics of compressing vortices, finite angular closure and observations' if spin else 'Reconstruction at an incompressible differentiable point with a known vorticity line')
def text(x,y,s,size=10,col=ink,face='S',align='left'):
    width=pdfmetrics.stringWidth(s,face,size)
    x=x-({'left':0,'center':.5,'right':1}[align])*width
    if x<1 or x+width>W-1:
        raise ValueError(s)
    c.setFillColor(col)
    c.setFont(face,size)
    c.drawString(x,y,s)
def line(x,y,u,v,col=teal,w=.8):
    c.setStrokeColor(col)
    c.setLineWidth(w)
    c.line(x,y,u,v)
def box(x,y,w,h,col=light):
    c.setFillColor(col)
    c.rect(x,y,w,h,fill=1,stroke=0)
def ring(x,y,r,col=teal,fill=False):
    c.setFillColor(col)
    c.setStrokeColor(col)
    c.setLineWidth(.9)
    c.circle(x,y,r,stroke=1,fill=int(fill))
def para(t,top,size=10.6,lh=16,width=A,x=L,face='F',color=ink):
    url=re.search(r'<(https?://[^>]+)>',t)
    if url:
        t=t[:url.start()].strip()
    for row in simpleSplit(t,face,size,width):
        top-=lh
        text(x,top,row,size,color,face)
    if url:
        title=['','Problem statement','Critical bounds','Recursive Water','Project and sources'][int(t[1])] if sweep else (['','Official problem statement','Axisymmetric equations','Angular momentum estimates','Local regularity','Critical norm estimates','Forced-flow paper','Project and reproduction files','Gamma function definitions','Gamma function magnitudes'] if spin else ['','Official problem statement','Theorem 1.1 (PDF)','TriOcta Lab on GitHub','Three pins on GitHub'])[int(t[1])]
        top-=lh
        text(x,top,title,9.3,teal,'B')
        c.linkURL(url[1],(x,top-3,x+pdfmetrics.stringWidth(title,'B',9.3),top+10),relative=0)
    return top-8
def equation(s,top):
    s=s.replace('\n',' ')
    special=s.startswith(r'\boxed')
    if special:s=s[7:-1]
    s=re.sub(r'\\frac(\d)(\d)',r'\\frac{\1}{\2}',s).replace(r'\ne0',r'\ne 0')
    path=TextPath((0,0),'$'+s+'$',size=16 if not special else 19,usetex=False)
    b=path.get_extents()
    scale=min(1,(A-18)/b.width)
    if scale<.70:raise ValueError(s)
    high=b.height*scale
    top-=6
    if special:
        box(L,top-high-16,A,high+16,mint)
        top-=8
    c.saveState()
    c.translate(W/2-scale*(b.x0+b.width/2),top-scale*b.y1)
    c.scale(scale,scale)
    draw_formula(path,teal if special else ink)
    c.restoreState()
    return top-high-(24 if special else 14)
def draw_formula(path,color):
    p=c.beginPath()
    for coords,code in path.iter_segments(curves=True,simplify=False):
        if code==Shape.MOVETO:p.moveTo(*coords)
        elif code==Shape.LINETO:p.lineTo(*coords)
        elif code==Shape.CURVE4:p.curveTo(*coords)
        elif code==Shape.CURVE3:
            m,n,u,v=coords
            p.curveTo((x+2*m)/3,(y+2*n)/3,(u+2*m)/3,(v+2*n)/3,u,v)
        elif code==Shape.CLOSEPOLY:p.close()
        if len(coords)>=2:x,y=coords[-2:]
    c.setFillColor(color)
    c.drawPath(p,stroke=0,fill=1,fillMode=1)

def rich(t,top,size=10.5,lh=16.9):
    """Keep each inline expression intact, using the same STIX paths as display math."""
    t=re.sub(r'\[([^]]+)\]\(([^)]+)\)',r'\1',t).replace('**','').replace(chr(96),'')
    x=L
    space=pdfmetrics.stringWidth(' ','F',size)
    gap=0
    for token in re.findall(r'\s+|\$[^$]+\$|[^\s$]+',t):
        if token.isspace():
            gap=space
            continue
        formula=token.startswith('$')
        if formula:
            path=TextPath((0,0),token,size=12.8,usetex=False)
            b=path.get_extents()
            scale=min(1,13.3/b.height)
            w=b.width*scale+2
        else:
            w=pdfmetrics.stringWidth(token,'F',size)
        if x+gap+w>R and token not in '.,?!':
            x=L
            top-=lh
        if x>L:x+=gap
        if formula:
            c.saveState()
            c.translate(x+1-scale*b.x0,top-lh+3.3-scale*(b.y0+b.height/2))
            c.scale(scale,scale)
            draw_formula(path,ink)
            c.restoreState()
        else:
            text(x,top-lh,token,size,ink,'F')
        x+=w
        gap=0
    return top-lh-8

def table(block,top):
    rows=[[s.strip() for s in r.strip('|').split('|')] for r in block.splitlines()]
    del rows[1]
    cols=list(zip(*rows,strict=True))
    sz=9.2
    widths=[max(pdfmetrics.stringWidth(v,'B' if i==0 else 'S',sz)
                for i,v in enumerate(col)) for col in cols]
    slack=(A-sum(widths))/len(cols)
    if slack<8:raise ValueError('Table too wide')
    y=top-6
    for j,row in enumerate(rows):
        y-=19
        box(L,y,A,19,ink if j==0 else (mint if j%2 else light))
        x=L
        for k,v in enumerate(row):
            left=k==0 or (k==1 and len(rows[0])>3 and rows[0][1] in ('Sampling protocol','Period'))
            x1=x+widths[k]+slack
            text(x+9 if left else x1-9,y+6.1,v,sz,HexColor('#ffffff') if j==0 else ink,
                 'B' if j==0 else 'S','left' if left else 'right')
            x=x1
    return y-13

def sweepplot(key,top):
    if key=='spiral':
        y=top-244
        box(L,y,A,242,ink)
        snow,green,orange,blue,grid=map(HexColor,['#f5faf9','#65e2c8','#ffa679','#82bfff','#325565'])
        cx,cy=L+151,y+121
        def xy(k,t,s=1):
            h=119*.84**t*s
            a=t*2*pi
            u,v,w=[(1,0,0),(-.5,.55**.5,5**-.5),(-.5,-.55**.5,-5**-.5)][k]
            return cx+h*(u*cos(a)-v*sin(a)),cy+h*(.39*(u*sin(a)+v*cos(a))+.921*w)
        for r in (119,100,84,71):
            c.setStrokeColor(grid)
            c.setLineWidth(.65)
            c.ellipse(cx-r,cy-.39*r,cx+r,cy+.39*r)
        line(cx,cy-107,cx,cy+107,grid,.65)
        colors=[blue,green,orange]
        for k,col in enumerate(colors):
            for s in (-1,1):
                a,b=xy(k,0,s)
                for i in range(1,481):
                    u,v=xy(k,i/240,s)
                    line(a,b,u,v,col,.95 if s==1 else .42)
                    a,b=u,v
                line(cx,cy,a,b,col,1.2)
                ring(a,b,2.9,col,s==1)
        ring(cx,cy,2.2,snow,True)
        x=L+304
        text(x,y+192,'TWO TURNS    /    q = 0.84',9,green,'B')
        text(x,y+159,'Six moving tips',17,snow,'F')
        for i,label in enumerate(['A     Horizontal control','B     Upper tip','C     Lower tip']):
            ring(x+3,y+128-i*21,2.4,colors[i],True)
            text(x+15,y+125-i*21,label,9.3,snow)
        text(x,y+46,'Trajectories in projection',8.6,snow)
        text(x,y+31,'Open dots mark opposite tips.',8.6,snow)
        return y-13
    if key=='tilt':
        y=top-181
        box(L,y,A,176,light)
        x=L+135
        for s in [-1,1]:
            line(x,y+86,x+102*s,y+86,muted,.8)
            line(x+102*s,y+86,x+102*s,y+86+51*s,rust,1.2)
            line(x,y+86,x+102*s,y+86+51*s,teal,2.4)
            ring(x+102*s,y+86+51*s,3.3,teal,s==1)
        ring(x,y+86,2.6,ink,True)
        text(x+52,y+72,'r',11,muted,'I')
        text(x+108,y+108,'r/2',10,rust,'I')
        text(x+43,y+119,'h',11,teal,'I')
        text(L+20,y+154,'ONE PIN    /    SIDE VIEW',8.5,teal,'B')
        text(L+295,y+136,'26.565°',20,teal,'F')
        text(L+295,y+118,'Pin elevation above the plane',9,ink)
        text(L+295,y+78,'31.091°',20,rust,'F')
        text(L+295,y+60,'Rotation of the frame about A',9,ink)
        text(L+295,y+23,'The two angles serve different roles.',8.5,muted)
        return y-12
    if key=='errors':
        import csv
        from math import log10
        y=top-189
        with (ROOT.parent/'analysis'/'sweep.csv').open(encoding='ascii') as f:
            rows=[r for r in csv.DictReader(f) if r['field']=='shear' and r['geometry']=='inclined']
        xx=lambda j:L+45+42*j
        yy=lambda v:y+28+(v+7)*14
        text(L,y+172,'Absolute error in the initial spin rate     /     T = H²',9.3,ink,'B')
        for j in range(0,10,3):
            text(xx(j),y+7,'1' if not j else '1/'+str(2**j),8,muted,'S','center')
        text(R-9,y+7,'H',9,ink,'I','right')
        for v in (0,-2,-4,-6):
            line(xx(0),yy(v),xx(9),yy(v),light,1)
            text(xx(0)-8,yy(v)-3,'1' if not v else f'1e{v}',8,muted,'S','right')
        for k,(protocol,n,col,name) in enumerate([('live_scaled','2',rust,'Two turns'),('live_scaled','3',ink,'Three turns'),('synchronized','2',teal,'Two frames')]):
            data=[r for r in rows if r['history']==protocol and r['scales']==n]
            assert len(data)==10
            x=L+15+145*k
            line(x,y+153,x+17,y+153,col,2)
            text(x+23,y+150,name,8.5,col,'B')
            for j,r in enumerate(data):
                assert float(r['H'])==2**-j
                b=yy(log10(float(r['abs_error'])))
                if j:line(xx(j-1),a,xx(j),b,col,1.4)
                ring(xx(j),b,1.9,col,True)
                a=b
        return y-10
    if key=='blind':
        y=top-170
        box(L,y,A,165,light)
        cx,cy=L+125,y+82
        for k in (-1,0,1):
            line(cx-105,cy-52*k,cx+105,cy+52*k,muted if not k else teal,1.35)
        ring(cx,cy,2.3,ink,True)
        for rad in [20,13,6]:
            ring(cx+15,cy+51,rad,rust,rad==6)
        line(cx+35,cy+51,L+257,cy+51,rust,1)
        text(L+264,cy+47,'Unsampled ball',10,rust,'B')
        text(L+264,cy+21,'Meridional section',10,ink,'B')
        text(L+264,cy+1,'Green lines trace the two cones.',9,muted)
        text(L+264,cy-15,'The equator runs between them.',9,muted)
        text(L+264,cy-41,'The ball can shrink at fixed energy.',9,ink)
        return y-10
    raise KeyError(key)

def spinplot(key,top):
    if key=='spin':
        y=top-200
        box(L,y,A,190,ink)
        bright,cold,warm=map(HexColor,['#ecfcf8','#69e2ce','#ffb795'])
        cx=L+123
        line(cx,y+12,cx,y+178,muted)
        for i in range(9):
            z=i/8
            rr=98/(1+2*z)**.5
            yc=y+162-z*132
            c.setStrokeColor(HexColor('#466578'))
            c.setLineWidth(.6)
            c.ellipse(cx-rr,yc-rr*.20,cx+rr,yc+rr*.20,stroke=1,fill=0)
        for j in range(3):
            for k in range(161):
                t=k/160
                phi=2*pi*j/3+2.1*log(1+2*t)
                rad=98/(1+2*t)**.5
                x1,y1=cx+rad*cos(phi),y+162-132*t+.2*rad*sin(phi)
                if k:line(x0,y0,x1,y1,[cold,warm,bright][j],1.5)
                if k in (0,160):ring(x1,y1,2.3,[cold,warm,bright][j],True)
                x0,y0=x1,y1
        text(L+250,y+152,'ONE MATERIAL RING',9,cold,'B')
        text(L+250,y+118,'Radius falls.',18,bright,'F')
        text(L+250,y+92,'Spin increases.',18,bright,'F')
        text(L+250,y+53,'Three tracers at successive times',9,cold)
        text(L+250,y+36,'Time increases down the page.',9,cold)
        return y-8
    if key=='cells':
        y=top-141
        box(L,y,A,135,light)
        x0,y0=L+121,y+67.5
        line(x0-103,y0,x0+103,y0,muted,.5)
        line(x0,y0-58,x0,y0+58,muted,.5)
        # Normalized exact contours of r² z exp(−r²−z²), in the two halves.
        for sign in [1,-1]:
            col=teal if sign==1 else rust
            for ratio in [.12,.4,.72,.94]:
                for j in range(145):
                    theta=2*pi*j/144
                    left,right=0.,5.
                    for _ in range(30):
                        t=(left+right)/2
                        r,z=1+t*cos(theta),2**(-.5)+t*sin(theta)
                        if min(r,z)>0 and r*r*z*exp(-r*r-z*z)>ratio*exp(-1.5)/2**.5:
                            left=t
                        else:right=t
                    px,py=x0+39*r,y0+sign*30*z
                    if j:
                        for direction in [1,-1]:
                            line(x0+direction*(px-x0),py,x0+direction*(xx-x0),yy,col,.95)
                    xx,yy=px,py
        text(L+253,y+105,'MERIDIONAL SECTION',8.7,teal,'B')
        text(L+253,y+82,'One toroid above the waist',10,teal,'B')
        text(L+253,y+65,'One below, with reversed flow',10,rust,'B')
        text(L+253,y+38,'Closed contours of the stream function.',9,ink)
        text(L+253,y+22,'Left and right cut the same toroid.',9,ink)
        return y-9
    import csv
    if key in ('layers','flux'):
        y=top-129
        box(L,y,A,123,light)
        layer=key=='layers'
        folder='analysis' if layer else 'simulation'
        name='layers.csv' if layer else 'transfer.csv'
        with (ROOT.parent/folder/name).open() as f:
            rows=list(csv.DictReader(f))
        groups=[('same','Same sign'),('alternate','Alternating'),('decay','Decaying')] if layer else [('co','Co-rotating'),('matchE','Opposed, matched energy'),('compress','Reversed circulation')]
        for j,(key1,caption) in enumerate(groups):
            labels=[caption]
            for value in ([8,32,128] if layer else [('0','2'),('0','4'),('0.6','2'),('0.6','4')]):
                if layer:
                    targets=[r for r in rows if r['q']=='0.84' and r['pattern']==key1 and int(r['layers'])==value]
                    assert len(targets)==1
                    labels.append(f"{float(targets[0]['L3_cubed']):.7g}")
                else:
                    targets=[r for r in rows if r['case']==key1 and r['n']=='72' and (r['time'],r['upper'])==value]
                    assert len(targets)==1
                    labels.append(f"{float(targets[0]['flux'])*10000:+.4f}")
            title=['Cubed L³ norm at q = 0.84','8 layers','32 layers','128 layers'] if layer else ['Flux × 10⁴','Start, K=2','Start, K=4','End, K=2','End, K=4']
            for i,label in enumerate(labels):
                pt=L+12 if i==0 else R-14-(len(labels)-i-1)*(96 if layer else 77)
                align='left' if i==0 else 'right'
                if j==0:text(pt,y+101,title[i],9.2,teal,'B',align)
                text(pt,y+73-27*j,label,9.5,ink if layer or not i else (teal if label.startswith('+') else rust),'S',align)
            if j==0:line(L+12,y+91,R-14,y+91,muted,.6)
        return y-8
    split=key=='split'
    with (ROOT.parent/'simulation'/('twins.csv' if split else 'vortices.csv')).open() as f:
        rows=list(csv.DictReader(f))
    y=top-180
    box(L,y,A,174,light)
    for index in range(2):
        x=L+44+index*246
        if split:
            field=['spin','pin_gap_vs_plus'][index]
            title=['Central angular velocity','Maximum pin difference'][index]
            lower,upper=[(.96,1.04),(0,.0004)][index]
            cases=['plus','minus'] if index==0 else ['minus']
        else:
            field=['spin','enstrophy'][index]
            title=['Central angular velocity','Mean enstrophy'][index]
            lower,upper=[(1.5,2.7),(.06,.09)][index]
            cases=['co']
        text(x-28,y+148,title,10,ink,'B')
        for t in (0,.5,1):
            line(x,y+42+83*t,x+181,y+42+83*t,HexColor('#c5d9d7'),.55)
            text(x-4,y+39+83*t,f'{lower+(upper-lower)*t:g}',7.6,muted,'S','right')
        for case in cases:
            col=rust if case=='minus' or not split and index else teal
            pts=[row for row in rows if row['case']==case and row['n']==('90' if split else '72')
                 and row['steps']==('8' if split else '36')]
            assert len(pts)==(3 if split else 4)
            for j,row in enumerate(pts):
                px=x+181*j/(len(pts)-1)
                py=y+42+83*(float(row[field])-lower)/(upper-lower)
                if j:line(xx,yy,px,py,col,1.6)
                ring(px,py,2.8,col,True)
                text(px,y+26,row['time'],8,muted,'S','center')
                xx,yy=px,py
    text(L+16,y+8,'Time in simulation units. '+('Teal is plus, orange is minus. At right the gap compares the two flows.' if split else 'Both panels show the same co-rotating run.'),8.2,muted)
    return y-11

def plot(key,top):
    if sweep:return sweepplot(key,top)
    if spin:return spinplot(key,top)
    if key=='cover':
        y=top-220
        box(L,y,A,203,ink)
        cx,cy=L+123,y+102
        cold,warm,pale=map(HexColor,['#75ebce','#ffb394','#f4fcff'])
        for r in [36,72]:ring(cx,cy,r,HexColor('#557180'))
        for j in range(3):
            a=j*2*pi/3
            for sign,color in [(1,cold),(-1,warm)]:
                x,z=cos(a)*sign,sin(a)*sign
                line(cx,cy,cx+72*x,cy+72*z,color,1.25)
                for r,rr in [(36,2),(72,3)]:ring(cx+r*x,cy+r*z,rr,color,True)
                text(cx+91*x,cy+91*z-3,('+' if sign>0 else '−')+'ABC'[j],9,color,'B','center')
        ring(cx,cy,3,pale,True)
        x=L+257
        text(x,y+160,'LOCAL INVERSE PROBLEM',9,cold,'B')
        for i,(v,title) in enumerate([('06','opposed sample points'),('02','measured columns'),('01','column recovered by constraints')]):
            text(x,y+120-i*37,v,18,pale,'F')
            text(x+40,y+121-i*37,title,9,pale)
        return y-15
    if key=='convergence':
        top-=2
        xs=[L+10,L+144,L+326]
        for i,h in enumerate([0,.5,.25,.125]):
            y=top-(i+1)*22
            if i%2==0:box(L,y,A,22,mint if i==0 else light)
            labels=['Outer radius h','Outer axial error','Two-radius axial error'] if not i else [str(h),f'{-.75*h*h-11/16*h**4:+.8f}',f'{11/64*h**4:+.8f}']
            for x,name in zip(xs,labels):text(x,y+7,name,9,teal if not i else ink,'B' if not i else 'S')
        return y-12
    if key=='matrix':
        top-=6
        for j,(x,title) in enumerate([(L+4,'Measured columns'),(L+272,'Completed gradient')]):
            text(x+105,top-9,title,9.5,teal,'B','center')
            for a,row in enumerate([['2','−3','5'],['4','−1','6'],['5','6','−1']]):
                for b,z in enumerate(row):
                    xx=x+b*70
                    yy=top-36-a*20
                    box(xx,yy,68,18,light if b<2 else mint)
                    text(xx+34,yy+5,z if b<2 or j else '?',10,teal if b==2 else ink,'B','center')
        text(W/2,top-51,'→',18,teal,'B','center')
        return top-81
    if key=='sign':
        y=top-98
        box(L,y,A,94,light)
        x=W/2
        line(x-204,y+43,x+204,y+43,muted)
        for v in [-1,0,1]:
            u=x+v*162
            col=[rust,ink,teal][v+1]
            ring(u,y+43,3,col,True)
            text(u,y+16,['−h','0','+h'][v+1],11,col,'B','center')
            text(u,y+66,['F(−h) = F(0) − mh','F(0)','F(h) = F(0) + mh'][v+1],9.4,col,'S','center')
        return y-8
    y=top-141
    box(L,y,A,135,light)
    x0,x1=L+43,R-18
    t=key=='tilt'
    low,high=(0,1) if t else (3,11)
    xx=lambda u:x0+u*(x1-x0)
    yy=lambda v:y+29+70*(v-low)/(high-low)
    for val in ([0,.5,1] if t else [3,7,11]):
        line(x0,yy(val),x1,yy(val),HexColor('#c1d3d4'))
        text(x0-8,yy(val)-3,str(val),8.5,muted,'S','right')
    for j in range(5):
        text(xx(j/4),y+10,(str(j*22.5).removesuffix('.0')+'°' if t else f'{.1+.2*j:.1f}'),8,muted,'S','center')
    text(x0,y+114,'Gradient error / curl magnitude by tilt' if t else 'Endpoint noise factor B(r) by radius ratio',9,ink,'B')
    for j in range(201):
        z=j/200
        r=.1+.8*z
        u,v=xx(z),yy(sin(pi*z/2) if t else 1/(r*(1-r))-1)
        if j:line(a,b,u,v,teal,1.7)
        a,b=u,v
    ring(xx(1/3 if t else .5),yy(.5 if t else 3),3,rust,True)
    text(xx(1/3 if t else .5)+10,yy(.5 if t else 3)+(22 if t else 10),'30° gives 1/2' if t else 'r = 1/2',8.5,rust,'B')
    return y-10

pages=re.split(r'\n\n(?=## \d\d \| )',src)
assert len(pages)==(20 if sweep else 23 if spin else 14)
for index,page in enumerate(pages):
    title,*blocks=page.split('\n\n')
    heading=title[2:] if not index else title.split('| ')[1]
    c.bookmarkPage('s'+str(index))
    c.addOutlineEntry(heading,'s'+str(index))
    text(L,H-43,'TRI-OCTAGON     /     FLUID MECHANICS',8.4,teal,'B')
    text(R,H-43,('MOVING PROBES     •     03' if sweep else 'DYNAMICS     •     02' if spin else 'LOCAL RECONSTRUCTION     •     01') if not index else f'SECTION    {index:02}',8.4,muted,'B','right')
    line(L,H-55,R,H-55,teal,1.15)
    line(L,45,R,45,light,1)
    text(L,30,'THREE PINS      /      PAPER III' if sweep else 'THREE PINS      /      RESEARCH NOTE',7.7,muted,'B')
    text(R,30,f'{index+1:02}     /     {len(pages):02}',8,muted,'B','right')
    if index:
        size=min(22,A*22/pdfmetrics.stringWidth(heading,'F',22))
        text(L,H-97,heading,size,ink,'F')
        top=H-110
    else:
        text(L,H-104,'Moving pins' if sweep else 'Spin, compression' if spin else 'Local velocity gradients',32,ink,'F')
        text(L,H-145,'in a changing flow' if sweep else 'and return flow' if spin else 'from three pins',32,teal,'I')
        text(L,H-178,blocks.pop(0),11.7,muted)
        for j in [0,1]:text(L,H-212-17*j,blocks.pop(0),10,ink,'S')
        top=H-237
    for block in blocks:
        if block.startswith('$$'):top=equation(block.strip('$\n'),top)
        elif block.startswith('<!--'):top=plot(block.split(':')[1].split()[0],top)
        elif block.startswith('#'):
            text(L,top-19,block.lstrip('# '),12.5,teal,'B')
            top-=24
        elif block.startswith('> '):
            rows=simpleSplit(block[2:],'S',9.8,A-29)
            hi=len(rows)*14+17
            y=top-hi-3
            box(L,y,A,hi,mint)
            box(L,y,2.5,hi,teal)
            para(block[2:],top-7,9.8,14,A-29,L+14,'S')
            top=y-6
        elif sweep and block.startswith('|'):top=table(block,top)
        elif sweep and block.startswith('~~~'):
            commands=block.splitlines()[1:-1]
            box(L,top-16*len(commands)-15,A,16*len(commands)+12,mint)
            for j,cmd in enumerate(commands):
                text(L+13,top-19-j*16,cmd,9.4,teal,'S')
            top-=16*len(commands)+23
        elif sweep and block.startswith('[Paper I]'):
            prefix='https://github.com/pzychozen/navier-stokes-three-pins/blob/main/'
            top-=20
            for k,(label,path) in enumerate([('Paper I','paper/paper.md'),('Paper II','paper/spin.md'),
                                             ('Theorem index','PROOFS.md'),('Probe files','examples/')]):
                x=L+k*A/4
                text(x,top,label,9.3,teal,'B')
                c.linkURL(prefix+path if k!=3 else prefix.replace('/blob/','/tree/')+path,
                          (x,top-3,x+100,top+11),relative=0)
        elif sweep and not re.match(r'^\[\d\]',block):top=rich(block,top)
        elif block.startswith('['):top=para(block,top,9.3,13.5,face='S')
        elif spin:top=para(block,top,10.7,16.2)
        else:top=para(block,top)
    print(index+1,round(top),heading)
    if top<53:raise ValueError(('Page overflow',index+1))
    c.showPage()
c.save()
doc = PdfReader(dest)
assert len(doc.pages)==len(pages)
assert not any('$' in p.extract_text() or '\\partial' in p.extract_text() for p in doc.pages)

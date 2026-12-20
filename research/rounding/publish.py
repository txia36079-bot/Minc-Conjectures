from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from pathlib import Path
import fitz, json
for name,f in [('Sans','DejaVuSans'),('B','DejaVuSans-Bold'),('M','DejaVuSansMono'),('I','DejaVuSerif-Italic')]:
    pdfmetrics.registerFont(TTFont(name,'/usr/share/fonts/truetype/dejavu/'+f+'.ttf'))
source=[fitz.open(n+'.pdf') for n in ('zh','en')]
titles=json.load(open('titles.json'))
W,H=source[0][0].rect.width,source[0][0].rect.height
N=len(titles)
assert all(len(d)==N for d in source)
marg=65.2
Path('tmp/pdfs').mkdir(parents=True, exist_ok=True)
template='tmp/pdfs/furniture.pdf'
ca=canvas.Canvas(template,pagesize=(W,H),pageCompression=1)
navy='#102D44'; teal='#006A68'; gray='#556D7B'; rule='#B8CCCC'; white='#FFFFFF';red='#B04E2A'
def line(x,y,xx,yy,w=.65,col=rule):
    ca.setStrokeColor(HexColor(col));ca.setLineWidth(w);ca.line(x,H-y,xx,H-yy)
def label(x,y,text,size=8,font='Sans',col=navy,align='l'):
    ca.setFont(font,size);ca.setFillColor(HexColor(col));fn={'l':ca.drawString,'c':ca.drawCentredString,'r':ca.drawRightString}[align]
    fn(x,H-y,text)
def rect(x,y,w,h,fill,rad=0):
    ca.setFillColor(HexColor(fill));ca.roundRect(x,H-y-h,w,h,rad,stroke=0,fill=1)
for i in range(N):
    line(marg,52,W-marg,52,.68)
    rect(marg,32,3,11,teal)
    line(marg,H-50,W-marg,H-50)
    label(W-marg,H-32,f'{i+1:02}  /  {N:02}',8.5,'M',teal,'r')
    if not i:
        for j,start in enumerate([1,4,8,13,18]):
            x=marg+j*93.65
            line(x,719,x+84,719,1.1,teal)
            label(x,737,'%02d'%(start+1),8.7,'B',teal)
    if i==18:
        for t,mid in enumerate([137,W/2,W-137]):
            label(mid,553,f'k = 4     t = {t}',10,'B',navy,'c')
            size=15.5
            left=mid-size*4
            y0=567
            for r in range(8):
                for c in range(8):
                    x=left+size*c
                    y=y0+size*r
                    forbidden=r<4 and c>=4 and (r,c)!=(0,4)
                    val=int((r<4)==(c<4))
                    if r==0 and c==4:val=t
                    if r==0 and c<t:val=0
                    if 4<=r<4+t and c==4:val=0
                    if 4<=r<4+t and c==r-4:val=1
                    rect(x+.38,y+.38,size-.76,size-.76,('#E3E9ED' if forbidden else '#E7F5F1') if not val else (red if val==2 else teal if (r<4)!=(c<4) else navy))
                    if val:label(x+size/2,y+size/2+3.1,str(val),8.8,'B',white,'c')
                    if forbidden:
                        for d in [1,-1]:line(x+size/2-2.4,y+size/2-2.4*d,x+size/2+2.4,y+size/2+2.4*d,.75,'#8396A0')
            line(mid,y0,mid,y0+8*size,1.5,white)
            line(left,y0+4*size,left+8*size,y0+4*size,1.5,white)
            label(mid,713,'per / 36 = '+str((4-t)**2+t**2),10.4,'B',teal if t<2 else red,'c')
    ca.showPage()
ca.save()
overlay=fitz.open(template)
for k,lang in enumerate(('zh','en')):
    doc=source[k]
    outlines=[]
    for i,title in enumerate(titles):
        page=doc[i]
        page.show_pdf_page(page.rect,overlay,i,overlay=False)
        if not i:
            for j,start in enumerate([1,4,8,13,18]):
                x=marg+j*93.65;page.insert_link({'kind':fitz.LINK_GOTO,'from':fitz.Rect(x,713,x+85,750),'page':start,'to':fitz.Point(0,0)})
        else:
            page.insert_link({'kind':fitz.LINK_GOTO,'from':fitz.Rect(marg,26,marg+180,51),'page':0,'to':fitz.Point(0,0)})
        outlines.append([1 if i in [0,1,4,8,13,18] else 2,('%02d  '%i if i else '')+title[k],i+1])
    doc.set_toc(outlines,collapse=1)
    doc.set_metadata({'title':titles[0][k],'subject':['整数矩阵的均衡性与禁格反例','Balancing integer matrices and an obstruction with forbidden cells'][k],'creator':'XeLaTeX and ReportLab'})
    doc.save('permanent-rounding-'+lang+'.pdf',garbage=4,deflate=True,deflate_fonts=True)

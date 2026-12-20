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
def diag(isnew,dx):
    x=dx; y=636
    rect(x,y,221,107,'#F3F7F7',4)
    label(x+13,y+16, 'AFTER' if isnew else 'BEFORE',7.8,'B',teal)
    label(x+207,y+16,"S′ = S ∖ {v}" if isnew else 'S',8.6,'Sans',gray,'r')
    y0=y+(79 if isnew else 44)
    y1=y+44;y2=y+79
    line(x+22,y+61.5,x+205,y+61.5,.5,'#C1D2D1')
    line(x+71,y0,x+161,y2 if isnew else y1,1.9,teal)
    ca.setDash(3,2)
    line(x+71,y0,x+161,y1 if isnew else y2,.95,red)
    ca.setDash()
    for yy,tag in ((y1,'J'),(y2,'Jᶜ')):
        rect(x+161,yy-10.5,44,21,'#DDEDEC',2.2)
        label(x+183,yy+3,tag,10,'I',teal,'c')
    rect(x+14,y0-10.5,57,21,navy,2.2)
    label(x+42.5,y0+3,"v ← w" if isnew else 'v',9.2,'I',white,'c')
    label(x+42.5,y+(47 if isnew else 82),"S′" if isnew else 'Sᶜ',9.3,'I',gray,'c')
    label(x+117,y+(92 if isnew else 38),'1 − o(1)',8.3,'Sans',teal,'c')
    label(x+117,y+(38 if isnew else 90),'o(1)',8.3,'Sans',red,'c')
for k in range(2):
    for i in range(N):
        pg=i+k*N
        line(marg,52,W-marg,52,.68)
        rect(marg,32,3,11,teal)
        label(marg+10,41,'MATCHINGS',8.3,'B',teal)
        label(marg+80,41,'/     ZERO SELECTION',8.1,'Sans',gray)
        label(W-marg-73,41,['ZH','EN'][k],8.25,'B',navy,'r')
        label(W-marg,41,['ENGLISH   ↗','CHINESE   ↗'][k],8.2,'B',teal,'r')
        if i==13:
            diag(False,marg)
            diag(True,W-marg-221)
        line(marg,H-47,W-marg,H-47)
        label(marg,H-29,'RESEARCH NOTE     /     WORKING DRAFT',7.45,'B',gray)
        label(W-marg,H-29,f'{pg+1:02}  /  {2*N:02}',8.5,'M',teal,'r')
        if not i:
            y=746
            for j,(start,name) in enumerate([(1,'Set-up'),(3,'Rigidity'),(8,'Local estimates'),(10,'Cut'),(14,'Conclusion')]):
                x=marg+j*94
                line(x,y-21,x+85,y-21,1.05,teal)
                label(x,y-6,'%02d'%(start+1+k*N),8,'B',teal)
                label(x+17,y-6,name,7.8,'Sans',navy)
        ca.showPage()
ca.save()
overlay=fitz.open(template)
doc=fitz.open()
for ss in source:doc.insert_pdf(ss)
outlines=[]
for k in range(2):
    for i,(cn,eng) in enumerate(titles):
        pg=i+k*N;page=doc[pg];page.show_pdf_page(page.rect,overlay,pg)
        jump=pg+N if k==0 else pg-N
        page.insert_link(dict(kind=fitz.LINK_GOTO,from_=None,**{'from':fitz.Rect(W-marg-64,25,W-marg+4,50),'page':jump,'to':fitz.Point(0,0)}))
        if not i:
            for j,start in enumerate([1,3,8,10,14]):
                x=marg+j*94;page.insert_link({'kind':fitz.LINK_GOTO,'from':fitz.Rect(x,720,x+85,751),'page':k*N+start,'to':fitz.Point(0,0)})
        outlines.append([2 if i else 1,('%02d  '%i if i else ('中文   |   ' if k==0 else 'English   |   '))+(cn if k==0 else eng),pg+1])
doc.set_toc(outlines,collapse=1)
doc.set_metadata({'title':'部分匹配中的零格子选择 | Selecting a zero for partial matchings','subject':'A conditional zero-selection theorem via one-row replacement and cut conservation. Chinese and English.','keywords':'partial matchings, integer matrices, permanental minors, cut identity','creator':'XeLaTeX and ReportLab'})
doc.save('zero-selection-zh-en.pdf',garbage=4,deflate=True,deflate_fonts=True)

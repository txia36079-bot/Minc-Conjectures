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
    x=dx; y=634
    rect(x,y,221,107,'#F3F7F7',4)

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
for i in range(N):
    line(marg,52,W-marg,52,.68)
    rect(marg,32,3,11,teal)
    if i==28:
        diag(False,marg)
        diag(True,W-marg-221)
    line(marg,H-50,W-marg,H-50)
    label(W-marg,H-32,f'{i+1:02}  /  {N:02}',8.5,'M',teal,'r')
    if not i:
        for j,start in enumerate([1,3,8,26,33]):
            x=marg+j*93.65
            line(x,719,x+84,719,1.1,teal)
            label(x,737,'%02d'%(start+1),8.7,'B',teal)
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
            for j,start in enumerate([1,3,8,26,33]):
                x=marg+j*93.65;page.insert_link({'kind':fitz.LINK_GOTO,'from':fitz.Rect(x,713,x+85,750),'page':start,'to':fitz.Point(0,0)})
        else:
            page.insert_link({'kind':fitz.LINK_GOTO,'from':fitz.Rect(marg,26,marg+180,51),'page':0,'to':fitz.Point(0,0)})
        outlines.append([1 if i in [0,1,3,8,13,19,26,33] else 2,('%02d  '%i if i else '')+title[k],i+1])
    doc.set_toc(outlines,collapse=1)
    doc.set_metadata({'title':titles[0][k],'subject':['正则二分多重图的部分匹配极小问题。供独立审读的证明稿。','A proposed proof for minimizing partial matchings in regular bipartite multigraphs.'][k],'keywords':['部分匹配, 二分图, 积和式, 两组重分配','partial matchings, permanents, bipartite multigraphs, redistribution'][k],'creator':'XeLaTeX and ReportLab'})
    doc.save('partial-matchings-'+lang+'.pdf',garbage=4,deflate=True,deflate_fonts=True)

"""Optional decorative rules and page indicators. Requires ReportLab and PyMuPDF."""
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
import fitz
import io

doc=fitz.open("flow.pdf")
assert len(doc)>0
buf=io.BytesIO()
W,H=doc[0].rect.width, doc[0].rect.height
c=canvas.Canvas(buf,pagesize=(W,H))
for i in range(len(doc)):
    c.setLineWidth(.55)
    c.setStrokeColor(HexColor('#A7C2C6'))
    c.line(65,H-50,W-65,H-50)
    c.line(65,48,W-65,48)
    c.setLineWidth(1.3)
    c.setStrokeColor(HexColor('#007C74'))
    c.line(65,H-50,116,H-50)
    c.setLineWidth(1)
    for j in range(len(doc)):
        c.setStrokeColor(HexColor('#007C74' if j==i else '#CCDEE0'))
        c.line(W-63-10*len(doc)+10*j,35,W-56-10*len(doc)+10*j,35)
    c.showPage()
c.save()
layer=fitz.open(stream=buf.getvalue(),filetype='pdf')
for i,p in enumerate(doc):
    p.show_pdf_page(p.rect,layer,i)
out='minc6-flow-zh.pdf'
doc.save(out,garbage=4,deflate=True)
new=fitz.open(out)
print('bookmarks',len(new.get_toc()),'links',len(new[-1].get_links()),'pages',len(new))

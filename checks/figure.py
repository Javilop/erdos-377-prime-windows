"""Rebuild the illustration, checking its counts."""
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor

def draw(out):
    c = canvas.Canvas(str(out), pagesize=(480,144), invariant=1, pageCompression=1)
    c.setTitle("Five tests on 32 consecutive cells")
    c.setAuthor("Javi Lopez")
    blue, dark, empty, sand = "#006862", "#15334B", "#E6EBEE", "#DFAC48"
    def label(x,y,txt,size=9,col=dark,middle=False):
        c.setFillColor(HexColor(col))
        c.setFont("Helvetica-Bold" if size>=9 else "Helvetica", size)
        (c.drawCentredString if middle else c.drawString)(x,y,txt)
    label(3,130,"Period")
    label(53,130,"Shift",middle=True)
    label(461,130,"Left",middle=True)
    for r in range(32):
        label(76+11.25*r,130,str(r),7,middle=True)
    alive=set(range(32))
    for j,(D,t,count) in enumerate([(2,0,32),(4,1,32),(8,4,24),(16,7,14),(32,3,9)]):
        y=109-j*18
        label(18,y+2,str(D),middle=True)
        label(53,y+2,str(t),middle=True)
        for r in range(32):
            pad=(r+t)%D-D//2
            if pad>=2:
                alive.discard(r)
            color=empty if r not in alive else blue if pad<0 else sand
            c.setFillColor(HexColor(color))
            c.roundRect(71.1+11.25*r,y,9.8,11,1.1,fill=1,stroke=0)
        assert len(alive)==count
        label(461,y+2,str(count),middle=True)
    assert sorted(alive)==[0,1,9,12,13,14,29,30,31]
    for x,col,txt in ((71,blue,"Inside the half-period"), (215,sand,"Inside the padding"),(348,empty,"Discarded")):
        c.setFillColor(HexColor(col))
        c.roundRect(x,10,9,9,1,fill=1,stroke=0)
        label(x+14,11,txt,8.5)
    c.showPage()
    c.save()

if __name__=="__main__":
    draw(Path(__file__).resolve().parents[1]/"windows.pdf")

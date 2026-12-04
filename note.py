"""Generate the two-page proof note with ReportLab 5 (python note.py).

Uses Cambria on Windows or DejaVu Serif on Linux. Run beside the output PDF.
"""

from datetime import datetime, timezone
import os
from pathlib import Path

from reportlab.lib import colors
from reportlab.lib.enums import TA_CENTER
from reportlab.lib.pagesizes import letter
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph


OUTPUT = Path(__file__).resolve().with_name("note.pdf")
RELEASE = (
    "https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/"
    "preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/"
)
SECTIONS = RELEASE + "build/sections/"
BFT = "https://arxiv.org/pdf/1908.08613#page=10"
SCHOLIA = "https://github.com/30k30/scholia/tree/b072c89c3edac06521868e32cc15b2bc91bd8533/erdos-687"
FORMAL_STATUS = (
    "The Lean companion checks the deduction of the explicit exponent from three numerical "
    "estimates. The README identifies the formal inputs. The general Jacobsthal corollary is proved on paper."
)
INK = colors.HexColor("#17232d")
MUTED = colors.HexColor("#425260")
BLUE = "#20527a"
LEFT, WIDTH = 57, letter[0] - 114


def fonts():
    windows = Path("C:/Windows/Fonts")
    if (windows / "cambria.ttc").exists():
        filenames = [windows / s for s in ("cambria.ttc", "cambriab.ttf", "cambriai.ttf", "cambriaz.ttf")]
    else:
        folder = Path("/usr/share/fonts/truetype/dejavu")
        filenames = [folder / s for s in (
            "DejaVuSerif.ttf", "DejaVuSerif-Bold.ttf", "DejaVuSerif-Italic.ttf",
            "DejaVuSerif-BoldItalic.ttf",
        )]
    for name, filename in zip(("Book", "BookBold", "BookItalic", "BookBoldItalic"), filenames):
        pdfmetrics.registerFont(TTFont(name, str(filename), subfontIndex=0))
    pdfmetrics.registerFontFamily("Book", normal="Book", bold="BookBold", italic="BookItalic",
                                  boldItalic="BookBoldItalic")


def style(name, size, leading, **kw):
    return ParagraphStyle(name, fontName=kw.pop("fontName", "Book"), textColor=kw.pop("textColor", INK),
                          fontSize=size, leading=leading, splitLongWords=False, **kw)


BODY = style("body", 11.4, 15.9)
EQUATION = style("equation", 12.5, 18, alignment=TA_CENTER)
BIG_EQUATION = style("main-equation", 17, 23, alignment=TA_CENTER)
HEADING = style("heading", 13, 17, fontName="BookBold")
TITLE = style("title", 24, 30)
SMALL = style("references", 10.15, 13.7, textColor=MUTED)


def link(url, words):
    return f'<link href="{url}" color="{BLUE}">{words}</link>'


def main():
    fonts()
    # Give reproducible builds the working paper's version date in the metadata.
    epoch = int(datetime(2026, 12, 3, tzinfo=timezone.utc).timestamp())
    os.environ.setdefault("SOURCE_DATE_EPOCH", str(epoch))
    pdf = Canvas(str(OUTPUT), pagesize=letter, invariant=True)
    pdf.setTitle("A logarithmic gain for unrestricted prime coverings")
    pdf.setAuthor("Rahil Banthia")
    pdf.setSubject("A consequence of a quantitative survivor bound for Erdős problem 687")
    y = 0

    def page(no):
        nonlocal y
        y = 735 if no == 1 else 725
        pdf.setStrokeColor(colors.HexColor("#aab5bd"))
        pdf.setLineWidth(.45)
        pdf.line(LEFT, 44, LEFT + WIDTH, 44)
        pdf.setFillColor(MUTED)
        pdf.setFont("Book", 9)
        pdf.drawString(LEFT, 29, "Rahil Banthia  ·  Working paper v0.1.0  ·  3 December 2026")
        pdf.drawRightString(LEFT + WIDTH, 29, str(no))

    def para(txt, typ=BODY, after=8):
        nonlocal y
        par = Paragraph(txt, typ)
        _, height = par.wrap(WIDTH, 760)
        y -= height
        if y < 53:
            raise ValueError(f"Text crosses the footer: {txt[:65]} at {y:.1f}")
        par.drawOn(pdf, LEFT, y)
        y -= after

    page(1)
    para("A logarithmic gain for<br/>unrestricted prime coverings", TITLE, 7)
    para("Rahil Banthia", style("byline", 14, 18), 14)
    para("Let <i>Y</i>(<i>x</i>) be the largest integer <i>y</i> for which one residue class modulo "
         "each prime <i>p</i> ≤ <i>x</i> can cover the interval [1,<i>y</i>]. Every class may be chosen "
         "independently. All logarithms below are natural.")
    para("<b>Theorem.</b> As <i>x</i> tends to infinity,", after=2)
    para("<i>Y</i>(<i>x</i>) ≪ <i>x</i><super>2</super> / (log <i>x</i>)<super>2 + 1/32</super>.",
         BIG_EQUATION, 11)
    para("OpenAI’s quantitative Jacobsthal theorem [1] counts the integers surviving a sieve up "
         "to a cutoff <i>z</i>. We extend that cutoff to <i>z</i>(log <i>z</i>)<super>1/64</super>. "
         "The progression estimate of Banks, Ford and Tao [2] bounds the loss from each additional prime, "
         "and the sum of these losses leaves a positive number of survivors.")
    para("Survivors at the starting cutoff", HEADING, 3)
    para("Write <i>L</i> = log <i>z</i>, <i>N</i> = ⌊<i>z</i><super>2</super>/<i>L</i><super>2</super>⌋, "
         "<i>w</i> = <i>L</i>/(log <i>L</i>)<super>2</super>, and <i>B</i> = <i>L</i>/log <i>w</i>. "
         "Fix any choice of residues and let <i>S</i><sub><i>t</i></sub> be the integers in "
         "[1, <i>N</i>] that avoid the classes for primes through <i>t</i>. For all sufficiently "
         "large <i>z</i>, uniformly in the classes,")
    para("|<i>S</i><sub><i>z</i></sub>| ≥ 0.0313 <i>N</i> log <i>L</i> / <i>L</i><super>2</super>.",
         EQUATION, 6)
    para("To track the constant, put <i>V</i><sub>0</sub> = ∏<sub><i>p</i>≤<i>w</i></sub> "
         "(1 − 1/<i>p</i>). Proposition 6.3 of [1] bounds the normalized reference margin from below "
         "by −0.01 + 2<i>I</i>/(4 exp(γ)), where γ is Euler’s constant. The accompanying "
         "constant calculation (<i>constants.md</i>) gives <i>I</i> &gt; 0.2227 and exp(γ) &lt; 1.85. "
         "Thus the margin exceeds 0.0501. Choose <i>c</i><sub>L</sub> = 0.0501 exp(γ). "
         "Section 11.1 of [1] retains at least "
         "(5/8)<i>c</i><sub>L</sub><i>NV</i><sub>0</sub>/<i>B</i><super>2</super>. By Mertens’ "
         "formula, <i>V</i><sub>0</sub>/<i>B</i><super>2</super> ∼ exp(−γ) log <i>L</i> / "
         "<i>L</i><super>2</super>. Since (5/8) × 0.0501 = 0.0313125, the displayed estimate follows.")
    para("Cost of extending the cutoff", HEADING, 3)
    para("Fix κ = 1/64 and put <i>x</i> = <i>zL</i><super>κ</super>. For each prime "
         "<i>z</i> &lt; <i>p</i> ≤ <i>x</i> and residue <i>a</i>, we have")
    para("|{<i>n</i> ∈ <i>S</i><sub><i>z</i></sub> : <i>n</i> ≡ <i>a</i> (mod <i>p</i>)}| "
         "≤ (2 + <i>o</i>(1)) <i>N</i> / (<i>pL</i>).", EQUATION, 5)
    para("Indeed, <i>z</i> exceeds √(<i>N</i>/log <i>N</i>). The progression bound "
         "in Banks–Ford–Tao §2.3 at that smaller cutoff is 2(<i>N</i>/<i>p</i>)/log(2<i>N</i>/<i>p</i>). "
         "The larger initial sieve only decreases the count. Here log(2<i>N</i>/<i>p</i>)/<i>L</i> "
         "tends to 1 uniformly across the band. Moving an interval endpoint by one has negligible cost.")
    pdf.showPage()

    page(2)
    para("Summing the losses", HEADING, 3)
    para("Let π(<i>t</i>) count primes through <i>t</i>. Partial summation and the prime number "
         "theorem give")
    para("∑<sub><i>z</i>&lt;<i>p</i>≤<i>x</i></sub> 1/<i>p</i> "
         "= (κ + <i>o</i>(1)) log <i>L</i> / <i>L</i>.", EQUATION, 6)
    para("In detail, the endpoint terms π(<i>x</i>)/<i>x</i> − π(<i>z</i>)/<i>z</i> are "
         "<i>O</i>(1/<i>L</i>). The integral of π(<i>t</i>)/<i>t</i><super>2</super> "
         "from <i>z</i> to <i>x</i> is (1 + <i>o</i>(1)) log(log <i>x</i> / log <i>z</i>). "
         "Since log <i>x</i> = <i>L</i> + κ log <i>L</i>, the integral has the stated leading term.")
    para("Adding the individual losses gives, uniformly over every residue assignment,")
    para("|<i>S</i><sub><i>x</i></sub>| ≥ (0.0313 − 1/32 − <i>o</i>(1)) "
         "<i>N</i> log <i>L</i> / <i>L</i><super>2</super> &gt; 0.", EQUATION, 6)
    para("Thus <i>Y</i>(<i>x</i>) &lt; <i>N</i>. The function <i>z</i> ↦ <i>z</i>(log "
         "<i>z</i>)<super>κ</super> is continuous and strictly increasing for <i>z</i> &gt; 1, "
         "so this covers every sufficiently large <i>x</i>. Substituting <i>z</i> = "
         "<i>x</i>/<i>L</i><super>κ</super> gives <i>N</i> ≤ <i>x</i><super>2</super> / "
         "<i>L</i><super>2+2κ</super>. Finally, <i>L</i> ∼ log <i>x</i> and 2κ = 1/32.")
    para("Consequence for general Jacobsthal gaps", HEADING, 3)
    para("Write <i>j</i>(<i>d</i>) for the least interval length that guarantees an integer coprime "
         "to <i>d</i>. Let <i>h</i>(<i>k</i>) be the maximum of <i>j</i>(<i>d</i>) over integers "
         "with at most <i>k</i> distinct prime divisors. Set <i>x</i> = <i>k</i> log <i>k</i> and choose "
         "<i>z</i>, <i>N</i> as above. Give unused primes through <i>x</i> arbitrary classes. "
         "There remain at most <i>k</i> divisor primes above <i>x</i>. For each, the progression "
         "argument of OpenAI §11.2 encloses its positions in a segment of length at most "
         "⌈<i>N</i>/<i>x</i>⌉ + 2 in progression coordinates. Sieving with the available small "
         "primes bounds the total loss by <i>O</i>(<i>k</i> + <i>N</i> / (log <i>k</i>)<super>2</super>). "
         "This is <i>o</i>(<i>N</i> log <i>L</i> / <i>L</i><super>2</super>). Some position "
         "survives for every translation. Hence <i>h</i>(<i>k</i>) ≤ <i>N</i> ≪ "
         "<i>k</i><super>2</super> / (log <i>k</i>)<super>1/32</super>.")
    para("Scope and attribution", HEADING, 3)
    para("The bound improves asymptotically on the upper bound <i>x</i><super>2</super> / "
         "[(log <i>x</i>)<super>2</super>(log log <i>x</i>)<super>2</super>] stated by van Veen [3]. "
         "Determining the order of <i>Y</i> remains open. " + FORMAL_STATUS)
    para("Rahil Banthia directed the investigation. OpenAI Codex assisted with derivation, drafting "
         "and Lean formalization.", SMALL, 7)
    para("References", HEADING, 4)
    para("[1] OpenAI. " + link(RELEASE + "paper.pdf", "<i>A quadratic bound for Jacobsthal’s function.</i>")
         + " 2026. " + link(SECTIONS + "introduction.tex#L130-L157", "Theorem 1.2")
         + ", " + link(SECTIONS + "reference.tex#L453-L485", "Proposition 6.3")
         + " and " + link(SECTIONS + "assembly.tex#L130-L210", "§11") + ".", SMALL, 3)
    para("[2] William Banks, Kevin Ford and Terence Tao. "
         + link(BFT, "<i>Large prime gaps and probabilistic models.</i>")
         + " Inventiones Mathematicae 233 (2023), 1471–1518, §2.3.", SMALL, 3)
    para("[3] HJ van Veen. " + link(SCHOLIA, "<i>Erdős #687 from the quadratic Jacobsthal bound.</i>")
         + " Scholia, October 2026.", SMALL, 0)
    pdf.showPage()
    pdf.save()


if __name__ == "__main__":
    main()

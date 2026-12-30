"""Rebuild the editable, single-page Chinese map. Python 3.10+, fontTools & Inkscape."""
from pathlib import Path
from html import escape
import re
import os,sys,subprocess,math
from fontTools.ttLib import TTFont
P=Path(__file__).resolve().parent
def fontpath(family):
    return subprocess.check_output(['fc-match','-f','%{file}',family],text=True)
fonts={}
for heavy in (False,True):
    suffix=':style=Bold' if heavy else ':style=Regular'
    for f in ['Noto Sans CJK SC','DejaVu Sans']:
        p=fontpath(f+suffix)
        ix=int(subprocess.check_output(['fc-match','-f','%{index}',f+suffix],text=True))
        face=TTFont(p,fontNumber=ix,lazy=True)
        fonts[heavy,f]=(face.getBestCmap(),face['hmtx'].metrics,face['head'].unitsPerEm)
def advance(t,b):
    out=0
    for c in t:
        for f in ['Noto Sans CJK SC','DejaVu Sans']:
            cm,hm,u=fonts[b,f]
            if ord(c) in cm:
                out+=hm[cm[ord(c)]][0]/u
                break
        else: raise ValueError('missing glyph '+repr(c))
    return out
ink='#102940'
body='#243C50'
muted='#456075'
blue='#165692'
green='#006953'
gold='#995100'
red='#A2333F'
purple='#624A92'
bg='#F4F7FA'
w='#FFFFFF'
A=[f'<svg xmlns="http://www.w3.org/2000/svg" width="594mm" height="420.75mm" viewBox="0 0 2640 1870" lang="zh-CN"><title>拉普拉斯峰值态传输 · 三次顶点下界证明路线图</title><desc>截至 R32。实线标出已证依赖，虚线为待证步骤。下方三栏列出附加条件和失效范围。</desc>']
def add(x): A.append(x)
def box(x,y,a,b,col,rad=0,line='none',dash=False):
    dst=' stroke-dasharray="12 8"' if dash else ''
    add(f'<rect x="{x}" y="{y}" width="{a}" height="{b}" rx="{rad}" fill="{col}" stroke="{line}" stroke-width="2"{dst}/>')
def rich(t,ns,y):
    s=escape(t)
    for a,b,scale in [('cλ','c',-1),('Σλ','Σ',-1),('2^(T/8)','2',1),('S)^q','S)',1),('t^(1−δ)','t',1)]:
        if a not in t:continue
        v=a[len(b):].lstrip('^')
        if v[0]=='(': v=v[1:-1]
        s=s.replace(a,b+f'<tspan y="{y-ns*.37*scale:.2f}" font-size="{ns*.72:.2f}">{v}</tspan><tspan y="{y}"></tspan>')
    if '<tspan' in s:
        s=re.sub(r'<tspan y="([0-9]+)"></tspan>([^<]+)',r'<tspan y="\1">\2</tspan>',s)
    return s
def txt(x,y,t,s=24,c=body,b=False,m=0,anchor='start'):
    ns=min(s,m/advance(t,b)) if m else s
    if ns<s*.9:print('fit',round(ns,1),t)
    assert ns>=18.1 or s<=18,(ns,t)
    add(f'<text x="{x}" y="{y}" fill="{c}" font-family="Noto Sans CJK SC, DejaVu Sans, sans-serif" font-size="{ns:.2f}" font-weight="{700 if b else 400}" text-anchor="{anchor}">{rich(t,ns,y)}</text>')
def line(pts,c=blue,sw=3,dash=False,head=True):
    p=' '.join(f'{x},{y}' for x,y in pts)
    token='stroke-dasharray="11 9"' if dash else ''
    add(f'<polyline points="{p}" fill="none" stroke="{c}" stroke-linejoin="round" stroke-width="{sw}" {token}/>')
    if head:
        a,b=pts[-2];x,y=pts[-1]
        ang=math.degrees(math.atan2(y-b,x-a))
        add(f'<path d="M0 0 L-15 -7 L-15 7 Z" transform="translate({x} {y}) rotate({ang})" fill="{c}"/>')
def begin(tag):add(f'<g id="{tag}">')
def end():add('</g>')
def circle(x,y,r,c):
    add(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{c}"/>')
xs=[72+639*i for i in range(4)]
def node(i,j,key,kind,title,rows,c=blue,fill=w):
    x=xs[i];y=[195,450,723][j];h=[178,216,168][j];bw=579
    begin('node-'+key)
    box(x,y,bw,h,fill,17, gold if c==gold else '#D2DEE7',c==gold)
    box(x+22,y+18,48,32,c,6)
    txt(x+46,y+42,key,21,w,True,44,'middle');txt(x+83,y+42,kind,20,c,True,475)
    txt(x+23,y+86,title,31 if j<2 else 28,ink,True,531)
    for k,t in enumerate(rows):
        txt(x+23,y+124+k*(34 if j==1 else 32),t,23 if j==2 else 24,body,False,530)
    end()
def right(i,j,c=blue,dash=False):
    y=[285,558,805][j]
    line([(xs[i]+584,y),(xs[i+1]-6,y)],c,4,dash)
def group(i,num,title,c):
    x=72+i*844
    box(x,983,808,785,w,15,'#D8E1E9')
    box(x,983,808,68,c,14);box(x,1021,808,30,c)
    txt(x+25,1028,num,25,'#E2F0F5',True)
    txt(x+94,1029,title,30,w,True,687)
def unit(i,j,key,title,tag,rows,c=green):
    x=72+i*844;y=1051+238*j
    begin('node-'+key)
    if j:line([(x+27,y),(x+781,y)],'#D5E0E8',2,False,False)
    box(x+25,y+23,43,36,c,5);txt(x+46.5,y+50,key,23,w,True,40,'middle')
    txt(x+83,y+50,title,27.5,ink,True,465)
    txt(x+782,y+48,tag,20.5,c,True,224,'end')
    for k,s in enumerate(rows):
        col,s=(s if type(s)==tuple else (body,s))
        txt(x+27,y+94+37*k,s,23.5,col,col in [gold,red,green],752)
    end()

from pathlib import Path
import re,sys,fitz,unicodedata as ud
import xml.etree.ElementTree as ET
def glyphtext(z):
    return ''.join(''.join(e.itertext()) for e in ET.parse(z).iter() if e.tag.endswith('}text'))
def correct(pdf,svg):
    """Preserve page drawing instructions. Restore the exact Unicode of the source SVG to embedded CID maps."""
    d=fitz.open(pdf);page=d[0]; expect=''.join(glyphtext(svg).split())
    byid={x[3].split('+')[-1]:x[0] for x in page.get_fonts()}
    glyphs={};index=0
    for span in page.get_texttrace():
        f=span['font']
        for cp,gid,*etc in span['chars']:
            ch=chr(cp)
            if ch.isspace():continue
            n=len(ud.normalize('NFKC',ch)) if 0xfb00<=cp<=0xfb06 else 1
            val=expect[index:index+n];index+=n
            if ch!=val:
                assert (cp==0xfffd or (0x2e80<=cp<=0x2fff and '\u3400'<=val<='\u9fff') or ud.normalize('NFKC',ch)==ud.normalize('NFKC',val) or (ch,val) in [('‒','–'),('⻓','长'),('⻅','见'),('⻔','门'),('⻛','风'),('⻢','马'),('⻬','齐'),('⻤','鬼'),('⻥','鱼')]),(index,f,cp,ch,val,expect[index-11:index+9])
            assert f in byid,(f,byid)
            k=(f,gid)
            if k in glyphs: assert glyphs[k]==val,(k,val,glyphs[k])
            glyphs[k]=val
    assert index==len(expect),(index,len(expect))
    for f,x in byid.items():
        m=int(d.xref_get_key(x,'ToUnicode')[1].split()[0])
        def change(g):
            a,gid=g[1],int(g[1],16)
            if (f,gid) not in glyphs:return g[0]
            return '<'+a+'> <'+glyphs[f,gid].encode('utf-16-be').hex()+'>'
        cm=re.sub(r'(?mi)^<([0-9a-f]{4})> <[0-9a-f]+>$',change,d.xref_stream(m).decode('ascii'))
        d.update_stream(m,cm.encode('ascii'))
    before=page.get_pixmap(matrix=fitz.Matrix(1,1)).digest
    data=d.tobytes(deflate=True,garbage=3)
    d.close()
    with fitz.open(stream=data,filetype='pdf') as d2:
        assert d2[0].get_pixmap(matrix=fitz.Matrix(1,1)).digest==before
        got=''.join(chr(x[0]) for s in d2[0].get_texttrace() for x in s['chars'])
        got=''.join(got.split())
        if expect!=got:
            diff=next((i for i,(a,b) in enumerate(zip(expect,got)) if a!=b),min(len(expect),len(got)))
            raise ValueError((diff,expect[diff-10:diff+20],got[diff-10:diff+20]))
    Path(pdf).write_bytes(data)
    return len(expect)

box(0,0,2640,1870,bg)
begin('header')
box(0,0,2640,164,ink)
box(72,31,7,102,'#60D2BB')
txt(104,56,'量子信息    /    组合拉普拉斯矩阵                                   研究路线     R1 – R32',22,'#A0E6D6',True)
txt(102,119,'精确峰值传输的距离代价',53,w,True)
txt(766,118,'三次顶点下界证明路线图',38,'#D0E4F5',False)
txt(1626,53,'截至 R32     ·     一般图仍未解决',28,'#FDE4AC',True)
line([(1628,93),(1680,93)],'#9BC9FF',4)
txt(1695,100,'已证推导',21,w,True)
line([(1838,93),(1890,93)],'#FFCB74',4,True)
txt(1907,100,'待证步骤',21,w,True)
box(2051,79,24,24,'#62D9BA',5);txt(2087,100,'附条件成立',21,w,True)
txt(2276,100,'×',32,'#FFA4AA',True);txt(2310,100,'反例仅限所述命题',21,w,True)
txt(1627,139,'＋ 表示合用两个输入。下方三栏按论证分组，编号对应逐轮索引。',19.5,'#C7D8E6')
end()
node(0,0,'P','定义  ·  有限简单连通无权图','两点相距 d，图有 n 个顶点',
 ['L = D − A，存在 t > 0 使','|(exp(−itL))ᵤᵥ| = Σλ |cλ|，峰值可小于 1。'])
node(1,0,'I','联合谱  ·  CGS 推论 5.5  /  R1','只有 cλ ≠ 0 的频率必须为整数',
 ['cλ 是整块谱投影在两标记间的条目。','零模 1/n 固定相位。单点谱可含无理数。'])
node(2,0,'Q','独立输入  ·  真实图上的正电流','正预解式的远点上界',
 ['任意 s > 0，有 [(I + sL)⁻¹]ᵤᵥ ≤ 4s/d³。','边电流与分层能量给出，毋须峰值。'])
node(3,0,'B','公开基线  ·  R1 定理 2.3  /  本仓库 Lean','n = Ω(d³ / log log d)',
 ['合用 I、Q 与正热窗的多项式估计。','一般图仍有双对数损失。'],blue,'#E5F1FF')
right(0,0);right(2,0)
circle(1320,285,20,blue);txt(1320,294,'+',29,w,True,34,'middle')
begin('edge-IQ-N')
line([(1320,306),(1320,411),(362,411),(362,444)],blue,3.6)
box(515,388,696,41,bg,5)
txt(863,418,'另一用法　将常数投影到保留的指数函数空间',22,blue,True,665,'middle')
txt(1371,420,'下排主线取 S = d³/n，T = S/128 ≥ 128，M = 8192 log n / T。',23,ink,True,1197)
end()
node(0,1,'N','必要条件  ·  R31 N  /  R32 §2','足够多的整数频率有大权重',
 ['J 由满足 n|cⱼ| ≥ exp(Tj/2) 的正整数 j 组成。','J 中各项 1/j 的和至少为 T log(2) / 2。','只用联合谱整数性，不要求完美传输。'])
node(1,1,'E','N ＋ Q ＋ 首次离开分解  ·  R32 定理 1','一个固定端点的每个合格区域',
 ['对右侧每个 K，式 (2) 的和都 ≥ T/1024。','只数出口向量的不同极点 −μ，0 < μ ≤ M。','其数量至少为 T ⌊2^(T/8)⌋ / 2048。'])
node(2,1,'O','待证的充分条件  ·  R32 式 (2)','能否在两端各找到一个低成本区域？',
 ['目标为 Σ (1+μ) / max(K,μ)² < T/1024。','1 ≤ K ≤ 2^(T/8) 取整数，两端可分别选择。','若对所有充分大的 S 都成立，就与 E 矛盾。'],gold,'#FFF5DF')
node(3,1,'G','一般图目标  ·  未解决','存在绝对常数 c > 0',
 ['对每个精确峰值点对，n ≥ c d³。','等价于所有这类点对的 S 一致有界。','尚无完整证明，亦无次三次无权反例。'],gold,'#FFF5DF')
right(0,1);right(1,1,gold,True);right(2,1,gold,True)
for x in [362,1001]:line([(x,670),(x,717)],green,3.6)
node(0,2,'M','附加条件  ·  R31 N §§5–7','用稠密分层子图覆盖高度数顶点',
 ['若各覆盖子图满足规定的体积、层宽和能量条件，','则 S 有界。例外度数窗口的总贡献仍待控制。'],green,'#E7F6F0')
node(1,2,'A','附加条件  ·  R32 定理 2','两端分别满足分块谱隙条件',
 ['分至多 A(1+S)^q t^(1−δ) 块，各块内谱隙 > t，','即可推出 S 有界。中段不需分层。'],green,'#E7F6F0')
node(2,2,'X','范围  ·  E、O、A 共用同一选区规则','以标记 x 为中心的闭距离球',
 ['B(x,⌈d/4⌉−1) ⊆ C ⊆ B(x,⌊(d−2)/2⌋)。','以全度数接地。A 中 1 ≤ t ≤ M，0 < δ ≤ 1。'],purple)
node(3,2,'U','上界实例  ·  OH 定理 4.11  /  R1 定理 6.1','已有 n = Θ(d³) 的精确峰值族',
 ['OH 给出多项式构造。R1 另给振幅趋近 1 的族。','实例达到目标量级，普遍下界仍需证明。'],purple)
txt(72,951,'其他已证结果与失效边界',35,ink,True)
txt(2568,948,'下文 r 是分层的步数。用 r³ 的界控制 d³ 时，必须另有 r ≥ εd，或直接控制实际距离。',23,muted,False,1820,'end')
group(0,'01','哪些额外信息能给出三次下界',green)
group(1,'02','哪些分层推广已被精确峰值图否定',red)
group(2,'03','局部信息、模型与树的适用范围',purple)
unit(0,0,'L','足够稠密的层，或足够多的点对','R2 · R6',[
'双向满足 R2 定理 10.1 的邻居分布条件，则 r³ ≤ 64000 n。',
'另一充分条件是正比例的有序点对相距至少 d 且精确达峰。',
'R6 允许各点对的峰值时刻不同，常数依赖该比例。',
(gold,'仅有一个标记点对时，密度可能随距离趋零。')])
unit(0,1,'C','有对称性的覆盖图','R11 · R24 A',[
'R11 在混合位置数受限时控制绕行。R24 改用径向迹估计。',
'胞常数空间约化、补空间对标记无贡献等假设仍须保留。',
'在 R24 的分胞条件下，群平移对称给出实际距离 d³ ≤ Cn。',
(gold,'只有层数界时，还须核对标记之间的真实距离。')])
unit(0,2,'Y','远区输运与完整距离带','R12–R14',[
'R12 证明跨距 D ≥ 2 的热块迹范数 ≤ Cnt/D³。',
'R13 在 n ≤ C₀d³ 下把固定时间的远点热响应转为频窗探针。',
'R14 控制两端容量乘积，单球内再细分不能提高容量总和。',
(gold,'仍缺由单个峰值点对强制宏观响应的证明。')])
unit(1,0,'F','有序割的乘积界','R21–R24',[
'R21 处理秩一割。R22 A 在邻割双侧全覆盖下允许高秩割。',
'R23 的单侧反例没有峰值。R24 C 给出 d = 3 的精确峰值图。',
(red,'× 仅一侧全覆盖仍能无损推广乘积界。'),
'保留双侧覆盖的定理不受影响。'],red)
unit(1,1,'D','低频计数与逐层失衡','R22–R25',[
'R22 B 用校正后的 a、b 得 n ≥ r³ / [46³(1+a+b)²]。',
'R24 D 用另一个失衡量给出带误差界。两式均保留。',
(red,'× 总能重分层使相应误差量有界。'),
'R23 与 R25 B 分别否定这两种保证，三次规模就会失效。'],red)
unit(1,2,'V','两条压缩路径','R24–R27',[
'R25 A 构造正交投影增量。R26 A 在度量条件数有界时证明，',
'任一长路径的正谱隙一致有下界，即可推出 n ≥ c d³。',
(red,'× 任意峰值图总能选到至少一条快的长路径。'),
'R27 对所有长分层给出反例，图的规模远超 d³。'],red)
unit(2,0,'S','消去与隐藏频率','R3–R5 · R7–R11',[
'R3–R5 限制变号、零点及删端点后的共振。R7–R8 检验',
'条件路径的分离响应与方差。仍须核对原端点可见性。',
'R9–R11 在真实峰值图中实现消去，完整距离带也会失效。',
(red,'× 中央带观察到的慢模态必进入原点对的混合谱。')],purple)
unit(2,1,'H','为什么还需要全图一致性','R28–R31',[
'R28 的到达条件和 R29 的热核正则性均有非峰值图通过。',
'R30 的带符号矩阵通过局部检验，内部却有正非对角元。',
'真实图的中央带体积约束排除了保留指定数据的补全。',
(gold,'R31 的极小非零系数也不能当成精确消去。')],purple)
unit(2,2,'T','树上的独立分类','R15–R20',[
'R15 选路后，R16–R17 得到近均匀分层的最短路算术条件。',
'R18 证明两叶达峰仅见于单边或偶数阶星图。R19 排除',
'用单点谱隙代替混合谱隙。R20 的大数界限于逐层等分枝树。',
(gold,'一般树上是否存在距离 6 或 7 的峰值点对仍待解。')],purple)
line([(72,1800),(2568,1800)],'#BCCCD8',2,False,False)
txt(72,1844,'公开依据   CGS · arXiv 2505.11986v4      OH · arXiv 2611.21567v1      基线 · GitHub 3ffbb2b',21,muted,False,1710)
txt(2568,1844,'公开版  /  逐条假设与核验范围见索引     01 / 01',21,ink,True,780,'end')
add('</svg>')
p=P/'Route-R1-R32.svg'
p.write_text('\n'.join(A),encoding='utf8')
subprocess.run(['inkscape',str(p),'--export-type=pdf','--export-filename='+str(p.with_suffix('.pdf'))],check=True)

print('SVG / PDF:',correct(p.with_suffix('.pdf'),p),'non-space characters matched')

"""Render the Chinese index without any network request or mathematical experiment."""
import csv, tempfile
with (P/'Round-index.csv').open(encoding='utf-8-sig',newline='') as csvfile:
    R=list(csv.reader(csvfile))[1:]
for i,row in enumerate(R,1):
    assert len(row)==9 and row[0]=='R'+str(i)
    row[0]=str(i)
assert len(R)==32
N=[
  [
    "怎样读这张图",
    "先看上方两条已证推导，再看哪一步需要额外假设",
    [
      [
        "P、I 和 Q  如何分工",
        "对每个不同特征值 λ，cλ=(Eλ)ᵤᵥ 取整个特征空间的正交投影。必须先合并重根。常数模为 1/n，三角不等式取等固定相位，混合频率比为有理数。整数矩给出混合频率之和为有理数，代数整数性于是推出 I。正混合频率的最大公因数为 g，sgn(cλ)=(−1)^(λ/g)。单点对角谱不受此整数性约束。Q 单独来自真实图的正电流，完全不需要达峰。"
      ],
      [
        "I + Q 到 B  已经公开的一般界",
        "公开文本 §2–5 在整数格点上取 J₀=⌈3 log n⌉、σ=1/(1+2 log J₀)。热窗给出 nσ[(L+σI)⁻¹]ᵥᵤ ≥ 1/(7e²)，Q 给出 σ²[(L+σI)⁻¹]ᵥᵤ ≤ 4/d³。合并并消去右侧的 n，d≥4 时有 n ≥ d³/[28e²(1+2 log(1+9 log d))]。公开 Lean 声明使用 +itL，与图中 −itL 互为复共轭，模相等。"
      ],
      [
        "I + Q 到 N  不以 B 或 R30 的模型为前提",
        "置 S=d³/n。R31 N 从 S≥2048 开始，图中为衔接 R32 统一取 S≥16384，较小 S 自动有界。用 Q 控制平移后热列的指数平均。对权重 α exp(−αt)，α=2/T，常数到保留指数张成空间的距离为 ∏ⱼ j/(j+α)。距离小于 1/2 迫使大系数整数集合 J 的倒数和足够大。J 只含 1≤j≤2 log n/T。"
      ],
      [
        "N 到 M  哪些覆盖已足够",
        "固定度数阈值。每个超过阈值的顶点均在某个至少占全图固定比例、层数 O(d)、各层宽度介于 W 与 CW 的子图内，且该子图满足 R31 M 式 (1) 的内部能量下界。N §5 即推出 S 有界。子图可重叠，标记不必在内。R31 A 给出的公共区域有到达量条件，且未证明包含所有所需的谱投影极大值点。"
      ]
    ]
  ],
  [
    "从出口到顶点数",
    "E 是必要条件，A 是已证的受限情形，O 仍未得到",
    [
      [
        "X  先定义接地出口，避免把重数当作可见性",
        "取图中所示闭球之间的任意 C。令 D=L[C,C] 保留全图度数，B=−L[C,Cᶜ]。首次离开向量 H(z)=Bᵀ(D+zI)⁻¹eₓ。仅计该向量实际有非零留数且 0<μ≤M 的不同极点 −μ。两个端区无相邻边，外侧出口可以重叠。用同一 z 作两次消元，得 R(z)ᵤᵥ=Hᵤ(z)ᵀR(z)Hᵥ(z)，R(z)=(L+zI)⁻¹，取普通转置。"
      ],
      [
        "E  同一端点、同一批整数、所有区域",
        "固定相容的正交约化空间后，存在一端 x 及 J*⊆J，Σⱼ∈J* 1/j ≥ T log(2)/4。在该端每个合格 C，对每个 j∈J*，均有 Σμ log[(j+2+μ)/max(1/2,∣μ−j∣)] ≥ Tj/8。证明在半径 1/2 的圆上取对数平均，重合极点也只有有限代价。R32 §3 可按式 (7) 删去总影响受控的留数，但须在真实乘积中还原。取零约化、无删除即可读图。"
      ],
      [
        "E 到 A  计数怎样推出条件三次",
        "令 A_K=Σμ(1+μ)/max(K,μ)²。对全部整数 1≤K≤2^(T/8) 均有 A_K≥T/1024。若两端各能选一个 C，对每个 1≤t≤M 可分成至多 A(1+S)^q t^(1−δ) 个内部谱隙严格大于 t 的块，则极小极大原理给出同样的计数上界。A≥1、q≥0、0<δ≤1 固定，允许单点，分块可随 t 变化。二进求和后取最大允许 K，即得矛盾。"
      ],
      [
        "虚线 O 到 G  仍然缺少什么",
        "若每个充分大 S 的峰值图都能在两端各选一个区域、一个允许的整数 K，使各自 A_K<T/1024，就能与 E 的固定一端量词矛盾。图中 E 到 O 的虚线表示要补的反向估计，不能把它读作 E 推出 O。没有任何已证实线进入 G。R1 与 OH 的三次规模构造只给可达的上界。"
      ]
    ]
  ],
  [
    "分层定理的边界",
    "F、D、V 和 C 各保留不同假设，不能相互替换",
    [
      [
        "F   乘积比较用的是哪些量",
        "边不跳层，κᵢ 是第 i 个跨层邻接块的二范数。θ₁<⋯<θᵣ 取前 r 个不同正混合频率。R21 的乘积比较在所有割秩一时成立。R22 A 可允许多个不相邻高秩割，但左右邻割要分别覆盖面向该高秩割的整个层，若无邻割则该端必须为标记单点。R24 C 仅放松一侧即失败，故不能把 R21 的任意秩替代因子一概换回 κᵢ。"
      ],
      [
        "D   计数必须扣掉非实零点",
        "每割将有向关联向量之和除以边数平方根作一列。H 是列在层内零和空间的投影，D 是扣掉列外积之和后在该空间的能量矩阵。a=rank(P低(D)H)。P低 是小于一的谱投影。b=p−c−η−(d−r)。p 为 R22 §9 约分 Ψ 在 [1,∞) 的极点重数，c 为相邻侧限异号及最右尾部强制的实根数，η 为标记预解式约分分子的非实零点重数。R23 否定的是校正后仍普适有界的猜想。"
      ],
      [
        "V   路径的谱隙与图的谱隙要分开",
        "两端单点且边不跳层时 r≤d。R24 B 用低于 1 的正谱空间作两端正交约化分拆。R25 A 引入投影增量和有实数质量的两条链。R26 A 使用任一条链的首正特征值，不能改成任意商图的谱隙。R27 的量词同时包含全部 r≥εd 的分层及条件数有固定上界的允许度量。其阶远超 d³。"
      ],
      [
        "C   R24 A 对真实距离还需群对称",
        "每层 N 胞，每胞 νᵢ 个顶点。胞常数空间对 L 约化，跨相邻层的总度双向逐层恒定，每点连到第 j 层至多 νⱼ 个邻居，包括本层。标记在首尾不同胞，胞常数空间的正交补对标记预解式贡献恒零。上述条件先控制层数。若标签构成有限群且共同左移与胞拉普拉斯对易，才由此结论控制实际绕行距离。"
      ]
    ]
  ],
  [
    "尚待解决的问题与核验范围",
    "三项待解问题依次对应图中 O、M、Y。",
    [
      [
        "01   两端能否各找到低成本出口",
        "首选核查真实图上 R32 式 (2) 的反向控制。两端各有一个合格区域即可，区域和 K 均可分开选。这个目标直接对接同端所有截面的必要条件。累加嵌套主子矩阵谱会重复计算，裸谱计数也可能包含不可见方向。"
      ],
      [
        "02   例外顶点能否支撑 R31 N 要求的倒数和",
        "针对不符合稠密覆盖的频率极大点，利用 N §§6–7 给出的度数区间并集而非重复计数，控制其能承担的 1/j 总量。若总量不足 N 的下界，结合覆盖内估计即可排除 S 无界。R30 中央带体积大，本身不保证这些极大点落在带内。"
      ],
      [
        "03   在 n≤C₀d³ 下，单个峰值能否强制宏观热响应",
        "能否找固定 ε、κ、T₀>0 及相距至少 εd 的任意两点，使 n(exp(−T₀L))ₓᵧ≥κ？R2 的热核上界已足以将这一结论转成三次界，R13 还提供完整距离带的等价检测。R27 的反例体积过大。R28 的次三次例只满足较晚到达条件，且不达峰。"
      ],
      [
        "证据说明   截至 R32",
        "B 的矩阵指数定理及审计行可在本仓库核对。其余 Lean 状态按已有声明与项目审计日志列示，未在本版重新运行内核。R20 的大数界有 56 个切片未完成。R26–30 仅见未编译稿，R31–32 按纸面列示。研究与形式化由 AI 完成，Tualatin Kerman 组织并提交。"
      ]
    ]
  ]
]
KEY='R1–R32    /    研究索引'
titles=['基线与频率限制','共振、密度与条件路径','从隐藏频率到跨区输运','宏观探针与树的算术','树的结构与有限排除','有序割与峰值反例','压缩路径和自适应分层','全图一致性与出口条件']
subs=['先区分一般顶点界、独立的高振幅构造和附条件结论。','路径上的流量、分离矩阵的秩与端点可见谱的维数是不同的量。','子集观察、完整距离带与原标记点对保留的信息依次不同。','R15 只记录选路。树的分支从 R16 起给出精确算术结论。','树上的单个点对与全部有根叶分别达到峰值，假设强度不同。','R23 反例没有峰值的仅指定理 III。R24 C 才处理峰值专属的单侧覆盖问题。','R26 的充分条件保留。R27 否定无体积限制的普遍选层保证。','R30 的矩阶不能当成图距离。R31–32 用真实图上的正电流和完整混合投影。']
W=2016;H=1428
def wrap(t,limit,b=False):
    # Break long Latin words only when necessary. Keep punctuation with its Chinese phrase.
    words=re.findall(r'[A-Za-z0-9_./⁺⁻−\-]+|.',t)
    ll=[];now=''
    for item in words:
        if not now and item.isspace():continue
        if advance(item,b)>limit:
            for c in item:
                if advance(now+c,b)>limit:ll.append(now.rstrip()); now=''
                now+=c
            continue
        if now and advance(now+item,b)>limit:
            if item in '。；，、：？！）】」』⟩.,)]}％≥≤':
                now+=item;continue
            tail=''
            if now[-1] in '（【「『([{': tail=now[-1]; now=now[:-1]
            ll.append(now.rstrip());now=tail
        now+=item
    if now.strip():ll.append(now.rstrip())
    return ll
def para(x,y,width,t,height,size=24,c=body,b=False):
    for s in [size-i*.5 for i in range(16)]:
        out=wrap(t,width/s-1.05,b)
        if ((len(out)-1)*s*1.39+s)<=height and max(advance(u,b)*s for u in out)<=width+0.001:break
    else:raise ValueError((t,out))
    assert s>=18.3,(s,t)
    for i,v in enumerate(out):txt(x,y+round(i*s*1.39),v,s,c,b,width)
    return len(out)
def start(pg,title,subtitle,cat):
    A.clear();add(f'<svg xmlns="http://www.w3.org/2000/svg" width="420mm" height="297.5mm" viewBox="0 0 {W} {H}"><title>{escape(title)}</title>')
    box(0,0,W,H,w);box(0,0,W,15,green)
    txt(65,65,cat,23,green,True)
    txt(1950,64,'组合拉普拉斯矩阵     /     精确峰值传输     /     公开路线图',21,muted,True,800,'end')
    txt(63,132,title,48,ink,True)
    txt(65,182,subtitle,25,body,False,1889)
    line([(65,1342),(1950,1342)],'#C8D7E1',2,False,False)
    txt(65,1391,'截至 R32    ·    B 的 Lean 定理可在本仓库核对。其余 Lean 标记仅据项目审计记录，本版未重新运行内核。',21,muted,False,1650)
    txt(1950,1392,f'{pg:02d}   /   12',23,ink,True,160,'end')
def section(o,k):
    pg=k+1
    start(pg,f'R{4*k+1} – R{4*k+4}     {titles[k]}',subs[k],KEY)
    XX=[65,281,881,1465,1951]
    box(65,222,1886,61,ink,7)
    for x,t in zip(XX,['轮次与节点','对象与结论','论证依赖与量词','证据范围与定理编号']):txt(x+15,263,t,23,w,True)
    for idx,row in enumerate(R[k*4:k*4+4]):
        j,badge,topic,res,dep,val,scope,loc,sec=row
        y=283+idx*259
        if idx%2:box(65,y,1886,259,bg)
        line([(65,y+258),(1951,y+258)],'#CFDBE3',1.6,False,False)
        txt(81,y+58,'R'+j,39,blue,True)
        para(81,y+106,180,badge,110,23,muted,True)
        txt(296,y+48,topic,26,ink,True,568)
        para(296,y+93,560,res,172,24)
        para(896,y+46,552,dep,224,24)
        col=green if '公开可查' in val else (gold if '部分' in val else purple)
        txt(1481,y+43,val,22.5,col,True,448)
        para(1481,y+83,450,scope,89,21.8)
        txt(1481,y+184,sec,19,blue,True,445)
        txt(1481,y+221,loc,19.5,muted,False,445)
    for x in XX[1:-1]:line([(x,285),(x,1318)],'#D8E2E9',1.5,False,False)
def detail(pg,info):
    title,sub,items=info
    start(pg,title,sub,'R1–R32    /    图与索引对照说明')
    for i,(t,a) in enumerate(items):
        y=224+i*272
        c=[blue,green,purple,gold][i]
        box(65,y,1886,250,bg,13);box(65,y+14,8,222,c,3)
        txt(104,y+56,t,30,c,True,1810)
        para(104,y+111,1810,a,156,26)
def main():
    d=fitz.open()
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp)
        stem=[]
        for i in range(12):
            if i<8:section(None,i)
            else:detail(i+1,N[i-8])
            add('</svg>')
            svg=tmp/f'p{i:02}.svg';svg.write_text('\n'.join(A))
            stem.append(svg)
        subprocess.run(['inkscape','--export-type=pdf']+[str(p) for p in stem],check=True)
        for svg in stem:
            pdf=svg.with_suffix('.pdf');n=correct(pdf,svg)
            print('Checked',svg.stem,n,'characters')
            with fitz.open(pdf) as page:
                d.insert_pdf(page)
    d.set_toc([[1,f'R{i*4+1}–R{i*4+4}  '+t,i+1] for i,t in enumerate(titles)]+[[1,k[0],i+9]for i,k in enumerate(N)])
    d.set_metadata({'title':'精确峰值传输 · R1–R32 证明与证据索引','subject':'组合拉普拉斯矩阵与精确峰值传输'})
    d.save(P/'Index-R1-R32.pdf',deflate=True,garbage=4)
    d.close()
main()

# Preserve all page geometry and glyphs while pruning unused CFF subroutines.
import io
from fontTools import cffLib, ttLib, subset
def finalize(name,title):
    path=P/(name+'-R1-R32.pdf')
    with fitz.open(path) as doc:
        view=[pg.get_pixmap().digest for pg in doc]
        txts=[pg.get_text() for pg in doc]
        for k in range(1,doc.xref_length()):
            if doc.xref_get_key(k,'Subtype')[1]!='/CIDFontType0C': continue
            cff=cffLib.CFFFontSet()
            ot=ttLib.TTFont(recalcBBoxes=False)
            cff.decompile(io.BytesIO(doc.xref_stream(k)),ot)
            cff.remove_unused_subroutines()
            out=io.BytesIO()
            cff.compile(out,ot)
            doc.update_stream(k,out.getvalue())
        doc.del_xml_metadata()
        doc.set_metadata({})
        doc.set_metadata({'title':title+' | R1–R32','author':'AI research and formalization. Organized and submitted by Tualatin Kerman.'})
        data=doc.tobytes(deflate=True,garbage=4)
    with fitz.open(stream=data,filetype='pdf') as check:
        assert [pg.get_pixmap().digest for pg in check]==view
        assert [pg.get_text() for pg in check]==txts
    path.write_bytes(data)
    print(path.name,len(data),'bytes, page pixels and text verified')
finalize('Route','精确峰值传输的距离代价')
finalize('Index','证明路线与逐轮索引')
# Render the preview from the same public PDF.
rgb=subprocess.check_output(['pdftoppm','-singlefile','-scale-to','3960',str(P/'Route-R1-R32.pdf')])
subprocess.run(['convert','ppm:-','+dither','-colors','192','-strip','PNG8:'+str(P/'Route-R1-R32.png')],input=rgb,check=True)

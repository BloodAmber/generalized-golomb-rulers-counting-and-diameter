#let ink = rgb("#162e45")
#let accent = rgb("#006c6c")
#let muted = rgb("#475e72")
#let sans = ("Libertinus Sans", "Microsoft YaHei", "Noto Sans SC")
#let title = if zh [广义 Golomb 标尺] else [Counting rulers with distance-dependent multiplicities]
#let label = if zh [计数、局部分布与最小直径] else [Counting · Local statistics · Diameter]
#set document(title: if zh {"广义 Golomb 标尺的计数、局部分布与最小直径"} else {"Counting rulers with distance-dependent multiplicities"})
#set page(paper: "a4", margin: (x: 22mm, top: 23mm, bottom: 22mm),
  header: context if counter(page).get().first() > 1 [
    #set text(font: sans, size: 9pt, fill: muted)
    #label #h(1fr) #if zh [研究导读] else [RESEARCH DRAFT]
    #v(3pt)
    #line(length: 100%, stroke: 0.5pt + rgb("#b6cacc"))
  ],
  footer: context if counter(page).get().first() > 1 [
    #set text(font: sans, size: 9pt, fill: muted)
    #if zh [文稿校验码] else [Source digest] #revision #h(1fr) #counter(page).display("1 / 1", both: true)
  ])
#set text(font: ("Libertinus Serif", "Microsoft YaHei", "Noto Serif SC"), size: if zh {10.4pt} else {11pt}, fill: ink, lang: if zh {"zh"} else {"en"})
#set par(leading: if zh {0.75em} else {0.64em}, justify: not zh)
#show link: set text(fill: accent)
#show heading: set text(font: sans, fill: ink)
#show heading.where(level: 1): set text(size: 20pt)
#show heading.where(level: 2): set text(size: 14pt, fill: accent)
#show heading.where(level: 3): set text(size: 12pt)
#show raw: set text(size: 8.6pt)
#show raw.where(block: true): it => block(fill: rgb("#eef4f5"), inset: 8pt, width: 100%, it)
#show table: set text(size: 9pt)
#set table(stroke: 0.35pt + rgb("#bbcdcf"), inset: 5pt, fill: (_, y) => if y == 0 {rgb("#e5f1f1")})
#show math.equation.where(block: true): set text(size: 10pt)
#let chapter(n, group) = block(sticky: true, below: 4pt)[
  #text(font: sans, fill: accent, weight: "bold", size: 10pt)[#n  /  #group]
]
#v(13mm)
#text(font: sans, size: 12pt, fill: accent, weight: "bold")[#if zh [中文研究导读] else [RESEARCH COLLECTION]]
#v(9mm)
#line(length: 21mm, stroke: 2pt + accent)
#v(7mm)
#block(width: 96%)[
  #set par(justify: false, leading: 0.55em)
  #text(size: 32pt, weight: "bold")[#title]
]
#v(6mm)
#text(font: sans, size: 16pt, fill: accent)[#label]
#v(1fr)
#if zh [
  本册介绍两种标尺计数、典型间距和幂律容量下的直径估计，并用四点标尺演示精确递推。完整证明见英文论文集与 Lean 4 源码。
] else [
  This collection studies finite sets of integer marks subject to bounds on the number of pairs at each distance. It includes exact recurrences, asymptotic counts, window laws and diameter estimates for power-law capacities.
]
#v(10mm)
#line(length: 100%, stroke: 0.6pt + muted)
#text(font: sans, size: 10pt, fill: muted)[
  #if zh [2026 年 12 月 20 日 · AI 生成的研究草稿，未经同行评审] else [20 December 2026 · AI-generated research draft · Not peer reviewed]
  #linebreak()
  #link("https://github.com/BloodAmber/generalized-golomb-rulers-counting-and-diameter")[GitHub / BloodAmber] #h(1fr) #revision
]
#pagebreak()
#outline(title: if zh [目录] else [Contents], depth: if zh {2} else {1}, indent: 12pt)

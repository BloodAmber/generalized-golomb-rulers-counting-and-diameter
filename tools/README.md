# Build and verification tools

Run commands from the repository root. The nine numerical checks use only the Python standard library and test finite examples.

| Command | Scope |
| --- | --- |
| `python -B tools/check_transfer.py` | Interval and optimal ruler counts, second differences, reflection classes and fixed points at spans 1 through 13, and the two-ended recurrence for every horizon from zero through the span at spans 0 through 20 |
| `python -B tools/check_tours.py` | Euler tours and square pairings |
| `python -B tools/check_tree.py` | Averaged tree formula |
| `python -B tools/check_complements.py` | Joint directed complement counts |
| `python -B tools/check_bands.py` | Simultaneous distance decomposition and separation at every stage cut in four inventories |
| `python -B tools/check_frontier.py` | Unconditional joint distance histograms, including overlapping triples and forgetting old slot endpoints |
| `python -B tools/check_orientation.py` | Rooted words, overlapping triples, disconnected tables and a rank-four example |
| `python -B tools/check_stages.py` | Bidirectional independence, two-product formula, center pairs and threshold-distance counts |
| `python -B tools/check_scaling.py` | Nested neighborhoods and scaled weights |

## Rebuild the PDFs

Run from the repository root with Python 3.10+, Pandoc 3.9.0.2 and the
[Typst Python binding](https://pypi.org/project/typst/0.15.2/) 0.15.2.
The original build used Windows, the bundled Libertinus fonts and Microsoft YaHei for Chinese.
The layout also lists Noto Sans SC and Noto Serif SC as alternatives.

```sh
python -m pip install typst==0.15.2
python tools/build_pdf.py
python tools/build_pdf.py --check
```

The first build command regenerates both files. The second builds in memory
and compares the bytes without modifying the PDFs. Different fonts or tool
versions can change the output. Run the check in the same environment as the build.

| Output | Sources in reading order |
| --- | --- |
| [English collection](../pdf/rulers.pdf) | English papers in [counting](../paper/counting), [statistics](../paper/statistics) and [diameter](../paper/diameter) |
| [Chinese guide](../pdf/guide-zh.pdf) | [Overview](../README.zh-CN.md) and [worked examples](../paper/counting/exact-transfer.zh-CN.md) |

The chapter lists live in [build_pdf.py](build_pdf.py). A missing or unlisted paper
fails the build. [layout.typ](layout.typ) sets the cover, contents, fonts and page numbers.
Each footer displays the first 12 hexadecimal digits of a SHA-256 digest of the
ordered source paths and UTF-8 Markdown contents with normalized line endings.

PDF links to notes and Lean files follow the default branch on GitHub.
For a permanent citation, use a specific revision from [CITATION.bib](../CITATION.bib).
The Lean proof guides and source files are linked separately in the [verification guide](../lean/README.md).

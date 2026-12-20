# Manuscripts

[English](Ye_Tao_Erdos307_EN.pdf) · [中文](Ye_Tao_Erdos307_ZH.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25437792)

These are two language versions of a single preprint by Zi Ye and Weiqi Tao. Corresponding statements and citations share the same identifiers. The reading guide gives page numbers for each language. The bibliography and TikZ figures are embedded in each standalone TeX source.

To reproduce the PDFs from this directory with Tectonic 0.17.0, put the output in a separate directory.

```sh
mkdir -p build
tectonic --outdir build Ye_Tao_Erdos307_EN.tex
tectonic --outdir build Ye_Tao_Erdos307_ZH.tex
```

Tectonic downloads its bundle on first use. Both versions use STIX Two Text, STIX Two Math and Latin Modern Mono. The Chinese version also uses ctex with Fandol. Package and font revisions can affect line breaks. The [build comparison](../checks/render-test.txt) used the same Tectonic bundle for both passes. PDF metadata can vary even if every page looks identical.

© 2026 Zi Ye and Weiqi Tao. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

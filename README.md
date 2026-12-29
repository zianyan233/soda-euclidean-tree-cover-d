# Exactly d trees for constant stretch in Euclidean d-space

[Zenodo DOI](https://doi.org/10.5281/zenodo.25736617)

**Independent preprint · 29 December 2026** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

[Bikeev–Kupavskii–Turevskii, SODA 2026, §5](https://arxiv.org/pdf/2508.16875#page=10). A paper proof of the exact minimum d for ordinary constant-stretch covers of finite Euclidean sets. Lean checks selected scan and four-point lemmas, not the end-to-end theorem.

[SODA 2026 原题，作者版 §5](https://arxiv.org/pdf/2508.16875#page=10)。纸面证明普通常数伸长覆盖恰需 d 棵树。Lean 核验部分扫描和四点引理，不是主定理的整体形式化。

## Verification

Lean 4.36.0 with local Mathlib, one file, 11 standard-axiom reports. Checks scan accounting and descent, quiet windows under stated observations, two scalar margins, and four-point gate inequalities. The construction, scale selection, topology, limiting argument and terminal reduction are on paper. Independent finite grid regression and cached TeX compilation passed.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [SODA 2026 · Bikeev–Kupavskii–Turevskii, pp. 3459–3471](https://doi.org/10.1137/1.9781611978971.125)
- [Author version, unnumbered question following Theorem 1, p. 2](https://arxiv.org/pdf/2508.16875#page=2)
- [Author version, §5, p. 10](https://arxiv.org/pdf/2508.16875#page=10)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.

# Matúš’s rationality conjecture for discrete conditional independence is false

*Forced probability fields and undecidability of implication*

Seth Douglas and Nidhal Mghirbi. Preprint, version 1.1.0, 23 December 2026. [Archive DOI](https://doi.org/10.5281/zenodo.25583626) (all versions); version 1.1.0: [10.5281/zenodo.25588331](https://doi.org/10.5281/zenodo.25588331). The archive holds exactly the files in `paper/`.

Changes in version 1.1.0: version 1.0.0 said that Sturmfels’s Bonus Problem for strictly positive tables of fixed shape remains open. A. Henriksson ([10.5281/zenodo.24586961](https://doi.org/10.5281/zenodo.24586961)) had already answered it on 27 November 2026; we credit him and cite our companion paper on larger alphabets ([10.5281/zenodo.25584745](https://doi.org/10.5281/zenodo.25584745)). The theorems and programs are unchanged.

## Abstract

Can every false rule of conditional independence be refuted by a finite distribution with rational probabilities? Matúš’s conjecture allows zero probabilities, and we show that it is false. A rule with one marginal conclusion fails on 52 five-state variables. In every finite counterexample to this rule, however large the alphabets, the joint probabilities generate a field containing the square root of five. The resulting independence structure has no strictly positive model. Henriksson (doi:10.5281/zenodo.24586961) answered Sturmfels’s Bonus Problem negatively for fixed state counts. Our companion paper (doi:10.5281/zenodo.25584745) gives strictly positive examples with no rational realization for any choice of finite alphabets. We force and attain the maximal real subfield of the cyclotomic field of each prime conductor at least five. The proof recovers addition from independence. Encoding composition of linear maps gives undecidability of implication for strictly positive finite laws, even rational laws arbitrarily close to uniform in relative error per cell. The same rules work for nonsingular Gaussian blocks of unbounded dimension with covariance arbitrarily close to identity in operator norm. One family proves that valid rules cannot be computably enumerated over any positive multiplicatively cancellative commutative semiring. The same holds on finite databases for unary independence atoms and functional dependencies with at most two determining columns per dependency.

## Archive contents

- `paper/` contains the manuscript PDF (`main.pdf`), the LaTeX sources (`main.tex` and the section files it includes), the plain-text abstract (`abstract.txt`) and the arXiv build file (`00README.json`).
- `paper/anc/` contains the finite replay programs (Python). Appendix A of the paper and `paper/anc/README.md` list what each checks and the expected results.
- The root contains citation metadata, licensing information and `SHA256SUMS`, the SHA-256 digest of every distributed file except the checksum list itself. Verify it from the root with `sha256sum -c SHA256SUMS`.

## Build and checks

Run pdfLaTeX four times on `paper/main.tex` (the figures use TikZ; the bibliography is in the source):

```sh
cd paper
pdflatex -interaction=nonstopmode -halt-on-error main.tex   # four times
```

Checks, from `paper/` (as `paper/anc/README.md` lists):

```sh
python -I -B anc/fields.py   # and the other commands in paper/anc/README.md
```

## Note on AI assistance

The language models Claude Opus 5.5 and GPT-6.3 Astra assisted with this work; the authors take responsibility for every claim (see "How this work was done" in the paper).

## Citation and license

Douglas, Seth, and Nidhal Mghirbi (2026). *Matúš’s rationality conjecture for discrete conditional independence is false*. Version 1.1.0. Zenodo. https://doi.org/10.5281/zenodo.25588331. [Citation metadata](CITATION.cff)

Paper and documentation are licensed under CC BY 4.0; the replay programs under MIT. [Licensing details](RIGHTS.md)

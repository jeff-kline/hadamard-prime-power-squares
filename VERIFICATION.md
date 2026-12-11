# Reproducing the paper

From the repository root run `make verify PYTHON=/path/to/python3`. It needs make, Python 3 and NumPy, and Pillow for the figure images; no downloads or searches are needed. It runs on one core in about 15 seconds and compares its complete output with the [expected transcript](evidence/expected.txt), then regenerates the two figure images and compares their pixels with `paper/H36.png` and `paper/H392.png` (PNG bytes depend on the zlib version).

The [verifier](evidence/verify.py) implements Theorem 7 of the paper with Sylvester's Hadamard matrix and the sign function $\sigma$ given there.

- `identities S` works in exact integer arithmetic in $\mathbb Z[\zeta]$, $\zeta^{2^{S-1}}=-1$. It checks that the coordinate map $\Phi$ is an isometry (Lemma 3), the identities $\langle\tau_0,a_0\rangle=0$, $\gamma(\mathrm N(\tau_0)+\mathrm N(a_0))=8/N$, $\gamma\,\mathrm N(\Sigma)\mathrm N(a_0)=8/N$ and $\Sigma=\sum_cY_c$, the orthogonality of $V$, and that every value $\Phi(uv(\tau_0\pm a_0))$ ($u\in\Gamma$, $v\in V$) and $\Phi(\Sigma va_0)$ has all coordinates $\pm1$. `make verify` runs it for $2\le s\le7$.
- `full S p` builds the matrix of order $2^Sp^2$ and checks $H^{\mathsf T}H=2^Sp^2I$ exactly (integers in float64 below $2^{53}$). `make verify` runs orders 36, 392, 484, 1444 and 4232.
- `spectral S p [e]` checks that for every character of $(\mathbb F_{q^2},+)$ the $2^S\times2^S$ Gram matrix of the transformed blocks equals $2^Sq^2I$ to within $10^{-6}$ (floating-point FFT). `make verify` runs orders 35344 ($s=4$) and 30752 ($s=5$).
- `control S p` negates $\sigma$ on one class of lines; $H^{\mathsf T}H$ must then fail. `make verify` runs it at order 392.

`make verify-full` (about two minutes on one core) adds the identities for $s=8$, the spectral check at the prime power $q=343$ (order 941192), and exact integer block correlations at the zero shift and fixed nonzero shifts at orders 2334784 ($s=6$, $q=191$) and 2064512 ($s=7$, $q=127$). It compares its output with the [full transcript](evidence/expected-full.txt).

Run `make paper` to rebuild [the PDF](paper/main.pdf) with pdfLaTeX (packages geometry, amsmath, amssymb, amsthm, booktabs, graphicx, hyperref), using two passes and a fixed timestamp.

**Lean.** The directory `lean/` builds with `lake build PPSq` (Lean v4.36.0, Mathlib v4.36.0, revision `fc4f59e`); `make lean` runs the build and `lake env lean PPSqAudit.lean`, which prints the axioms of each principal theorem. The workflow `.github/workflows/lean.yml` runs the same steps on GitHub and fails on any `sorry`, `admit`, `native_decide` or `axiom` declaration, or on any axiom other than `propext`, `Classical.choice` and `Quot.sound`. The expected report is in `evidence/lean.txt`. On commit `581ae97`, the last commit that changes `lean/`, [run 48715020062](https://github.com/jeff-kline/hadamard-prime-power-squares/actions/runs/48715020062) built it, printed this report and found no placeholders. Run 48707962279 of the private development repository (commit `4842518`), whose Lean files differ from `lean/` only in file-header comments and the package version, printed the same report. [Lean README](lean/README.md) · [Statement review](audit/lean-fidelity.md)

The release manifest gives SHA-256 digests of the tracked files. Run `shasum -a 256 -c MANIFEST.sha256` in an extracted candidate to verify them. [Manifest](MANIFEST.sha256)

## Candidate replay

The December 10 release audit used GNU Make 3.81, Python 3.9.6 with NumPy 2.0.2 and Pillow 11.3.0, and pdfTeX 1.40.22 (TeX Live 2021). A clean copy reproduced `make verify` in 10.6 s and `make verify-full` in 93 s on one core, and two builds of the PDF were byte-identical. [Audit ledger](audit/LEDGER.md)

The tagged reading copy (v0.1.0) has SHA-256 `7e1a51bb91892b247801314af20f6d6238a9e6c94ba41c4e2b8c56947f9d197b`. On the default branch the title line also carries the version DOI, so the living `paper/main.pdf` has SHA-256 `6720d1889abad96b84dd8ffe48c6217e7aedd75b595a7d8fc99859441db63f9c`.

Version 0.2.0 candidate: source SHA-256 `d4cf0eb834a27ff7e9a10a627c745fdbe8565c6240d607599053a5e01960c5f2`, PDF SHA-256 `52e0d211b09f002d964af074d5fa9bf4cfddd54edd8041c43d8206cf47177e1e`. Two consecutive builds gave the same PDF. It adds Section 6 on the Lean formalization, a clause in the abstract, two references, a sentence on the role of AI and the new version line; no theorem or proof changed. The PDF has 9 pages, and every embedded font is Type 1.

On the default branch the title line also carries the version 0.2.0 DOI: source SHA-256 `5b56b23b3cad9e6b16d794d6d2073b0aa2b139d23f14d1fa5e1cfc2b3921ff15`, PDF SHA-256 `8f6853bb40adf5bc82c826745a401b5df7ad09459978ab99040e6ed5cc611fa6`. The tagged reading copy (v0.2.0) is the candidate PDF above.

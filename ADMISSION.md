# Admission record

**Current verdict: ADMITTED.** Version 0.2.0, 10 December 2026 (Chicago). Jeffery Kline. Prepared under the [public research standard](https://jeff-kline.github.io/posts/research-program/index.html). Admission is a release decision, not peer review or a certificate of correctness. Independent expert review is pending.

## Version 0.2.0

Version 0.2.0 adds a Lean 4 formalization of Theorem 1, Theorem 7, Lemmas 3–5 and Proposition 6 (`lean/`, Section 6 of the paper). No theorem or proof of version 0.1.0 changed.

| Gate | State | Evidence |
| --- | --- | --- |
| P1, prior work | PASS for the searched scope | Version 0.2.0 makes no new priority claim. A short rescan on 10 December 2026 (GitHub repositories and code with controls, Kolpakov's repository, the Hexagon feed, the newest arXiv math.CO Hadamard items) found nothing new. [Search log](audit/P1-SEARCH-LOG.md) |
| A1, claim consistency | PASS | The author approved the new abstract clause, Section 6 and the README text on 10 December 2026. A cold claims review compared every statement about the formalization with the Lean sources; it found that the first sketch of the Lean proof of Proposition 6 described a different route and that "admissible sign function" was undefined. Both were fixed, and the author approved the revised text. Two cold Codex reviews checked the formal statements against the paper. [Lean statement review](audit/lean-fidelity.md) · [Audit ledger](audit/LEDGER.md) |
| R1, reproducibility and stewardship | PASS | The public workflow built `lean/` and printed the axiom report on commit `581ae97` ([run 48715020062](https://github.com/jeff-kline/hadamard-prime-power-squares/actions/runs/48715020062)). In a clean extraction of the candidate, `make verify` matched its transcript and figure pixels, two `make paper` builds gave the pinned PDF, and every manifest hash matched. The Zenodo ZIP matches the GitHub tag zipball byte for byte. [Verification](VERIFICATION.md) |

Obstacle and reach: unchanged from version 0.1.0 (below); the formalization does not change the mechanism.

GitHub published v0.2.0 on 10 December 2026 (Chicago). The tag points to commit `94bf62b6a6bbc9bccdca00cab21b20943a281ea1`. Zenodo lists 11 December 2026 (UTC) as the publication date. [GitHub release](https://github.com/jeff-kline/hadamard-prime-power-squares/releases/tag/v0.2.0) · [Version DOI](https://doi.org/10.5281/zenodo.25078834) · [Concept DOI](https://doi.org/10.5281/zenodo.25053527)

The GitHub zipball, downloaded twice, and the Zenodo file are 556134 bytes each. Their common SHA-256 is `9e2c88df1dfb941d9acc9b3af79dfc63b5cb1ddbed3baf54452163f39e1614b4`. Zenodo's MD5 is `47e4303ca76a3a9f702bb7ea97e1d31f`. `git archive v0.2.0` (zip, twice) gives SHA-256 `671d426ca1cb0f90880bc7faa8791cf18f9d36be30656cc2d3a6cd2af108edd8`. The default branch carries the postpublication DOI and admission record.

The site entry on [jeff-kline.github.io](https://jeff-kline.github.io/#project-hadamard-prime-power-squares) links the version 0.2.0 DOI and says that the construction and its proof are formalized in Lean (site commit `0451137`).

The author approved the prose, the candidate push, the tag and release, and the site entry and admission records on 10 December 2026.

Hexagon deposit: [hexagon:2612.01251v1](https://hexagonmath.org/abs/2612.01251), 11 December 2026, CC BY 4.0. Hexagon compiled it from the uploaded source, `main.tex` (byte-identical to `paper/main.tex`) and the two figure images; its text is identical to the admitted PDF apart from Hexagon's identifier stamp.

## Version 0.1.0

**Verdict: ADMITTED.** Version 0.1.0, 10 December 2026 (Chicago). Jeffery Kline. Prepared under the [public research standard](https://jeff-kline.github.io/posts/research-program/index.html). Admission is a release decision, not peer review or a certificate of correctness. Independent expert review is pending.

| Gate | State | Evidence |
| --- | --- | --- |
| P1, prior work | PASS for the searched scope | A pre-public rescan on 10 December 2026 of GitHub code and repositories, Hexagon, aiXiv, the arXiv math.CO listing for 4–10 December and the works citing Leung, Ma and Schmidt found no statement of Theorem 1 for $s\ge3$ or of Proposition 6. A cross-model review then showed that Xia, Xia and Seberry (2003) give order $4q^2$ for $q=7^r$ and $23^r$; the paper, README and abstract credit them. The arXiv API, the Xia–Liu papers and the 2021 Xia–Xia–Seberry full text were not accessible. [Prior work](audit/PRIOR-ART.md) |
| A1, claim consistency | PASS | The author approved the title, abstract and README introduction on 10 December 2026, and later the same day the credit to the difference families of Leung, Ma and Schmidt and the sentence on Xia, Xia and Seberry. A proof review, a claims and citations review and a reproduction review (process-separated AI agents) checked the candidate; their findings were fixed. A cross-model review (Codex) corrected the density statement to an upper density. [Audit ledger](audit/LEDGER.md) |
| R1, reproducibility and stewardship | PASS | `make verify` matched its transcript and regenerated the figure pixels in a clean extraction of the tagged commit, and the eight-page PDF rebuilt identically. The Zenodo ZIP matches the GitHub tag zipball byte for byte. [Verification](VERIFICATION.md) · [Corrections](CORRECTIONS.md) |

**Obstacle.** Leung, Ma and Schmidt (2006) remark that the cyclotomic approach seems to get harder as $s$ grows and that, to their knowledge, order $4q^2$ had no general construction for $q\equiv7\pmod 8$; Xia, Zuo, Xia and Seberry (2023) record the same exception. Theorem 1 gives one construction for every $s$.

**Reach.** Corollary 2 lowers Kolpakov's bound on $\tau(q^2b)$ from exponent $2^s-2$ to $\max(2,s)$, and the share of primes $p$ with $\sup_j\tau(p^{2j})>L$ from $O(1/L)$ to an upper density of at most $2^{-L}$.

GitHub published v0.1.0 on 10 December 2026 at 13:34 UTC (07:34 Chicago). The tag points to commit `ae493fd489ad33c3d71b61f0a7cdc3b29de5abce`. Zenodo lists 10 December 2026 as the publication date. [GitHub release](https://github.com/jeff-kline/hadamard-prime-power-squares/releases/tag/v0.1.0) · [Version DOI](https://doi.org/10.5281/zenodo.25053528) · [Concept DOI](https://doi.org/10.5281/zenodo.25053527)

The GitHub zipball, downloaded twice, and the Zenodo file are 459663 bytes each. Their common SHA-256 is `775b4eab3a7e5ad2f04fa0a2a97a4342bae4084422ca50dbe478cbf046314cf0`. Zenodo's MD5 is `a8e8a20bedf53a6043c237256e0ea1ff`. The default branch carries the postpublication DOI and admission record.

The site entry on [jeff-kline.github.io](https://jeff-kline.github.io/#project-hadamard-prime-power-squares) went live on 10 December 2026 (site commit `f6df57b`).

The author approved the release notes, the tag and release, the site entry and the admission records on 10 December 2026.

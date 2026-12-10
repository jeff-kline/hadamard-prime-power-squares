# Release record

Current verdict: NOT YET ADMITTED

December 10, 2026. This is the local candidate for version 0.1.0 of *Hadamard matrices of order $2^sq^2$ for prime powers $q\equiv3\pmod 4$*. Jeffery Kline's [public research standard](https://jeff-kline.github.io/posts/research-program/index.html) governs the release decision. Independent human expert review remains outstanding.

| Gate | Result | Evidence |
| --- | --- | --- |
| P1 · Prior work and attribution | PASS for the searched sources | The pre-publication rescan of 2026-12-10 (GitHub code and repositories, Hexagon, aiXiv, the arXiv math.CO listing, works citing Leung, Ma and Schmidt) found no statement of Theorem 1 for $s\ge3$. The arXiv API, the Xia–Liu papers and the 2021 Xia–Xia–Seberry full text were not accessible. [Prior work](audit/PRIOR-ART.md) |
| A1 · Claims and verification | PASS | A separate proof review checked Sections 2–4 and found no gap; a claims review checked every surface and source sentence; findings were applied. [Audit ledger](audit/LEDGER.md) |
| R1 · Reproduction and archive | PARTIAL | A clean copy reproduced both verification targets and the PDF. Public tag, archive byte comparison and DOI remain pending. [Verification](VERIFICATION.md) |

The intended repository is `jeff-kline/hadamard-prime-power-squares`. The planned archive route uses Zenodo's GitHub integration. The author controls repository visibility, public push, tag, release and any result-site update, and enables the integration in Zenodo. Admission requires a public archive with verified version metadata and file identity.

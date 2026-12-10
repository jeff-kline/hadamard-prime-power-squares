# Prior-work comparison (version 0.1.0 candidate)

Searches dated 2026-12-10. The delegated search log is [P1-SEARCH-LOG.md](P1-SEARCH-LOG.md); the root agent's GitHub code searches, run after it, are recorded below.
Novelty is qualified by this search; it is not a claim about the whole literature.

## Closest results

| Source | What it gives | Relation to Theorem 1 |
|---|---|---|
| Xia and Liu, JCTA 58 (1991); JSPI 51 (1996), as stated by Leung, Ma and Schmidt (2006, introduction) | Hadamard matrices of order $4q^2$ for prime powers $q\equiv1\pmod 4$ and $q\equiv3\pmod 8$ | Same order at $s=2$; used in Corollary 2 for $q\equiv1\pmod 4$. The Xia–Liu papers themselves were not read. |
| Leung, Ma and Schmidt, JCTA 113 (2006) 822–838 (read) | Lemma 4 / Corollary 5: difference families of $2^s$ blocks in $(\mathbb F_{q^2},+)$ for every $q\equiv3\pmod 4$; regular $4q^2$ for primes $q\equiv7\pmod{16}$ under a Jacobi-sum condition; remark that no general $4q^2$ construction for $q\equiv7\pmod 8$ was known | Same building blocks (lines and half-lines); different assembly. LMS do not turn $2^s\ge8$ blocks into real Hadamard matrices of order $2^sq^2$. |
| Kolpakov, butson_towers `theory/proofs/cyclotomic_prime_square_multipliers.md` (read; one commit, 2026-12-06 UTC; repository HEAD 1ce1912 on 2026-12-10) | $\tau(q^2b)\le\max\{2^s-2,\,s+\tau(b)\}$; density of primes with $T(p)>L$ is $O(1/L)$ | Theorem 1 lowers $2^s-2$ to $s$; density becomes $O(2^{-L})$. |
| Xia, Xia and Seberry, AJC 27 (2003) 263–275 (read) | Regular Hadamard $4k^2$ for listed products, including $k=7^r$ and $k=23^r$ for every $r\ge1$ (Propositions 8 and 11 and the remark after Proposition 8); for odd $r$ these $q$ are $\equiv7\pmod{16}$ | Two infinite subfamilies at $s=3$, where order $4q^2$ beats our $8q^2$; not the whole class. Corrected 2026-12-10: the first version of this row said "only $q=7,23$", taken from the abstract; a cross-model review (Codex) pointed to the powers, and the root agent confirmed them in the PDF. Cited in the paper and README. |
| Xia, Xia and Seberry, Bull. Iranian Math. Soc. 47 (2021) 601–625, doi:10.1007/s41980-020-00402-9 (online 2020) | Partitions of $GF(q)$ for every $q\equiv7\pmod{16}$; SDS/Hadamard results under polynomial conditions on $(a,b,c,d)$ | Full text NOT read (paywalled); snippet only. We found no claim of $4q^2$ for every $q\equiv7\pmod{16}$. |
| Xia, Zuo, Xia and Seberry, AJC 85 (2023) 220–227 (read) | $4$-$\{q^2;q(q-1)/2;q(q-2)\}$ SDS known for $q\equiv1,3\pmod 4$ "except for $q\equiv7\pmod 8$" | Confirms $q\equiv7\pmod 8$ is the open case in 2023. |
| Egan, Kotsireas, London and Ó Catháin, arXiv:2610.27175v2 (read) | Problem 13 (bounded exponent) open; Table 4 has no uniform $2^sq^2$ family | Theorem 1 is not a bounded exponent. |
| Kolpakov, Hexagon 2612.01002 (read) | Butson Hadamard matrices BH$(8q,p)$ via operator identities | Suggested the operator-identity approach; no real $2^sq^2$ statement. |

## GitHub code search (root agent, 2026-12-10, `gh api search/code`)

The delegated log records a failed positive control for `gh search code`. The API route used here did return hits (positive control: `butson_towers` found two files), but code search does not index every repository, so zero hits are weak evidence.

- `butson_towers`: 2 hits, both `ajt60gaibb/OpenProblemsInNLA` FR-08 (Hadamard conjecture entry, last checked 2026-11-29). Read: lists Kolpakov's 34 orders and the order-4792 construction; nothing on $2^sq^2$.
- `Leung Ma Schmidt hadamard`: 802 hits; first 15 screened. One relevant: `elder-plinius/V3R1T4S` record table for regular order $8836=4\cdot47^2$, listed as open on 2026-10-30. Theorem 1 gives order $16\cdot47^2$, not regular, so it does not touch that entry.
- `hadamard "q^2" "v_2(q+1)"`: 0 hits.
- `hadamard "8q^2"`, `hadamard "2^s q^2"`, `Kolpakov hadamard prime square`, `hadamard "half-lines" quaternion`: NOT PERFORMED in the first pass (API rate limit); rerun in the pre-publication rescan below.

## Pre-publication rescan (root agent, 2026-12-10, before public visibility)

GitHub code search (`gh api search/code`, first 15 hits screened by path, relevant files read):

- `hadamard "8q^2"`: 54 hits. One relevant: `arhancanli/quantavane-hadamard-family`, `paper/c1_note.tex`, Hadamard matrices of order $4(4q^2+3)$ for prime powers $q\equiv3\pmod 8$. Different orders; it cites Xia–Liu, Leung–Ma–Schmidt and Leung–Momihara–Xiang as the nearest families, consistent with our record.
- `hadamard "2^s q^2"`: 0 hits.
- `Kolpakov hadamard prime square`: 28 hits, all bibliography dumps, arXiv metadata or news digests; `icyklop/ai-math-catalogue` README read: no entry on $2^sq^2$.
- `hadamard "half-lines" quaternion`: 17 hits, none on Hadamard constructions.
- `Leung Ma Schmidt hadamard "7 mod 8"`: 2 hits (a search script for order 668, a review log); neither constructs $2^sq^2$.
- `hadamard "v_2(q+1)"`: 0 hits.

GitHub repository search (`gh search repos`, sorted by update): `hadamard prime power square`, `hadamard 4q^2`, `butson hadamard quaternion`, `hadamard matrices order`. The only hit was this repository.

Hexagon: the all-submissions RSS feed covered only 2026-12-10 06:15–13:15 UTC (50 items, none relevant). The site search for "hadamard" listed the December 2026 Hadamard deposits; titles screened: 2612.00106 to 2612.01041. Read: 2612.00752 (partial Hadamard matrices, asymptotic), 2612.01003 (Hadamard sections of Paley matrices). None constructs orders $2^sq^2$.

aiXiv: front page fetched; no Hadamard item.

arXiv: the export API returned "Rate exceeded" twice (NOT PERFORMED). The math.CO listing for 2026-12-04 to 2026-12-10 (439 entries) was screened for Hadamard, Butson, difference families and quaternions: 2612.12658 (Đoković, Kotsireas, Kumar, Ó Catháin, Seberry, skew and symmetric Hadamard matrices), 2612.12372 (the same asymptotic result as Hexagon 2612.00752), 2612.11212 (difference families of block size 6). None constructs orders $2^sq^2$. Other arXiv categories were not screened.

Works citing Leung, Ma and Schmidt (OpenAlex, 17 works, all titles screened). Two read at the abstract level: Leung and Momihara, *New constructions of Hadamard matrices* (JCTA 2020, arXiv 1809.05253), orders $4(uv+1)$ and $8(uv+1)$; Leung, Momihara and Xiang (arXiv 1907.02623), order $4(2q^2+1)$. Neither gives $2^sq^2$. The 2020 Xia–Xia–Seberry entry is already listed above.

Outcome: no source found that states Theorem 1 for $s\ge3$ or the eigen-identity of Proposition 6.

## Not performed or not accessible

arXiv API (HTTP 429), the Xia–Liu papers, Xia–Xia–Seberry 2021 full text, the Seberry–Yamada book, MathSciNet/zbMATH. See the log.

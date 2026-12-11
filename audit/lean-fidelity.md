# Lean statement review

The Lean kernel checks that the proofs in `lean/` are correct. It does not check that the formal statements say what the paper says. This record covers that question.

**Verdict: PASS WITH NOTES.** `PPSq.main` states Theorem 1 exactly (EQUAL): for every natural number $q$ that is a prime power with $q\equiv3\pmod 4$, an integer matrix of order $2^{v_2(q+1)}q^2$ satisfying Mathlib's `Matrix.IsHadamard`. `PPSq.thm7` states Theorem 7 for every admissible sign function (odd, with values $\pm1$ and $\sum_{r=0}^{q}\sigma(z^r)Y(z^r)=\Sigma$, as in the remark after the proof of Theorem 7) and every Hadamard seed of order $N/2$ (EQUAL). The two notes are harmless strengthenings: `C_shift` (Lemma 5, $CT=-TC$) holds for functions with values in any additive commutative group, and `sigmaR_adm` holds for every natural $q\equiv3\pmod 4$.

## Process

1. The definitions and the 18 statements were written before any proof, with `sorry` bodies, in a private development repository.
2. A cold review by three process-separated Codex (gpt-6.2-astra) agents compared every definition and statement with `paper/main.tex` of version 0.1.0. It found that the first `thm7` fixed one sign function while the paper allows every admissible one, and that the basis clause of Lemma 3, the identity $CT=-TC$ of Lemma 5 and the generation of $\mathbb F_q^\times$ by the norm had no formal statement. [Full review](lean/fidelity-review.md)
3. The statements were corrected, and a second review of the changed declarations returned PASS WITH NOTES. [Second review](lean/fidelity-review-delta.md)
4. The statements were then frozen (development commit `a168bb5`) and the proofs written. The final text of all 18 statements, including docstrings, equals the reviewed text after whitespace normalization (`compare_statements.py`: 18 of 18 SAME). `thm7`, `main` and `main_hyp_three` moved verbatim to `PPSq/Theorems.lean`, because their proofs import files that import `PPSq/Statements.lean`. In the release copy only file-header comments differ from the development repository.

## Statements

| Lean | Paper | Judgment |
|---|---|---|
| `exists_isGen`, `gpow_lines`, `gpow_card_add_one`, `eta_det_succ` | Section 3: a generator $z$ of $\mathbb F_{q^2}^\times$, its powers represent the lines, the norm generates $\mathbb F_q^\times$ and is a nonsquare, $\det(zx,zy)=z^{q+1}\det(x,y)$ | EQUAL |
| `Cmat_transpose`, `Cmat_mul_self`, `C_shift` | Lemma 5 | EQUAL; `C_shift` STRONGER (any additive group) |
| `bvec_orthonormal`, `bvec_span`, `Phi_dot`, `Bform_mul` | Lemma 3 and the trace form of Section 2 | EQUAL |
| `Phi_signs` | Lemma 4 | EQUAL |
| `prop6` | Proposition 6 | EQUAL |
| `sylvester` | Sylvester's matrices of order $2^k$ | EQUAL |
| `sigmaR_adm` | the example sign function of Section 4 | STRONGER (every $q\equiv3\pmod 4$) |
| `thm7` | Theorem 7, for every admissible $\sigma$ and every Hadamard seed | EQUAL |
| `main` | Theorem 1 | EQUAL |
| `main_hyp_three` | $q=3$ meets the hypotheses of Theorem 1 (order 36) | instance |

The definitions (the plane as pairs, $\mathbb Q(\zeta)$ as $\mathbb Q[X]/(X^N+1)$, quaternions as pairs, $\Phi$, $Y$, $\tau_0$, $a_0$, $\Sigma$, $V$, $F_v$, $H$) were each judged EQUAL to the paper's in the reviews above; the modelling choices are listed in the header of `lean/PPSq/Defs.lean`.

## Non-vacuity

`main` has no hypotheses beyond those of Theorem 1, and its proof instantiates `thm7` with a generator, Sylvester's matrix and the example sign function (`main_field`). So the hypotheses of `thm7` are met for every prime power $q\equiv3\pmod 4$.

## Not formalized

Corollary 2 (the bounds on $\tau$) and the computations of Section 5.

## Who did what

Codex (gpt-6.2-astra) proved the plane lemmas, Lemma 5, Proposition 6, Lemma 3, the Fourier transform and flatness, Sylvester's matrices and the admissibility of the example sign function. A Claude Opus 5.5 agent proved Lemma 4, the entries of the matrix, Theorem 7 and Theorem 1. A separate Claude Opus 5.5 orchestrator wrote the definitions and statements and checked each round: unchanged statements, no `sorry`, `admit`, `native_decide` or `axiom`, and the axiom report of every build. These are AI reviews, not independent expert review.

# Lean formalization

This directory proves Theorem 1 and Theorem 7 of the paper in Lean 4 with Mathlib, together with Lemmas 3, 4 and 5 and Proposition 6. Corollary 2 and the computations of Section 5 are not formalized.

- `PPSq/Defs.lean` defines the construction: $\mathbb F_{q^2}$ as pairs over $\mathbb F_q$, the matrix $C$ on lines, $\mathbb Q(\zeta)$ as $\mathbb Q[X]/(X^N+1)$, quaternions as pairs, the coordinate map $\Phi$, and the matrix $H$ of Theorem 7. Its header lists the modelling choices.
- `PPSq/Statements.lean` states the lemmas and Proposition 6; `PPSq/Theorems.lean` states and proves Theorem 7 (`thm7`, for every odd sign function $\sigma$ with $\sum_{r=0}^{q}\sigma(z^r)Y(z^r)=\Sigma$, defined as `IsAdmSigma`) and Theorem 1 (`main`).
- The other files hold the proofs.

`PPSq.main` states: for every prime power $q\equiv3\pmod 4$ there is an integer matrix of order $2^{v_2(q+1)}q^2$ satisfying Mathlib's `Matrix.IsHadamard`. It takes no hypotheses beyond these.

## Build

With [elan](https://github.com/leanprover/elan) installed, run `make lean` in the repository root, or in this directory

```sh
lake exe cache get
lake build PPSq
lake env lean PPSqAudit.lean
```

The toolchain is pinned in `lean-toolchain` (Lean v4.36.0) and Mathlib in `lake-manifest.json` (tag v4.36.0). The last command prints the axioms of each principal theorem; every one depends only on `propext`, `Classical.choice` and `Quot.sound`. The expected output is in `evidence/lean.txt`. The workflow `.github/workflows/lean.yml` runs the same build.

[Statement review](../audit/lean-fidelity.md)

import Mathlib

/-!
# Definitions for "Hadamard matrices of order 2^s q^2" (Kline)

Paper: `paper/main.tex` of the same release. Section numbers refer to it.

Modelling choices (compared with the paper in `audit/lean-fidelity.md`):
* `F_{q^2}` is `F × F` with `(a, b) = a + b i`, `i^2 = -1` (`-1` is a nonsquare as `q ≡ 3 mod 4`).
  With `δ = 2i` the paper's form `(x^q y - x y^q)/δ` is `det` below.
* `ℚ(ζ)` is `ℚ[X]/(X^N + 1)`, `N = 2^(s-1)`, with `ζ` the class of `X`.
* A quaternion over `K = ℚ(ζ + ζ⁻¹)` is written `z₁ + z₂ i` with `zₖ ∈ ℚ(ζ)` and `i z = conj z i`,
  as in Section 2 of the paper (`K(j)` identified with `ℚ(ζ)`, `j ↦ ζ^(N/2)`).
* `Tr_{K/ℚ} x = (1/2) Tr_{ℚ(ζ)/ℚ} x` for `x ∈ K`.
* `expo` picks the least exponent; functions of the exponent used here (`Yr`, admissible `σ`) have period
  dividing `2(q+1) ∣ q^2 - 1`, so they are functions of the point.
* `σ` is a parameter of the construction (`IsAdmSigma`); `sigmaR` is the paper's example.
* `Φ` is defined through the dual basis (`Tr_{K/ℚ}(γ x b_m)`), coordinates ordered `x₁, x₂, y₁, -y₂` along
  `1, i, j, k` (`ji = -k`).
* At `s = 0, 1` the definitions are total but degenerate (`N = 1`, `ζ = -1`); every theorem about the
  construction has `s ≥ 2` (from `4 ∣ q + 1`).
* Rows of `Hmat` are indexed by `(F × F) × (Fin (N/2) × Fin 4)`, columns by `(F × F) × (Fin 2 × Fin 2 × Fin (N/2))`.
-/

open Polynomial Finset

noncomputable section

namespace PPSq

/-! ## The plane `F_{q^2} = F[i]` (Section 3) -/

section Plane

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Multiplication in `F[i]`, `i^2 = -1`, on pairs `(a, b) = a + b i`. -/
def gmul (x y : F × F) : F × F :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- `gpow z r = z^r` in `F[i]`. -/
def gpow (z : F × F) : ℕ → F × F
  | 0 => (1, 0)
  | r + 1 => gmul (gpow z r) z

/-- The alternating form `det(x, y) = (x^q y - x y^q)/δ` with `δ = 2i`. -/
def det (x y : F × F) : F :=
  x.1 * y.2 - x.2 * y.1

/-- The quadratic character `η` of `F` (with `η 0 = 0`), as an integer. -/
def eta (t : F) : ℤ :=
  quadraticChar F t

/-- `z` generates the multiplicative group of `F[i]`. -/
def IsGen (z : F × F) : Prop :=
  ∀ x : F × F, x ≠ 0 → ∃ r : ℕ, gpow z r = x

/-- The matrix of `C` (Lemma 5) on the line representatives `z^r`, `0 ≤ r ≤ q`. -/
def Cmat (z : F × F) : Matrix (Fin (Fintype.card F + 1)) (Fin (Fintype.card F + 1)) ℤ :=
  fun r r' => eta (det (gpow z r) (gpow z r'))

open Classical in
/-- Some exponent `r` with `z^r = x` (and `0` if there is none, e.g. for `x = 0`). -/
def expo (z x : F × F) : ℕ :=
  if h : ∃ r, gpow z r = x then Nat.find h else 0

end Plane

/-! ## `ℚ(ζ)` and quaternions over `K` (Section 2) -/

section Cyclo

/-- `N = 2^(s-1)`. -/
abbrev Nn (s : ℕ) : ℕ := 2 ^ (s - 1)

/-- `X^N + 1`, the `2^s`-th cyclotomic polynomial. -/
def cyc (s : ℕ) : ℚ[X] := X ^ Nn s + 1

theorem cyc_irreducible (s : ℕ) : Irreducible (cyc s) := by
  have h : cyclotomic (2 ^ ((s - 1) + 1)) ℚ = cyc s := by
    rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
    simp [cyc, Nn, Finset.sum_range_succ, add_comm]
  rw [← h]
  exact cyclotomic.irreducible_rat (by positivity)

instance (s : ℕ) : Fact (Irreducible (cyc s)) := ⟨cyc_irreducible s⟩

/-- `ℚ(ζ)`, with `ζ` a primitive `2^s`-th root of unity. -/
abbrev Lz (s : ℕ) : Type := AdjoinRoot (cyc s)

/-- `ζ`. -/
def zeta (s : ℕ) : Lz s := AdjoinRoot.root (cyc s)

theorem cyc_conj_root (s : ℕ) :
    (cyc s).eval₂ (Algebra.ofId ℚ (Lz s)) (zeta s ^ (2 * Nn s - 1)) = 0 := by
  have hz : zeta s ^ Nn s = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have h := AdjoinRoot.eval₂_root (cyc s)
    change (X ^ Nn s + 1 : ℚ[X]).eval₂ _ (zeta s) = 0 at h
    simpa only [eval₂_add, eval₂_X_pow, eval₂_one] using h
  have hn : 0 < Nn s := by unfold Nn; positivity
  have ho : Odd (2 * Nn s - 1) := ⟨Nn s - 1, by omega⟩
  simp only [cyc, eval₂_add, eval₂_X_pow, eval₂_one]
  rw [← pow_mul, Nat.mul_comm (2 * Nn s - 1) (Nn s), pow_mul, hz, ho.neg_one_pow,
    neg_add_cancel]

/-- Complex conjugation on `ℚ(ζ)`: `ζ ↦ ζ⁻¹ = ζ^(2N-1)`. -/
def cconj (s : ℕ) : Lz s →ₐ[ℚ] Lz s :=
  AdjoinRoot.liftAlgHom (cyc s) (Algebra.ofId ℚ (Lz s)) (zeta s ^ (2 * Nn s - 1)) (cyc_conj_root s)

/-- Quaternions over `K`, written `z₁ + z₂ i` with `zₖ ∈ ℚ(ζ)`. -/
abbrev HQ (s : ℕ) : Type := Lz s × Lz s

/-- Quaternion product: `(z₁ + z₂ i)(w₁ + w₂ i) = (z₁ w₁ - z₂ conj w₂) + (z₁ w₂ + z₂ conj w₁) i`. -/
def hmul {s : ℕ} (v w : HQ s) : HQ s :=
  (v.1 * w.1 - v.2 * cconj s w.2, v.1 * w.2 + v.2 * cconj s w.1)

/-- Quaternion conjugate `conj(z₁ + z₂ i) = conj z₁ - z₂ i`. -/
def hconj {s : ℕ} (v : HQ s) : HQ s :=
  (cconj s v.1, -v.2)

/-- The norm `v conj v = z₁ conj z₁ + z₂ conj z₂ ∈ K`. -/
def hnorm {s : ℕ} (v : HQ s) : Lz s :=
  v.1 * cconj s v.1 + v.2 * cconj s v.2

/-- The real part of a quaternion, an element of `K`. -/
def hre {s : ℕ} (v : HQ s) : Lz s :=
  (v.1 + cconj s v.1) / 2

/-- `⟨v, w⟩ = Re(conj v * w)`. -/
def hinner {s : ℕ} (v w : HQ s) : Lz s :=
  hre (hmul (hconj v) w)

/-- `γ = (1 + ζ)(1 + ζ⁻¹)/N`. -/
def gam (s : ℕ) : Lz s :=
  (1 + zeta s) * (1 + (zeta s)⁻¹) / (Nn s : Lz s)

/-- `b_m = (ζ^m + ζ^(1-m))/(1 + ζ)`, used for `1 ≤ m ≤ N/2`. -/
def bvec (s m : ℕ) : Lz s :=
  (zeta s ^ m + zeta s ^ (1 - (m : ℤ))) / (1 + zeta s)

/-- The trace form `B(v, w) = Tr_{K/ℚ}(γ ⟨v, w⟩)`. -/
def Bform {s : ℕ} (v w : HQ s) : ℚ :=
  Algebra.trace ℚ (Lz s) (gam s * hinner v w) / 2

/-- The `K`-coordinates of `v` along `1, i, j, k`: `v = x₁ + x₂ i + y₁ j - y₂ k` where
`zₖ = xₖ + yₖ j` (proof of Lemma 4). -/
def kcoord {s : ℕ} (v : HQ s) : Fin 4 → Lz s :=
  ![(v.1 + cconj s v.1) / 2, (v.2 + cconj s v.2) / 2,
    (v.1 - cconj s v.1) / (2 * zeta s ^ (Nn s / 2)),
    -((v.2 - cconj s v.2) / (2 * zeta s ^ (Nn s / 2)))]

/-- `Φ`: the coordinate of `v` along `b_(m+1) e`, computed with the dual basis (Lemma 3:
the `b_m` are orthonormal for `Tr_{K/ℚ}(γ x y)`). -/
def Phi {s : ℕ} (c : Fin (Nn s / 2) × Fin 4) (v : HQ s) : ℚ :=
  Algebra.trace ℚ (Lz s) (gam s * kcoord v c.2 * bvec s ((c.1 : ℕ) + 1)) / 2

/-- Sign polynomials (Section 2): `∑_{m ∈ S} p_m ζ^m`, `p_m = ±1`, `S` the even or the odd
integers in `[0, N)`. -/
def IsSignPoly {s : ℕ} (P : Lz s) : Prop :=
  ∃ (par : ℕ) (p : ℕ → ℤ), par < 2 ∧ (∀ m, p m = 1 ∨ p m = -1) ∧
    P = ∑ m ∈ (range (Nn s)).filter (fun m => m % 2 = par), (p m : Lz s) * zeta s ^ m

/-- `Y(z^r) = ε^⌊r/2⌋ i^(r mod 2)`, with `ε = ζ` (Section 3). -/
def Yr (s r : ℕ) : HQ s :=
  if r % 2 = 0 then (zeta s ^ (r / 2), 0) else (0, zeta s ^ (r / 2))

end Cyclo

/-! ## The construction (Section 4) -/

section Construction

/-- The odd sign function `σ(z^r)`: for `0 ≤ r ≤ q`, `r = 2N m + c` (`0 ≤ c < 2N`),
`σ = (-1)^m` if `m < (ν+1)/2` and `-(-1)^m` otherwise; extended by `σ(z^(r+q+1)) = -σ(z^r)`. -/
def sigmaR (q s r : ℕ) : ℤ :=
  let m := (r % (q + 1)) / 2 ^ s
  let nu := (q + 1) / 2 ^ s
  (-1) ^ (r / (q + 1)) * (if m < (nu + 1) / 2 then (-1) ^ m else -(-1) ^ m)

/-- `τ₀ = 1 + 2(1 + ε)⁻¹ i`. -/
def tau0 (s : ℕ) : HQ s := (1, 2 / (1 + zeta s))

/-- `a₀ = (1 - ε)(1 + ε)⁻¹`. -/
def a0 (s : ℕ) : HQ s := ((1 - zeta s) / (1 + zeta s), 0)

/-- `Σ = 2(1 - ε)⁻¹(1 + i)`. -/
def Sig (s : ℕ) : HQ s := (2 / (1 - zeta s), 2 / (1 - zeta s))

/-- `h(ζ²)` for the row `k` of a Hadamard matrix `Hs` of order `N/2`. -/
def hpoly (s : ℕ) (Hs : Matrix (Fin (Nn s / 2)) (Fin (Nn s / 2)) ℤ) (k : Fin (Nn s / 2)) : Lz s :=
  ∑ m : Fin (Nn s / 2), (Hs k m : Lz s) * zeta s ^ (2 * (m : ℕ))

/-- The `2^s` quaternions `V = {G, G i : G ∈ 𝒢}`, `𝒢 = {h(ζ²), ζ h(ζ²)}`. -/
def vel (s : ℕ) (Hs : Matrix (Fin (Nn s / 2)) (Fin (Nn s / 2)) ℤ)
    (t : Fin 2 × Fin 2 × Fin (Nn s / 2)) : HQ s :=
  let G := if t.1 = 0 then hpoly s Hs t.2.2 else zeta s * hpoly s Hs t.2.2
  if t.2.1 = 0 then (G, 0) else (0, G)

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Admissible sign functions (Section 4 and the closing remark): `σ(z^r) = ±1`, odd
(`σ(z^(r+q+1)) = -σ(z^r)`), and `∑_{r=0}^{q} σ(z^r) Y(z^r) = Σ`. -/
def IsAdmSigma (q s : ℕ) (σ : ℕ → ℤ) : Prop :=
  (∀ r, σ r = 1 ∨ σ r = -1) ∧ (∀ r, σ (r + (q + 1)) = -σ r) ∧
    ∑ r ∈ Finset.range (q + 1), σ r • Yr s r = Sig s

/-- `F_v(x) = Y(x) v (τ₀ + σ(x) a₀)` for `x ≠ 0`, `F_v(0) = Σ v a₀` (Theorem 7), for a sign
function `σ` given on exponents (`σ(x) = σ r` when `x = z^r`). -/
def Fv (s : ℕ) (σ : ℕ → ℤ) (z : F × F) (v : HQ s) (x : F × F) : HQ s :=
  if x = 0 then hmul (hmul (Sig s) v) (a0 s)
  else hmul (hmul (Yr s (expo z x)) v) (tau0 s + σ (expo z x) • a0 s)

/-- The matrix of Theorem 7: rows `(x, c)`, columns `(x', v)`, entry `Φ_c(F_v(x' - x))`. -/
def Hmat (s : ℕ) (σ : ℕ → ℤ) (z : F × F) (Hs : Matrix (Fin (Nn s / 2)) (Fin (Nn s / 2)) ℤ) :
    Matrix ((F × F) × (Fin (Nn s / 2) × Fin 4)) ((F × F) × (Fin 2 × Fin 2 × Fin (Nn s / 2))) ℚ :=
  fun xc xv => Phi xc.2 (Fv s σ z (vel s Hs xv.2) (xv.1 - xc.1))

end Construction

end PPSq

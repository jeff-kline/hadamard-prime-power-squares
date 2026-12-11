import PPSq.Defs
import PPSq.LineShift
import PPSq.PlanePowers
import PPSq.LineSquare
import PPSq.EigenPeriod
import PPSq.EigenKernel
import PPSq.EigenReflection
import PPSq.EigenShift
import PPSq.EigenNorm
import PPSq.PowerTrace
import PPSq.BasisGram
import PPSq.QuaternionTrace
import PPSq.BasisSpan
import PPSq.Sylvester
import PPSq.SigmaAdmissible
import PPSq.SignCoordinates

/-!
# Statements of the paper's lemmas and of Proposition 6

These statements were fixed before the proofs and compared with the paper (`audit/lean-fidelity.md` of the
same release). Theorem 7 and Theorem 1 are in `PPSq/Theorems.lean`; each proof here cites a lemma from the
other files.
-/

open Finset

noncomputable section

namespace PPSq

/-! ## Item 1: the plane and Lemma 5 -/

section Lines

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `F[i]` has a generator of its multiplicative group. -/
theorem exists_isGen (hq : Fintype.card F % 4 = 3) : ∃ z : F × F, IsGen z := by
  exact exists_isGen_plane hq

/-- The `z^r`, `0 ≤ r ≤ q`, represent the `q + 1` lines through `0`, each exactly once. -/
theorem gpow_lines (hq : Fintype.card F % 4 = 3) {z : F × F} (hz : IsGen z) (x : F × F)
    (hx : x ≠ 0) :
    ∃! r : Fin (Fintype.card F + 1), ∃ c : F, c ≠ 0 ∧ x = c • gpow z r := by
  exact gpow_lines_plane hq hz x hx

/-- The norm `z^(q+1)` lies in `F`, generates `Fˣ`, and is a nonsquare. -/
theorem gpow_card_add_one (hq : Fintype.card F % 4 = 3) {z : F × F} (hz : IsGen z) :
    ∃ c : F, eta c = -1 ∧ (∀ t : F, t ≠ 0 → ∃ k : ℕ, c ^ k = t) ∧
      gpow z (Fintype.card F + 1) = (c, 0) := by
  exact gpow_card_add_one_plane hq hz

/-- `det(z x, z y) = N(z) det(x, y)` and `η(N(z)) = -1`, on representatives. -/
theorem eta_det_succ (hq : Fintype.card F % 4 = 3) {z : F × F} (hz : IsGen z) (r r' : ℕ) :
    eta (det (gpow z (r + 1)) (gpow z (r' + 1))) = -eta (det (gpow z r) (gpow z r')) := by
  obtain ⟨c, hc, _, hn⟩ := gpow_card_add_one hq hz
  have h : z.1 ^ 2 + z.2 ^ 2 = c :=
    congrArg Prod.fst ((gpow_norm_plane hq z).symm.trans hn)
  apply lines_eta_succ
  rwa [h]

/-- Lemma 5: `C T = -T C` on odd functions (values in any additive group), where `(T f)(r) = f(r+1)`
and `(C f)(z^r) = ∑_{r'=0}^{q} η(det(z^r, z^r')) f(r')`. -/
theorem C_shift (hq : Fintype.card F % 4 = 3) {z : F × F} (hz : IsGen z) {M : Type*} [AddCommGroup M]
    (f : ℕ → M) (hf : ∀ r, f (r + (Fintype.card F + 1)) = -f r) (r : ℕ) :
    ∑ r' : Fin (Fintype.card F + 1), eta (det (gpow z (r + 1)) (gpow z r')) • f (r' : ℕ) =
      -∑ r' : Fin (Fintype.card F + 1), eta (det (gpow z r) (gpow z r')) • f ((r' : ℕ) + 1) := by
  obtain ⟨c, hc, _, hn⟩ := gpow_card_add_one hq hz
  exact lines_shift hc hn (eta_det_succ hq hz) f hf r

/-- Lemma 5: `C` is skew-symmetric. -/
theorem Cmat_transpose (hq : Fintype.card F % 4 = 3) (z : F × F) :
    (Cmat z).transpose = -Cmat z := by
  exact lines_transpose hq z

/-- Lemma 5: `C^2 = -q I`. -/
theorem Cmat_mul_self (hq : Fintype.card F % 4 = 3) {z : F × F} (hz : IsGen z) :
    Cmat z * Cmat z = -((Fintype.card F : ℤ) • (1 : Matrix _ _ ℤ)) := by
  exact Cmat_mul_self_of_lines hq (gpow_lines hq hz) (gpow_card_add_one hq hz)

end Lines

/-! ## Items 2–3: Lemmas 3 and 4 -/

section Coordinates

/-- Lemma 3: `b_1, …, b_(N/2)` are orthonormal for `Tr_{K/ℚ}(γ x y)`. -/
theorem bvec_orthonormal (s : ℕ) (hs : 2 ≤ s) (m n : Fin (Nn s / 2)) :
    Algebra.trace ℚ (Lz s) (gam s * bvec s ((m : ℕ) + 1) * bvec s ((n : ℕ) + 1)) / 2 =
      if m = n then 1 else 0 := by
  exact bvec_orthonormal_of_trace s hs (trace_zeta_zpow s) m n

/-- Lemma 3: the `b_m` span `K`: every `x` fixed by conjugation is `∑ Tr_{K/ℚ}(γ x b_m) b_m`. -/
theorem bvec_span (s : ℕ) (hs : 2 ≤ s) (x : Lz s) (hx : cconj s x = x) :
    x = ∑ m : Fin (Nn s / 2),
      ((Algebra.trace ℚ (Lz s) (gam s * x * bvec s ((m : ℕ) + 1)) / 2 : ℚ) : Lz s) *
        bvec s ((m : ℕ) + 1) := by
  exact bvec_span_of_gram s hs (finrank_Lz s) (bvec_fixed s) (cconj_j s hs)
    (bvec_orthonormal s hs) x hx

/-- Lemma 3: `Φ(v) · Φ(w) = B(v, w)`. -/
theorem Phi_dot (s : ℕ) (hs : 2 ≤ s) (v w : HQ s) :
    ∑ c, Phi c v * Phi c w = Bform v w := by
  exact phi_dot_of_span s hs (bvec_span s hs) v w

/-- Lemma 3: `B(u v a, u w a) = N(u) N(a) B(v, w)` when `N(u), N(a)` are rational. -/
theorem Bform_mul (s : ℕ) (hs : 2 ≤ s) (u v w a : HQ s) (nu na : ℚ)
    (hu : hnorm u = (nu : Lz s)) (ha : hnorm a = (na : Lz s)) :
    Bform (hmul (hmul u v) a) (hmul (hmul u w) a) = nu * na * Bform v w := by
  exact Bform_mul_of_norms s u v w a nu na hu ha

/-- Lemma 4: `Φ(2(1 + ε)⁻¹(P₁ + P₂ i))` has all coordinates `±1`. -/
theorem Phi_signs (s : ℕ) (hs : 2 ≤ s) {P₁ P₂ : Lz s} (h₁ : IsSignPoly P₁) (h₂ : IsSignPoly P₂)
    (c : Fin (Nn s / 2) × Fin 4) :
    Phi c ((2 / (1 + zeta s)) * P₁, (2 / (1 + zeta s)) * P₂) = 1 ∨
      Phi c ((2 / (1 + zeta s)) * P₁, (2 / (1 + zeta s)) * P₂) = -1 := by
  exact phi_signs_proof s hs h₁ h₂ c

end Coordinates

/-! ## Item 4: Proposition 6 -/

section Eigen

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Proposition 6: there is a pure quaternion `μ` of norm `q` with `C Y = Y μ`. -/
theorem prop6 (hq : Fintype.card F % 4 = 3) (s : ℕ) (hs : s = padicValNat 2 (Fintype.card F + 1))
    {z : F × F} (hz : IsGen z) :
    ∃ μ : HQ s, hre μ = 0 ∧ hnorm μ = (Fintype.card F : Lz s) ∧
      ∀ r : ℕ, ∑ r' : Fin (Fintype.card F + 1), eta (det (gpow z r) (gpow z r')) • Yr s r' =
        hmul (Yr s r) μ := by
  let μ := eigenApply z (Yr s) 0
  let c (j : ℕ) := eta (det (gpow z 0) (gpow z j))
  obtain ⟨u, hu, _, hn⟩ := gpow_card_add_one hq hz
  have hc0 : c 0 = 0 := by simp [c, det, gpow, eta, quadraticChar_zero]
  have hc := eigen_row_reflection hq (zeta_pow_half_period hq hs) (cconj_zeta s) c hc0
    (eigen_kernel_reflect hq z hu hn (eta_det_succ hq hz))
  change cconj s μ.1 = -μ.1 ∧ cconj s μ.2 = zeta s * μ.2 at hc
  have he (r : ℕ) : eigenApply z (Yr s) r = hmul (Yr s r) μ :=
    eigenApply_eigen s z (fun f hf k => C_shift hq hz f hf k)
      (Yr_odd hq hs) hc.1 hc.2 r
  refine ⟨μ, ?_, ?_, he⟩
  · simp [hre, hc.1]
  · exact eigen_norm_from_square (Cmat z) (Cmat_mul_self hq hz) μ rfl hc.1 (fun i => he i)

end Eigen

/-! ## Items 5–8: Theorem 7 and Theorem 1 -/

section Main

/-- Sylvester: a Hadamard matrix of every order `2^k`. -/
theorem sylvester (k : ℕ) : ∃ Hs : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℤ, Hs.IsHadamard := by
  exact sylvester_proof k

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The paper's example sign function is admissible. -/
theorem sigmaR_adm (q s : ℕ) (hq : q % 4 = 3) (hs : s = padicValNat 2 (q + 1)) :
    IsAdmSigma q s (sigmaR q s) := by
  exact sigmaR_adm_proof q s hq hs

-- `thm7`, `main` and `main_hyp_three` moved verbatim to `PPSq/Theorems.lean` (import cycle).

end Main

end PPSq

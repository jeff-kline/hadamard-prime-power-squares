import PPSq.PowerTrace
import PPSq.QuaternionTrace

/-! Trace orthogonality for the quaternion vectors indexing the columns. -/

open Finset

noncomputable section

namespace PPSq

local instance (s : ℕ) : CharZero (Lz s) := algebraRat.charZero (Lz s)

theorem trace_cconj_eq (s : ℕ) (x : Lz s) :
    Algebra.trace ℚ (Lz s) (cconj s x) = Algebra.trace ℚ (Lz s) x := by
  have hinv : Function.Involutive (cconj s) := cconj_cconj s
  exact Algebra.trace_eq_of_algEquiv (AlgEquiv.ofBijective (cconj s) hinv.bijective) x

private theorem traceHre (s : ℕ) (v : HQ s) :
    Algebra.trace ℚ (Lz s) (hre v) = Algebra.trace ℚ (Lz s) v.1 := by
  have hv : hre v + hre v = v.1 + cconj s v.1 := by unfold hre; ring
  have ht := congrArg (Algebra.trace ℚ (Lz s)) hv
  simp only [map_add, trace_cconj_eq] at ht
  linarith

theorem trace_hinner_parts (s : ℕ) (x y : HQ s) :
    Algebra.trace ℚ (Lz s) (hinner x y) =
      Algebra.trace ℚ (Lz s) (cconj s x.1 * y.1) +
      Algebra.trace ℚ (Lz s) (cconj s x.2 * y.2) := by
  rw [hinner, traceHre]
  change Algebra.trace ℚ (Lz s) (cconj s x.1 * y.1 - (-x.2) * cconj s y.2) = _
  rw [neg_mul, sub_neg_eq_add, map_add]
  congr 1
  simpa only [map_mul, cconj_cconj] using trace_cconj_eq s (cconj s x.2 * y.2)

private theorem traceIntMul (s : ℕ) (a : ℤ) (x : Lz s) :
    Algebra.trace ℚ (Lz s) ((a : Lz s) * x) = (a : ℚ) * Algebra.trace ℚ (Lz s) x := by
  simpa only [smul_eq_mul] using map_intCast_smul (Algebra.trace ℚ (Lz s)) (Lz s) ℚ a x

/-- Two monomials below degree N have a nonzero trace pairing only at equal exponents. -/
private theorem traceMonomials (s : ℕ) (a b : ℤ) (i j : ℕ) (hi : i < Nn s) (hj : j < Nn s) :
    Algebra.trace ℚ (Lz s) (cconj s ((a : Lz s) * zeta s ^ i) * ((b : Lz s) * zeta s ^ j)) =
      if i = j then (a : ℚ) * (b : ℚ) * (Nn s : ℚ) else 0 := by
  have hp : cconj s (zeta s ^ i) * zeta s ^ j = zeta s ^ ((j : ℤ) - i) := by
    rw [map_pow, cconj_zeta, inv_pow, zpow_natCast_sub_natCast₀ (zeta_ne_zero s),
      div_eq_mul_inv, mul_comm]
  rw [map_mul (cconj s), map_intCast (cconj s),
    show (a : Lz s) * cconj s (zeta s ^ i) * ((b : Lz s) * zeta s ^ j) =
      (a : Lz s) * ((b : Lz s) * (cconj s (zeta s ^ i) * zeta s ^ j)) by ring,
    hp, traceIntMul, traceIntMul,
    trace_zeta_zpow s _ (by omega) (by omega)]
  by_cases he : i = j
  · subst j
    simp [mul_assoc]
  · simp [he, show (j : ℤ) - i ≠ 0 by omega]

private def parityPoly (s : ℕ) (H : Matrix (Fin (Nn s / 2)) (Fin (Nn s / 2)) ℤ)
    (p : Fin 2) (k : Fin (Nn s / 2)) : Lz s :=
  ∑ m : Fin (Nn s / 2), (H k m : Lz s) * zeta s ^ (2 * (m : ℕ) + (p : ℕ))

private theorem hadamardRows {d : ℕ} (H : Matrix (Fin d) (Fin d) ℤ)
    (hH : H.IsHadamard) (k l : Fin d) :
    ∑ m, (H k m : ℚ) * (H l m : ℚ) = if k = l then (d : ℚ) else 0 := by
  have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℤ => M k l) hH.mul_conjTranspose
  have hz : ∑ m, H k m * H l m = if k = l then (d : ℤ) else 0 := by
    by_cases he : k = l <;>
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, he] using h
  by_cases he : k = l
  · rw [ite_eq_left he] at hz ⊢
    exact_mod_cast hz
  · rw [ite_eq_right he] at hz ⊢
    exact_mod_cast hz

private theorem parityInj {d : ℕ} (p q : Fin 2) (m n : Fin d) :
    2 * (m : ℕ) + (p : ℕ) = 2 * (n : ℕ) + (q : ℕ) ↔ p = q ∧ m = n := by
  constructor
  · intro h
    have hp := p.isLt
    have hq := q.isLt
    constructor <;> apply Fin.ext <;> omega
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem parityBound (N : ℕ) (p : Fin 2) (m : Fin (N / 2)) :
    2 * (m : ℕ) + (p : ℕ) < N := by
  have hm := m.isLt
  have hp := p.isLt
  omega

private theorem traceParity (s : ℕ) (H : Matrix (Fin (Nn s / 2)) (Fin (Nn s / 2)) ℤ)
    (hH : H.IsHadamard) (p q : Fin 2) (k l : Fin (Nn s / 2)) :
    Algebra.trace ℚ (Lz s) (cconj s (parityPoly s H p k) * parityPoly s H q l) =
      if p = q ∧ k = l then (Nn s : ℚ) * ((Nn s / 2 : ℕ) : ℚ) else 0 := by
  classical
  calc
    _ = ∑ m : Fin (Nn s / 2), ∑ n : Fin (Nn s / 2),
        if p = q ∧ m = n then (H k m : ℚ) * (H l n : ℚ) * (Nn s : ℚ) else 0 := by
      unfold parityPoly
      rw [map_sum, Finset.sum_mul, map_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.mul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [traceMonomials s _ _ _ _ (parityBound _ p m) (parityBound _ q n)]
      simp only [parityInj p q m n]
    _ = _ := by
      by_cases hp : p = q
      · simp only [and_iff_right hp, Fintype.sum_ite_eq]
        rw [← Finset.sum_mul, hadamardRows H hH]
        by_cases hk : k = l <;> simp [hk, mul_comm]
      · simp [hp]

private def quatSlot {s : ℕ} (b : Fin 2) (G : Lz s) : HQ s :=
  if b = 0 then (G, 0) else (0, G)

private theorem velAsSlot (s : ℕ) (H : Matrix (Fin (Nn s / 2)) (Fin (Nn s / 2)) ℤ)
    (p b : Fin 2) (k : Fin (Nn s / 2)) :
    vel s H (p, b, k) = quatSlot b (parityPoly s H p k) := by
  change quatSlot b (if p = 0 then hpoly s H k else zeta s * hpoly s H k) = _
  apply congrArg (quatSlot b)
  fin_cases p
  · simp [parityPoly, hpoly]
  · change zeta s * hpoly s H k = ∑ m : Fin (Nn s / 2),
      (H k m : Lz s) * zeta s ^ (2 * (m : ℕ) + 1)
    rw [hpoly, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [pow_succ]
    ring

private theorem traceSlots (s : ℕ) (b c : Fin 2) (u v : Lz s) :
    Algebra.trace ℚ (Lz s) (hinner (quatSlot b u) (quatSlot c v)) =
      if b = c then Algebra.trace ℚ (Lz s) (cconj s u * v) else 0 := by
  rw [trace_hinner_parts]
  fin_cases b <;> fin_cases c <;> simp [quatSlot]

/-- The unweighted trace form on the construction vectors is diagonal,
with squared length N²/4 in the trace of the fixed subfield. -/
theorem vel_trace_orthogonal (s : ℕ) (hs : 2 ≤ s)
    (Hs : Matrix (Fin (Nn s / 2)) (Fin (Nn s / 2)) ℤ) (hHs : Hs.IsHadamard)
    (t u : Fin 2 × Fin 2 × Fin (Nn s / 2)) :
    Algebra.trace ℚ (Lz s) (hinner (vel s Hs t) (vel s Hs u)) / 2 =
      if t = u then (Nn s : ℚ) ^ 2 / 4 else 0 := by
  have hnat : 2 * (Nn s / 2) = Nn s := by
    unfold Nn
    rw [show s - 1 = (s - 2) + 1 by omega, pow_succ]
    omega
  have hd : (2 : ℚ) * ((Nn s / 2 : ℕ) : ℚ) = (Nn s : ℚ) := by exact_mod_cast hnat
  have half : (Nn s : ℚ) * ((Nn s / 2 : ℕ) : ℚ) / 2 = (Nn s : ℚ) ^ 2 / 4 := by
    linear_combination (Nn s : ℚ) / 4 * hd
  rcases t with ⟨p, b, k⟩
  rcases u with ⟨q, c, l⟩
  rw [velAsSlot, velAsSlot, traceSlots, traceParity s Hs hHs]
  by_cases hp : p = q <;> by_cases hb : b = c <;> by_cases hk : k = l <;>
    simp [hp, hb, hk] <;> simpa using half

end PPSq

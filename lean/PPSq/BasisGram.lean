import PPSq.EigenPeriod

/-! The conjugation-fixed vectors and their trace products in Lemma 3. -/

noncomputable section

namespace PPSq

private theorem bvec_zpow (s m : ℕ) :
    bvec s m = (zeta s ^ (m : ℤ) + zeta s ^ (1 - (m : ℤ))) / (1 + zeta s) := by
  simp only [bvec, zpow_natCast]

private theorem zeta_mul_inv_denom (s : ℕ) :
    zeta s * (1 + (zeta s)⁻¹) = 1 + zeta s := by
  rw [mul_add, mul_one, mul_inv_cancel₀ (zeta_ne_zero s), add_comm]

private theorem bvec_conj_quotient (s m : ℕ) :
    bvec s m = (zeta s ^ (-(m : ℤ)) + zeta s ^ ((m : ℤ) - 1)) / (1 + (zeta s)⁻¹) := by
  have hmul (a : ℤ) : zeta s * zeta s ^ a = zeta s ^ (1 + a) :=
    (zpow_one_add₀ (zeta_ne_zero s) a).symm
  calc
    bvec s m = (zeta s * (zeta s ^ (-(m : ℤ)) + zeta s ^ ((m : ℤ) - 1))) /
        (zeta s * (1 + (zeta s)⁻¹)) := by
      rw [bvec_zpow, zeta_mul_inv_denom, mul_add, hmul, hmul,
        show 1 + -(m : ℤ) = 1 - (m : ℤ) by omega,
        show 1 + ((m : ℤ) - 1) = m by omega, add_comm (zeta s ^ (m : ℤ))]
    _ = _ := mul_div_mul_left _ _ (zeta_ne_zero s)

theorem bvec_fixed (s m : ℕ) : cconj s (bvec s m) = bvec s m := by
  calc
    _ = (zeta s ^ (-(m : ℤ)) + zeta s ^ ((m : ℤ) - 1)) / (1 + (zeta s)⁻¹) := by
      simp only [bvec_zpow, map_div₀, map_add, map_zpow₀, cconj_zeta, inv_zpow', map_one,
        neg_sub]
    _ = _ := (bvec_conj_quotient s m).symm

theorem gam_fixed (s : ℕ) : cconj s (gam s) = gam s := by
  simp only [gam, map_div₀, map_mul, map_add, map_one, map_inv₀, cconj_zeta,
    inv_inv, map_natCast]
  rw [mul_comm (1 + (zeta s)⁻¹)]

theorem bvec_denom_ne_zero (s : ℕ) (hs : 2 ≤ s) : 1 + zeta s ≠ 0 := by
  let _ : CharZero (Lz s) := algebraRat.charZero (Lz s)
  have he : Even (Nn s) := by
    have hk : s - 1 = (s - 2) + 1 := by omega
    exact ⟨2 ^ (s - 2), by rw [Nn, hk, pow_succ, Nat.mul_two]⟩
  intro h
  have hz : zeta s = -1 := by linear_combination h
  have hp := zeta_pow_Nn s
  rw [hz, he.neg_one_pow] at hp
  norm_num at hp

private theorem gram_cancel {K : Type*} [Field K] (d e c x y : K)
    (hd : d ≠ 0) (he : e ≠ 0) (hc : c ≠ 0) :
    d * e / c * (x / d) * (y / e) = c⁻¹ * (x * y) := by
  field_simp [hd, he, hc]

private theorem gram_expand (s : ℕ) (a b : ℤ) :
    (zeta s ^ a + zeta s ^ (1 - a)) * (zeta s ^ (-b) + zeta s ^ (b - 1)) =
      zeta s ^ (a - b) + zeta s ^ (a + b - 1) +
      zeta s ^ (1 - a - b) + zeta s ^ (b - a) := by
  simp only [add_mul, mul_add, ← zpow_add₀ (zeta_ne_zero s)]
  rw [show a + -b = a - b by omega, show a + (b - 1) = a + b - 1 by omega,
    show 1 - a + -b = 1 - a - b by omega, show 1 - a + (b - 1) = b - a by omega]
  ac_rfl

private theorem gram_product (s m n : ℕ) (hs : 2 ≤ s) :
    gam s * bvec s m * bvec s n =
      (Nn s : ℚ)⁻¹ • (zeta s ^ ((m : ℤ) - n) + zeta s ^ ((m : ℤ) + n - 1) +
      zeta s ^ (1 - (m : ℤ) - n) + zeta s ^ ((n : ℤ) - m)) := by
  have hd := bvec_denom_ne_zero s hs
  have he : 1 + (zeta s)⁻¹ ≠ 0 := by
    intro h
    apply hd
    rw [← zeta_mul_inv_denom, h, mul_zero]
  have hn : (Nn s : Lz s) ≠ 0 := by
    let _ : CharZero (Lz s) := algebraRat.charZero (Lz s)
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))
  rw [gam, bvec_zpow s m, bvec_conj_quotient s n, gram_cancel _ _ _ _ _ hd he hn,
    gram_expand, Algebra.smul_def, map_inv₀, map_natCast]

/-- The four powers in the trace product contribute exactly two copies of the
degree on the diagonal, and zero everywhere else. -/
theorem bvec_orthonormal_of_trace (s : ℕ) (hs : 2 ≤ s)
    (htrace : ∀ k : ℤ, -(Nn s : ℤ) < k → k < (Nn s : ℤ) →
      Algebra.trace ℚ (Lz s) (zeta s ^ k) = if k = 0 then (Nn s : ℚ) else 0)
    (m n : Fin (Nn s / 2)) :
    Algebra.trace ℚ (Lz s) (gam s * bvec s ((m : ℕ) + 1) * bvec s ((n : ℕ) + 1)) / 2 =
      if m = n then 1 else 0 := by
  let a : ℤ := ((m.val + 1 : ℕ) : ℤ)
  let b : ℤ := ((n.val + 1 : ℕ) : ℤ)
  have bounds (N i : ℕ) (hi : i < N / 2) :
      1 ≤ ((i + 1 : ℕ) : ℤ) ∧ 2 * ((i + 1 : ℕ) : ℤ) ≤ (N : ℤ) := by
    have hlo : 1 ≤ i + 1 := by omega
    have hhi : 2 * (i + 1) ≤ N := by omega
    constructor
    · exact_mod_cast hlo
    · exact_mod_cast hhi
  have ha : 1 ≤ a ∧ 2 * a ≤ (Nn s : ℤ) := bounds _ _ m.isLt
  have hb : 1 ≤ b ∧ 2 * b ≤ (Nn s : ℤ) := bounds _ _ n.isLt
  rw [gram_product _ _ _ hs]
  change Algebra.trace ℚ (Lz s) ((Nn s : ℚ)⁻¹ •
      (zeta s ^ (a - b) + zeta s ^ (a + b - 1) + zeta s ^ (1 - a - b) +
      zeta s ^ (b - a))) / 2 = _
  simp only [map_smul, smul_eq_mul, map_add]
  rw [htrace (a - b) (by omega) (by omega),
    htrace (a + b - 1) (by omega) (by omega),
    htrace (1 - a - b) (by omega) (by omega),
    htrace (b - a) (by omega) (by omega),
    ite_eq_right (show a + b - 1 ≠ 0 by omega), ite_eq_right (show 1 - a - b ≠ 0 by omega)]
  have hN : (Nn s : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))
  by_cases h : m = n
  · have hab : a = b := by subst n; rfl
    have diag (x : ℚ) (hx : x ≠ 0) : x⁻¹ * (x + x) / 2 = 1 := by
      norm_num only [mul_add, inv_mul_cancel₀ hx]
    simpa [h, hab] using diag (Nn s : ℚ) hN
  · have hab : a ≠ b := by
      intro he
      apply h
      apply Fin.ext
      dsimp [a, b] at he
      omega
    simp [sub_ne_zero.mpr hab, sub_ne_zero.mpr hab.symm, h]

end PPSq

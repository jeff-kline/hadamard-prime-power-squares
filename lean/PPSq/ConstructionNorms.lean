import PPSq.BasisGram
import PPSq.QuaternionTrace

noncomputable section

namespace PPSq

private theorem norm_sum_calc {K : Type*} [Field K] (p q u v n : K)
    (hp : p ≠ 0) (hq : q ≠ 0) (hn : n ≠ 0) (h : p * q + u * v = 4) :
    p * q / n * (1 + 2 / p * (2 / q) + u / p * (v / q)) = 8 / n := by
  calc
    _ = (p * q + 4 + u * v) / n := by field_simp [hp, hq, hn] <;> ring
    _ = _ := by rw [show p * q + 4 + u * v = 8 by linear_combination h]

private theorem norm_sig_calc {K : Type*} [Field K] (p q u v n : K)
    (hp : p ≠ 0) (hq : q ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hn : n ≠ 0) :
    p * q / n * (2 / u * (2 / v) + 2 / u * (2 / v)) * (u / p * (v / q)) = 8 / n := by
  field_simp [hp, hq, hu, hv, hn] <;> ring

private theorem norm_orth_calc {K : Type*} [Field K] (p q u v : K)
    (hp : p ≠ 0) (hq : q ≠ 0) (h : u * q + v * p = 0) : (u / p + v / q) / 2 = 0 := by
  have hz : u / p + v / q = 0 := by
    rw [div_add_div _ _ hp hq, mul_comm p v, h, zero_div]
  rw [hz, zero_div]

/-- The three scalar identities used in the Fourier flatness calculation. -/
theorem construction_norms (s : ℕ) (hs : 2 ≤ s) :
    gam s * (hnorm (tau0 s) + hnorm (a0 s)) = 8 / (Nn s : Lz s) ∧
    gam s * hnorm (Sig s) * hnorm (a0 s) = 8 / (Nn s : Lz s) ∧
    hinner (tau0 s) (a0 s) = 0 := by
  let _ : CharZero (Lz s) := algebraRat.charZero (Lz s)
  have hz := zeta_ne_zero s
  have hp := bvec_denom_ne_zero s hs
  have hm : 1 - zeta s ≠ 0 := by
    intro h
    have he := (sub_eq_zero.mp h).symm
    have hpow := zeta_pow_Nn s
    rw [he, one_pow] at hpow
    norm_num at hpow
  have hp' : 1 + (zeta s)⁻¹ ≠ 0 := by
    simpa only [map_add, map_one, cconj_zeta] using ((map_ne_zero (cconj s)).mpr hp)
  have hm' : 1 - (zeta s)⁻¹ ≠ 0 := by
    simpa only [map_sub, map_one, cconj_zeta] using ((map_ne_zero (cconj s)).mpr hm)
  have hn : (Nn s : Lz s) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))
  have hsum : (1 + zeta s) * (1 + (zeta s)⁻¹) + (1 - zeta s) * (1 - (zeta s)⁻¹) = 4 := by
    field_simp [hz] <;> ring
  have hcross : (1 - zeta s) * (1 + (zeta s)⁻¹) + (1 - (zeta s)⁻¹) * (1 + zeta s) = 0 := by
    field_simp [hz] <;> ring
  constructor
  · simp only [gam, hnorm, tau0, a0, map_one, map_div₀, map_add, map_sub, map_ofNat,
      cconj_zeta, map_zero, one_mul, mul_zero, add_zero]
    exact norm_sum_calc _ _ _ _ _ hp hp' hn hsum
  constructor
  · simp only [gam, hnorm, Sig, a0, map_div₀, map_add, map_sub, map_one, map_ofNat,
      cconj_zeta, map_zero, mul_zero, add_zero]
    exact norm_sig_calc _ _ _ _ _ hp hp' hm hm' hn
  · simp only [hinner, hre, hmul, hconj, tau0, a0, map_one, map_zero, map_div₀,
      map_add, map_sub, map_mul, map_neg, map_ofNat, cconj_zeta, one_mul,
      mul_zero, sub_zero]
    exact norm_orth_calc _ _ _ _ hp hp' hcross

end PPSq

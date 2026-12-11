import PPSq.ConstructionNorms

/-! Real quaternion pairings for the even and odd Fourier terms. -/

noncomputable section
namespace PPSq

local instance (s : ℕ) : CharZero (Lz s) := algebraRat.charZero (Lz s)

abbrev flatA (s r : ℕ) (v : HQ s) := hmul (hmul (Yr s r) v) (a0 s)
abbrev flatB (s r : ℕ) (μ v : HQ s) := hmul (hmul (hmul (Yr s r) μ) v) (tau0 s)

private theorem flat_assoc {s : ℕ} (u v w : HQ s) :
    hmul (hmul u v) w = hmul u (hmul v w) := by
  apply Prod.ext <;> simp only [hmul, map_add, map_sub, map_mul, cconj_cconj] <;> ring

private theorem flat_left {s : ℕ} (u v w : HQ s) :
    hinner (hmul u v) (hmul u w) = hnorm u * hinner v w := by
  simp only [hinner, hre, hconj, hmul, hnorm, map_add, map_sub, map_mul, map_neg, cconj_cconj]
  ring

private theorem flat_right {s : ℕ} (v w a : HQ s) :
    hinner (hmul v a) (hmul w a) = hnorm a * hinner v w := by
  simp only [hinner, hre, hconj, hmul, hnorm, map_add, map_sub, map_mul, map_neg, cconj_cconj]
  ring

private theorem flat_skew {s : ℕ} (μ v w : HQ s) (hp : hre μ = 0) :
    hinner (hmul μ v) w = -hinner v (hmul μ w) := by
  have hμ : cconj s μ.1 = -μ.1 := by
    unfold hre at hp
    linear_combination 2 * hp
  simp only [hinner, hre, hconj, hmul, map_add, map_sub, map_mul, map_neg, cconj_cconj, hμ]
  ring

/-- Polarizing the norm identity in the right factor gives both mixed pairings. -/
private theorem flat_polar {s : ℕ} (v w a b : HQ s) :
    hinner (hmul v a) (hmul w b) + hinner (hmul v b) (hmul w a) =
      2 * hinner a b * hinner v w := by
  simp only [hinner, hre, hconj, hmul, map_add, map_sub, map_mul, map_neg, cconj_cconj]
  ring

theorem flat_Yr_norm (s r : ℕ) : hnorm (Yr s r) = 1 := by
  have hz : zeta s ^ (r/2) * cconj s (zeta s ^ (r/2)) = 1 := by
    rw [map_pow, cconj_zeta, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (zeta_ne_zero s))]
  by_cases h : r % 2 = 0 <;> simpa [Yr, h, hnorm] using hz

private theorem flat_trace_nat (s n : ℕ) (x : Lz s) :
    Algebra.trace ℚ (Lz s) ((n : Lz s) * x) = (n : ℚ) * Algebra.trace ℚ (Lz s) x := by
  simpa only [smul_eq_mul] using map_natCast_smul (Algebra.trace ℚ (Lz s)) (Lz s) ℚ n x

private theorem flat_trace_coeff (s : ℕ) (x : Lz s) :
    Algebra.trace ℚ (Lz s) (8 / (Nn s : Lz s) * x) =
      (8 / (Nn s : ℚ)) * Algebra.trace ℚ (Lz s) x := by
  have hn : Nn s ≠ 0 := pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)
  have hL : (Nn s : Lz s) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hQ : (Nn s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have he : (Nn s : Lz s) * (8 / (Nn s : Lz s) * x) = 8 * x := by field_simp [hL] <;> ring
  have ht := (flat_trace_nat s (Nn s) _).symm.trans
    ((congrArg (Algebra.trace ℚ (Lz s)) he).trans (flat_trace_nat s 8 x))
  calc
    _ = (8 * Algebra.trace ℚ (Lz s) x) / (Nn s : ℚ) := by
      apply (eq_div_iff hQ).2
      rw [mul_comm]
      exact ht
    _ = _ := by ring

theorem flatness_zero_form (s : ℕ) (hs : 2 ≤ s) (v w : HQ s) :
    Bform (hmul (hmul (Sig s) v) (a0 s)) (hmul (hmul (Sig s) w) (a0 s)) =
      (8 / (Nn s : ℚ)) * (Algebra.trace ℚ (Lz s) (hinner v w) / 2) := by
  have hn := (construction_norms s hs).2.1
  unfold Bform
  rw [flat_right, flat_left,
    show gam s * (hnorm (a0 s) * (hnorm (Sig s) * hinner v w)) =
      (gam s * hnorm (Sig s) * hnorm (a0 s)) * hinner v w by ring, hn, flat_trace_coeff]
  ring

theorem flatness_diagonal_form (s : ℕ) (hs : 2 ≤ s) (r q : ℕ) (μ v w : HQ s)
    (hμ : hnorm μ = (q : Lz s)) :
    (q : ℚ)^2 * Bform (flatA s r v) (flatA s r w) +
      (q : ℚ) * Bform (flatB s r μ v) (flatB s r μ w) =
      (q : ℚ)^2 * ((8 / (Nn s : ℚ)) * (Algebra.trace ℚ (Lz s) (hinner v w) / 2)) := by
  let x := hinner v w
  have he : gam s * (hnorm (a0 s) * x) + gam s * (hnorm (tau0 s) * x) =
      (8 / (Nn s : Lz s)) * x := by
    linear_combination x * (construction_norms s hs).1
  have ht := congrArg (Algebra.trace ℚ (Lz s)) he
  rw [map_add, flat_trace_coeff] at ht
  unfold Bform flatA flatB
  rw [flat_right, flat_left, flat_Yr_norm, one_mul,
    flat_right, flat_assoc (Yr s r) μ v, flat_assoc (Yr s r) μ w,
    flat_left, flat_Yr_norm, one_mul, flat_left, hμ]
  change (q : ℚ)^2 * (Algebra.trace ℚ (Lz s) (gam s * (hnorm (a0 s) * x)) / 2) +
    q * (Algebra.trace ℚ (Lz s) (gam s * (hnorm (tau0 s) * ((q : Lz s) * x))) / 2) = _
  rw [show gam s * (hnorm (tau0 s) * ((q : Lz s) * x)) =
    (q : Lz s) * (gam s * (hnorm (tau0 s) * x)) by ring, flat_trace_nat]
  change _ = (q : ℚ)^2 * ((8 / (Nn s : ℚ)) * (Algebra.trace ℚ (Lz s) x / 2))
  linear_combination (q : ℚ)^2 / 2 * ht

theorem flatness_cross_form (s : ℕ) (hs : 2 ≤ s) (r : ℕ) (μ v w : HQ s)
    (hp : hre μ = 0) :
    Bform (flatA s r v) (flatB s r μ w) = Bform (flatB s r μ v) (flatA s r w) := by
  apply congrArg (fun x : Lz s => Algebra.trace ℚ (Lz s) (gam s * x) / 2)
  simp only [flatA, flatB, flat_assoc, flat_left, flat_Yr_norm, one_mul]
  rw [flat_skew μ (hmul v (tau0 s)) (hmul w (a0 s)) hp,
    ← flat_assoc μ w (a0 s), ← flat_assoc μ w (tau0 s)]
  have he := flat_polar v (hmul μ w) (tau0 s) (a0 s)
  rw [(construction_norms s hs).2.2, mul_zero, zero_mul] at he
  linear_combination he

end PPSq

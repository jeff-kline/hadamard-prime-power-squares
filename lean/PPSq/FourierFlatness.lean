import PPSq.FlatnessCoordinates
import PPSq.FlatnessAlgebra
import PPSq.VectorOrthogonality
import PPSq.FourierTransform

noncomputable section

namespace PPSq

private theorem flat_scale (s q : ℕ) (hs : 2 ≤ s)
    (H : Matrix (Fin (Nn s / 2)) (Fin (Nn s / 2)) ℤ) (hH : H.IsHadamard)
    (t u : Fin 2 × Fin 2 × Fin (Nn s / 2)) :
    (((q : ℚ)^2 * ((8 / (Nn s : ℚ)) *
      (Algebra.trace ℚ (Lz s) (hinner (vel s H t) (vel s H u)) / 2)) : ℚ) : ℂ) =
      if t = u then ((2 ^ s * q ^ 2 : ℕ) : ℂ) else 0 := by
  rw [vel_trace_orthogonal s hs H hH]
  by_cases h : t = u
  · simp only [if_pos h]
    have hn : (Nn s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
    have he : 2 ^ s = Nn s * 2 := by
      calc
        2 ^ s = 2 ^ ((s - 1) + 1) := by congr 1 <;> omega
        _ = _ := pow_succ _ _
    have hrat : (q : ℚ)^2 * (8 / (Nn s : ℚ) * ((Nn s : ℚ)^2 / 4)) =
        ((2 ^ s * q^2 : ℕ) : ℚ) := by
      rw [he]
      push_cast
      field_simp [hn] <;> ring
    exact_mod_cast hrat
  · simp [h]

/-- The Hermitian Gram matrix of the transformed columns is the same scalar
identity at every frequency, including the origin. -/
theorem fourier_flatness {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 3) (s : ℕ) (hs : s = padicValNat 2 (Fintype.card F + 1))
    {z : F × F} (hz : IsGen z) (σ : ℕ → ℤ) (hσ : IsAdmSigma (Fintype.card F) s σ)
    (Hs : Matrix (Fin (Nn s / 2)) (Fin (Nn s / 2)) ℤ) (hHs : Hs.IsHadamard)
    (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (y : F × F)
    (t u : Fin 2 × Fin 2 × Fin (Nn s / 2)) :
    (∑ c, star (coordinateTransform ψ z σ (vel s Hs t) c y) *
      coordinateTransform ψ z σ (vel s Hs u) c y) =
      if t = u then ((2^s * Fintype.card F^2 : ℕ) : ℂ) else 0 := by
  have hs2 : 2 ≤ s := by
    rw [hs, Nat.padicValNat_def]
    have hd : (2 : ℕ)^2 ∣ Fintype.card F + 1 := by
      change 4 ∣ Fintype.card F + 1
      omega
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide : (2 : ℕ) ≠ 1)
      (Nat.succ_ne_zero (Fintype.card F))).mp hd
  obtain ⟨μ, hp, hn, _, hval⟩ := coordinate_fourier hq hs hz hσ
  let v := vel s Hs t
  let w := vel s Hs u
  let q := Fintype.card F
  have scale := flat_scale s q hs2 Hs hHs t u
  change (∑ c, star (coordinateTransform ψ z σ v c y) * coordinateTransform ψ z σ w c y) = _
  by_cases hy : y = 0
  · subst y
    have hz0 (a : HQ s) (c : Fin (Nn s / 2) × Fin 4) := (hval ψ hψ a c).1
    simp_rw [hz0]
    rw [flat_scaled_dot s hs2, flatness_zero_form s hs2]
    exact scale
  · let r := expo z y
    have hne (a : HQ s) (c : Fin (Nn s / 2) × Fin 4) := (hval ψ hψ a c).2 y hy
    simp_rw [hne]
    have he := flat_mixed_dot s hs2 q (σ r) (hσ.1 r) (fourierGauss ψ)
      (fourierGauss_sq hq ψ hψ) (fourierGauss_star hq ψ hψ)
      (flatA s r v) (flatB s r μ v) (flatA s r w) (flatB s r μ w)
      (flatness_cross_form s hs2 r μ v w hp)
    exact he.trans ((congrArg (fun a : ℚ => (a : ℂ))
      (flatness_diagonal_form s hs2 r q μ v w hn)).trans scale)

end PPSq

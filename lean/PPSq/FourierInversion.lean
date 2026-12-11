import PPSq.FourierTransform

/-! Inversion for the determinant character, and its implication for the column Gram matrix. -/

noncomputable section

namespace PPSq

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Summing over all frequencies detects precisely the zero displacement. -/
theorem determinant_character_sum (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (d : F × F) :
    (∑ y, ψ (det y d)) = if d = 0 then (Fintype.card F : ℂ) ^ 2 else 0 := by
  rcases d with ⟨a, b⟩
  have hd (i j : F) : det (i,j) (a,b) = i * b + j * (-a) := by simp [det, sub_eq_add_neg]
  rw [Fintype.sum_prod_type]
  simp_rw [hd, AddChar.map_add_eq_mul, ← Finset.mul_sum]
  rw [← Finset.sum_mul, AddChar.sum_mulShift b hψ, AddChar.sum_mulShift (-a) hψ]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [ha, hb, Prod.ext_iff, pow_two]

private def planeTransform (ψ : AddChar F ℂ) (f : F × F → ℚ) (y : F × F) : ℂ :=
  ∑ x, ψ (det y x) * (f x : ℂ)

private theorem shifted_product (ψ : AddChar F ℂ) (f g : F × F → ℚ) (d y : F × F) :
    ψ (det y (-d)) * (star (planeTransform ψ f y) * planeTransform ψ g y) =
      ∑ x, ∑ z, ψ (det y (z - (x + d))) * ((f x : ℂ) * (g z : ℂ)) := by
  have hphase (x z : F × F) :
      ψ (det y (-d)) * ((starRingEnd ℂ) (ψ (det y x)) * ψ (det y z)) =
        ψ (det y (z - (x + d))) := by
    rw [← ψ.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    apply congrArg ψ
    simp [det] <;> ring
  change ψ (det y (-d)) *
    ((starRingEnd ℂ) (∑ x, ψ (det y x) * (f x : ℂ)) * (∑ z, ψ (det y z) * (g z : ℂ))) = _
  rw [map_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [map_mul, map_ratCast]
  calc
    _ = (ψ (det y (-d)) * ((starRingEnd ℂ) (ψ (det y x)) * ψ (det y z))) *
        ((f x : ℂ) * (g z : ℂ)) := by ring
    _ = _ := by rw [hphase]

private theorem shifted_parseval (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (f g : F × F → ℚ) (d : F × F) :
    (∑ y, ψ (det y (-d)) * (star (planeTransform ψ f y) * planeTransform ψ g y)) =
      (Fintype.card F : ℂ) ^ 2 * ∑ x, (f x : ℂ) * (g (x + d) : ℂ) := by
  simp_rw [shifted_product]
  calc
    _ = ∑ x, ∑ z, ∑ y, ψ (det y (z - (x + d))) * ((f x : ℂ) * (g z : ℂ)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      simp_rw [← Finset.sum_mul, determinant_character_sum ψ hψ, sub_eq_zero]
      simp [ite_mul]

private theorem flat_correlation {C : Type*} [Fintype C] (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (f g : C → F × F → ℚ) (k : ℂ)
    (hflat : ∀ y, (∑ c, star (planeTransform ψ (f c) y) * planeTransform ψ (g c) y) = k)
    (d : F × F) :
    (∑ c, ∑ x, (f c x : ℂ) * (g c (x + d) : ℂ)) = if d = 0 then k else 0 := by
  have hq : (Fintype.card F : ℂ) ^ 2 ≠ 0 := by
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  apply mul_left_cancel₀ hq
  calc
    _ = ∑ c, ∑ y, ψ (det y (-d)) * (star (planeTransform ψ (f c) y) *
          planeTransform ψ (g c) y) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => (shifted_parseval ψ hψ (f c) (g c) d).symm
    _ = ∑ y, ψ (det y (-d)) * k := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.mul_sum, hflat]
    _ = _ := by
      rw [← Finset.sum_mul, determinant_character_sum ψ hψ]
      by_cases hd : d = 0 <;> simp [hd]

/-- Flatness at all frequencies implies the desired rational column Gram identity. -/
theorem Hmat_gram_of_flat (s : ℕ) (σ : ℕ → ℤ) (z : F × F)
    (Hs : Matrix (Fin (Nn s / 2)) (Fin (Nn s / 2)) ℤ) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (hflat : ∀ (y : F × F) (t u : Fin 2 × Fin 2 × Fin (Nn s / 2)),
      (∑ c, star (coordinateTransform ψ z σ (vel s Hs t) c y) *
        coordinateTransform ψ z σ (vel s Hs u) c y) =
          if t = u then ((2 ^ s * Fintype.card F ^ 2 : ℕ) : ℂ) else 0) :
    (Hmat s σ z Hs).transpose * Hmat s σ z Hs = ((2 ^ s * Fintype.card F ^ 2 : ℕ) : ℚ) • 1 := by
  classical
  let K := 2 ^ s * Fintype.card F ^ 2
  let f (t : Fin 2 × Fin 2 × Fin (Nn s / 2)) (c : Fin (Nn s / 2) × Fin 4) (x : F × F) :=
    Phi c (Fv s σ z (vel s Hs t) x)
  apply Matrix.ext
  rintro ⟨a, t⟩ ⟨b, u⟩
  have h := flat_correlation ψ hψ (f t) (f u) (if t = u then (K : ℂ) else 0)
    (fun y => hflat y t u) (b - a)
  have hcol : (∑ xc : (F × F) × (Fin (Nn s / 2) × Fin 4),
      (f t xc.2 (a - xc.1) : ℂ) * (f u xc.2 (b - xc.1) : ℂ)) =
      if (a,t) = (b,u) then (K : ℂ) else 0 := by
    rw [Fintype.sum_prod_type_right]
    calc
      _ = ∑ c, ∑ x, (f t c x : ℂ) * (f u c (x + (b-a)) : ℂ) := by
        apply Finset.sum_congr rfl
        intro c _
        apply Fintype.sum_equiv (Equiv.subLeft a)
        intro x
        simp only [Equiv.subLeft_apply]
        rw [show a - x + (b - a) = b - x by abel]
      _ = _ := by
        rw [h]
        by_cases ha : a = b
        · subst b
          simp
        · simp [ha, Ne.symm ha, sub_eq_zero]
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  change (∑ xc : (F × F) × (Fin (Nn s / 2) × Fin 4), f t xc.2 (a - xc.1) * f u xc.2 (b - xc.1)) =
    (K : ℚ) * (if (a,t) = (b,u) then 1 else 0)
  by_cases he : (a,t) = (b,u)
  · rw [if_pos he, mul_one]
    rw [if_pos he] at hcol
    exact_mod_cast hcol
  · rw [if_neg he, mul_zero]
    rw [if_neg he] at hcol
    exact_mod_cast hcol

end PPSq

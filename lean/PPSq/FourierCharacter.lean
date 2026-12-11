import PPSq.Defs

/-! Scalar Fourier sums on punctured lines in the plane over a finite field. -/

noncomputable section

namespace PPSq

open Finset AddChar

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private abbrev complexEta (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    MulChar F ℂ :=
  (quadraticChar F).ringHomComp (Int.castRingHom ℂ)

/-- The complex quadratic Gauss sum used in the coordinate Fourier formula. -/
def fourierGauss (ψ : AddChar F ℂ) : ℂ := gaussSum (complexEta F) ψ

theorem fourier_exists_primitive (F : Type*) [Field F] [Fintype F] :
    ∃ ψ : AddChar F ℂ, ψ.IsPrimitive :=
  ⟨FiniteField.primitiveChar_to_Complex F, FiniteField.primitiveChar_to_Complex_isPrimitive F⟩

private theorem fourier_eta_neg_one (hq : Fintype.card F % 4 = 3) :
    eta (-1 : F) = -1 :=
  quadraticChar_neg_one_iff_not_isSquare.mpr (fun h => FiniteField.isSquare_neg_one_iff.mp h hq)

private theorem complexEta_ne_one (hq : Fintype.card F % 4 = 3) : complexEta F ≠ 1 := by
  intro h
  have H := DFunLike.congr_fun h (-1 : F)
  rw [MulChar.one_apply isUnit_neg_one] at H
  change (eta (-1 : F) : ℂ) = 1 at H
  rw [fourier_eta_neg_one hq] at H
  norm_num at H

theorem fourierGauss_sq (hq : Fintype.card F % 4 = 3) (ψ : AddChar F ℂ)
    (hψ : ψ.IsPrimitive) : fourierGauss ψ ^ 2 = -(Fintype.card F : ℂ) := by
  rw [fourierGauss, gaussSum_sq (complexEta_ne_one hq)
    ((quadraticChar_isQuadratic F).comp (Int.castRingHom ℂ)) hψ]
  change (eta (-1 : F) : ℂ) * (Fintype.card F : ℂ) = _
  rw [fourier_eta_neg_one hq] <;> norm_num

private theorem sum_zero_units (f : F → ℂ) :
    (∑ t : F, f t) = f 0 + ∑ u : Fˣ, f u := by
  classical
  rw [Fintype.sum_eq_add_sum_subtype_ne f 0]
  exact congrArg (f 0 + ·) (unitsEquivNeZero.sum_comp (fun x : {a : F // a ≠ 0} => f x.1)).symm

private theorem fourier_even_units (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (d : F) :
    (∑ u : Fˣ, ψ ((u : F) * d)) = (if d = 0 then (Fintype.card F : ℂ) else 0) - 1 := by
  have h := AddChar.sum_mulShift d hψ
  rw [sum_zero_units (fun x : F => ψ (x * d))] at h
  simp only [zero_mul, AddChar.map_zero_eq_one, Nat.cast_ite, Nat.cast_zero] at h
  linear_combination h

private theorem fourier_odd_units (hq : Fintype.card F % 4 = 3) (ψ : AddChar F ℂ) (d : F) :
    (∑ u : Fˣ, (eta (u : F) : ℂ) * ψ ((u : F) * d)) = (eta d : ℂ) * fourierGauss ψ := by
  have hz : eta (0 : F) = 0 := quadraticChar_zero
  calc
    _ = gaussSum (complexEta F) (ψ.mulShift d) := by
      change _ = ∑ x : F, (eta x : ℂ) * ψ (d * x)
      rw [sum_zero_units (fun x : F => (eta x : ℂ) * ψ (d * x))]
      simp only [hz, Int.cast_zero, zero_mul, zero_add, mul_comm d]
    _ = _ := by
      by_cases hd : d = 0
      · subst d
        rw [AddChar.mulShift_zero, gaussSum_one_right (complexEta_ne_one hq), hz, Int.cast_zero, zero_mul]
      · let u := Units.mk0 d hd
        change gaussSum (complexEta F) (ψ.mulShift (u : F)) = _
        rw [gaussSum_mulShift_eq, ((quadraticChar_isQuadratic F).comp (Int.castRingHom ℂ)).inv] <;> rfl

/-- A line contributes its constant coefficient and its quadratic-character coefficient. -/
theorem fourier_unit_sum (hq : Fintype.card F % 4 = 3) (ψ : AddChar F ℂ)
    (hψ : ψ.IsPrimitive) (d : F) (A B : ℂ) :
    (∑ u : Fˣ, ψ ((u : F) * d) * (A + (eta (u : F) : ℂ) * B)) =
      ((if d = 0 then (Fintype.card F : ℂ) else 0) - 1) * A +
        fourierGauss ψ * (eta d : ℂ) * B := by
  calc
    _ = ∑ u : Fˣ, (ψ ((u : F) * d) * A + ((eta (u : F) : ℂ) * ψ ((u : F) * d)) * B) := by
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        fourier_even_units ψ hψ, fourier_odd_units hq]
      ring

variable {I : Type*} [Fintype I]

/-- The even part sums to its full-field multiple at frequency zero. -/
theorem fourier_lines_zero (hq : Fintype.card F % 4 = 3) (ψ : AddChar F ℂ)
    (hψ : ψ.IsPrimitive) (A B : I → ℂ) :
    (∑ i, A i) + (∑ i, ∑ u : Fˣ, ψ ((u : F) * 0) * (A i + (eta (u : F) : ℂ) * B i)) =
      (Fintype.card F : ℂ) * ∑ i, A i := by
  have hz : eta (0 : F) = 0 := quadraticChar_zero
  simp_rw [fourier_unit_sum hq ψ hψ]
  simp only [ite_true, hz, Int.cast_zero, mul_zero, zero_mul, add_zero, ← Finset.mul_sum]
  ring

/-- At nonzero frequency the even part singles out its kernel line and the odd part
is the determinant-character transform times the Gauss sum. -/
theorem fourier_lines_nonzero (hq : Fintype.card F % 4 = 3) (ψ : AddChar F ℂ)
    (hψ : ψ.IsPrimitive) (d : I → F) (A B : I → ℂ) (j : I) (hd : ∀ i, d i = 0 ↔ i = j) :
    (∑ i, A i) + (∑ i, ∑ u : Fˣ, ψ ((u : F) * d i) * (A i + (eta (u : F) : ℂ) * B i)) =
      (Fintype.card F : ℂ) * A j + fourierGauss ψ * ∑ i, (eta (d i) : ℂ) * B i := by
  classical
  simp_rw [fourier_unit_sum hq ψ hψ, hd, sub_mul, one_mul, mul_assoc (fourierGauss ψ)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [ite_mul] <;> ring

end PPSq

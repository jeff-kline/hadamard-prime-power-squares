import PPSq.Defs

noncomputable section

namespace PPSq

/-- Right multiplication is additive in the first quaternion argument. -/
private def eigenRightMul {s : ℕ} (μ : HQ s) : HQ s →+ HQ s where
  toFun x := hmul x μ
  map_zero' := by apply Prod.ext <;> simp [hmul]
  map_add' x y := by apply Prod.ext <;> simp [hmul, add_mul] <;> ring

open scoped Matrix.Module in
/-- Evaluate the squared matrix identity at the first row, where Y is one.
The first coordinate of μ² is minus the norm when its first slot is anti-real. -/
theorem eigen_norm_from_square {q s : ℕ} (C : Matrix (Fin (q+1)) (Fin (q+1)) ℤ)
    (hC : C * C = -((q : ℤ) • (1 : Matrix _ _ ℤ))) (μ : HQ s)
    (hzero : (∑ j : Fin (q+1), C 0 j • Yr s j) = μ)
    (hA : cconj s μ.1 = -μ.1)
    (heig : ∀ i : Fin (q+1), (∑ j : Fin (q+1), C i j • Yr s j) = hmul (Yr s i) μ) :
    hnorm μ = (q : Lz s) := by
  let Y : Fin (q+1) → HQ s := fun j => Yr s j
  let R := eigenRightMul μ
  have he (j : Fin (q+1)) : R (Y j) = (C • Y) j := (heig j).symm
  have hsq : hmul μ μ = -((q : ℤ) • Yr s 0) := calc
    hmul μ μ = R (∑ j : Fin (q+1), C 0 j • Y j) := congrArg R hzero.symm
    _ = ∑ j : Fin (q+1), C 0 j • R (Y j) := by rw [map_sum]; simp only [map_zsmul]
    _ = (C • (C • Y)) 0 := by simp only [he, Matrix.Module.smul_apply]
    _ = ((C * C) • Y) 0 := by rw [mul_smul]
    _ = -((q : ℤ) • Yr s 0) := by
      rw [hC, neg_smul, smul_assoc, one_smul] <;> rfl
  have hk := congrArg Prod.fst hsq
  change μ.1 * μ.1 - μ.2 * cconj s μ.2 = -((q : ℤ) • (Yr s 0).1) at hk
  simp [Yr, zsmul_eq_mul] at hk
  unfold hnorm
  rw [hA]
  linear_combination -hk

end PPSq

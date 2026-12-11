import PPSq.Defs

namespace PPSq

open scoped Kronecker

private theorem sylvester_two : (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℤ).IsHadamard := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Unitary.mem_iff]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem sylvester_proof (k : ℕ) : ∃ H : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℤ, H.IsHadamard := by
  induction k with
  | zero =>
    change ∃ H : Matrix (Fin 1) (Fin 1) ℤ, H.IsHadamard
    refine ⟨1, ?_⟩
    constructor
    · intro i j
      rw [Matrix.one_apply, if_pos (Subsingleton.elim i j)]
      exact (unitary ℤ).one_mem
    · simp
    · simp
  | succ k ih =>
    obtain ⟨A, hA⟩ := ih
    let e : Fin (2 ^ k) × Fin 2 ≃ Fin (2 ^ (k + 1)) :=
      finProdFinEquiv.trans (finCongr (pow_succ 2 k).symm)
    exact ⟨_, (hA.kronecker sylvester_two).reindex e e⟩

end PPSq

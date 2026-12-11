import PPSq.Defs

/-!
# From a rational `±1` matrix with `Mᵀ M = n I` to an integer Hadamard matrix

A rational matrix with entries `±1`, square up to relabelling (both index types have `n`
elements), with `Mᵀ M = n I`, gives an integer Hadamard matrix of order `n` on `Fin n`.
The other product `M Mᵀ = n I` comes from `Matrix.IsHadamard.of_mul_conjTranspose`.
-/

namespace PPSq

open Finset

theorem int_hadamard_of_rat {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (n : ℕ) (M : Matrix R C ℚ) (hent : ∀ i j, M i j = 1 ∨ M i j = -1)
    (hgram : M.transpose * M = (n : ℚ) • 1) (hR : Fintype.card R = n) (hC : Fintype.card C = n)
    (hn : 0 < n) : ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsHadamard := by
  obtain ⟨Mz, hcast⟩ : ∃ Mz : Matrix R C ℤ, ∀ i j, ((Mz i j : ℤ) : ℚ) = M i j :=
    ⟨fun i j => if M i j = 1 then 1 else -1, fun i j => by
      rcases hent i j with h | h <;> norm_num [h]⟩
  have hpm : ∀ i j, Mz i j = 1 ∨ Mz i j = -1 := by
    intro i j
    rcases hent i j with h | h
    · left
      exact_mod_cast (hcast i j).trans h
    · right
      exact_mod_cast (hcast i j).trans h
  have hgz : ∀ c c', (∑ r, Mz r c * Mz r c') = if c = c' then (n : ℤ) else 0 := by
    intro c c'
    have h := congrFun (congrFun hgram c) c'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero] at h
    have h' : ((∑ r, Mz r c * Mz r c' : ℤ) : ℚ) = ∑ r, M r c * M r c' := by
      simp only [Int.cast_sum, Int.cast_mul, hcast]
    apply Int.cast_injective (α := ℚ)
    rw [h', h]
    split_ifs <;> simp
  obtain ⟨e₁⟩ : Nonempty (R ≃ Fin n) := ⟨Fintype.equivFinOfCardEq hR⟩
  obtain ⟨e₂⟩ : Nonempty (C ≃ Fin n) := ⟨Fintype.equivFinOfCardEq hC⟩
  have hsum : ∀ c c', ∑ k, Mz (e₁.symm k) c * Mz (e₁.symm k) c' = ∑ r, Mz r c * Mz r c' :=
    fun c c' => Equiv.sum_comp e₁.symm (fun r => Mz r c * Mz r c')
  refine ⟨Matrix.reindex e₁ e₂ Mz, ?_⟩
  apply Matrix.isHadamard_conjTranspose_iff.mp
  refine Matrix.IsHadamard.of_mul_conjTranspose ?_ ?_ ?_
  · intro i j
    rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    exact hpm _ _
  · rw [Matrix.conjTranspose_conjTranspose]
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, Fintype.card_fin, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [hsum, hgz]
    simp only [Equiv.apply_eq_iff_eq]
  · rw [Fintype.card_fin]
    exact isRegular_iff_ne_zero.mpr (by exact_mod_cast hn.ne')

end PPSq

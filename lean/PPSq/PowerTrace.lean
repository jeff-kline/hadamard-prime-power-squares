import PPSq.EigenPeriod

/-! Traces of powers of ζ in the basis of the cyclotomic quotient. -/

noncomputable section

namespace PPSq

open Polynomial

private theorem natDegree_cyc (s : ℕ) : (cyc s).natDegree = Nn s := by
  simpa only [cyc, map_one] using
    (natDegree_X_pow_add_C (n := Nn s) (r := (1 : ℚ)))

/-- The power basis indexed by the exponents below N. -/
def zetaPowerBasis (s : ℕ) : Module.Basis (Fin (Nn s)) ℚ (Lz s) :=
  (AdjoinRoot.powerBasis (cyc_irreducible s).ne_zero).basis.reindex
    (finCongr (natDegree_cyc s))

theorem zetaPowerBasis_apply (s : ℕ) (i : Fin (Nn s)) :
    zetaPowerBasis s i = zeta s ^ (i : ℕ) := by
  rw [zetaPowerBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow] <;> rfl

theorem finrank_Lz (s : ℕ) : Module.finrank ℚ (Lz s) = Nn s := by
  rw [Module.finrank_eq_card_basis (zetaPowerBasis s), Fintype.card_fin]

/-- Multiplication by a positive power below N moves every basis vector
to a different basis vector, with a minus sign when the exponent wraps. -/
theorem trace_zeta_pow_eq_zero (s k : ℕ) (hpos : 0 < k) (hlt : k < Nn s) :
    Algebra.trace ℚ (Lz s) (zeta s ^ k) = 0 := by
  classical
  rw [Algebra.trace_eq_matrix_trace (zetaPowerBasis s), Matrix.trace]
  apply Finset.sum_eq_zero
  intro i _
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, zetaPowerBasis_apply, ← pow_add]
  by_cases h : k + (i : ℕ) < Nn s
  · let j : Fin (Nn s) := ⟨k + i, h⟩
    have hji : j ≠ i := by
      intro he
      have he' : k + (i : ℕ) = i := congrArg Fin.val he
      omega
    rw [← show zetaPowerBasis s j = zeta s ^ (k + (i : ℕ)) from zetaPowerBasis_apply s j,
      Module.Basis.repr_self_apply, if_neg hji]
  · have hi := i.isLt
    let j : Fin (Nn s) := ⟨k + i - Nn s, by omega⟩
    have hj : (j : ℕ) = k + i - Nn s := rfl
    have hji : j ≠ i := by
      intro he
      have he' := congrArg Fin.val he
      omega
    have hw : zeta s ^ (k + (i : ℕ)) = -zetaPowerBasis s j := by
      calc
        _ = zeta s ^ (Nn s + (j : ℕ)) := by congr 1 <;> omega
        _ = -zetaPowerBasis s j := by
          rw [pow_add, zeta_pow_Nn, neg_one_mul, zetaPowerBasis_apply]
    rw [hw, map_neg]
    simp [Module.Basis.repr_self_apply, hji]

/-- Only exponent zero contributes to the trace in the open interval (-N,N). -/
theorem trace_zeta_zpow (s : ℕ) (a : ℤ) (hlo : -(Nn s : ℤ) < a) (hhi : a < (Nn s : ℤ)) :
    Algebra.trace ℚ (Lz s) (zeta s ^ a) = if a = 0 then (Nn s : ℚ) else 0 := by
  by_cases h0 : a = 0
  · subst a
    simpa using Algebra.trace_algebraMap_of_basis (zetaPowerBasis s) (1 : ℚ)
  rw [if_neg h0]
  by_cases h : 0 ≤ a
  · have ha : (a.toNat : ℤ) = a := Int.toNat_of_nonneg h
    rw [← ha, zpow_natCast]
    exact trace_zeta_pow_eq_zero s _ (by omega) (by omega)
  · let k := ((Nn s : ℤ) + a).toNat
    have hk : (k : ℤ) = (Nn s : ℤ) + a := Int.toNat_of_nonneg (by omega)
    have hp : zeta s ^ k = -(zeta s ^ a) := by
      rw [← zpow_natCast, hk, zpow_add₀ (zeta_ne_zero s), zpow_natCast, zeta_pow_Nn,
        neg_one_mul]
    rw [show zeta s ^ a = -(zeta s ^ k) by rw [hp, neg_neg], map_neg,
      trace_zeta_pow_eq_zero s k (by omega) (by omega), neg_zero]

end PPSq

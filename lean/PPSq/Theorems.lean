import PPSq.Statements
import PPSq.ColumnGram
import PPSq.HmatEntries
import PPSq.IntHadamard

/-!
# Theorem 7 and Theorem 1

These statements were fixed with those of `PPSq/Statements.lean` and compared with the paper
(`audit/lean-fidelity.md`). They live in a separate file because their proofs need `Hmat_gram`
(`ColumnGram`) and `Hmat_entries` (`HmatEntries`), which import `PPSq/Statements.lean`.
-/

open Finset

noncomputable section

namespace PPSq

section Main

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Theorem 7 (with the closing remark): for every admissible sign function `σ` and every Hadamard
matrix `Hs` of order `N/2`, the matrix has entries `±1` and `Hᵀ H = 2^s q^2 I`. -/
theorem thm7 (hq : Fintype.card F % 4 = 3) (s : ℕ) (hs : s = padicValNat 2 (Fintype.card F + 1))
    {z : F × F} (hz : IsGen z) (σ : ℕ → ℤ) (hσ : IsAdmSigma (Fintype.card F) s σ)
    (Hs : Matrix (Fin (Nn s / 2)) (Fin (Nn s / 2)) ℤ) (hHs : Hs.IsHadamard) :
    (∀ i j, Hmat s σ z Hs i j = 1 ∨ Hmat s σ z Hs i j = -1) ∧
      (Hmat s σ z Hs).transpose * Hmat s σ z Hs = ((2 ^ s * Fintype.card F ^ 2 : ℕ) : ℚ) • 1 :=
  ⟨Hmat_entries hq s hs hz σ hσ Hs hHs, Hmat_gram hq s hs hz σ hσ Hs hHs⟩

/-- Theorem 1 for a finite field `F` with `|F| ≡ 3 (mod 4)`. -/
theorem main_field (hq : Fintype.card F % 4 = 3) :
    ∃ H : Matrix (Fin (2 ^ padicValNat 2 (Fintype.card F + 1) * Fintype.card F ^ 2))
        (Fin (2 ^ padicValNat 2 (Fintype.card F + 1) * Fintype.card F ^ 2)) ℤ, H.IsHadamard := by
  obtain ⟨s, hs⟩ : ∃ s, s = padicValNat 2 (Fintype.card F + 1) := ⟨_, rfl⟩
  rw [← hs]
  have hs2 : 2 ≤ s := by
    rw [hs, Nat.padicValNat_def]
    have hd : (2 : ℕ)^2 ∣ Fintype.card F + 1 := by
      change 4 ∣ Fintype.card F + 1
      omega
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide : (2 : ℕ) ≠ 1)
      (Nat.succ_ne_zero (Fintype.card F))).mp hd
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
  have hN : Nn (t + 2) / 2 = 2 ^ t := by
    show 2 ^ (t + 2 - 1) / 2 = 2 ^ t
    rw [show t + 2 - 1 = t + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num : 0 < 2)]
  obtain ⟨z, hz⟩ := exists_isGen hq
  obtain ⟨Hs0, hHs0⟩ := sylvester t
  have hσ := sigmaR_adm (Fintype.card F) (t + 2) hq hs
  obtain ⟨hent, hgram⟩ := thm7 hq (t + 2) hs hz (sigmaR (Fintype.card F) (t + 2)) hσ
    (Matrix.reindex (finCongr hN.symm) (finCongr hN.symm) Hs0)
    (hHs0.reindex (finCongr hN.symm) (finCongr hN.symm))
  refine int_hadamard_of_rat _ _ hent hgram ?_ ?_ ?_
  · simp only [Fintype.card_prod, Fintype.card_fin, hN]
    ring
  · simp only [Fintype.card_prod, Fintype.card_fin, hN]
    ring
  · exact mul_pos (pow_pos (by norm_num) _) (pow_pos Fintype.card_pos _)

/-- Theorem 1: a Hadamard matrix of order `2^s q^2` for every prime power `q ≡ 3 (mod 4)`,
where `s = v₂(q + 1)`. -/
theorem main (q : ℕ) (hq : IsPrimePow q) (h3 : q % 4 = 3) :
    ∃ H : Matrix (Fin (2 ^ padicValNat 2 (q + 1) * q ^ 2))
        (Fin (2 ^ padicValNat 2 (q + 1) * q ^ 2)) ℤ, H.IsHadamard := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  haveI : Fact p.Prime := ⟨hp⟩
  letI : Fintype (GaloisField p k) := Fintype.ofFinite _
  classical
  have hc : Fintype.card (GaloisField p k) = p ^ k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p k hk.ne'
  have key := main_field (F := GaloisField p k) (by rw [hc]; exact h3)
  rw [hc] at key
  exact key

/-- Non-vacuity: `q = 3` satisfies the hypotheses of `main` (order `2^2 · 9 = 36`). -/
theorem main_hyp_three : IsPrimePow 3 ∧ 3 % 4 = 3 ∧ 2 ^ padicValNat 2 (3 + 1) * 3 ^ 2 = 36 := by
  have h4 : padicValNat 2 (3 + 1) = 2 := by
    rw [show (3 + 1 : ℕ) = 2 ^ 2 by norm_num, Nat.padicValNat_def, Nat.multiplicity_prime_pow]
  refine ⟨Nat.prime_three.isPrimePow, by norm_num, ?_⟩
  rw [h4]
  norm_num

end Main

end PPSq

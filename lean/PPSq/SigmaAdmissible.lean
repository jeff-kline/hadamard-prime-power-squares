import PPSq.EigenPeriod

/-! The explicit sign function of §4. Each full block contributes the same
quaternion sum up to sign, with one more positive block than negative blocks. -/

open Finset

noncomputable section

namespace PPSq

private theorem sigma_sign (q s r : ℕ) : sigmaR q s r = 1 ∨ sigmaR q s r = -1 := by
  rcases neg_one_pow_eq_or ℤ (r / (q + 1)) with h | h <;>
    rcases neg_one_pow_eq_or ℤ ((r % (q + 1)) / 2 ^ s) with h' | h' <;>
    by_cases hc : (r % (q + 1)) / 2 ^ s < ((q + 1) / 2 ^ s + 1) / 2 <;>
    simp [sigmaR, h, h', hc]

private theorem sigma_odd (q s r : ℕ) : sigmaR q s (r + (q + 1)) = -sigmaR q s r := by
  simp only [sigmaR, Nat.add_mod_right, Nat.add_div_right r (Nat.succ_pos q), pow_succ] <;> ring

private theorem sum_blocks {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m b : ℕ) :
    (∑ k ∈ range (m * b), f k) = ∑ i ∈ range m, ∑ j ∈ range b, f (i * b + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

private theorem yr_cycle (s : ℕ) (hb : 2 ^ s = 2 * Nn s) (r : ℕ) :
    Yr s (r + 2 ^ s) = -Yr s r := by
  have hp : (r + 2 ^ s) % 2 = r % 2 := by rw [hb]; omega
  have hd : (r + 2 ^ s) / 2 = r / 2 + Nn s := by rw [hb]; omega
  by_cases h : r % 2 = 0 <;> simp [Yr, hp, hd, h, pow_add, zeta_pow_Nn]

private theorem yr_block (s : ℕ) (hb : 2 ^ s = 2 * Nn s) (i j : ℕ) :
    Yr s (i * 2 ^ s + j) = ((-1 : ℤ) ^ i) • Yr s j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_mul, show i * 2 ^ s + 2 ^ s + j = (i * 2 ^ s + j) + 2 ^ s by omega,
      yr_cycle s hb, ih, pow_succ, mul_neg_one, neg_smul]

private def blockSign (m i : ℕ) : ℤ := if i < (m + 1) / 2 then 1 else -1

private theorem blockSign_sum (m : ℕ) (hm : Odd m) : ∑ i ∈ range m, blockSign m i = 1 := by
  obtain ⟨k, hk⟩ := hm
  have he : m = (k + 1) + k := by omega
  have hh : (m + 1) / 2 = k + 1 := by omega
  calc
    _ = (∑ i ∈ range (k + 1), blockSign m i) + ∑ i ∈ range k, blockSign m (k + 1 + i) := by
      conv_lhs => enter [1]; rw [he]
      rw [sum_range_add]
    _ = (∑ _i ∈ range (k + 1), (1 : ℤ)) + ∑ _i ∈ range k, (-1 : ℤ) := by
      congr 1
      · apply sum_congr rfl
        intro i hi
        simp only [blockSign, hh, if_pos (mem_range.mp hi)]
      · apply sum_congr rfl
        intro i _
        simp only [blockSign, hh, if_neg (show ¬ k + 1 + i < k + 1 by omega)]
    _ = _ := by simp <;> ring

private theorem signed_block_term (q s m i j : ℕ) (hb : 2 ^ s = 2 * Nn s)
    (hfac : m * 2 ^ s = q + 1) (hi : i < m) (hj : j < 2 ^ s) :
    sigmaR q s (i * 2 ^ s + j) • Yr s (i * 2 ^ s + j) = blockSign m i • Yr s j := by
  have hbpos : 0 < 2 ^ s := by positivity
  have hlt : i * 2 ^ s + j < q + 1 := calc
    _ < (i + 1) * 2 ^ s := by rw [Nat.succ_mul]; omega
    _ ≤ m * 2 ^ s := Nat.mul_le_mul_right _ hi
    _ = q + 1 := hfac
  have hdiv : (i * 2 ^ s + j) / 2 ^ s = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hbpos, Nat.div_eq_of_lt hj, Nat.zero_add]
  have hnu : (q + 1) / 2 ^ s = m := by rw [← hfac, Nat.mul_div_cancel _ hbpos]
  rw [sigmaR, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, hdiv, hnu, pow_zero, one_mul,
    yr_block s hb]
  rcases neg_one_pow_eq_or ℤ i with h | h <;>
    by_cases hc : i < (m + 1) / 2 <;> simp [h, hc, blockSign]

private theorem sum_yr_pairs (s n : ℕ) :
    (∑ r ∈ range (n * 2), Yr s r) =
      (∑ i ∈ range n, zeta s ^ i, ∑ i ∈ range n, zeta s ^ i) := by
  have he (i : ℕ) : Yr s (i * 2) = (zeta s ^ i, 0) := by
    simp [Yr]
  have ho (i : ℕ) : Yr s (i * 2 + 1) = (0, zeta s ^ i) := by
    simp only [Yr, show (i * 2 + 1) % 2 = 1 by omega,
      show (i * 2 + 1) / 2 = i by omega] <;> simp
  induction n with
  | zero => simp <;> rfl
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_succ, sum_range_succ, ih, he, ho, sum_range_succ] <;> simp [Prod.mk_add_mk]

private theorem yr_full_sum (s : ℕ) (hb : 2 ^ s = 2 * Nn s) :
    ∑ r ∈ range (2 ^ s), Yr s r = Sig s := by
  let _ : CharZero (Lz s) := algebraRat.charZero (Lz s)
  have hz : 1 - zeta s ≠ 0 := by
    intro h
    have hpow := zeta_pow_Nn s
    rw [(sub_eq_zero.mp h).symm, one_pow] at hpow
    norm_num at hpow
  have hgeom : (∑ i ∈ range (Nn s), zeta s ^ i) = 2 / (1 - zeta s) := by
    apply (eq_div_iff hz).mpr
    rw [geom_sum_mul_neg, zeta_pow_Nn]
    ring
  rw [hb, Nat.mul_comm 2, sum_yr_pairs, hgeom] <;> rfl

/-- The published sign pattern has the required values, line-period shift, and quaternion sum. -/
theorem sigmaR_adm_proof (q s : ℕ) (hq : q % 4 = 3) (hs : s = padicValNat 2 (q + 1)) :
    IsAdmSigma q s (sigmaR q s) := by
  let m := Nat.divMaxPow (q + 1) 2
  have hm : ¬ 2 ∣ m := Nat.not_dvd_divMaxPow (by decide : 1 < 2) (by omega)
  have ho : Odd m := Nat.odd_iff.mpr (by omega)
  have hfac : m * 2 ^ s = q + 1 := by
    rw [hs]
    exact Nat.divMaxPow_mul_pow_padicValNat 2 (q + 1)
  have hb : 2 ^ s = 2 * Nn s := by
    cases s with
    | zero =>
      have hm' : m = q + 1 := by simpa using hfac
      omega
    | succ t => simp [Nn, pow_succ, Nat.mul_comm]
  refine ⟨sigma_sign q s, sigma_odd q s, ?_⟩
  calc
    _ = ∑ i ∈ range m, ∑ j ∈ range (2 ^ s),
        sigmaR q s (i * 2 ^ s + j) • Yr s (i * 2 ^ s + j) := by
      conv_lhs => enter [1]; rw [← hfac]
      exact sum_blocks _ _ _
    _ = ∑ i ∈ range m, blockSign m i • (∑ j ∈ range (2 ^ s), Yr s j) := by
      apply sum_congr rfl
      intro i hi
      rw [Finset.smul_sum]
      apply sum_congr rfl
      intro j hj
      exact signed_block_term q s m i j hb hfac (mem_range.mp hi) (mem_range.mp hj)
    _ = Sig s := by rw [← Finset.sum_smul, blockSign_sum m ho, one_smul, yr_full_sum s hb]

end PPSq

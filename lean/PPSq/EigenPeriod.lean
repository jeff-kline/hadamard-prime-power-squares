import PPSq.Defs

/-! Cyclotomic powers and the sign change of the vector in Proposition 6. -/

open Polynomial

noncomputable section

namespace PPSq

theorem zeta_pow_Nn (s : ℕ) : zeta s ^ Nn s = -1 := by
  apply eq_neg_of_add_eq_zero_left
  have h := AdjoinRoot.eval₂_root (cyc s)
  change (X ^ Nn s + 1 : ℚ[X]).eval₂ _ (zeta s) = 0 at h
  simpa only [eval₂_add, eval₂_X_pow, eval₂_one] using h

theorem zeta_ne_zero (s : ℕ) : zeta s ≠ 0 := by
  intro hz
  have hn : Nn s ≠ 0 := pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)
  have h := zeta_pow_Nn s
  rw [hz, zero_pow hn] at h
  exact (neg_ne_zero.mpr one_ne_zero) h.symm

theorem cconj_zeta (s : ℕ) : cconj s (zeta s) = (zeta s)⁻¹ := by
  have hc : cconj s (zeta s) = zeta s ^ (2 * Nn s - 1) :=
    AdjoinRoot.liftAlgHom_root (cyc s) _ _ _
  have hn : 0 < Nn s := by unfold Nn; positivity
  rw [hc, ← one_div]
  apply (eq_div_iff (zeta_ne_zero s)).2
  rw [← pow_succ, show 2 * Nn s - 1 + 1 = Nn s + Nn s by omega,
    pow_add, zeta_pow_Nn]
  simp

theorem zeta_pow_half_period {q s : ℕ} (hq : q % 4 = 3)
    (hs : s = padicValNat 2 (q + 1)) : zeta s ^ ((q + 1) / 2) = -1 := by
  let m := Nat.divMaxPow (q + 1) 2
  have hm : ¬2 ∣ m := Nat.not_dvd_divMaxPow (by decide : 1 < 2) (by omega)
  have ho : Odd m := Nat.odd_iff.mpr (by omega)
  have hfac : m * 2 ^ s = q + 1 := by
    rw [hs]
    exact Nat.divMaxPow_mul_pow_padicValNat 2 (q + 1)
  cases s with
  | zero =>
    simp only [pow_zero, mul_one] at hfac
    have := Nat.odd_iff.mp ho
    omega
  | succ k =>
    have hd : 2 * (2 ^ k * m) = q + 1 := by
      simpa only [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hfac
    have hh : (q + 1) / 2 = Nn (k + 1) * m := by
      change (q + 1) / 2 = 2 ^ k * m
      omega
    rw [hh, pow_mul, zeta_pow_Nn, ho.neg_one_pow]

theorem Yr_odd {q s : ℕ} (hq : q % 4 = 3) (hs : s = padicValNat 2 (q + 1))
    (r : ℕ) : Yr s (r + (q + 1)) = -Yr s r := by
  have he : q + 1 = 2 * ((q + 1) / 2) := by omega
  have hp : (r + (q + 1)) % 2 = r % 2 := by
    conv_lhs => rw [he]
    exact Nat.add_mul_mod_self_left _ _ _
  have hd : (r + (q + 1)) / 2 = r / 2 + (q + 1) / 2 := by
    conv_lhs => rw [he]
    exact Nat.add_mul_div_left _ _ (by decide)
  by_cases hr : r % 2 = 0 <;>
    simp [Yr, hp, hd, hr, pow_add, zeta_pow_half_period hq hs]

end PPSq

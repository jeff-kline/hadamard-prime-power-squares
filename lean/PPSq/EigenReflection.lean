import PPSq.Defs

/-! Conjugation of the two coordinates of the zeroth row of `C Y`. -/

open Finset

noncomputable section

namespace PPSq

/-- Reverse the row index about `q + 1` to conjugate the even and odd sums. -/
theorem eigen_row_reflection {q s : ℕ} (hq : q % 4 = 3)
    (hζ : zeta s ^ ((q + 1) / 2) = -1) (hinv : cconj s (zeta s) = (zeta s)⁻¹)
    (c : ℕ → ℤ) (hc0 : c 0 = 0)
    (hc : ∀ j, j ≤ q + 1 → c (q + 1 - j) = (-1 : ℤ) ^ j * c j) :
    let μ := ∑ j : Fin (q + 1), c j.val • Yr s j.val
    cconj s μ.1 = -μ.1 ∧ cconj s μ.2 = zeta s * μ.2 := by
  classical
  let t : ℕ → HQ s := fun j => c j • Yr s j
  have hpow (a b : ℕ) (hab : a + b = (q + 1) / 2) :
      cconj s (zeta s ^ a) = -(zeta s ^ b) := by
    have hp : zeta s ^ a * zeta s ^ b = -1 := by rw [← pow_add, hab, hζ]
    have ha : zeta s ^ a ≠ 0 := by
      intro hz
      norm_num [hz] at hp
    rw [map_pow, hinv, inv_pow]
    apply mul_left_cancel₀ ha
    rw [mul_inv_cancel₀ ha, mul_neg, hp, neg_neg]
  have hterm (j : ℕ) (hj : j ≤ q + 1) :
      cconj s (t j).1 = -(t (q + 1 - j)).1 ∧
      cconj s (t j).2 = zeta s * (t (q + 1 - j)).2 := by
    by_cases he : j % 2 = 0
    · have hr : (q + 1 - j) % 2 = 0 := by omega
      have hcoef : c (q + 1 - j) = c j := by
        rw [hc j hj, neg_one_pow_eq_pow_mod_two, he, pow_zero, one_mul]
      have hp := hpow (j / 2) ((q + 1 - j) / 2) (by omega)
      constructor
      · simp only [t, Yr, if_pos he, if_pos hr, hcoef, Prod.smul_fst,
          map_zsmul, hp, smul_neg]
      · simp [t, Yr, he, hr, Prod.smul_snd]
    · have hr : (q + 1 - j) % 2 ≠ 0 := by omega
      have ho : j % 2 = 1 := by omega
      have hcoef : c (q + 1 - j) = -c j := by
        rw [hc j hj, neg_one_pow_eq_pow_mod_two, ho, pow_one, neg_one_mul]
      have hp := hpow (j / 2) (((q + 1 - j) / 2) + 1) (by omega)
      rw [pow_succ] at hp
      constructor
      · simp [t, Yr, he, hr, Prod.smul_fst]
      · simp only [t, Yr, if_neg he, if_neg hr, hcoef, Prod.smul_snd, map_zsmul, hp]
        simp only [zsmul_eq_mul, Int.cast_neg]
        ring
  -- The extra endpoint has coefficient zero, and makes the range symmetric.
  have hcend : c (q + 1) = 0 := by simpa [hc0] using hc 0 (Nat.zero_le _)
  have htend : t (q + 1) = 0 := by simp [t, hcend]
  have hsum : (∑ j : Fin (q + 1), c j.val • Yr s j.val) =
      ∑ j ∈ range (q + 1 + 1), t j := by
    rw [sum_range_succ, htend, add_zero]
    exact Fin.sum_univ_eq_sum_range t _
  have href (f : ℕ → Lz s) :
      (∑ j ∈ range (q + 1 + 1), f (q + 1 - j)) =
        ∑ j ∈ range (q + 1 + 1), f j := by
    simpa using sum_range_reflect f (q + 1 + 1)
  dsimp only
  rw [hsum]
  simp only [Prod.fst_sum, Prod.snd_sum, map_sum]
  constructor
  · calc
      _ = ∑ j ∈ range (q + 1 + 1), -(t (q + 1 - j)).1 := by
        apply sum_congr rfl
        intro j hj
        exact (hterm j (by have h := mem_range.mp hj; omega)).1
      _ = _ := by rw [sum_neg_distrib, href (fun j => (t j).1)]
  · calc
      _ = ∑ j ∈ range (q + 1 + 1), zeta s * (t (q + 1 - j)).2 := by
        apply sum_congr rfl
        intro j hj
        exact (hterm j (by have h := mem_range.mp hj; omega)).2
      _ = _ := by rw [← mul_sum, href (fun j => (t j).2)]

end PPSq

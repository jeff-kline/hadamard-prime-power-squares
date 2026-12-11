import PPSq.Statements
import PPSq.FourierCharacter

noncomputable section

namespace PPSq

/-- A Gauss sum whose square is a negative real number is purely imaginary. -/
theorem fourierGauss_star {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 3) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) :
    star (fourierGauss ψ) = -fourierGauss ψ := by
  let g := fourierGauss ψ
  have hg : g ^ 2 = -(Fintype.card F : ℂ) := fourierGauss_sq hq ψ hψ
  have hr := congrArg Complex.re hg
  have hi := congrArg Complex.im hg
  simp only [sq, Complex.mul_re, Complex.neg_re, Complex.natCast_re] at hr
  simp only [sq, Complex.mul_im, Complex.neg_im, Complex.natCast_im, neg_zero] at hi
  have hpos : 0 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have him : g.im ≠ 0 := by
    intro h
    rw [h] at hr
    nlinarith [sq_nonneg g.re]
  have hz : g.re * g.im = 0 := by linarith only [hi, mul_comm g.re g.im]
  have hre : g.re = 0 := (mul_eq_zero.mp hz).resolve_right him
  change star g = -g
  apply Complex.ext <;> simp [Complex.star_def, hre]

private theorem phi_complex_dot (s : ℕ) (hs : 2 ≤ s) (v w : HQ s) :
    ∑ c, (Phi c v : ℂ) * (Phi c w : ℂ) = (Bform v w : ℂ) := by
  simpa only [Rat.cast_sum, Rat.cast_mul] using
    congrArg (fun x : ℚ => (x : ℂ)) (Phi_dot s hs v w)

theorem flat_scaled_dot (s : ℕ) (hs : 2 ≤ s) (q : ℕ) (v w : HQ s) :
    ∑ c, star ((q : ℂ) * (Phi c v : ℂ)) * ((q : ℂ) * (Phi c w : ℂ)) =
      (((q : ℚ) ^ 2 * Bform v w : ℚ) : ℂ) := by
  calc
    _ = ∑ c, (q : ℂ) ^ 2 * ((Phi c v : ℂ) * (Phi c w : ℂ)) := by
      apply Finset.sum_congr rfl
      intro c _
      simp only [star_mul, star_natCast, star_ratCast]
      ring
    _ = _ := by rw [← Finset.mul_sum, phi_complex_dot s hs]; push_cast <;> rfl

/-- Hermitian product of the even and odd Fourier terms. The mixed pairings cancel. -/
theorem flat_mixed_dot (s : ℕ) (hs : 2 ≤ s) (q : ℕ) (k : ℤ) (hk : k = 1 ∨ k = -1)
    (g : ℂ) (hg : g ^ 2 = -(q : ℂ)) (hgstar : star g = -g)
    (a b d e : HQ s) (hmix : Bform a e = Bform b d) :
    ∑ c, star ((q : ℂ) * k * (Phi c a : ℂ) + g * (Phi c b : ℂ)) *
        ((q : ℂ) * k * (Phi c d : ℂ) + g * (Phi c e : ℂ)) =
      (((q : ℚ) ^ 2 * Bform a d + (q : ℚ) * Bform b e : ℚ) : ℂ) := by
  let h := (q : ℂ) * k
  have hsq : h ^ 2 = (q : ℂ) ^ 2 := by rcases hk with rfl | rfl <;> simp [h]
  have hstar : star h = h := by simp [h, mul_comm]
  have pair (x y z w : ℚ) :
      star (h * (x : ℂ) + g * (y : ℂ)) * (h * (z : ℂ) + g * (w : ℂ)) =
      (q : ℂ)^2 * ((x : ℂ) * z) + (q : ℂ) * ((y : ℂ) * w) +
        h * g * ((x : ℂ) * w - (y : ℂ) * z) := by
    simp only [star_add, star_mul, hstar, star_ratCast, hgstar]
    linear_combination ((x : ℂ) * z) * hsq - ((y : ℂ) * w) * hg
  change (∑ c, star (h * (Phi c a : ℂ) + g * (Phi c b : ℂ)) *
      (h * (Phi c d : ℂ) + g * (Phi c e : ℂ))) = _
  simp_rw [pair]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    phi_complex_dot s hs, hmix, sub_self, mul_zero, add_zero]
  push_cast <;> rfl


end PPSq

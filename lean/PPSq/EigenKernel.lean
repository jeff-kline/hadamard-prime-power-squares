import PPSq.Defs

namespace PPSq

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Reflection of the zeroth row. Shifting both indices by j reaches the
scalar representative at exponent q+1; its character and the determinant
swap each contribute a minus sign. -/
theorem eigen_kernel_reflect (hq : Fintype.card F % 4 = 3) (z : F × F)
    {c : F} (hc : eta c = -1) (hn : gpow z (Fintype.card F + 1) = (c, 0))
    (hs : ∀ r t, eta (det (gpow z (r+1)) (gpow z (t+1))) =
      -eta (det (gpow z r) (gpow z t)))
    (j : ℕ) (hj : j ≤ Fintype.card F + 1) :
    eta (det (gpow z 0) (gpow z (Fintype.card F + 1 - j))) =
      (-1 : ℤ)^j * eta (det (gpow z 0) (gpow z j)) := by
  let D := Fintype.card F + 1
  let K (r t : ℕ) := eta (det (gpow z r) (gpow z t))
  have shift (r t k : ℕ) : K (r+k) (t+k) = (-1 : ℤ)^k * K r t := by
    induction k with
    | zero => simp
    | succ k ih =>
      change K ((r+k)+1) ((t+k)+1) = (-1 : ℤ)^(k+1) * K r t
      rw [show K ((r+k)+1) ((t+k)+1) = -K (r+k) (t+k) from hs _ _, ih, pow_succ]
      ring
  have edge : K j D = K 0 j := by
    have hd : det (gpow z j) (c, 0) = (c * (-1)) * det (gpow z 0) (gpow z j) := by
      simp [det, gpow]
      <;> ring
    have hm : quadraticChar F (-1) = -1 :=
      quadraticChar_neg_one_iff_not_isSquare.mpr (fun h => FiniteField.isSquare_neg_one_iff.mp h hq)
    change eta (det (gpow z j) (gpow z (Fintype.card F + 1))) = _
    rw [hn, hd]
    change quadraticChar F ((c * (-1)) * _) = quadraticChar F _
    rw [map_mul, map_mul, show quadraticChar F c = -1 from hc, hm]
    ring
  have h := shift 0 (D-j) j
  rw [Nat.zero_add, Nat.sub_add_cancel hj, edge] at h
  change K 0 (D-j) = (-1 : ℤ)^j * K 0 j
  rw [h, ← mul_assoc, ← mul_pow]
  simp

end PPSq

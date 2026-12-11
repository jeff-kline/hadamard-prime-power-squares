import PPSq.EigenPeriod

/-! The coordinates and multiplication laws of the quaternion trace form. -/

open Finset

noncomputable section

namespace PPSq

local instance (s : ℕ) : CharZero (Lz s) := algebraRat.charZero (Lz s)

theorem cconj_cconj (s : ℕ) (x : Lz s) : cconj s (cconj s x) = x := by
  have h : (cconj s).comp (cconj s) = AlgHom.id ℚ (Lz s) := by
    apply AdjoinRoot.algHom_ext
    change cconj s (cconj s (zeta s)) = zeta s
    rw [cconj_zeta, map_inv₀, cconj_zeta, inv_inv]
  exact AlgHom.congr_fun h x

theorem j_sq (s : ℕ) (hs : 2 ≤ s) : (zeta s ^ (Nn s / 2)) ^ 2 = -1 := by
  have h : Nn s = 2 ^ (s - 2) * 2 := by
    unfold Nn
    rw [show s - 1 = (s - 2) + 1 by omega, pow_succ]
  rw [← pow_mul, show Nn s / 2 * 2 = Nn s by omega, zeta_pow_Nn]

theorem cconj_j (s : ℕ) (hs : 2 ≤ s) :
    cconj s (zeta s ^ (Nn s / 2)) = -(zeta s ^ (Nn s / 2)) := by
  rw [map_pow, cconj_zeta, inv_pow, ← one_div]
  apply (div_eq_iff (pow_ne_zero _ (zeta_ne_zero s))).2
  rw [neg_mul, ← sq, j_sq s hs, neg_neg]

private def qreal {s : ℕ} (x : Lz s) : Lz s := (x + cconj s x) / 2

private def qimag {s : ℕ} (x : Lz s) : Lz s :=
  (x - cconj s x) / (2 * zeta s ^ (Nn s / 2))

private theorem qreal_fixed (s : ℕ) (x : Lz s) : cconj s (qreal x) = qreal x := by
  simp only [qreal, map_div₀, map_ofNat, map_add, cconj_cconj]
  rw [add_comm (cconj s x) x]

private theorem qimag_fixed (s : ℕ) (hs : 2 ≤ s) (x : Lz s) :
    cconj s (qimag x) = qimag x := by
  simp only [qimag, map_div₀, map_sub, map_mul, map_ofNat, cconj_j s hs, cconj_cconj, mul_neg]
  have hd : 2 * zeta s ^ (Nn s / 2) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (zeta_ne_zero s))
  apply (div_eq_div_iff (neg_ne_zero.mpr hd) hd).2
  ring

private theorem kcoord_fixed (s : ℕ) (hs : 2 ≤ s) (v : HQ s) (e : Fin 4) :
    cconj s (kcoord v e) = kcoord v e := by
  fin_cases e
  · exact qreal_fixed s v.1
  · exact qreal_fixed s v.2
  · exact qimag_fixed s hs v.1
  · change cconj s (-qimag v.2) = -qimag v.2
    rw [map_neg, qimag_fixed s hs]

private theorem qparts_pair (s : ℕ) (hs : 2 ≤ s) (x y : Lz s) :
    qreal x * qreal y + qimag x * qimag y =
      (cconj s x * y + x * cconj s y) / 2 := by
  let j := zeta s ^ (Nn s / 2)
  have hj : (2 * j) * (2 * j) = -4 := calc
    (2 * j) * (2 * j) = 4 * j ^ 2 := by ring
    _ = -4 := by rw [show j ^ 2 = -1 from j_sq s hs]; ring
  change (x + cconj s x) / 2 * ((y + cconj s y) / 2) +
    ((x - cconj s x) / (2 * j)) * ((y - cconj s y) / (2 * j)) = _
  rw [div_mul_div_comm (x - cconj s x) (2 * j) (y - cconj s y) (2 * j), hj]
  ring

private theorem hinner_coords (s : ℕ) (hs : 2 ≤ s) (v w : HQ s) :
    hinner v w = ∑ e, kcoord v e * kcoord w e := by
  calc
    hinner v w =
        (qreal v.1 * qreal w.1 + qimag v.1 * qimag w.1) +
        (qreal v.2 * qreal w.2 + qimag v.2 * qimag w.2) := by
      rw [qparts_pair s hs, qparts_pair s hs]
      simp only [hinner, hre, hconj, hmul, map_sub, map_mul, map_neg, cconj_cconj]
      ring
    _ = _ := by
      rw [Fin.sum_univ_four]
      change _ = qreal v.1 * qreal w.1 + qreal v.2 * qreal w.2 +
        qimag v.1 * qimag w.1 + (-qimag v.2) * (-qimag w.2)
      ring

private theorem trace_rat_mul (s : ℕ) (r : ℚ) (x : Lz s) :
    Algebra.trace ℚ (Lz s) ((r : Lz s) * x) = r * Algebra.trace ℚ (Lz s) x := by
  have ht := (Algebra.trace ℚ (Lz s)).map_smul r x
  first
  | simpa only [smul_eq_mul, Rat.cast_id] using
      map_ratCast_smul (Algebra.trace ℚ (Lz s)) (Lz s) ℚ r x
  | simpa only [Rat.smul_def, Rat.cast_id] using ht
  | have hr (f : ℚ →+* Lz s) : f r = (r : Lz s) := by
      first
      | exact eq_ratCast f r
      | exact (eq_ratCast f r).trans (eq_ratCast (AdjoinRoot.of (cyc s)) r).symm
    simp only [Algebra.smul_def, Algebra.algebraMap_self_apply] at ht
    refine Eq.trans ?_ ht
    exact congrArg (fun z : Lz s => Algebra.trace ℚ (Lz s) (z * x)) (hr _).symm

/-- Expand one factor of each of the four coordinate pairings in the trace-dual basis. -/
theorem phi_dot_of_span (s : ℕ) (hs : 2 ≤ s)
    (hspan : ∀ x : Lz s, cconj s x = x →
      x = ∑ m : Fin (Nn s / 2),
        ((Algebra.trace ℚ (Lz s) (gam s * x * bvec s ((m : ℕ) + 1)) / 2 : ℚ) : Lz s) *
          bvec s ((m : ℕ) + 1))
    (v w : HQ s) : ∑ c, Phi c v * Phi c w = Bform v w := by
  classical
  rw [Fintype.sum_prod_type_right, Bform, hinner_coords s hs, Finset.mul_sum, map_sum,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  symm
  have hw := hspan (kcoord w e) (kcoord_fixed s hs w e)
  change kcoord w e = ∑ m : Fin (Nn s / 2),
    (Phi (m, e) w : Lz s) * bvec s ((m : ℕ) + 1) at hw
  rw [← mul_assoc]
  calc
    _ = Algebra.trace ℚ (Lz s) (gam s * kcoord v e *
        (∑ m : Fin (Nn s / 2), (Phi (m, e) w : Lz s) * bvec s ((m : ℕ) + 1))) / 2 :=
      congrArg (fun z => Algebra.trace ℚ (Lz s) (gam s * kcoord v e * z) / 2) hw
    _ = _ := by
      rw [Finset.mul_sum, map_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro m _
      rw [show gam s * kcoord v e * ((Phi (m, e) w : Lz s) * bvec s ((m : ℕ) + 1)) =
        (Phi (m, e) w : Lz s) * (gam s * kcoord v e * bvec s ((m : ℕ) + 1)) by ring,
        trace_rat_mul]
      change Phi (m, e) w * _ / 2 =
        (Algebra.trace ℚ (Lz s) (gam s * kcoord v e * bvec s ((m : ℕ) + 1)) / 2) * Phi (m, e) w
      ring

private theorem hinner_left (s : ℕ) (u v w : HQ s) :
    hinner (hmul u v) (hmul u w) = hnorm u * hinner v w := by
  simp only [hinner, hre, hconj, hmul, hnorm, map_add, map_sub, map_mul, map_neg, cconj_cconj]
  ring

private theorem hinner_right (s : ℕ) (v w a : HQ s) :
    hinner (hmul v a) (hmul w a) = hnorm a * hinner v w := by
  simp only [hinner, hre, hconj, hmul, hnorm, map_add, map_sub, map_mul, map_neg, cconj_cconj]
  ring

theorem Bform_mul_of_norms (s : ℕ) (u v w a : HQ s) (nu na : ℚ)
    (hu : hnorm u = (nu : Lz s)) (ha : hnorm a = (na : Lz s)) :
    Bform (hmul (hmul u v) a) (hmul (hmul u w) a) = nu * na * Bform v w := by
  unfold Bform
  rw [hinner_right, hinner_left, hu, ha,
    show gam s * ((na : Lz s) * ((nu : Lz s) * hinner v w)) =
      (nu : Lz s) * ((na : Lz s) * (gam s * hinner v w)) by ring,
    trace_rat_mul, trace_rat_mul]
  ring

end PPSq

import PPSq.Defs

/-! The character sum for the square of the line matrix in Lemma 5. -/

noncomputable section

namespace PPSq

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem lineSq_det_self (a : F × F) : det a a = 0 := by
  simp [det, mul_comm]

private theorem lineSq_det_smul_left (a b : F × F) (c : F) :
    det (c • a) b = c * det a b := by
  change c * a.1 * b.2 - c * a.2 * b.1 = c * (a.1 * b.2 - a.2 * b.1)
  ring

private theorem lineSq_det_smul_right (a b : F × F) (c : F) :
    det a (c • b) = c * det a b := by
  change a.1 * (c * b.2) - a.2 * (c * b.1) = c * (a.1 * b.2 - a.2 * b.1)
  ring

private theorem lineSq_proportional {a b : F × F} (hb : b ≠ 0) (hd : det a b = 0) :
    ∃ c : F, a = c • b := by
  have h : a.1 * b.2 = a.2 * b.1 := sub_eq_zero.mp hd
  by_cases hb₁ : b.1 = 0
  · have hb₂ : b.2 ≠ 0 := fun h₂ => hb (Prod.ext hb₁ h₂)
    refine ⟨a.2 / b.2, Prod.ext ?_ ?_⟩
    · change a.1 = a.2 / b.2 * b.1
      rw [div_mul_eq_mul_div₀, eq_div_iff hb₂]
      exact h
    · exact (div_mul_cancel₀ _ hb₂).symm
  · refine ⟨a.1 / b.1, Prod.ext ?_ ?_⟩
    · exact (div_mul_cancel₀ _ hb₁).symm
    · change a.2 = a.1 / b.1 * b.2
      rw [div_mul_eq_mul_div₀, eq_div_iff hb₁]
      exact h.symm

private theorem lineSq_card_other {n : ℕ} (j : Fin (n + 1)) :
    Fintype.card {k : Fin (n + 1) // k ≠ j} = n := by
  have h := Fintype.card_congr (Equiv.optionSubtypeNe j)
  rw [Fintype.card_option, Fintype.card_fin] at h
  omega

private theorem lineSq_character_ratio (x y : F) (hy : y ≠ 0) :
    eta x * eta y = eta (x / y) := by
  have h : x / y * y ^ 2 = x * y := by
    rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hy]
  change quadraticChar F x * quadraticChar F y = quadraticChar F (x / y)
  rw [← map_mul, ← h, map_mul, quadraticChar_sq_one' hy, mul_one]

private abbrev LineSqIndex (F : Type*) [Fintype F] := Fin (Fintype.card F + 1)

private theorem lineSq_diagonal (v : LineSqIndex F → F × F)
    (hind : ∀ {i j}, i ≠ j → det (v i) (v j) ≠ 0)
    (hminus : quadraticChar F (-1) = -1) (i : LineSqIndex F) :
    (∑ k, eta (det (v i) (v k)) * eta (det (v k) (v i))) = -(Fintype.card F : ℤ) := by
  have hzero : eta (0 : F) = 0 := quadraticChar_zero
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i, lineSq_det_self, hzero, zero_mul, zero_add]
  calc
    _ = ∑ _ : {k // k ≠ i}, (-1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro k _
      have hswap : det (v i) (v k.val) = (-1 : F) * det (v k.val) (v i) := by
        unfold det
        ring
      change quadraticChar F (det (v i) (v k.val)) * quadraticChar F (det (v k.val) (v i)) = -1
      rw [hswap, map_mul, hminus, mul_assoc, ← pow_two, quadraticChar_sq_one (hind k.property),
        mul_one]
    _ = _ := by simp [lineSq_card_other i]

private theorem lineSq_off_diagonal (v : LineSqIndex F → F × F)
    (hcover : ∀ x : F × F, x ≠ 0 → ∃ k, ∃ c : F, c ≠ 0 ∧ x = c • v k)
    (hind : ∀ {i j}, i ≠ j → det (v i) (v j) ≠ 0) (hchar : ringChar F ≠ 2)
    (i j : LineSqIndex F) (hij : i ≠ j) :
    (∑ k, eta (det (v i) (v k)) * eta (det (v k) (v j))) = 0 := by
  -- All lines except `j` have a finite slope in the basis `v i, v j`.
  let slope (k : {k // k ≠ j}) := det (v i) (v k.val) / det (v k.val) (v j)
  have hsur : Function.Surjective slope := by
    intro t
    let y := v i + t • v j
    have hyj : det y (v j) = det (v i) (v j) := by
      change ((v i).1 + t * (v j).1) * (v j).2 - ((v i).2 + t * (v j).2) * (v j).1 = _
      unfold det
      ring
    have hiy : det (v i) y = t * det (v i) (v j) := by
      change (v i).1 * ((v i).2 + t * (v j).2) - (v i).2 * ((v i).1 + t * (v j).1) = _
      unfold det
      ring
    have hy : y ≠ 0 := by
      intro h
      apply hind hij
      rw [← hyj, h]
      simp [det]
    obtain ⟨k, c, hc, hkc⟩ := hcover y hy
    have hk : k ≠ j := by
      rintro rfl
      apply hind hij
      rw [← hyj, hkc, lineSq_det_smul_left, lineSq_det_self, mul_zero]
    refine ⟨⟨k, hk⟩, ?_⟩
    change det (v i) (v k) / det (v k) (v j) = t
    calc
      _ = det (v i) y / det y (v j) := by
        rw [hkc, lineSq_det_smul_left, lineSq_det_smul_right, mul_div_mul_left _ _ hc]
      _ = t := by rw [hyj, hiy, mul_div_cancel_right₀ _ (hind hij)]
  have hbij := (Fintype.bijective_iff_surjective_and_card slope).2 ⟨hsur, lineSq_card_other j⟩
  have hzero : eta (0 : F) = 0 := quadraticChar_zero
  rw [Fintype.sum_eq_add_sum_subtype_ne _ j, lineSq_det_self, hzero, mul_zero, zero_add]
  calc
    _ = ∑ k : {k // k ≠ j}, eta (slope k) := by
      apply Finset.sum_congr rfl
      intro k _
      exact lineSq_character_ratio _ _ (hind k.property)
    _ = ∑ t : F, eta t := hbij.sum_comp _
    _ = 0 := quadraticChar_sum_zero hchar

/-- The line-representative and norm conclusions imply the square identity of Lemma 5. -/
theorem Cmat_mul_self_of_lines (hq : Fintype.card F % 4 = 3) {z : F × F}
    (hlines : ∀ x : F × F, x ≠ 0 →
      ∃! i : Fin (Fintype.card F + 1), ∃ c : F, c ≠ 0 ∧ x = c • gpow z i)
    (hnorm : ∃ c : F, eta c = -1 ∧ (∀ t : F, t ≠ 0 → ∃ k : ℕ, c ^ k = t) ∧
      gpow z (Fintype.card F + 1) = (c, 0)) :
    Cmat z * Cmat z = -((Fintype.card F : ℤ) • (1 : Matrix _ _ ℤ)) := by
  let v (i : LineSqIndex F) := gpow z i
  obtain ⟨c, hc, _, hpow⟩ := hnorm
  have hc0 : c ≠ 0 := by
    intro h
    have hz : eta (0 : F) = 0 := quadraticChar_zero
    rw [h, hz] at hc
    norm_num at hc
  have hv : ∀ i, v i ≠ 0 := by
    intro i hi
    have htail : ∀ n : ℕ, gpow z (i.val + n) = 0 := by
      intro n
      induction n with
      | zero => exact hi
      | succ n ih =>
        change gmul (gpow z (i.val + n)) z = 0
        rw [ih]
        apply Prod.ext <;> simp [gmul]
    have h := htail (Fintype.card F + 1 - i.val)
    rw [Nat.add_sub_of_le i.isLt.le, hpow] at h
    exact hc0 (congrArg Prod.fst h)
  have hind : ∀ {i j}, i ≠ j → det (v i) (v j) ≠ 0 := by
    intro i j hij hd
    obtain ⟨d, hd⟩ := lineSq_proportional (hv j) hd
    have hd0 : d ≠ 0 := by
      intro h
      exact hv i (by simpa [h] using hd)
    apply hij
    exact (hlines (v i) (hv i)).unique (y₁ := i) (y₂ := j) ⟨1, one_ne_zero, (one_smul F _).symm⟩
      ⟨d, hd0, hd⟩
  have hns : ¬IsSquare (-1 : F) := fun h => (FiniteField.isSquare_neg_one_iff.mp h) hq
  have hchar : ringChar F ≠ 2 := fun h => hns (FiniteField.isSquare_of_char_two h _)
  ext i j
  rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.smul_apply]
  by_cases hij : i = j
  · subst j
    simpa [Cmat, v, Matrix.one_apply_eq, zsmul_eq_mul] using
      lineSq_diagonal v hind (quadraticChar_neg_one_iff_not_isSquare.mpr hns) i
  · simpa [Cmat, v, Matrix.one_apply_ne hij] using
      lineSq_off_diagonal v (fun x hx => (hlines x hx).exists) hind hchar i j hij

end PPSq

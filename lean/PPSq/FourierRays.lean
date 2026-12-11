import PPSq.PlanePowers
import PPSq.EigenPeriod

/-! Coordinates on the nonzero rays and their quadratic-character action. -/

noncomputable section

namespace PPSq

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {z : F × F}

theorem fourier_ray_cases (hq : Fintype.card F % 4 = 3) (hz : IsGen z) (y : F × F)
    (hy : y ≠ 0) :
    ∃ i : Fin (Fintype.card F + 1), ∃ u : Fˣ, y = (u : F) • gpow z i := by
  obtain ⟨i, a, ha, he⟩ := (gpow_lines_plane hq hz y hy).exists
  exact ⟨i, Units.mk0 a ha, he⟩

private def fourierRayPoint (z : F × F) : Option (Fin (Fintype.card F + 1) × Fˣ) → F × F
  | none => 0
  | some (i, u) => (u : F) • gpow z i

private theorem fourierRayPoint_bijective (hq : Fintype.card F % 4 = 3) (hz : IsGen z) :
    Function.Bijective (fourierRayPoint z) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨?_, ?_⟩
  · intro y
    by_cases hy : y = 0
    · exact ⟨none, hy.symm⟩
    obtain ⟨i, u, hi⟩ := fourier_ray_cases hq hz y hy
    exact ⟨some (i, u), hi.symm⟩
  · simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    rw [Fintype.card_eq_card_units_add_one F]
    ring

theorem fourier_ray_ne_zero (hq : Fintype.card F % 4 = 3) (hz : IsGen z)
    (i : Fin (Fintype.card F + 1)) (u : Fˣ) : (u : F) • gpow z i ≠ 0 := by
  intro he
  have h : some (i, u) = none := (fourierRayPoint_bijective hq hz).injective he
  cases h

theorem fourier_ray_sum (hq : Fintype.card F % 4 = 3) (hz : IsGen z)
    {M : Type*} [AddCommMonoid M] (f : F × F → M) :
    ∑ x, f x = f 0 + ∑ i : Fin (Fintype.card F + 1), ∑ u : Fˣ, f ((u : F) • gpow z i) := by
  classical
  rw [← (fourierRayPoint_bijective hq hz).sum_comp f, Fintype.sum_option, Fintype.sum_prod_type] <;> rfl

theorem fourier_det_smul_left (a b : F × F) (c : F) :
    det (c • a) b = c * det a b := by
  change c * a.1 * b.2 - c * a.2 * b.1 = c * (a.1 * b.2 - a.2 * b.1)
  ring

theorem fourier_det_smul_right (a b : F × F) (c : F) :
    det a (c • b) = c * det a b := by
  change a.1 * (c * b.2) - a.2 * (c * b.1) = c * (a.1 * b.2 - a.2 * b.1)
  ring

private theorem ray_proportional {a b : F × F} (hb : b ≠ 0) (hd : det a b = 0) :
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

theorem fourier_ray_det (hq : Fintype.card F % 4 = 3) (hz : IsGen z)
    (i : Fin (Fintype.card F + 1)) (u : Fˣ) (r : Fin (Fintype.card F + 1)) :
    det ((u : F) • gpow z i) (gpow z r) = 0 ↔ r = i := by
  constructor
  · intro he
    have hr : gpow z r ≠ 0 := by simpa using fourier_ray_ne_zero hq hz r 1
    obtain ⟨c, hc⟩ := ray_proportional hr he
    have hi := fourier_ray_ne_zero hq hz i u
    have hc0 : c ≠ 0 := fun h => hi (by simpa only [h, zero_smul] using hc)
    exact (gpow_lines_plane hq hz _ hi).unique (y₁ := r) (y₂ := i) ⟨c, hc0, hc⟩
      ⟨(u : F), u.ne_zero, rfl⟩
  · rintro rfl
    rw [fourier_det_smul_left]
    simp [det, mul_comm]

private theorem ray_gpow_blocks {c : F} {m : ℕ}
    (hc : gpow z m = (c, 0)) (r k : ℕ) :
    gpow z (m * k + r) = c ^ k • gpow z r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, show m * k + m + r = m + (m * k + r) by ac_rfl,
      gpow_add_scalar_period hc, ih, smul_smul, pow_succ']

private theorem ray_odd_blocks {M : Type*} [AddCommGroup M] {m : ℕ} (f : ℕ → M)
    (hf : ∀ n, f (n + m) = -f n) (r k : ℕ) :
    f (m * k + r) = ((-1 : ℤ) ^ k) • f r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, show m * k + m + r = (m * k + r) + m by ac_rfl,
      hf, ih, pow_succ', neg_one_mul, neg_smul]

/-- Division of the chosen exponent by the line period recovers the unique ray
and its scalar. Both factors pick up the quadratic character of that scalar. -/
theorem fourier_ray_values (hq : Fintype.card F % 4 = 3) {s : ℕ}
    (hs : s = padicValNat 2 (Fintype.card F + 1)) (hz : IsGen z) {σ : ℕ → ℤ}
    (hσ : IsAdmSigma (Fintype.card F) s σ) (r : Fin (Fintype.card F + 1)) (u : Fˣ) :
    Yr s (expo z ((u : F) • gpow z r)) = eta (u : F) • Yr s r ∧
    σ (expo z ((u : F) • gpow z r)) = eta (u : F) * σ r := by
  classical
  let m := Fintype.card F + 1
  let x := (u : F) • gpow z r
  let n := expo z x
  let k := n / m
  let i : Fin m := ⟨n % m, Nat.mod_lt _ (Nat.succ_pos _)⟩
  have hn : m * k + i.val = n := Nat.div_add_mod n m
  have hex := hz x (fourier_ray_ne_zero hq hz r u)
  have hxn : gpow z n = x := by
    change gpow z (expo z x) = x
    rw [expo, dif_pos hex]
    exact Nat.find_spec hex
  obtain ⟨c, hc, _, hp⟩ := gpow_card_add_one_plane hq hz
  have hc0 : c ≠ 0 := by
    rintro rfl
    change quadraticChar F 0 = -1 at hc
    rw [quadraticChar_zero] at hc
    norm_num at hc
  let d := Units.mk0 (c ^ k) (pow_ne_zero _ hc0)
  have he : some (i, d) = some (r, u) := by
    apply (fourierRayPoint_bijective hq hz).injective
    change c ^ k • gpow z i = x
    calc
      _ = gpow z (m * k + i.val) := (ray_gpow_blocks hp i k).symm
      _ = x := (congrArg (gpow z) hn).trans hxn
  have he' := Option.some.inj he
  have hi : i = r := congrArg Prod.fst he'
  have hd : c ^ k = (u : F) := congrArg (fun p : Fin m × Fˣ => (p.2 : F)) he'
  have hu : eta (u : F) = (-1 : ℤ) ^ k := by
    change quadraticChar F (u : F) = _
    rw [← hd, map_pow]
    exact congrArg (fun a : ℤ => a ^ k) hc
  have odd_eval {M : Type} [AddCommGroup M] (f : ℕ → M) (hf : ∀ a, f (a + m) = -f a) :
      f n = eta (u : F) • f r := calc
    _ = f (m * k + i.val) := congrArg f hn.symm
    _ = ((-1 : ℤ) ^ k) • f i := ray_odd_blocks f hf i k
    _ = _ := by rw [hi, hu]
  refine ⟨odd_eval (Yr s) (Yr_odd hq hs), ?_⟩
  change σ n = eta (u : F) * σ r
  exact (odd_eval σ hσ.2.1).trans (Int.zsmul_eq_mul (eta (u : F)) (σ r))

end PPSq

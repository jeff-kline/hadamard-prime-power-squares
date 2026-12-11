import PPSq.Plane

/-! Division of exponents into a line representative and a scalar power. -/

noncomputable section

namespace PPSq

variable {F : Type*} [Field F]

theorem gpow_add_scalar_period {z : F × F} {c : F} {m : ℕ}
    (h : gpow z m = (c, 0)) (r : ℕ) : gpow z (m + r) = c • gpow z r := by
  induction r with
  | zero => simpa [gpow, Prod.smul_mk, smul_eq_mul] using h
  | succ r ih =>
    change gmul (gpow z (m + r)) z = c • gmul (gpow z r) z
    rw [ih]
    apply Prod.ext
    · change (c * (gpow z r).1) * z.1 - (c * (gpow z r).2) * z.2 =
        c * ((gpow z r).1 * z.1 - (gpow z r).2 * z.2)
      ring
    · change (c * (gpow z r).1) * z.2 + (c * (gpow z r).2) * z.1 =
        c * ((gpow z r).1 * z.2 + (gpow z r).2 * z.1)
      ring

private theorem gpow_blocks {z : F × F} {c : F} {m : ℕ}
    (h : gpow z m = (c, 0)) (r k : ℕ) :
    gpow z (m * k + r) = c ^ k • gpow z r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, show m * k + m + r = m + (m * k + r) by ac_rfl,
      gpow_add_scalar_period h, ih, smul_smul, pow_succ']

variable [Fintype F] [DecidableEq F]

private theorem rayExpansion {z : F × F} {c : F} (hz : IsGen z)
    (h : gpow z (Fintype.card F + 1) = (c, 0)) (x : F × F) (hx : x ≠ 0) :
    ∃ (r : Fin (Fintype.card F + 1)) (k : ℕ),
      c ^ k ≠ 0 ∧ c ^ k • gpow z r = x := by
  obtain ⟨n, hn⟩ := hz x hx
  let m := Fintype.card F + 1
  let r : Fin m := ⟨n % m, Nat.mod_lt _ (Nat.succ_pos _)⟩
  let k := n / m
  have he : c ^ k • gpow z r = x := calc
    c ^ k • gpow z r = gpow z (m * (n / m) + n % m) :=
      (gpow_blocks h (n % m) k).symm
    _ = gpow z n := by rw [Nat.div_add_mod]
    _ = x := hn
  exact ⟨r, k, fun hk => hx (by simpa only [hk, zero_smul] using he.symm), he⟩

/-- The extra input `none` accounts for the origin in the cardinality comparison. -/
private def rayPoint (z : F × F) : Option (Fin (Fintype.card F + 1) × Fˣ) → F × F
  | none => 0
  | some (r, u) => (u : F) • gpow z r

private theorem rayPoint_injective {z : F × F} {c : F} (hz : IsGen z)
    (h : gpow z (Fintype.card F + 1) = (c, 0)) : Function.Injective (rayPoint z) := by
  refine ((Fintype.bijective_iff_surjective_and_card (rayPoint z)).2 ?_).1
  constructor
  · intro x
    by_cases hx : x = 0
    · exact ⟨none, hx.symm⟩
    obtain ⟨r, k, hck, he⟩ := rayExpansion hz h x hx
    exact ⟨some (r, Units.mk0 (c ^ k) hck), he⟩
  · simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    rw [Fintype.card_eq_card_units_add_one F]
    ring

private theorem rayCoordinates_unique {z : F × F} (hinj : Function.Injective (rayPoint z))
    {i j : Fin (Fintype.card F + 1)} {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (he : a • gpow z i = b • gpow z j) : i = j ∧ a = b := by
  let u := Units.mk0 a ha
  let v := Units.mk0 b hb
  have hp : some (i, u) = some (j, v) := hinj he
  have hp' := Option.some.inj hp
  exact ⟨congrArg Prod.fst hp', congrArg (fun p : Fin (Fintype.card F + 1) × Fˣ => (p.2 : F)) hp'⟩

theorem gpow_lines_plane (hq : Fintype.card F % 4 = 3) {z : F × F} (hz : IsGen z)
    (x : F × F) (hx : x ≠ 0) :
    ∃! r : Fin (Fintype.card F + 1), ∃ c : F, c ≠ 0 ∧ x = c • gpow z r := by
  have h := gpow_norm_plane hq z
  obtain ⟨r, k, hck, he⟩ := rayExpansion hz h x hx
  refine ⟨r, ⟨_, hck, he.symm⟩, ?_⟩
  rintro j ⟨b, hb, hj⟩
  exact (rayCoordinates_unique (rayPoint_injective hz h) (i := j) (j := r) hb hck
    (hj.symm.trans he.symm)).1

theorem gpow_card_add_one_plane (hq : Fintype.card F % 4 = 3) {z : F × F}
    (hz : IsGen z) :
    ∃ c : F, eta c = -1 ∧ (∀ t : F, t ≠ 0 → ∃ k : ℕ, c ^ k = t) ∧
      gpow z (Fintype.card F + 1) = (c, 0) := by
  let c := z.1 ^ 2 + z.2 ^ 2
  have h : gpow z (Fintype.card F + 1) = (c, 0) := gpow_norm_plane hq z
  have hgen : ∀ t : F, t ≠ 0 → ∃ k : ℕ, c ^ k = t := by
    intro t ht
    have hpair : (t, (0 : F)) ≠ 0 := fun e => ht (congrArg Prod.fst e)
    obtain ⟨r, k, hck, he⟩ := rayExpansion hz h (t, 0) hpair
    have hzero : t • gpow z 0 = (t, 0) := by simp [gpow, Prod.smul_mk, smul_eq_mul]
    exact ⟨k, (rayCoordinates_unique (rayPoint_injective hz h) (i := r) (j := 0)
      hck ht (he.trans hzero.symm)).2⟩
  refine ⟨c, ?_, hgen, h⟩
  apply quadraticChar_neg_one_iff_not_isSquare.mpr
  intro hc
  obtain ⟨k, hk⟩ := hgen (-1) (by simp)
  apply plane_nonsquare hq
  simpa only [hk] using IsSquare.pow k hc

end PPSq

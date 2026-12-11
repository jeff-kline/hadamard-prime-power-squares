import PPSq.Defs

noncomputable section

namespace PPSq

abbrev GaussianPlane (F : Type*) [Field F] := QuadraticAlgebra F (-1) 0

variable {F : Type*} [Field F]

/-- The coordinates used in the statement, viewed in the quadratic algebra. -/
def toPlane (x : F × F) : GaussianPlane F := ⟨x.1, x.2⟩

theorem toPlane_injective : Function.Injective (toPlane (F := F)) :=
  (QuadraticAlgebra.equivProd (-1 : F) 0).symm.injective

@[simp] theorem toPlane_zero : toPlane (0 : F × F) = 0 := rfl

theorem toPlane_gmul (x y : F × F) :
    toPlane (gmul x y) = toPlane x * toPlane y := by
  apply QuadraticAlgebra.ext <;> simp [toPlane, gmul] <;> ring

theorem toPlane_gpow (z : F × F) (r : ℕ) :
    toPlane (gpow z r) = toPlane z ^ r := by
  induction r with
  | zero => rw [pow_zero]; rfl
  | succ r ih => rw [gpow, toPlane_gmul, ih, pow_succ]

instance [Fintype F] : Fintype (GaussianPlane F) :=
  Fintype.ofEquiv (F × F) (QuadraticAlgebra.equivProd (-1 : F) 0).symm

variable [Fintype F]

theorem plane_nonsquare (hq : Fintype.card F % 4 = 3) : ¬ IsSquare (-1 : F) :=
  fun h => FiniteField.isSquare_neg_one_iff.mp h hq

theorem exists_isGen_plane (hq : Fintype.card F % 4 = 3) : ∃ z : F × F, IsGen z := by
  letI : Fact (¬ IsSquare (-1 : F)) := ⟨plane_nonsquare hq⟩
  obtain ⟨u, hu⟩ := IsCyclic.exists_monoid_generator (α := (GaussianPlane F)ˣ)
  refine ⟨((u : GaussianPlane F).re, (u : GaussianPlane F).im), ?_⟩
  intro x hx
  have hx' : toPlane x ≠ 0 :=
    fun h => hx (toPlane_injective (h.trans toPlane_zero.symm))
  obtain ⟨r, hr⟩ := (Submonoid.mem_powers_iff _ _).mp (hu (Units.mk0 (toPlane x) hx'))
  refine ⟨r, toPlane_injective ?_⟩
  rw [toPlane_gpow]
  change (u : GaussianPlane F) ^ r = toPlane x
  simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using
    congrArg (fun v : (GaussianPlane F)ˣ => (v : GaussianPlane F)) hr

/-- Frobenius fixes the ground field and sends the quadratic generator to its negative. -/
private theorem plane_frobenius (hq : Fintype.card F % 4 = 3) (x : GaussianPlane F) :
    x ^ Fintype.card F = star x := by
  let i : GaussianPlane F := QuadraticAlgebra.omega
  have h₂ : i ^ 2 = -1 := by
    rw [sq, QuadraticAlgebra.omega_mul_omega_eq_mk]
    apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have h₄ : i ^ 4 = 1 := by
    calc i ^ 4 = (i ^ 2) ^ 2 := by rw [← pow_mul]
         _ = 1 := by rw [h₂]; norm_num
  have h₃ : i ^ 3 = -i := by rw [pow_succ, h₂, neg_one_mul]
  have hi : star i = -i := by
    apply QuadraticAlgebra.ext <;> simp [i]
  have hΦ : FiniteField.frobeniusAlgHom F (GaussianPlane F) =
      (QuadraticAlgebra.starAlgEquiv (R := F) (a := -1) (b := 0)).toAlgHom := by
    apply QuadraticAlgebra.algHom_ext
    change i ^ Fintype.card F = star i
    have hcard : Fintype.card F = 4 * (Fintype.card F / 4) + 3 := by omega
    rw [hcard, pow_add, pow_mul, h₄, one_pow, one_mul, h₃, hi]
  exact DFunLike.congr_fun hΦ x

theorem gpow_norm_plane (hq : Fintype.card F % 4 = 3) (z : F × F) :
    gpow z (Fintype.card F + 1) = (z.1 ^ 2 + z.2 ^ 2, 0) := by
  apply toPlane_injective
  rw [toPlane_gpow, pow_succ, plane_frobenius hq]
  apply QuadraticAlgebra.ext
  · change (z.1 + 0 * z.2) * z.1 + (-1) * (-z.2) * z.2 = z.1 ^ 2 + z.2 ^ 2
    ring
  · change (z.1 + 0 * z.2) * z.2 + (-z.2) * z.1 + 0 * (-z.2) * z.2 = 0
    ring

end PPSq

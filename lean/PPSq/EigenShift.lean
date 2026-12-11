import PPSq.Defs

/-! The one-step recurrence for the quaternion eigenfunction of Proposition 6. -/

noncomputable section

namespace PPSq

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {M P : Type*} [AddCommGroup M] [AddCommGroup P]

/-- Apply the line-character matrix to a function on the exponents. -/
def eigenApply (z : F × F) (f : ℕ → M) (r : ℕ) : M :=
  ∑ j : Fin (Fintype.card F + 1), eta (det (gpow z r) (gpow z j)) • f j

theorem eigenApply_map (z : F × F) (f : ℕ → M) (g : M →+ P) (r : ℕ) :
    eigenApply z (fun t => g (f t)) r = g (eigenApply z f r) := by
  simp only [eigenApply, map_sum, map_zsmul]

/-- Increasing the exponent exchanges the two components of `Yr` and multiplies
the new first component by `ζ`. -/
private def yrStep (s : ℕ) : HQ s →+ HQ s where
  toFun v := (zeta s * v.2, v.1)
  map_zero' := Prod.ext (mul_zero _) rfl
  map_add' v w := Prod.ext (mul_add _ _ _) rfl

private theorem yrStep_succ (s r : ℕ) : Yr s (r + 1) = yrStep s (Yr s r) := by
  change Yr s (r + 1) = (zeta s * (Yr s r).2, (Yr s r).1)
  by_cases h : r % 2 = 0
  · have hm : (r + 1) % 2 ≠ 0 := by omega
    have hd : (r + 1) / 2 = r / 2 := by omega
    simp [Yr, h, hm, hd]
  · have hm : (r + 1) % 2 = 0 := by omega
    have hd : (r + 1) / 2 = r / 2 + 1 := by omega
    simp [Yr, h, hm, hd, pow_succ, mul_comm]

private theorem yrStep_hmul {s : ℕ} (v μ : HQ s)
    (hA : cconj s μ.1 = -μ.1) (hB : cconj s μ.2 = zeta s * μ.2) :
    hmul (yrStep s v) μ = -yrStep s (hmul v μ) := by
  apply Prod.ext
  · change zeta s * v.2 * μ.1 - v.1 * cconj s μ.2 =
      -(zeta s * (v.1 * μ.2 + v.2 * cconj s μ.1))
    rw [hA, hB]
    ring
  · change zeta s * v.2 * μ.2 + v.1 * cconj s μ.1 =
      -(v.1 * μ.1 - v.2 * cconj s μ.2)
    rw [hA, hB]
    ring

/-- The conjugation identities at exponent zero imply the eigenidentity at
every exponent by the anticommutation of the line matrix with the shift. -/
theorem eigenApply_eigen (s : ℕ) (z : F × F)
    (hshift : ∀ (f : ℕ → HQ s), (∀ t, f (t + (Fintype.card F + 1)) = -f t) →
      ∀ r, eigenApply z f (r + 1) = -eigenApply z (fun t => f (t + 1)) r)
    (hodd : ∀ t, Yr s (t + (Fintype.card F + 1)) = -Yr s t)
    (hA : cconj s (eigenApply z (Yr s) 0).1 = -(eigenApply z (Yr s) 0).1)
    (hB : cconj s (eigenApply z (Yr s) 0).2 = zeta s * (eigenApply z (Yr s) 0).2)
    (r : ℕ) : eigenApply z (Yr s) r = hmul (Yr s r) (eigenApply z (Yr s) 0) := by
  let μ := eigenApply z (Yr s) 0
  change eigenApply z (Yr s) r = hmul (Yr s r) μ
  induction r with
  | zero =>
    change μ = hmul (Yr s 0) μ
    simp [Yr, hmul]
  | succ r ih =>
    have hfun : (fun t => Yr s (t + 1)) = (fun t => yrStep s (Yr s t)) :=
      funext (yrStep_succ s)
    calc
      eigenApply z (Yr s) (r + 1) = -eigenApply z (fun t => Yr s (t + 1)) r :=
        hshift (Yr s) hodd r
      _ = -yrStep s (eigenApply z (Yr s) r) := by rw [hfun, eigenApply_map]
      _ = -yrStep s (hmul (Yr s r) μ) := by rw [ih]
      _ = hmul (Yr s (r + 1)) μ := by
        rw [yrStep_succ, yrStep_hmul _ μ hA hB]

end PPSq

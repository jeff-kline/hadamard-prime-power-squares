import PPSq.Defs

noncomputable section

namespace PPSq

def fourierRightMul {s : ℕ} (a : HQ s) : HQ s →+ HQ s where
  toFun x := hmul x a
  map_zero' := by apply Prod.ext <;> simp [hmul]
  map_add' x y := by apply Prod.ext <;> simp [hmul, add_mul] <;> ring

def fourierLeftMul {s : ℕ} (a : HQ s) : HQ s →+ HQ s where
  toFun x := hmul a x
  map_zero' := by apply Prod.ext <;> simp [hmul]
  map_add' x y := by apply Prod.ext <;> simp [hmul, mul_add] <;> ring

private theorem kcoord_add {s : ℕ} (v w : HQ s) (e : Fin 4) :
    kcoord (v + w) e = kcoord v e + kcoord w e := by
  fin_cases e <;> simp [kcoord, add_div, sub_eq_add_neg] <;> ring

/-- A rational coordinate of Φ followed by the inclusion in the Fourier coefficient field. -/
def fourierCoord {s : ℕ} (c : Fin (Nn s / 2) × Fin 4) : HQ s →+ ℂ where
  toFun x := (Phi c x : ℂ)
  map_zero' := by
    have h (e : Fin 4) : kcoord (0 : HQ s) e = 0 := by
      fin_cases e <;> simp [kcoord]
    simp [Phi, h]
  map_add' x y := by
    simp only [Phi, kcoord_add, mul_add, add_mul, map_add, add_div, Rat.cast_add]

/-- The coordinate seen as an additive function of the left factor of Y v a. -/
def fourierProbe {s : ℕ} (c : Fin (Nn s / 2) × Fin 4) (v a : HQ s) : HQ s →+ ℂ :=
  (fourierCoord c).comp ((fourierRightMul a).comp (fourierRightMul v))

@[simp] theorem fourierProbe_apply {s : ℕ} (c : Fin (Nn s / 2) × Fin 4) (v a x : HQ s) :
    fourierProbe c v a x = (Phi c (hmul (hmul x v) a) : ℂ) := rfl

/-- Splitting the odd and even pieces on a line only uses integer linearity. -/
theorem fourier_split {s : ℕ} (c : Fin (Nn s / 2) × Fin 4)
    (x v a b : HQ s) (k : ℤ) :
    (Phi c (hmul (hmul x v) (a + k • b)) : ℂ) =
      fourierProbe c v a x + (k : ℂ) * fourierProbe c v b x := by
  let L := (fourierCoord c).comp (fourierLeftMul (hmul x v))
  change L (a + k • b) = L a + (k : ℂ) * L b
  rw [map_add, map_zsmul, zsmul_eq_mul]

end PPSq

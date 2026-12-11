import PPSq.FourierCoordinates
import PPSq.FourierCharacter
import PPSq.FourierRays
import PPSq.Statements

/-! The coordinate Fourier transform on the plane, with sign convention ψ(det(y,x)). -/

noncomputable section

namespace PPSq

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {s : ℕ} {z : F × F} {σ : ℕ → ℤ}

def coordinateTransform (ψ : AddChar F ℂ) (z : F × F) (σ : ℕ → ℤ) (v : HQ s)
    (c : Fin (Nn s / 2) × Fin 4) (y : F × F) : ℂ :=
  ∑ x, ψ (det y x) * (Phi c (Fv s σ z v x) : ℂ)

private theorem even_probe_ray (hq : Fintype.card F % 4 = 3)
    (hs : s = padicValNat 2 (Fintype.card F + 1)) (hz : IsGen z)
    (hσ : IsAdmSigma (Fintype.card F) s σ) (P : HQ s →+ ℂ)
    (i : Fin (Fintype.card F + 1)) (u : Fˣ) :
    (σ (expo z ((u : F) • gpow z i)) : ℂ) * P (Yr s (expo z ((u : F) • gpow z i))) =
      (σ i : ℂ) * P (Yr s i) := by
  obtain ⟨hY, hsign⟩ := fourier_ray_values hq hs hz hσ i u
  rw [hY, hsign, Int.cast_mul, map_zsmul, zsmul_eq_mul]
  have h : eta (u : F) = 1 ∨ eta (u : F) = -1 := quadraticChar_dichotomy u.ne_zero
  rcases h with h | h <;> simp [h]

private theorem probe_zsmul (P : HQ s →+ ℂ) (k : ℤ) (x : HQ s) :
    P (k • x) = (k : ℂ) * P x := by
  rw [map_zsmul, zsmul_eq_mul]

private theorem origin_probe (hσ : IsAdmSigma (Fintype.card F) s σ) (P : HQ s →+ ℂ) :
    P (Sig s) = ∑ i : Fin (Fintype.card F + 1), (σ i : ℂ) * P (Yr s i) := by
  have h : (∑ i : Fin (Fintype.card F + 1), σ i • Yr s i) = Sig s :=
    (Fin.sum_univ_eq_sum_range (fun i => σ i • Yr s i) _).trans hσ.2.2
  rw [← h, map_sum]
  simp only [probe_zsmul]

private theorem transform_by_lines (hq : Fintype.card F % 4 = 3)
    (hs : s = padicValNat 2 (Fintype.card F + 1)) (hz : IsGen z)
    (hσ : IsAdmSigma (Fintype.card F) s σ) (ψ : AddChar F ℂ) (v : HQ s)
    (c : Fin (Nn s / 2) × Fin 4) (y : F × F) :
    coordinateTransform ψ z σ v c y =
      (∑ i : Fin (Fintype.card F + 1), (σ i : ℂ) * fourierProbe c v (a0 s) (Yr s i)) +
      ∑ i : Fin (Fintype.card F + 1), ∑ u : Fˣ,
        ψ ((u : F) * det y (gpow z i)) *
          ((σ i : ℂ) * fourierProbe c v (a0 s) (Yr s i) +
            (eta (u : F) : ℂ) * fourierProbe c v (tau0 s) (Yr s i)) := by
  unfold coordinateTransform
  rw [fourier_ray_sum hq hz]
  apply congrArg₂ (· + ·)
  · have hd : det y 0 = 0 := by simp [det]
    rw [hd, AddChar.map_zero_eq_one, one_mul]
    simpa only [Fv, if_pos rfl, ite_true, fourierProbe_apply] using
      (origin_probe hσ (fourierProbe c v (a0 s)))
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro u _
    rw [fourier_det_smul_right]
    apply congrArg (ψ ((u : F) * det y (gpow z i)) * ·)
    rw [Fv, if_neg (fourier_ray_ne_zero hq hz i u), fourier_split,
      even_probe_ray hq hs hz hσ (fourierProbe c v (a0 s)) i u,
      (fourier_ray_values hq hs hz hσ i u).1, map_zsmul, zsmul_eq_mul, add_comm]

/-- One pure eigenquaternion of norm q works simultaneously for all coordinates, vectors,
and primitive characters. The factor qσ is a rational scalar and g is the complex Gauss sum. -/
theorem coordinate_fourier (hq : Fintype.card F % 4 = 3)
    (hs : s = padicValNat 2 (Fintype.card F + 1)) (hz : IsGen z)
    (hσ : IsAdmSigma (Fintype.card F) s σ) :
    ∃ μ : HQ s, hre μ = 0 ∧ hnorm μ = (Fintype.card F : Lz s) ∧
      (∀ r, eigenApply z (Yr s) r = hmul (Yr s r) μ) ∧
      ∀ (ψ : AddChar F ℂ), ψ.IsPrimitive → ∀ (v : HQ s) (c : Fin (Nn s / 2) × Fin 4),
        coordinateTransform ψ z σ v c 0 =
          (Fintype.card F : ℂ) * (Phi c (hmul (hmul (Sig s) v) (a0 s)) : ℂ) ∧
        ∀ y : F × F, y ≠ 0 → coordinateTransform ψ z σ v c y =
          (Fintype.card F : ℂ) * (σ (expo z y) : ℂ) *
            (Phi c (hmul (hmul (Yr s (expo z y)) v) (a0 s)) : ℂ) +
          fourierGauss ψ * (Phi c (hmul (hmul (hmul (Yr s (expo z y)) μ) v) (tau0 s)) : ℂ) := by
  classical
  obtain ⟨μ, hp, hn, heig⟩ := prop6 hq s hs hz
  refine ⟨μ, hp, hn, heig, ?_⟩
  intro ψ hψ v c
  let A (i : Fin (Fintype.card F + 1)) := (σ i : ℂ) * fourierProbe c v (a0 s) (Yr s i)
  let B (i : Fin (Fintype.card F + 1)) := fourierProbe c v (tau0 s) (Yr s i)
  constructor
  · rw [transform_by_lines hq hs hz hσ]
    have hd (i : Fin (Fintype.card F + 1)) : det (0 : F × F) (gpow z i) = 0 := by simp [det]
    simp_rw [hd]
    calc
      _ = (Fintype.card F : ℂ) * ∑ i, A i := fourier_lines_zero hq ψ hψ A B
      _ = _ := congrArg ((Fintype.card F : ℂ) * ·) (origin_probe hσ (fourierProbe c v (a0 s))).symm
  · intro y hy
    obtain ⟨i, u, hrep⟩ := fourier_ray_cases hq hz y hy
    let d (r : Fin (Fintype.card F + 1)) := det y (gpow z r)
    have hd (r) : d r = 0 ↔ r = i := by simpa only [d, hrep] using fourier_ray_det hq hz i u r
    have hpoint : gpow z (expo z y) = y := by
      rw [expo, dif_pos (hz y hy)]
      exact Nat.find_spec (hz y hy)
    have heven : A i = (σ (expo z y) : ℂ) * fourierProbe c v (a0 s) (Yr s (expo z y)) := by
      rw [hrep]
      exact (even_probe_ray hq hs hz hσ (fourierProbe c v (a0 s)) i u).symm
    let P := fourierProbe c v (tau0 s)
    have hodd : (∑ r, (eta (d r) : ℂ) * B r) = P (hmul (Yr s (expo z y)) μ) := by
      have he := congrArg P (heig (expo z y))
      simpa only [map_sum, probe_zsmul, hpoint, P, B, d] using he
    rw [transform_by_lines hq hs hz hσ]
    calc
      _ = (Fintype.card F : ℂ) * A i + fourierGauss ψ * ∑ r, (eta (d r) : ℂ) * B r :=
        fourier_lines_nonzero hq ψ hψ d A B i hd
      _ = _ := by rw [heven, hodd, ← mul_assoc] <;> rfl

end PPSq

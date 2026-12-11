import PPSq.FourierFlatness
import PPSq.FourierInversion

noncomputable section

namespace PPSq

/-- Column orthogonality in Theorem 7, for any admissible sign function. -/
theorem Hmat_gram {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 3) (s : ℕ) (hs : s = padicValNat 2 (Fintype.card F + 1))
    {z : F × F} (hz : IsGen z) (σ : ℕ → ℤ) (hσ : IsAdmSigma (Fintype.card F) s σ)
    (Hs : Matrix (Fin (Nn s / 2)) (Fin (Nn s / 2)) ℤ) (hHs : Hs.IsHadamard) :
    (Hmat s σ z Hs).transpose * Hmat s σ z Hs = ((2^s * Fintype.card F^2 : ℕ) : ℚ) • 1 := by
  obtain ⟨ψ, hψ⟩ := fourier_exists_primitive F
  exact Hmat_gram_of_flat s σ z Hs ψ hψ (fourier_flatness hq s hs hz σ hσ Hs hHs ψ hψ)

end PPSq

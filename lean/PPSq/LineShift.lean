import PPSq.Defs

namespace PPSq

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem det_swap (x y : F × F) : det y x = -det x y := by
  unfold det
  ring

theorem lines_transpose (hq : Fintype.card F % 4 = 3) (z : F × F) :
    (Cmat z).transpose = -Cmat z := by
  have hm : quadraticChar F (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr
      (fun h => FiniteField.isSquare_neg_one_iff.mp h hq)
  ext i j
  change quadraticChar F (det (gpow z j) (gpow z i)) =
    -quadraticChar F (det (gpow z i) (gpow z j))
  rw [det_swap (gpow z i) (gpow z j), ← neg_one_mul, map_mul, hm, neg_one_mul]

theorem lines_eta_succ {z : F × F} (hz : eta (z.1 ^ 2 + z.2 ^ 2) = -1)
    (r t : ℕ) :
    eta (det (gpow z (r+1)) (gpow z (t+1))) = -eta (det (gpow z r) (gpow z t)) := by
  have scale (x y : F × F) :
      det (gmul x z) (gmul y z) = (z.1 ^ 2 + z.2 ^ 2) * det x y := by
    unfold det gmul
    ring
  change quadraticChar F (det (gmul (gpow z r) z) (gmul (gpow z t) z)) = _
  rw [scale, map_mul, show quadraticChar F (z.1 ^ 2 + z.2 ^ 2) = -1 from hz]
  simp [eta]

private theorem signed_sum {M : Type*} [AddCommGroup M] (q : ℕ) (a b : ℕ → M)
    (step : ∀ k, a (k+1) = -b k) (edge : a 0 = -b q) :
    (∑ t : Fin (q+1), a t) = -∑ t : Fin (q+1), b t := by
  rw [Fin.sum_univ_succ (fun t : Fin (q+1) => a t),
    Fin.sum_univ_castSucc (fun t : Fin (q+1) => b t)]
  change a 0 + (∑ t : Fin q, a ((t : ℕ) + 1)) = -((∑ t : Fin q, b t) + b q)
  simp only [step, edge, Finset.sum_neg_distrib]
  abel

theorem lines_shift {z : F × F} {c : F} (hc : eta c = -1)
    (hn : gpow z (Fintype.card F + 1) = (c, 0))
    (hs : ∀ r t : ℕ, eta (det (gpow z (r+1)) (gpow z (t+1))) =
      -eta (det (gpow z r) (gpow z t)))
    {M : Type*} [AddCommGroup M] (f : ℕ → M)
    (hf : ∀ r, f (r + (Fintype.card F + 1)) = -f r) (r : ℕ) :
    ∑ t : Fin (Fintype.card F + 1), eta (det (gpow z (r+1)) (gpow z t)) • f (t : ℕ) =
      -∑ t : Fin (Fintype.card F + 1), eta (det (gpow z r) (gpow z t)) • f ((t : ℕ)+1) := by
  let q := Fintype.card F
  let a (t : ℕ) := eta (det (gpow z (r+1)) (gpow z t)) • f t
  let b (t : ℕ) := eta (det (gpow z r) (gpow z t)) • f (t+1)
  have step (k : ℕ) : a (k+1) = -b k := by
    simp only [a, b, hs, neg_smul]
  have wrap (x : F × F) : eta (det x (gpow z (q+1))) = -eta (det x (gpow z 0)) := by
    have scale : det x (c, 0) = c * det x (gpow z 0) := by
      simp [det, gpow]
      <;> ring
    rw [hn, scale]
    change quadraticChar F (c * _) = -quadraticChar F _
    rw [map_mul, show quadraticChar F c = -1 from hc, neg_one_mul]
  have last : a (q+1) = a 0 := by
    have hf0 : f (q+1) = -f 0 := by simpa [q] using hf 0
    simp only [a, wrap, hf0, neg_smul, smul_neg, neg_neg]
  exact signed_sum q a b step (last.symm.trans (step q))

end PPSq

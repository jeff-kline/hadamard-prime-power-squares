import PPSq.EigenPeriod

noncomputable section

namespace PPSq

/-- The fixed vectors and their multiples by the anti-fixed unit together fill the
cyclotomic field. Projection onto the fixed part gives the trace reconstruction. -/
theorem bvec_span_of_gram (s : ℕ) (hs : 2 ≤ s)
    (hrank : Module.finrank ℚ (Lz s) = Nn s)
    (hfixed : ∀ m, cconj s (bvec s m) = bvec s m)
    (hjconj : cconj s (zeta s ^ (Nn s / 2)) = -(zeta s ^ (Nn s / 2)))
    (orth : ∀ m n : Fin (Nn s / 2),
      Algebra.trace ℚ (Lz s) (gam s * bvec s ((m : ℕ) + 1) * bvec s ((n : ℕ) + 1)) / 2 =
        if m = n then 1 else 0)
    (x : Lz s) (hx : cconj s x = x) :
    x = ∑ m : Fin (Nn s / 2),
      ((Algebra.trace ℚ (Lz s) (gam s * x * bvec s ((m : ℕ) + 1)) / 2 : ℚ) : Lz s) *
        bvec s ((m : ℕ) + 1) := by
  classical
  letI : CharZero (Lz s) := algebraRat.charZero (Lz s)
  let I := Fin (Nn s / 2)
  let V := I → ℚ
  let b (i : I) := bvec s ((i : ℕ) + 1)
  let j := zeta s ^ (Nn s / 2)
  have hj : j ≠ 0 := pow_ne_zero _ (zeta_ne_zero s)
  let coeff (i : I) : Lz s →ₗ[ℚ] ℚ := {
    toFun := fun y => Algebra.trace ℚ (Lz s) (gam s * y * b i) / 2
    map_add' := by intro y z; simp only [mul_add, add_mul, map_add, add_div]
    map_smul' := by
      intro a y
      simp only [mul_smul_comm, smul_mul_assoc, map_smul, RingHom.id_apply, smul_eq_mul] <;> ring }
  let synth : V →ₗ[ℚ] Lz s := {
    toFun := fun a => ∑ i, a i • b i
    map_add' := by
      intro a c
      change (∑ i, (a i + c i) • b i) = (∑ i, a i • b i) + ∑ i, c i • b i
      simp only [add_smul, Finset.sum_add_distrib]
    map_smul' := by
      intro r a
      change (∑ i, (r * a i) • b i) = r • ∑ i, a i • b i
      simp only [Finset.smul_sum, smul_smul] }
  have readback (a : V) (n : I) : coeff n (synth a) = a n := by
    have hgram (i : I) : coeff n (b i) = if i = n then 1 else 0 :=
      orth i n
    change coeff n (∑ i, a i • b i) = a n
    simp [map_sum, hgram, smul_eq_mul, mul_ite]
  have inj : Function.Injective synth := by
    intro a c h
    funext n
    simpa only [readback] using congrArg (coeff n) h
  have fixed (a : V) : cconj s (synth a) = synth a := by
    change cconj s (∑ i, a i • b i) = ∑ i, a i • b i
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    calc
      cconj s (a i • b i) = a i • cconj s (b i) :=
        map_rat_smul (cconj s) (a i) (b i)
      _ = a i • b i := congrArg (fun z : Lz s => a i • z) (hfixed ((i : ℕ) + 1))
  let both : (V × V) →ₗ[ℚ] Lz s := {
    toFun := fun p => synth p.1 + j * synth p.2
    map_add' := by
      intro p q
      change synth (p.1 + q.1) + j * synth (p.2 + q.2) = _
      simp only [map_add, mul_add]
      abel
    map_smul' := by
      intro r p
      change synth (r • p.1) + j * synth (r • p.2) = r • (synth p.1 + j * synth p.2)
      rw [map_smul, map_smul, mul_smul_comm, smul_add] }
  have hcj : cconj s j = -j := hjconj
  have two : (2 : Lz s) ≠ 0 := by norm_num
  have hinj : Function.Injective both := by
    rintro ⟨a, u⟩ ⟨c, v⟩ h
    change synth a + j * synth u = synth c + j * synth v at h
    have hc := congrArg (cconj s) h
    simp only [map_add, map_mul, fixed, hcj] at hc
    have hreal : synth a = synth c := by
      apply mul_left_cancel₀ two
      linear_combination h + hc
    rw [hreal] at h
    exact Prod.ext (inj hreal) (inj (mul_left_cancel₀ hj (add_left_cancel h)))
  letI : FiniteDimensional ℚ (Lz s) := Module.finite_of_finrank_pos (by
    rw [hrank]; unfold Nn; positivity)
  have hd : Nn s / 2 + Nn s / 2 = Nn s := by
    have he : s - 1 = (s - 2) + 1 := by omega
    unfold Nn
    rw [he, pow_succ]
    omega
  have hdim : Module.finrank ℚ (V × V) = Module.finrank ℚ (Lz s) := by
    simpa only [V, I, Module.finrank_prod, Module.finrank_fin_fun, hrank] using hd
  obtain ⟨⟨a, u⟩, h⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj x
  change synth a + j * synth u = x at h
  have hc := congrArg (cconj s) h
  simp only [map_add, map_mul, fixed, hcj, hx] at hc
  have hreal : synth a = x := by
    apply mul_left_cancel₀ two
    linear_combination h + hc
  change x = ∑ i : I, ((coeff i x : ℚ) : Lz s) * b i
  rw [← hreal]
  simp only [readback] <;> simp [synth, Algebra.smul_def]

end PPSq

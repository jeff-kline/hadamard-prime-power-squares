import PPSq.SignCoordinates

/-!
# Theorem 7, entries: every entry of `Hmat` is `±1`

Paper, Section 4, "Entries". Every value of `F_v` has the form `2(1 + ε)⁻¹(P₁ + P₂ i)` with
(generalized) sign polynomials `P₁, P₂`: this holds for `v(τ₀ ± a₀)` and `Σ v a₀`, `v ∈ V`, by
direct computation, and left multiplication by `Y(x) ∈ ⟨ε, i⟩` preserves the form. Lemma 4
(`phi_signs_gsp`) then gives the entries.
-/

open Finset

noncomputable section

namespace PPSq

local instance (s : ℕ) : CharZero (Lz s) := algebraRat.charZero (Lz s)

/-! ## Closure of generalized sign polynomials -/

theorem gsp_neg {s : ℕ} {P : Lz s} (h : IsGSP P) : IsGSP (-P) := by
  obtain ⟨par, p, ε, d, hpar, hp, hε, rfl⟩ := h
  refine ⟨par, fun m => -p m, ε, d, hpar, fun m => ?_, hε, ?_⟩
  · rcases hp m with h | h <;> simp [h]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Int.cast_neg, neg_mul]

theorem gsp_zpow_mul {s : ℕ} (k : ℤ) {P : Lz s} (h : IsGSP P) : IsGSP (zeta s ^ k * P) := by
  obtain ⟨par, p, ε, d, hpar, hp, hε, rfl⟩ := h
  refine ⟨par, p, ε, d + k, hpar, hp, hε, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show ε * (m : ℤ) + (d + k) = (ε * (m : ℤ) + d) + k by ring,
    zpow_add₀ (zeta_ne_zero s) (ε * (m : ℤ) + d) k]
  ring

theorem gsp_zeta_mul {s : ℕ} {P : Lz s} (h : IsGSP P) : IsGSP (zeta s * P) := by
  have h' := gsp_zpow_mul 1 h
  rwa [zpow_one] at h'

theorem gsp_pow_mul {s : ℕ} (k : ℕ) {P : Lz s} (h : IsGSP P) : IsGSP (zeta s ^ k * P) := by
  have h' := gsp_zpow_mul (k : ℤ) h
  rwa [zpow_natCast] at h'

theorem gsp_conj {s : ℕ} {P : Lz s} (h : IsGSP P) : IsGSP (cconj s P) := by
  obtain ⟨par, p, ε, d, hpar, hp, hε, rfl⟩ := h
  refine ⟨par, p, -ε, -d, hpar, hp, by omega, ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, map_intCast, map_zpow₀, cconj_zeta, inv_zpow']
  exact congrArg (fun t => (p m : Lz s) * zeta s ^ t) (by ring)

/-- The coefficients of the row `k` of `Hs`, as a function on exponents `2m`. -/
def hpolyCoef (s : ℕ) (Hs : Matrix (Fin (Nn s / 2)) (Fin (Nn s / 2)) ℤ) (k : Fin (Nn s / 2))
    (a : ℕ) : ℤ :=
  if h : a / 2 < Nn s / 2 then Hs k ⟨a / 2, h⟩ else 1

theorem hpoly_gsp (s : ℕ) (hs : 2 ≤ s) (Hs : Matrix (Fin (Nn s / 2)) (Fin (Nn s / 2)) ℤ)
    (hH : ∀ i j, Hs i j = 1 ∨ Hs i j = -1) (k : Fin (Nn s / 2)) : IsGSP (hpoly s Hs k) := by
  have hNe : 2 ∣ Nn s := dvd_pow_self 2 (by omega)
  have hp : ∀ a, hpolyCoef s Hs k a = 1 ∨ hpolyCoef s Hs k a = -1 := by
    intro a
    unfold hpolyCoef
    split_ifs
    · exact hH _ _
    · exact Or.inl rfl
  refine ⟨0, hpolyCoef s Hs k, 1, 0, by norm_num, hp, Or.inl rfl, ?_⟩
  unfold hpoly
  refine Finset.sum_bij' (fun m _ => 2 * (m : ℕ))
    (fun a ha => (⟨a / 2, by simp only [Finset.mem_filter, Finset.mem_range] at ha; omega⟩ :
      Fin (Nn s / 2)))
    ?_ ?_ ?_ ?_ ?_
  · intro m _
    have hm := m.isLt
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  · intro a _
    exact Finset.mem_univ _
  · intro m _
    apply Fin.ext
    show 2 * (m : ℕ) / 2 = (m : ℕ)
    omega
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    show 2 * (a / 2) = a
    omega
  · intro m _
    have hm := m.isLt
    have hc : hpolyCoef s Hs k (2 * (m : ℕ)) = Hs k m := by
      unfold hpolyCoef
      rw [dif_pos (by omega)]
      exact congrArg (Hs k) (Fin.ext (by show 2 * (m : ℕ) / 2 = (m : ℕ); omega))
    show (Hs k m : Lz s) * zeta s ^ (2 * (m : ℕ)) =
      (hpolyCoef s Hs k (2 * (m : ℕ)) : Lz s) *
        zeta s ^ ((1 : ℤ) * ((2 * (m : ℕ) : ℕ) : ℤ) + 0)
    rw [hc, one_mul, add_zero, zpow_natCast]

/-! ## The form `2(1 + ε)⁻¹(P₁ + P₂ i)` -/

/-- `v = 2(1 + ε)⁻¹(P₁ + P₂ i)` with generalized sign polynomials `P₁, P₂`. -/
def IsSignForm {s : ℕ} (v : HQ s) : Prop :=
  ∃ P₁ P₂ : Lz s, IsGSP P₁ ∧ IsGSP P₂ ∧
    v = ((2 / (1 + zeta s)) * P₁, (2 / (1 + zeta s)) * P₂)

theorem sg_pair_eq {α β : Type*} {a c : α} {b d : β} (h₁ : a = c) (h₂ : b = d) :
    (a, b) = (c, d) := by
  rw [h₁, h₂]

theorem sg_hmul_assoc {s : ℕ} (a b c : HQ s) : hmul (hmul a b) c = hmul a (hmul b c) := by
  refine Prod.ext ?_ ?_ <;> simp only [hmul, map_sub, map_add, map_mul, cconj_cconj] <;> ring

theorem sg_hmul_re {s : ℕ} (G A B : Lz s) : hmul (G, 0) (A, B) = (G * A, G * B) := by
  simp only [hmul, zero_mul, sub_zero, add_zero]

theorem sg_hmul_im {s : ℕ} (G A B : Lz s) :
    hmul (0, G) (A, B) = (-(G * cconj s B), G * cconj s A) := by
  simp only [hmul, zero_mul, zero_sub, zero_add]

theorem sg_one_sub_zeta_ne_zero (s : ℕ) : 1 - zeta s ≠ 0 := by
  intro h
  have hz : zeta s = 1 := (sub_eq_zero.mp h).symm
  have hp := zeta_pow_Nn s
  rw [hz, one_pow] at hp
  norm_num at hp

theorem sg_cconj_two_zeta_div (s : ℕ) (hs : 2 ≤ s) :
    cconj s (2 * zeta s / (1 + zeta s)) = 2 / (1 + zeta s) := by
  have hz := zeta_ne_zero s
  simp only [map_div₀, map_mul, map_ofNat, map_add, map_one, cconj_zeta]
  rw [div_eq_div_iff (sg_inv_denom_ne_zero s hs) (bvec_denom_ne_zero s hs)]
  linear_combination (2 : Lz s) * inv_mul_cancel₀ hz

theorem sg_cconj_a0 (s : ℕ) (hs : 2 ≤ s) :
    cconj s ((1 - zeta s) / (1 + zeta s)) = -((1 - zeta s) / (1 + zeta s)) := by
  have hz := zeta_ne_zero s
  simp only [map_div₀, map_sub, map_add, map_one, cconj_zeta]
  rw [← neg_div, div_eq_div_iff (sg_inv_denom_ne_zero s hs) (bvec_denom_ne_zero s hs)]
  linear_combination (-2 : Lz s) * mul_inv_cancel₀ hz

theorem sg_sig_a0 (s : ℕ) :
    2 / (1 - zeta s) * ((1 - zeta s) / (1 + zeta s)) = 2 / (1 + zeta s) := by
  rw [div_mul_div_comm, mul_comm (2 : Lz s), mul_div_mul_left _ _ (sg_one_sub_zeta_ne_zero s)]

theorem sg_tau_eq (s : ℕ) (k : ℤ) :
    tau0 s + k • a0 s = (1 + (k : Lz s) * ((1 - zeta s) / (1 + zeta s)), 2 / (1 + zeta s)) := by
  refine Prod.ext ?_ ?_ <;> simp [tau0, a0, zsmul_eq_mul]

theorem sg_tau_val (s : ℕ) (hs : 2 ≤ s) (k : ℤ) (hk : k = 1 ∨ k = -1) :
    tau0 s + k • a0 s = (2 / (1 + zeta s), 2 / (1 + zeta s)) ∨
      tau0 s + k • a0 s = (2 * zeta s / (1 + zeta s), 2 / (1 + zeta s)) := by
  have hd := bvec_denom_ne_zero s hs
  rw [sg_tau_eq]
  rcases hk with rfl | rfl
  · left
    refine sg_pair_eq ?_ rfl
    rw [Int.cast_one, one_mul, one_add_div hd]
    exact congrArg (· / (1 + zeta s)) (by ring)
  · right
    refine sg_pair_eq ?_ rfl
    rw [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg, one_sub_div hd]
    exact congrArg (· / (1 + zeta s)) (by ring)

theorem form_re_plus {s : ℕ} {G : Lz s} (hG : IsGSP G) :
    IsSignForm (hmul (G, 0) (2 / (1 + zeta s), 2 / (1 + zeta s))) := by
  rw [sg_hmul_re]
  exact ⟨G, G, hG, hG, sg_pair_eq (by ring) (by ring)⟩

theorem form_re_minus {s : ℕ} {G : Lz s} (hG : IsGSP G) :
    IsSignForm (hmul (G, 0) (2 * zeta s / (1 + zeta s), 2 / (1 + zeta s))) := by
  rw [sg_hmul_re]
  exact ⟨zeta s * G, G, gsp_zeta_mul hG, hG, sg_pair_eq (by ring) (by ring)⟩

theorem form_im_plus (s : ℕ) (hs : 2 ≤ s) {G : Lz s} (hG : IsGSP G) :
    IsSignForm (hmul (0, G) (2 / (1 + zeta s), 2 / (1 + zeta s))) := by
  rw [sg_hmul_im, sg_cconj_two_div s hs]
  exact ⟨-(zeta s * G), zeta s * G, gsp_neg (gsp_zeta_mul hG), gsp_zeta_mul hG,
    sg_pair_eq (by ring) (by ring)⟩

theorem form_im_minus (s : ℕ) (hs : 2 ≤ s) {G : Lz s} (hG : IsGSP G) :
    IsSignForm (hmul (0, G) (2 * zeta s / (1 + zeta s), 2 / (1 + zeta s))) := by
  rw [sg_hmul_im, sg_cconj_two_div s hs, sg_cconj_two_zeta_div s hs]
  exact ⟨-(zeta s * G), G, gsp_neg (gsp_zeta_mul hG), hG, sg_pair_eq (by ring) (by ring)⟩

theorem form_zero_re (s : ℕ) (hs : 2 ≤ s) {G : Lz s} (hG : IsGSP G) :
    IsSignForm (hmul (hmul (Sig s) (G, 0)) (a0 s)) := by
  have hSa := sg_sig_a0 s
  simp only [Sig, a0, hmul, map_zero, mul_zero, zero_mul, sub_zero, zero_add, zero_sub, add_zero,
    sg_cconj_a0 s hs]
  exact ⟨G, -cconj s G, hG, gsp_neg (gsp_conj hG),
    sg_pair_eq (by linear_combination G * hSa) (by linear_combination (-cconj s G) * hSa)⟩

theorem form_zero_im (s : ℕ) (hs : 2 ≤ s) {G : Lz s} (hG : IsGSP G) :
    IsSignForm (hmul (hmul (Sig s) (0, G)) (a0 s)) := by
  have hSa := sg_sig_a0 s
  simp only [Sig, a0, hmul, map_zero, mul_zero, zero_mul, sub_zero, zero_add, zero_sub, add_zero,
    sg_cconj_a0 s hs]
  exact ⟨-cconj s G, -G, gsp_neg (gsp_conj hG), gsp_neg hG,
    sg_pair_eq (by linear_combination (-cconj s G) * hSa) (by linear_combination (-G) * hSa)⟩

theorem form_Yr {s : ℕ} (hs : 2 ≤ s) (r : ℕ) {v : HQ s} (hv : IsSignForm v) :
    IsSignForm (hmul (Yr s r) v) := by
  obtain ⟨P₁, P₂, h₁, h₂, rfl⟩ := hv
  unfold Yr
  split_ifs
  · rw [sg_hmul_re]
    exact ⟨zeta s ^ (r / 2) * P₁, zeta s ^ (r / 2) * P₂, gsp_pow_mul _ h₁, gsp_pow_mul _ h₂,
      sg_pair_eq (by ring) (by ring)⟩
  · rw [sg_hmul_im, sg_cconj_two_div_mul s hs, sg_cconj_two_div_mul s hs]
    exact ⟨-(zeta s ^ (r / 2) * (zeta s * cconj s P₂)), zeta s ^ (r / 2) * (zeta s * cconj s P₁),
      gsp_neg (gsp_pow_mul _ (gsp_zeta_mul (gsp_conj h₂))),
      gsp_pow_mul _ (gsp_zeta_mul (gsp_conj h₁)), sg_pair_eq (by ring) (by ring)⟩

theorem vel_cases (s : ℕ) (hs : 2 ≤ s) (Hs : Matrix (Fin (Nn s / 2)) (Fin (Nn s / 2)) ℤ)
    (hH : ∀ i j, Hs i j = 1 ∨ Hs i j = -1) (t : Fin 2 × Fin 2 × Fin (Nn s / 2)) :
    ∃ G : Lz s, IsGSP G ∧ (vel s Hs t = (G, 0) ∨ vel s Hs t = (0, G)) := by
  have hG : IsGSP (if t.1 = 0 then hpoly s Hs t.2.2 else zeta s * hpoly s Hs t.2.2) := by
    split_ifs
    · exact hpoly_gsp s hs Hs hH _
    · exact gsp_zeta_mul (hpoly_gsp s hs Hs hH _)
  refine ⟨_, hG, ?_⟩
  by_cases h : t.2.1 = 0
  · left
    simp only [vel, h, ↓reduceIte]
  · right
    simp only [vel, h, ↓reduceIte]

theorem Fv_form {F : Type*} [Field F] [Fintype F] [DecidableEq F] {s : ℕ} (hs : 2 ≤ s)
    (σ : ℕ → ℤ) (hσ : ∀ r, σ r = 1 ∨ σ r = -1) (z : F × F)
    (Hs : Matrix (Fin (Nn s / 2)) (Fin (Nn s / 2)) ℤ) (hH : ∀ i j, Hs i j = 1 ∨ Hs i j = -1)
    (t : Fin 2 × Fin 2 × Fin (Nn s / 2)) (x : F × F) :
    IsSignForm (Fv s σ z (vel s Hs t) x) := by
  obtain ⟨G, hG, hv⟩ := vel_cases s hs Hs hH t
  unfold Fv
  split_ifs with hx
  · rcases hv with hv | hv <;> rw [hv]
    · exact form_zero_re s hs hG
    · exact form_zero_im s hs hG
  · rw [sg_hmul_assoc]
    apply form_Yr hs
    rcases sg_tau_val s hs (σ (expo z x)) (hσ _) with ht | ht <;> rw [ht] <;>
      rcases hv with hv | hv <;> rw [hv]
    · exact form_re_plus hG
    · exact form_im_plus s hs hG
    · exact form_re_minus hG
    · exact form_im_minus s hs hG

/-- Theorem 7, entries: under the hypotheses of `thm7`, every entry of `Hmat` is `1` or `-1`. -/
theorem Hmat_entries {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 3) (s : ℕ) (hs : s = padicValNat 2 (Fintype.card F + 1))
    {z : F × F} (hz : IsGen z) (σ : ℕ → ℤ) (hσ : IsAdmSigma (Fintype.card F) s σ)
    (Hs : Matrix (Fin (Nn s / 2)) (Fin (Nn s / 2)) ℤ) (hHs : Hs.IsHadamard) :
    ∀ i j, Hmat s σ z Hs i j = 1 ∨ Hmat s σ z Hs i j = -1 := by
  have hs2 : 2 ≤ s := by
    rw [hs, Nat.padicValNat_def]
    have hd : (2 : ℕ)^2 ∣ Fintype.card F + 1 := by
      change 4 ∣ Fintype.card F + 1
      omega
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide : (2 : ℕ) ≠ 1)
      (Nat.succ_ne_zero (Fintype.card F))).mp hd
  have hH : ∀ i j, Hs i j = 1 ∨ Hs i j = -1 := fun i j => by
    have h := Unitary.mul_star_self_of_mem (hHs.apply_mem i j)
    rw [star_trivial] at h
    exact Int.eq_one_or_neg_one_of_mul_eq_one h
  rintro ⟨x, c⟩ ⟨x', t⟩
  obtain ⟨P₁, P₂, h₁, h₂, he⟩ := Fv_form hs2 σ hσ.1 z Hs hH t (x' - x)
  show Phi c (Fv s σ z (vel s Hs t) (x' - x)) = 1 ∨ Phi c (Fv s σ z (vel s Hs t) (x' - x)) = -1
  rw [he]
  exact phi_signs_gsp s hs2 h₁ h₂ c

end PPSq

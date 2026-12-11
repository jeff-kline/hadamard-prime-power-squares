import PPSq.PowerTrace
import PPSq.BasisGram
import PPSq.QuaternionTrace

/-!
# Lemma 4: the coordinates of `2(1 + ε)⁻¹(P₁ + P₂ i)` are `±1`

We compute each coordinate `Φ_c` directly from traces of powers of `ζ`. For a monomial `ζ^k`,
the `x`-coordinate along `b_n` is `t(k - n) + t(k + n - 1)`, where `t(j) = Tr(ζ^j)/N` is
`(-1)^(j/N)` if `N ∣ j` and `0` otherwise. Summing over the exponents of a sign polynomial (one
parity class below `N`), exactly one exponent meets exactly one of the two residues, so the
coordinate is `±1`. The `y`-coordinates are the `x`-coordinates of `ζ^(-N/2) P`.

The argument is carried out for *generalized* sign polynomials `∑_{m ∈ S} p_m ζ^(ε m + d)`
(`ε = ±1`, `d ∈ ℤ`), a class closed under `-`, multiplication by powers of `ζ`, and conjugation;
this is what the entries of the matrix of Theorem 7 need.
-/

open Finset

noncomputable section

namespace PPSq

local instance (s : ℕ) : CharZero (Lz s) := algebraRat.charZero (Lz s)

/-! ## Traces of arbitrary powers of `ζ` -/

/-- `Tr(ζ^j) / N`: `(-1)^(j/N)` when `N ∣ j`, and `0` otherwise. -/
def tz (s : ℕ) (j : ℤ) : ℚ :=
  if j % (Nn s : ℤ) = 0 then (-1 : ℚ) ^ (j / (Nn s : ℤ)) else 0

theorem sg_Nn_pos (s : ℕ) : (0 : ℤ) < (Nn s : ℤ) := by
  have h : 0 < Nn s := by unfold Nn; positivity
  exact_mod_cast h

theorem sg_two_dvd_Nn (s : ℕ) (hs : 2 ≤ s) : (2 : ℤ) ∣ (Nn s : ℤ) := by
  have h : (2 : ℕ) ∣ Nn s := dvd_pow_self 2 (by omega)
  exact_mod_cast h

theorem trace_zeta_zpow_all (s : ℕ) (j : ℤ) :
    Algebra.trace ℚ (Lz s) (zeta s ^ j) = (Nn s : ℚ) * tz s j := by
  have hNpos := sg_Nn_pos s
  have hz := zeta_ne_zero s
  obtain ⟨r, hr⟩ : ∃ r, r = j % (Nn s : ℤ) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = j / (Nn s : ℤ) := ⟨_, rfl⟩
  have h0 : 0 ≤ r := by rw [hr]; exact Int.emod_nonneg _ hNpos.ne'
  have h1 : r < (Nn s : ℤ) := by rw [hr]; exact Int.emod_lt_of_pos _ hNpos
  have h2 : (Nn s : ℤ) * q + r = j := by rw [hq, hr]; exact Int.mul_ediv_add_emod _ _
  have hpow : zeta s ^ j = algebraMap ℚ (Lz s) ((-1 : ℚ) ^ q) * zeta s ^ r := by
    rw [← h2, zpow_add₀ hz, zpow_mul, zpow_natCast, zeta_pow_Nn, map_zpow₀, map_neg, map_one]
  rw [hpow, ← Algebra.smul_def, map_smul, smul_eq_mul,
    trace_zeta_zpow s r (by linarith) h1, tz, ← hr, ← hq]
  by_cases h : r = 0
  · rw [if_pos h, if_pos h]
    ring
  · rw [if_neg h, if_neg h]
    ring

theorem tz_neg (s : ℕ) (j : ℤ) : tz s (-j) = tz s j := by
  unfold tz
  by_cases h : j % (Nn s : ℤ) = 0
  · have hd : (Nn s : ℤ) ∣ j := Int.dvd_of_emod_eq_zero h
    have h' : (-j) % (Nn s : ℤ) = 0 := Int.emod_eq_zero_of_dvd (dvd_neg.mpr hd)
    rw [if_pos h, if_pos h', Int.neg_ediv_of_dvd hd, zpow_neg]
    rcases Int.even_or_odd (j / (Nn s : ℤ)) with he | he
    · rw [he.neg_one_zpow, inv_one]
    · rw [he.neg_one_zpow, inv_neg_one]
  · have h' : ¬ (-j) % (Nn s : ℤ) = 0 := by
      intro h''
      exact h (Int.emod_eq_zero_of_dvd (dvd_neg.mp (Int.dvd_of_emod_eq_zero h'')))
    rw [if_neg h, if_neg h']

/-! ## Sums over one parity class -/

theorem sg_exists_rep (N e : ℤ) (hN : 0 < N) :
    ∃ a0 : ℕ, (a0 : ℤ) < N ∧ ∃ k : ℤ, (a0 : ℤ) + e = N * k := by
  obtain ⟨r, hr⟩ : ∃ r, r = (-e) % N := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (-e) / N := ⟨_, rfl⟩
  have h0 : 0 ≤ r := by rw [hr]; exact Int.emod_nonneg _ hN.ne'
  have h1 : r < N := by rw [hr]; exact Int.emod_lt_of_pos _ hN
  have h2 : N * q + r = -e := by rw [hq, hr]; exact Int.mul_ediv_add_emod _ _
  refine ⟨r.toNat, by omega, -q, ?_⟩
  rw [Int.toNat_of_nonneg h0]
  linear_combination h2

theorem sg_sum_zero (s : ℕ) (hs : 2 ≤ s) (par : ℕ) (p : ℕ → ℤ) (e : ℤ)
    (h : ¬ e % 2 = (par : ℤ)) :
    ∑ a ∈ (range (Nn s)).filter (fun m => m % 2 = par), (p a : ℚ) * tz s ((a : ℤ) + e) = 0 := by
  apply Finset.sum_eq_zero
  intro a ha
  obtain ⟨_, ha2⟩ := Finset.mem_filter.mp ha
  have hnz : ¬ ((a : ℤ) + e) % (Nn s : ℤ) = 0 := by
    intro hmod
    obtain ⟨c, hc⟩ := dvd_trans (sg_two_dvd_Nn s hs) (Int.dvd_of_emod_eq_zero hmod)
    omega
  rw [tz, if_neg hnz, mul_zero]

theorem sg_sum_single (s : ℕ) (hs : 2 ≤ s) (par : ℕ) (p : ℕ → ℤ)
    (hp : ∀ m, p m = 1 ∨ p m = -1) (e : ℤ) (h : e % 2 = (par : ℤ)) :
    ∑ a ∈ (range (Nn s)).filter (fun m => m % 2 = par), (p a : ℚ) * tz s ((a : ℤ) + e) = 1 ∨
    ∑ a ∈ (range (Nn s)).filter (fun m => m % 2 = par), (p a : ℚ) * tz s ((a : ℤ) + e) = -1 := by
  have hNpos := sg_Nn_pos s
  obtain ⟨c2, hc2⟩ := sg_two_dvd_Nn s hs
  obtain ⟨a0, ha0N, k0, hk0⟩ := sg_exists_rep (Nn s : ℤ) e hNpos
  have ha0N' : a0 < Nn s := by exact_mod_cast ha0N
  obtain ⟨w, hw⟩ : ∃ w, w = c2 * k0 := ⟨_, rfl⟩
  have hpar0 : a0 % 2 = par := by
    have h2 : (a0 : ℤ) + e = 2 * w := by rw [hk0, hc2, hw]; ring
    omega
  have hmem : a0 ∈ (range (Nn s)).filter (fun m => m % 2 = par) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha0N', hpar0⟩
  have hzero : ∀ b ∈ (range (Nn s)).filter (fun m => m % 2 = par), b ≠ a0 →
      (p b : ℚ) * tz s ((b : ℤ) + e) = 0 := by
    intro b hb hne
    have hbN : (b : ℤ) < (Nn s : ℤ) := by
      have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      exact_mod_cast hb'
    have hnz : ¬ ((b : ℤ) + e) % (Nn s : ℤ) = 0 := by
      intro hmod
      obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hmod
      have hdiff : (b : ℤ) = (a0 : ℤ) + (Nn s : ℤ) * (k - k0) := by
        linear_combination hk - hk0
      have hb' : (b : ℤ) % (Nn s : ℤ) = (b : ℤ) := Int.emod_eq_of_lt (by positivity) hbN
      have ha' : (a0 : ℤ) % (Nn s : ℤ) = (a0 : ℤ) := Int.emod_eq_of_lt (by positivity) ha0N
      have hba : (b : ℤ) = (a0 : ℤ) := by
        rw [← hb', hdiff, Int.add_mul_emod_self_left, ha']
      exact hne (by exact_mod_cast hba)
    rw [tz, if_neg hnz, mul_zero]
  rw [Finset.sum_eq_single_of_mem a0 hmem hzero]
  have htz : tz s ((a0 : ℤ) + e) = (-1 : ℚ) ^ k0 := by
    rw [tz, hk0, if_pos (Int.mul_emod_right _ _), Int.mul_ediv_cancel_left _ hNpos.ne']
  rw [htz]
  rcases Int.even_or_odd k0 with hk | hk
  · rw [hk.neg_one_zpow, mul_one]
    rcases hp a0 with h' | h' <;> simp [h']
  · rw [hk.neg_one_zpow, mul_neg_one]
    rcases hp a0 with h' | h' <;> simp [h']

theorem sg_pair_sum (s : ℕ) (hs : 2 ≤ s) (par : ℕ) (hpar : par < 2) (p : ℕ → ℤ)
    (hp : ∀ m, p m = 1 ∨ p m = -1) (e₁ e₂ : ℤ) (he : (e₁ + e₂) % 2 = 1) :
    ∑ a ∈ (range (Nn s)).filter (fun m => m % 2 = par),
        (p a : ℚ) * (tz s ((a : ℤ) + e₁) + tz s ((a : ℤ) + e₂)) = 1 ∨
    ∑ a ∈ (range (Nn s)).filter (fun m => m % 2 = par),
        (p a : ℚ) * (tz s ((a : ℤ) + e₁) + tz s ((a : ℤ) + e₂)) = -1 := by
  simp only [mul_add, Finset.sum_add_distrib]
  by_cases h : e₁ % 2 = (par : ℤ)
  · have h' : ¬ e₂ % 2 = (par : ℤ) := by omega
    rw [sg_sum_zero s hs par p e₂ h', add_zero]
    exact sg_sum_single s hs par p hp e₁ h
  · have h' : e₂ % 2 = (par : ℤ) := by omega
    rw [sg_sum_zero s hs par p e₁ h, zero_add]
    exact sg_sum_single s hs par p hp e₂ h'

/-! ## Generalized sign polynomials -/

/-- Generalized sign polynomials `∑_{m ∈ S} p_m ζ^(ε m + d)`, `p_m = ±1`, `ε = ±1`, `d ∈ ℤ`,
with `S` the even or the odd integers in `[0, N)`. -/
def IsGSP {s : ℕ} (P : Lz s) : Prop :=
  ∃ (par : ℕ) (p : ℕ → ℤ) (ε d : ℤ), par < 2 ∧ (∀ m, p m = 1 ∨ p m = -1) ∧
    (ε = 1 ∨ ε = -1) ∧
    P = ∑ m ∈ (range (Nn s)).filter (fun m => m % 2 = par), (p m : Lz s) * zeta s ^ (ε * (m : ℤ) + d)

theorem gsp_of_sign {s : ℕ} {P : Lz s} (h : IsSignPoly P) : IsGSP P := by
  obtain ⟨par, p, hpar, hp, rfl⟩ := h
  refine ⟨par, p, 1, 0, hpar, hp, Or.inl rfl, ?_⟩
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [one_mul, add_zero, zpow_natCast]

/-! ## Coordinate functionals -/

/-- `Q ↦ Tr_{K/ℚ}(γ A(Q) b_n)`. -/
def coordFun (s n : ℕ) (A : Lz s → Lz s) (Q : Lz s) : ℚ :=
  Algebra.trace ℚ (Lz s) (gam s * A Q * bvec s n) / 2

/-- The `x`-part (`1`- or `i`-coordinate in `K`) of `2(1 + ζ)⁻¹ Q`. -/
def Ax (s : ℕ) (Q : Lz s) : Lz s :=
  (2 / (1 + zeta s) * Q + cconj s (2 / (1 + zeta s) * Q)) / 2

/-- The `y`-part (`j`- or `-k`-coordinate in `K`) of `2(1 + ζ)⁻¹ Q`. -/
def Ay (s : ℕ) (Q : Lz s) : Lz s :=
  (2 / (1 + zeta s) * Q - cconj s (2 / (1 + zeta s) * Q)) / (2 * zeta s ^ (Nn s / 2))

theorem coordFun_add (s n : ℕ) (A : Lz s → Lz s) (hadd : ∀ x y, A (x + y) = A x + A y)
    (x y : Lz s) : coordFun s n A (x + y) = coordFun s n A x + coordFun s n A y := by
  unfold coordFun
  rw [hadd, mul_add, add_mul, map_add, add_div]

theorem coordFun_mul (s n : ℕ) (A : Lz s → Lz s)
    (hmul : ∀ (k : ℤ) x, A ((k : Lz s) * x) = (k : Lz s) * A x) (k : ℤ) (x : Lz s) :
    coordFun s n A ((k : Lz s) * x) = (k : ℚ) * coordFun s n A x := by
  unfold coordFun
  have hsm : gam s * ((k : Lz s) * A x) * bvec s n = (k : ℚ) • (gam s * A x * bvec s n) := by
    rw [Algebra.smul_def, map_intCast]
    ring
  rw [hmul, hsm, map_smul, smul_eq_mul, mul_div_assoc]

theorem coordFun_sum (s n : ℕ) (A : Lz s → Lz s) (hadd : ∀ x y, A (x + y) = A x + A y)
    (hmul : ∀ (k : ℤ) x, A ((k : Lz s) * x) = (k : Lz s) * A x)
    (S : Finset ℕ) (p : ℕ → ℤ) (f : ℕ → Lz s) :
    coordFun s n A (∑ a ∈ S, (p a : Lz s) * f a) = ∑ a ∈ S, (p a : ℚ) * coordFun s n A (f a) := by
  refine (map_sum (AddMonoidHom.mk' (coordFun s n A) (coordFun_add s n A hadd))
    (fun a => (p a : Lz s) * f a) S).trans ?_
  exact Finset.sum_congr rfl fun a _ => coordFun_mul s n A hmul (p a) (f a)

theorem coordFun_neg (s n : ℕ) (A : Lz s → Lz s) (Q : Lz s) :
    coordFun s n (fun x => -A x) Q = -coordFun s n A Q := by
  simp only [coordFun, mul_neg, neg_mul, map_neg, neg_div]

theorem Ax_add (s : ℕ) (x y : Lz s) : Ax s (x + y) = Ax s x + Ax s y := by
  simp only [Ax, mul_add, map_add]
  ring

theorem Ax_intmul (s : ℕ) (k : ℤ) (x : Lz s) : Ax s ((k : Lz s) * x) = (k : Lz s) * Ax s x := by
  simp only [Ax, map_mul, map_intCast]
  ring

theorem Ay_add (s : ℕ) (x y : Lz s) : Ay s (x + y) = Ay s x + Ay s y := by
  simp only [Ay, mul_add, map_add]
  ring

theorem Ay_intmul (s : ℕ) (k : ℤ) (x : Lz s) : Ay s ((k : Lz s) * x) = (k : Lz s) * Ay s x := by
  simp only [Ay, map_mul, map_intCast]
  ring

/-! ## The monomial computation -/

private theorem sg_bvec_zpow (s m : ℕ) :
    bvec s m = (zeta s ^ (m : ℤ) + zeta s ^ (1 - (m : ℤ))) / (1 + zeta s) := by
  simp only [bvec, zpow_natCast]

private theorem sg_zeta_mul_inv_denom (s : ℕ) :
    zeta s * (1 + (zeta s)⁻¹) = 1 + zeta s := by
  rw [mul_add, mul_one, mul_inv_cancel₀ (zeta_ne_zero s), add_comm]

theorem sg_inv_denom_ne_zero (s : ℕ) (hs : 2 ≤ s) : 1 + (zeta s)⁻¹ ≠ 0 := by
  intro h
  apply bvec_denom_ne_zero s hs
  rw [← sg_zeta_mul_inv_denom, h, mul_zero]

private theorem sg_bvec_conj (s m : ℕ) :
    bvec s m = (zeta s ^ (-(m : ℤ)) + zeta s ^ ((m : ℤ) - 1)) / (1 + (zeta s)⁻¹) := by
  have hmul (a : ℤ) : zeta s * zeta s ^ a = zeta s ^ (1 + a) :=
    (zpow_one_add₀ (zeta_ne_zero s) a).symm
  calc
    bvec s m = (zeta s * (zeta s ^ (-(m : ℤ)) + zeta s ^ ((m : ℤ) - 1))) /
        (zeta s * (1 + (zeta s)⁻¹)) := by
      rw [sg_bvec_zpow, sg_zeta_mul_inv_denom, mul_add, hmul, hmul,
        show 1 + -(m : ℤ) = 1 - (m : ℤ) by omega,
        show 1 + ((m : ℤ) - 1) = m by omega, add_comm (zeta s ^ (m : ℤ))]
    _ = _ := mul_div_mul_left _ _ (zeta_ne_zero s)

private theorem sg_gram_cancel {K : Type*} [Field K] (d e c x y : K)
    (hd : d ≠ 0) (he : e ≠ 0) (hc : c ≠ 0) :
    d * e / c * (x / d) * (y / e) = c⁻¹ * (x * y) := by
  field_simp [hd, he, hc]

private theorem sg_gram_expand (s : ℕ) (a b : ℤ) :
    (zeta s ^ a + zeta s ^ (1 - a)) * (zeta s ^ (-b) + zeta s ^ (b - 1)) =
      zeta s ^ (a - b) + zeta s ^ (a + b - 1) +
      zeta s ^ (1 - a - b) + zeta s ^ (b - a) := by
  simp only [add_mul, mul_add, ← zpow_add₀ (zeta_ne_zero s)]
  rw [show a + -b = a - b by omega, show a + (b - 1) = a + b - 1 by omega,
    show 1 - a + -b = 1 - a - b by omega, show 1 - a + (b - 1) = b - a by omega]
  ac_rfl

/-- The trace pairing of `(ζ^k + ζ^(1-k))/(1 + ζ)` with `b_n`. -/
theorem sg_coord_core (s : ℕ) (hs : 2 ≤ s) (k : ℤ) (n : ℕ) :
    Algebra.trace ℚ (Lz s) (gam s * ((zeta s ^ k + zeta s ^ (1 - k)) / (1 + zeta s)) *
      bvec s n) / 2 = tz s (k - n) + tz s (k + n - 1) := by
  have hd := bvec_denom_ne_zero s hs
  have he := sg_inv_denom_ne_zero s hs
  have hn : (Nn s : Lz s) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))
  have hN : (Nn s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))
  have hsm (X : Lz s) : ((Nn s : Lz s))⁻¹ * X = ((Nn s : ℚ))⁻¹ • X := by
    rw [Algebra.smul_def, map_inv₀, map_natCast]
  rw [gam, sg_bvec_conj s n, sg_gram_cancel _ _ _ _ _ hd he hn, sg_gram_expand, hsm, map_smul,
    smul_eq_mul]
  simp only [map_add, trace_zeta_zpow_all]
  rw [show (1 : ℤ) - k - n = -(k + n - 1) by ring, tz_neg,
    show (n : ℤ) - k = -(k - n) by ring, tz_neg]
  have key : ∀ (N a b : ℚ), N ≠ 0 → N⁻¹ * (N * a + N * b + N * b + N * a) / 2 = a + b := by
    intro N a b h0
    rw [show N⁻¹ * (N * a + N * b + N * b + N * a) = (N⁻¹ * N) * (2 * (a + b)) by ring,
      inv_mul_cancel₀ h0]
    ring
  exact key _ _ _ hN

theorem sg_cconj_two_div (s : ℕ) (hs : 2 ≤ s) :
    cconj s (2 / (1 + zeta s)) = 2 * zeta s / (1 + zeta s) := by
  have hz := zeta_ne_zero s
  simp only [map_div₀, map_ofNat, map_add, map_one, cconj_zeta]
  rw [div_eq_div_iff (sg_inv_denom_ne_zero s hs) (bvec_denom_ne_zero s hs)]
  linear_combination (-2 : Lz s) * mul_inv_cancel₀ hz

theorem sg_cconj_two_div_mul (s : ℕ) (hs : 2 ≤ s) (Q : Lz s) :
    cconj s (2 / (1 + zeta s) * Q) = 2 / (1 + zeta s) * (zeta s * cconj s Q) := by
  rw [map_mul, sg_cconj_two_div s hs]
  ring

theorem Ax_zpow (s : ℕ) (hs : 2 ≤ s) (k : ℤ) :
    Ax s (zeta s ^ k) = (zeta s ^ k + zeta s ^ (1 - k)) / (1 + zeta s) := by
  have hz := zeta_ne_zero s
  have h1k : zeta s ^ (1 - k) = zeta s * zeta s ^ (-k) := by
    rw [sub_eq_add_neg, zpow_add₀ hz, zpow_one]
  rw [Ax, sg_cconj_two_div_mul s hs, map_zpow₀, cconj_zeta, inv_zpow', h1k]
  ring

theorem Ay_zpow (s : ℕ) (hs : 2 ≤ s) (k : ℤ) :
    Ay s (zeta s ^ k) = (zeta s ^ (k - ((Nn s / 2 : ℕ) : ℤ)) +
      zeta s ^ (1 - (k - ((Nn s / 2 : ℕ) : ℤ)))) / (1 + zeta s) := by
  have hz := zeta_ne_zero s
  have hJinv : (zeta s ^ (Nn s / 2))⁻¹ = -(zeta s ^ (Nn s / 2)) := by
    apply inv_eq_of_mul_eq_one_right
    rw [mul_neg, ← sq, j_sq s hs, neg_neg]
  have hk1 : zeta s ^ (k - ((Nn s / 2 : ℕ) : ℤ)) = zeta s ^ k * (zeta s ^ (Nn s / 2))⁻¹ := by
    rw [zpow_sub₀ hz, zpow_natCast, div_eq_mul_inv]
  have hk2 : zeta s ^ (1 - (k - ((Nn s / 2 : ℕ) : ℤ))) =
      zeta s * zeta s ^ (-k) * zeta s ^ (Nn s / 2) := by
    rw [show (1 : ℤ) - (k - ((Nn s / 2 : ℕ) : ℤ)) = 1 + -k + ((Nn s / 2 : ℕ) : ℤ) by ring,
      zpow_add₀ hz, zpow_add₀ hz, zpow_one, zpow_natCast]
  rw [Ay, sg_cconj_two_div_mul s hs, map_zpow₀, cconj_zeta, inv_zpow', hk1, hk2, hJinv,
    div_eq_mul_inv _ (2 * zeta s ^ (Nn s / 2)), mul_inv, hJinv]
  ring

theorem coord_x_zpow (s : ℕ) (hs : 2 ≤ s) (n : ℕ) (k : ℤ) :
    coordFun s n (Ax s) (zeta s ^ k) = tz s (k + -(n : ℤ)) + tz s (k + ((n : ℤ) - 1)) := by
  rw [coordFun, Ax_zpow s hs, sg_coord_core s hs]
  exact congrArg₂ (· + ·) (congrArg (tz s) (by ring)) (congrArg (tz s) (by ring))

theorem coord_y_zpow (s : ℕ) (hs : 2 ≤ s) (n : ℕ) (k : ℤ) :
    coordFun s n (Ay s) (zeta s ^ k) =
      tz s (k + (-((Nn s / 2 : ℕ) : ℤ) - n)) + tz s (k + (-((Nn s / 2 : ℕ) : ℤ) + n - 1)) := by
  rw [coordFun, Ay_zpow s hs, sg_coord_core s hs]
  exact congrArg₂ (· + ·) (congrArg (tz s) (by ring)) (congrArg (tz s) (by ring))

/-! ## Signs of the coordinates -/

theorem coord_signs_gsp (s : ℕ) (hs : 2 ≤ s) (n : ℕ) (A : Lz s → Lz s)
    (hadd : ∀ x y, A (x + y) = A x + A y)
    (hmul : ∀ (k : ℤ) x, A ((k : Lz s) * x) = (k : Lz s) * A x)
    (f₁ f₂ : ℤ) (hf : (f₁ + f₂) % 2 = 1)
    (hmono : ∀ k : ℤ, coordFun s n A (zeta s ^ k) = tz s (k + f₁) + tz s (k + f₂))
    {P : Lz s} (hP : IsGSP P) :
    coordFun s n A P = 1 ∨ coordFun s n A P = -1 := by
  obtain ⟨par, p, ε, d, hpar, hp, hε, rfl⟩ := hP
  obtain ⟨e₁, e₂, he, hkey⟩ : ∃ e₁ e₂ : ℤ, (e₁ + e₂) % 2 = 1 ∧ ∀ a : ℕ,
      tz s (ε * (a : ℤ) + d + f₁) + tz s (ε * (a : ℤ) + d + f₂) =
        tz s ((a : ℤ) + e₁) + tz s ((a : ℤ) + e₂) := by
    rcases hε with rfl | rfl
    · exact ⟨d + f₁, d + f₂, by omega, fun a =>
        congrArg₂ (· + ·) (congrArg (tz s) (by ring)) (congrArg (tz s) (by ring))⟩
    · exact ⟨-d - f₁, -d - f₂, by omega, fun a =>
        congrArg₂ (· + ·) ((tz_neg s _).symm.trans (congrArg (tz s) (by ring)))
          ((tz_neg s _).symm.trans (congrArg (tz s) (by ring)))⟩
  have hsum : coordFun s n A (∑ m ∈ (range (Nn s)).filter (fun m => m % 2 = par),
      (p m : Lz s) * zeta s ^ (ε * (m : ℤ) + d)) =
      ∑ a ∈ (range (Nn s)).filter (fun m => m % 2 = par),
        (p a : ℚ) * (tz s ((a : ℤ) + e₁) + tz s ((a : ℤ) + e₂)) := by
    refine (coordFun_sum s n A hadd hmul _ p (fun m => zeta s ^ (ε * (m : ℤ) + d))).trans
      (Finset.sum_congr rfl fun a _ => ?_)
    exact congrArg (fun t => (p a : ℚ) * t) ((hmono _).trans (hkey a))
  rw [hsum]
  exact sg_pair_sum s hs par hpar p hp e₁ e₂ he

theorem Phi_coord0 (s : ℕ) (m : Fin (Nn s / 2)) (P₁ P₂ : Lz s) :
    Phi (m, 0) ((2 / (1 + zeta s)) * P₁, (2 / (1 + zeta s)) * P₂) =
      coordFun s ((m : ℕ) + 1) (Ax s) P₁ := rfl

theorem Phi_coord1 (s : ℕ) (m : Fin (Nn s / 2)) (P₁ P₂ : Lz s) :
    Phi (m, 1) ((2 / (1 + zeta s)) * P₁, (2 / (1 + zeta s)) * P₂) =
      coordFun s ((m : ℕ) + 1) (Ax s) P₂ := rfl

theorem Phi_coord2 (s : ℕ) (m : Fin (Nn s / 2)) (P₁ P₂ : Lz s) :
    Phi (m, 2) ((2 / (1 + zeta s)) * P₁, (2 / (1 + zeta s)) * P₂) =
      coordFun s ((m : ℕ) + 1) (Ay s) P₁ := rfl

theorem Phi_coord3 (s : ℕ) (m : Fin (Nn s / 2)) (P₁ P₂ : Lz s) :
    Phi (m, 3) ((2 / (1 + zeta s)) * P₁, (2 / (1 + zeta s)) * P₂) =
      coordFun s ((m : ℕ) + 1) (fun x => -Ay s x) P₂ := rfl

/-- Lemma 4 for generalized sign polynomials. -/
theorem phi_signs_gsp (s : ℕ) (hs : 2 ≤ s) {P₁ P₂ : Lz s} (h₁ : IsGSP P₁) (h₂ : IsGSP P₂)
    (c : Fin (Nn s / 2) × Fin 4) :
    Phi c ((2 / (1 + zeta s)) * P₁, (2 / (1 + zeta s)) * P₂) = 1 ∨
      Phi c ((2 / (1 + zeta s)) * P₁, (2 / (1 + zeta s)) * P₂) = -1 := by
  obtain ⟨m, e⟩ := c
  have hx : ∀ {P : Lz s}, IsGSP P → coordFun s ((m : ℕ) + 1) (Ax s) P = 1 ∨
      coordFun s ((m : ℕ) + 1) (Ax s) P = -1 := fun hP =>
    coord_signs_gsp s hs _ (Ax s) (Ax_add s) (Ax_intmul s) _ _ (by omega)
      (coord_x_zpow s hs _) hP
  have hy : ∀ {P : Lz s}, IsGSP P → coordFun s ((m : ℕ) + 1) (Ay s) P = 1 ∨
      coordFun s ((m : ℕ) + 1) (Ay s) P = -1 := fun hP =>
    coord_signs_gsp s hs _ (Ay s) (Ay_add s) (Ay_intmul s) _ _ (by omega)
      (coord_y_zpow s hs _) hP
  have h4 : ∀ e : Fin 4, e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by decide
  rcases h4 e with rfl | rfl | rfl | rfl
  · rw [Phi_coord0]
    exact hx h₁
  · rw [Phi_coord1]
    exact hx h₂
  · rw [Phi_coord2]
    exact hy h₁
  · rw [Phi_coord3, coordFun_neg]
    rcases hy h₂ with h | h
    · right
      rw [h]
    · left
      rw [h, neg_neg]

/-- Lemma 4 (the pinned form `Phi_signs`). -/
theorem phi_signs_proof (s : ℕ) (hs : 2 ≤ s) {P₁ P₂ : Lz s} (h₁ : IsSignPoly P₁)
    (h₂ : IsSignPoly P₂) (c : Fin (Nn s / 2) × Fin 4) :
    Phi c ((2 / (1 + zeta s)) * P₁, (2 / (1 + zeta s)) * P₂) = 1 ∨
      Phi c ((2 / (1 + zeta s)) * P₁, (2 / (1 + zeta s)) * P₂) = -1 :=
  phi_signs_gsp s hs (gsp_of_sign h₁) (gsp_of_sign h₂) c

end PPSq

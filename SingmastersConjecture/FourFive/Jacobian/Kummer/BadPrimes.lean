/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib
public import SingmastersConjecture.FourFive.Defs
public import SingmastersConjecture.FourFive.Jacobian.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Defs
public import SingmastersConjecture.FourFive.Jacobian.LocDefs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.ScalePrimEquiv

@[expose] public section

namespace SingmastersConjecture

/-! ### `ZLoc45` valuation, Hensel/Newton lifting, and bad-prime helpers -/

private structure BadPrimeSpec (p : ℕ) [Fact p.Prime] where
  hp5 : p ≠ 5
  r_p : ℤ
  c_p : ℤ
  hc : ¬ (p : ℤ) ∣ c_p
  h0 : (p : ℤ) ^ 2 ∣ 5 * (r_p ^ 5 - 5 * r_p ^ 3 + 4 * r_p + 5) - (p : ℤ) * c_p
  h1 : (p : ℤ) ∣ 25 * r_p ^ 4 - 75 * r_p ^ 2 + 20
  hnull : ∀ u : Fin 4 → ZMod p, rkummerQuarticR45 u = 0 → (∀ i, rkummerDeltaR45 u i = 0) →
    (r_p : ZMod p) ^ 2 * u 0 - (r_p : ZMod p) * u 1 + u 2 = 0

private structure DoubleRootData (a b : Polynomial ℚ) (p : ℕ) [Fact p.Prime] (r_p : ℤ) where
  hdeg2 : a.natDegree = 2
  s₁z : ZLoc45 p
  s₂z : ZLoc45 p
  x₄z : ZLoc45 p
  t : ZMod p
  hs1 : s₁z.1 = -a.coeff 1
  hs2 : s₂z.1 = a.coeff 0
  hx4 : x₄z.1 = (1 / 5 : ℚ) * b.coeff 1 ^ 2 - (-a.coeff 1) * ((-a.coeff 1) ^ 2 - a.coeff 0 - 5)
  hs1_r : redZLoc45 p s₁z = 2 * (r_p : ZMod p)
  hs2_r : redZLoc45 p s₂z = (r_p : ZMod p) ^ 2
  hx4_r : redZLoc45 p x₄z = t
  hdt : ∀ i, rkummerDeltaR45 ![1, 2 * (r_p : ZMod p), (r_p : ZMod p) ^ 2, t] i = 0

private lemma padicValRat_eq {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : x ≠ 0) :
    padicValRat p x = (padicValInt p x.num : ℤ) - (padicValNat p x.den : ℤ) := by
  conv_lhs => rw [← Rat.num_div_den x]
  rw [padicValRat.div (Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hx))
    (Nat.cast_ne_zero.mpr x.den_nz), padicValRat.of_int, padicValRat.of_nat]

private lemma mem_zloc_iff {p : ℕ} [hp : Fact p.Prime] (x : ℚ) :
    x ∈ ZLoc45 p ↔ 0 ≤ padicValRat p x := by
  by_cases hx : x = 0
  · subst hx; simp [ZLoc45]
  · rw [padicValRat_eq hx]
    refine ⟨fun h => by simp [padicValNat.eq_zero_of_not_dvd h], fun h hpd => ?_⟩
    have hpn : ¬ p ∣ x.num.natAbs := fun h1 =>
      hp.out.not_dvd_one (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd h1 hpd)
    have hn : padicValInt p x.num = 0 := by
      simpa [padicValInt] using padicValNat.eq_zero_of_not_dvd hpn
    have hd : 1 ≤ padicValNat p x.den := one_le_padicValNat_of_dvd x.den_nz hpd
    omega

private lemma mem_zloc_of_sq {p : ℕ} [Fact p.Prime] {x : ℚ} (h : x ^ 2 ∈ ZLoc45 p) :
    x ∈ ZLoc45 p := by
  rw [mem_zloc_iff, padicValRat.pow] at h; rw [mem_zloc_iff]; omega

private lemma int_dvd_of_val_pos {p : ℕ} [Fact p.Prime] {z : ℤ}
    (h : z ≠ 0 → 1 ≤ padicValRat p (z : ℚ)) : (p : ℤ) ∣ z := by
  by_cases hz : z = 0
  · simp [hz]
  · have hv := h hz; rw [padicValRat.of_int] at hv; simp only [padicValInt] at hv
    exact Int.ofNat_dvd_left.mpr (dvd_trans
      (dvd_pow_self p (by omega : padicValNat p z.natAbs ≠ 0)) pow_padicValNat_dvd)

private lemma div_int_mem_zloc {p : ℕ} [Fact p.Prime] (n d : ℤ) (hd : (d : ZMod p) ≠ 0) :
    ∃ h : (n : ℚ) / (d : ℚ) ∈ ZLoc45 p,
      redZLoc45 p ⟨(n : ℚ) / (d : ℚ), h⟩ = (n : ZMod p) * (d : ZMod p)⁻¹ := by
  have hpd : ¬ (p : ℤ) ∣ d := fun h => hd ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mpr h)
  have hd0 : d ≠ 0 := fun h0 => hpd (by simp [h0])
  have hmem : (n : ℚ) / (d : ℚ) ∈ ZLoc45 p := by
    rw [mem_zloc_iff]; by_cases hn : n = 0
    · simp [hn]
    · rw [padicValRat.div (Int.cast_ne_zero.mpr hn) (Int.cast_ne_zero.mpr hd0),
        padicValRat.of_int, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hpd]; omega
  refine ⟨hmem, ?_⟩
  have hr : redZLoc45 p ⟨(n : ℚ) / (d : ℚ), hmem⟩ * (d : ZMod p) = (n : ZMod p) := by
    simpa using congrArg (redZLoc45 p)
      (Subtype.ext (div_mul_cancel₀ _ (Int.cast_ne_zero.mpr hd0)) :
        (⟨(n : ℚ) / (d : ℚ), hmem⟩ : ZLoc45 p) * (d : ZLoc45 p) = (n : ZLoc45 p))
  rw [← hr, mul_assoc, mul_inv_cancel₀ hd, mul_one]

private lemma mem_div_p_zloc {p : ℕ} [hp : Fact p.Prime] (z : ZLoc45 p)
    (hz : redZLoc45 p z = 0) : z.1 / (p : ℚ) ∈ ZLoc45 p := by
  by_cases hz0 : z.1 = 0
  · simp [hz0]
  · have hden : (z.1.den : ZMod p) ≠ 0 := fun h => z.2 ((ZMod.natCast_eq_zero_iff z.1.den p).mp h)
    have hp_num : (p : ℤ) ∣ z.1.num := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      ((mul_eq_zero.mp hz).resolve_right (inv_ne_zero hden))
    have hvn : 1 ≤ padicValInt p z.1.num := one_le_padicValNat_of_dvd
      (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hz0)) (Int.ofNat_dvd_left.mp hp_num)
    have hvd : padicValNat p z.1.den = 0 := padicValNat.eq_zero_of_not_dvd z.2
    rw [mem_zloc_iff, padicValRat.div hz0 (Nat.cast_ne_zero.mpr hp.out.ne_zero),
      padicValRat_eq hz0, padicValRat.self hp.out.one_lt]; omega

private lemma inv_mem_zloc {p : ℕ} [Fact p.Prime] (z : ZLoc45 p)
    (hz : redZLoc45 p z ≠ 0) : z.1 ≠ 0 ∧ z.1⁻¹ ∈ ZLoc45 p := by
  have hnum : (z.1.num : ZMod p) ≠ 0 := fun h =>
    hz (by change (z.1.num : ZMod p) * _ = 0; simp [h])
  have hne : z.1 ≠ 0 := fun h => hnum (by simp [h])
  have hpn : ¬ (p : ℤ) ∣ z.1.num := fun h =>
    hnum ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h)
  refine ⟨hne, ?_⟩
  rw [mem_zloc_iff, padicValRat.inv, padicValRat_eq hne,
    padicValInt.eq_zero_of_not_dvd hpn, padicValNat.eq_zero_of_not_dvd z.2]; simp

private lemma quad_newton_lift {p : ℕ} [hp : Fact p.Prime] (a₂ c₁ c₂ : ZLoc45 p) (r₀ : ℤ)
    (hA0 : redZLoc45 p (a₂ * (r₀ : ZLoc45 p) ^ 2 - c₁ * (r₀ : ZLoc45 p) + c₂) = 0)
    (hAp0 : redZLoc45 p (2 * a₂ * (r₀ : ZLoc45 p) - c₁) ≠ 0) :
    ∀ j : ℕ, ∃ r y : ZLoc45 p, redZLoc45 p r = (r₀ : ZMod p) ∧
      a₂.1 * r.1 ^ 2 - c₁.1 * r.1 + c₂.1 = (p : ℚ) ^ (j + 1) * y.1 := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  intro j; induction j with
  | zero =>
    let A0 : ZLoc45 p := a₂ * (r₀ : ZLoc45 p) ^ 2 - c₁ * (r₀ : ZLoc45 p) + c₂
    refine ⟨(r₀ : ZLoc45 p), ⟨A0.1 / (p : ℚ), mem_div_p_zloc A0 hA0⟩, by simp, ?_⟩
    change A0.1 = (p : ℚ) ^ 1 * (A0.1 / (p : ℚ)); rw [pow_one, mul_div_cancel₀ _ hp0]
  | succ j ih =>
    rcases ih with ⟨r, y, hr_red, hAr⟩
    let Apz : ZLoc45 p := 2 * a₂ * r - c₁
    have hAp_red : redZLoc45 p Apz ≠ 0 := by
      have : redZLoc45 p Apz = redZLoc45 p (2 * a₂ * (r₀ : ZLoc45 p) - c₁) := by
        simp [Apz, hr_red]
      rwa [this]
    obtain ⟨hAp_ne, hAp_inv⟩ := inv_mem_zloc Apz hAp_red
    let step : ZLoc45 p := (p : ZLoc45 p) ^ (j + 1) * (y * ⟨Apz.1⁻¹, hAp_inv⟩)
    refine ⟨r - step, (p : ZLoc45 p) ^ j * a₂ * (y * ⟨Apz.1⁻¹, hAp_inv⟩) ^ 2, ?_, ?_⟩
    · simp [step, zero_pow (by omega : j + 1 ≠ 0), hr_red]
    · have hmul : (2 * a₂.1 * r.1 - c₁.1) * step.1 = a₂.1 * r.1 ^ 2 - c₁.1 * r.1 + c₂.1 := by
        change Apz.1 * ((p : ℚ) ^ (j + 1) * (y.1 * Apz.1⁻¹)) = _; rw [hAr]; field_simp [hAp_ne]
      have htay : a₂.1 * (r - step).1 ^ 2 - c₁.1 * (r - step).1 + c₂.1 = a₂.1 * step.1 ^ 2 := by
        change a₂.1 * (r.1 - step.1) ^ 2 - c₁.1 * (r.1 - step.1) + c₂.1 = _
        linear_combination -hmul
      rw [htay]
      change a₂.1 * ((p : ℚ) ^ (j + 1) * (y.1 * Apz.1⁻¹)) ^ 2 =
        (p : ℚ) ^ (j + 1 + 1) * ((p : ℚ) ^ j * a₂.1 * (y.1 * Apz.1⁻¹) ^ 2)
      have hexp : ((p : ℚ) ^ (j + 1)) ^ 2 = (p : ℚ) ^ (j + 1 + 1) * (p : ℚ) ^ j := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [mul_pow]; linear_combination a₂.1 * (y.1 * Apz.1⁻¹) ^ 2 * hexp

private lemma eval_curve_shift {p : ℕ} [hp : Fact p.Prime] (S : BadPrimeSpec p)
    (r : ZLoc45 p) (hr : redZLoc45 p r = (S.r_p : ZMod p)) :
    ∃ e : ZLoc45 p, (curvePoly45 ℚ).eval r.1 = (p : ℚ) * (S.c_p : ℚ) + (p : ℚ) ^ 2 * e.1 := by
  rcases S.h0 with ⟨q0, hq0⟩; rcases S.h1 with ⟨q1, hq1⟩
  let α : ZLoc45 p := ⟨(r - (S.r_p : ZLoc45 p)).1 / (p : ℚ), mem_div_p_zloc _ (by simp [hr])⟩
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hr_eq : r.1 = (S.r_p : ℚ) + (p : ℚ) * α.1 := by
    change r.1 = (S.r_p : ℚ) + (p : ℚ) * ((r.1 - (S.r_p : ℚ)) / (p : ℚ)); field_simp; ring
  let h : ZLoc45 p := (p : ZLoc45 p) * α
  refine ⟨(q0 : ZLoc45 p) + (q1 : ZLoc45 p) * α + α ^ 2 * (50 * (S.r_p : ZLoc45 p) ^ 3 -
    75 * (S.r_p : ZLoc45 p) + (50 * (S.r_p : ZLoc45 p) ^ 2 - 25) * h +
    25 * (S.r_p : ZLoc45 p) * h ^ 2 + 5 * h ^ 3), ?_⟩
  have hq0' : 5 * ((S.r_p : ℚ) ^ 5 - 5 * (S.r_p : ℚ) ^ 3 + 4 * (S.r_p : ℚ) + 5) -
      (p : ℚ) * (S.c_p : ℚ) = (p : ℚ) ^ 2 * (q0 : ℚ) := by exact_mod_cast hq0
  have hq1' : 25 * (S.r_p : ℚ) ^ 4 - 75 * (S.r_p : ℚ) ^ 2 + 20 = (p : ℚ) * (q1 : ℚ) := by
    exact_mod_cast hq1
  simp only [curvePoly45, polyF45, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat, hr_eq]
  change _ = (p : ℚ) * (S.c_p : ℚ) + (p : ℚ) ^ 2 * ((q0 : ℚ) + (q1 : ℚ) * α.1 +
    α.1 ^ 2 * (50 * (S.r_p : ℚ) ^ 3 - 75 * (S.r_p : ℚ) +
      (50 * (S.r_p : ℚ) ^ 2 - 25) * ((p : ℚ) * α.1) +
      25 * (S.r_p : ℚ) * ((p : ℚ) * α.1) ^ 2 + 5 * ((p : ℚ) * α.1) ^ 3))
  linear_combination hq0' + (p : ℚ) * α.1 * hq1'

private lemma sq_ne_p_mul {p : ℕ} [hp : Fact p.Prime] {c_p : ℤ} (hc : ¬ (p : ℤ) ∣ c_p)
    (x : ℚ) (e : ZLoc45 p) (hx : x ^ 2 = (p : ℚ) * (c_p : ℚ) + (p : ℚ) ^ 2 * e.1) : False := by
  let rhs : ZLoc45 p := (p : ZLoc45 p) * (c_p : ZLoc45 p) + (p : ZLoc45 p) ^ 2 * e
  let xz : ZLoc45 p := ⟨x, mem_zloc_of_sq (show x ^ 2 ∈ ZLoc45 p from hx.symm ▸ rhs.2)⟩
  have hred0 : redZLoc45 p xz = 0 := eq_zero_of_pow_eq_zero (n := 2) (by
    simpa [rhs] using congrArg (redZLoc45 p) (Subtype.ext hx : xz ^ 2 = rhs))
  let yz : ZLoc45 p := ⟨x / (p : ℚ), mem_div_p_zloc xz hred0⟩
  have hcp : (c_p : ZLoc45 p) = (p : ZLoc45 p) * (yz ^ 2 - e) := Subtype.ext (by
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    change (c_p : ℚ) = (p : ℚ) * ((x / (p : ℚ)) ^ 2 - e.1); field_simp at hx ⊢
    linear_combination -hx)
  exact hc ((ZMod.intCast_zmod_eq_zero_iff_dvd c_p p).mp (by
    simpa using congrArg (redZLoc45 p) hcp))

/-! ### Mumford degree-2 unpacking and Kummer utilities -/

private noncomputable def mumfordQ45 (a b : Polynomial ℚ) : Polynomial ℚ :=
  let s₁ := -a.coeff 1; let s₂ := a.coeff 0; let b₁ := b.coeff 1
  Polynomial.C 5 * Polynomial.X ^ 3 + Polynomial.C (5 * s₁) * Polynomial.X ^ 2 +
    Polynomial.C (5 * s₁ ^ 2 - 5 * s₂ - 25) * Polynomial.X +
    Polynomial.C (5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁ - b₁ ^ 2)

private def mumfordQZLoc {p : ℕ} [Fact p.Prime] (s₁ s₂ x₄ r : ZLoc45 p) : ZLoc45 p :=
  5 * r ^ 3 + 5 * s₁ * r ^ 2 + (5 * s₁ ^ 2 - 5 * s₂ - 25) * r +
    (5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁ - 5 * (x₄ + s₁ * (s₁ ^ 2 - s₂ - 5)))

private lemma mumfordQZLoc_val {p : ℕ} [Fact p.Prime] {a b : Polynomial ℚ}
    (s₁z s₂z x₄z r : ZLoc45 p) (hs1 : s₁z.1 = -a.coeff 1) (hs2 : s₂z.1 = a.coeff 0)
    (hx4 : x₄z.1 = (1 / 5 : ℚ) * b.coeff 1 ^ 2 -
      (-a.coeff 1) * ((-a.coeff 1) ^ 2 - a.coeff 0 - 5)) :
    (mumfordQZLoc s₁z s₂z x₄z r).1 = (mumfordQ45 a b).eval r.1 := by
  simp only [mumfordQ45, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  change 5 * r.1 ^ 3 + 5 * s₁z.1 * r.1 ^ 2 + (5 * s₁z.1 ^ 2 - 5 * s₂z.1 - 25) * r.1 +
    (5 * s₁z.1 ^ 3 - 10 * s₁z.1 * s₂z.1 - 25 * s₁z.1 -
      5 * (x₄z.1 + s₁z.1 * (s₁z.1 ^ 2 - s₂z.1 - 5))) = _
  rw [hs1, hs2, hx4]; ring

private lemma absurd_of_aq_dvd_p2 {p : ℕ} [Fact p.Prime] (S : BadPrimeSpec p)
    {a b : Polynomial ℚ} (hdiv : curvePoly45 ℚ - b ^ 2 = a * mumfordQ45 a b)
    (r e₁ : ZLoc45 p) (hr : redZLoc45 p r = (S.r_p : ZMod p))
    (haq : a.eval r.1 * (mumfordQ45 a b).eval r.1 = (p : ℚ) ^ 2 * e₁.1) : False := by
  obtain ⟨e₂, hF⟩ := eval_curve_shift S r hr
  have hev := congrArg (Polynomial.eval r.1) hdiv
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul] at hev
  exact sq_ne_p_mul S.hc (b.eval r.1) (e₂ - e₁) (by
    change _ = (p : ℚ) * (S.c_p : ℚ) + (p : ℚ) ^ 2 * (e₂.1 - e₁.1); linarith)

private lemma mumford_deg2 {a b : Polynomial ℚ} (hred : IsReducedMumford45 a b)
    (hdeg2 : a.natDegree = 2) :
    a = Polynomial.X ^ 2 - Polynomial.C (-a.coeff 1) * Polynomial.X + Polynomial.C (a.coeff 0) ∧
    b = Polynomial.C (b.coeff 1) * Polynomial.X + Polynomial.C (b.coeff 0) ∧
    curvePoly45 ℚ - b ^ 2 = a * mumfordQ45 a b ∧
    rkummerQuarticR45 (rkummerRat45 a b) = 0 := by
  set s₁ : ℚ := -a.coeff 1; set s₂ : ℚ := a.coeff 0
  set b₁ : ℚ := b.coeff 1; set b₀ : ℚ := b.coeff 0
  have ha_deg : a.degree = (2 : ℕ) := by rw [Polynomial.degree_eq_natDegree hred.1.ne_zero, hdeg2]
  have hb_lt : b.degree < (2 : ℕ) := ha_deg ▸ hred.2.2.1
  have hlc : a.coeff 2 = 1 := hdeg2 ▸ hred.1.leadingCoeff
  have ha_eq : a = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ := by
    ext n; match n with
    | 0 => simp [s₂] | 1 => simp [s₁] | 2 => simp [hlc]
    | n + 3 => simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < n + 3)]
  have hb_eq : b = Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀ := by
    ext n; match n with
    | 0 => simp [b₀] | 1 => simp [b₁]
    | n + 2 => simp [(Polynomial.degree_lt_iff_coeff_zero b 2).mp hb_lt (n + 2) (by omega)]
  let R₁ : ℚ := (5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20) -
    s₁ * b₁ ^ 2 - 2 * b₁ * b₀
  let R₀ : ℚ := (-5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25) + s₂ * b₁ ^ 2 - b₀ ^ 2
  have hrem : curvePoly45 ℚ - b ^ 2 - a * mumfordQ45 a b =
      Polynomial.C R₁ * Polynomial.X + Polynomial.C R₀ := by
    simp only [mumfordQ45, curvePoly45, polyF45]
    rw [show -a.coeff 1 = s₁ from rfl, show a.coeff 0 = s₂ from rfl, show b.coeff 1 = b₁ from rfl,
      ha_eq, hb_eq]
    simp only [R₁, R₀, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; ring
  have hrem0 : Polynomial.C R₁ * Polynomial.X + Polynomial.C R₀ = 0 :=
    Polynomial.eq_zero_of_dvd_of_degree_lt (hrem ▸ dvd_sub hred.2.2.2 (dvd_mul_right a _))
      (by rw [ha_deg, Polynomial.degree_lt_iff_coeff_zero]; rintro (_ | _ | m) hm <;> simp_all)
  have hR1 : R₁ = 0 := by simpa using congrArg (fun p : Polynomial ℚ => p.coeff 1) hrem0
  have hR0 : R₀ = 0 := by simpa using congrArg (fun p : Polynomial ℚ => p.coeff 0) hrem0
  refine ⟨ha_eq, hb_eq, sub_eq_zero.mp (hrem.trans hrem0), ?_⟩
  have hq25 : 25 * rkummerQuarticR45 (rkummerRat45 a b) =
      R₁ ^ 2 + 4 * b₁ * b₀ * R₁ - 4 * b₁ ^ 2 * R₀ := by
    simp only [rkummerRat45, hdeg2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
      ↓reduceIte, rkummerQuarticR45, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      R₁, R₀, s₁, s₂, b₁, b₀]; ring
  rw [hR1, hR0] at hq25; linarith

private lemma rkummerDeltaR45_scale {R : Type*} [CommRing R] (c : R) (u : Fin 4 → R) (i : Fin 4) :
    rkummerDeltaR45 (fun j => c * u j) i = c ^ 4 * rkummerDeltaR45 u i := by
  fin_cases i <;> (dsimp [rkummerDeltaR45, rkummerDelta1R45, rkummerDelta2R45, rkummerDelta3R45,
    rkummerDelta4R45]; ring)

private lemma dvd_of_dvd_rkummerGcd45 {w : Fin 4 → ℤ} {m : ℕ} (hm : m ∣ rkummerGcd45 w) :
    ∀ i : Fin 4, (m : ℤ) ∣ w i := fun i => Int.ofNat_dvd_left.mpr (by
  fin_cases i
  · exact dvd_trans hm (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
  · exact dvd_trans hm (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  · exact dvd_trans hm (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  · exact dvd_trans hm (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))

private lemma not_all_dvd_of_prim {p : ℕ} [hp : Fact p.Prime] {k : Fin 4 → ℤ}
    (hprim : IsPrimTuple45 k) (h0 : (p : ℤ) ∣ k 0) (h1 : (p : ℤ) ∣ k 1)
    (h2 : (p : ℤ) ∣ k 2) (h3 : (p : ℤ) ∣ k 3) : False :=
  hp.out.not_dvd_one (hprim ▸ Nat.dvd_gcd
    (Nat.dvd_gcd (Int.ofNat_dvd_left.mp h0) (Int.ofNat_dvd_left.mp h1))
    (Nat.dvd_gcd (Int.ofNat_dvd_left.mp h2) (Int.ofNat_dvd_left.mp h3)))

/-! ### Generic bad-prime elimination by degree and integrality -/

private lemma bad_prime_deg_le_one {p : ℕ} [hp : Fact p.Prime] (S : BadPrimeSpec p)
    {a b : Polynomial ℚ} {k : Fin 4 → ℤ} (hred : IsReducedMumford45 a b) (hdeg_lt : a.natDegree < 2)
    (hprim : IsPrimTuple45 k) {α : ℚ} (hα_pos : 0 < α)
    (hα : ∀ i, (k i : ℚ) = α * rkummerRat45 a b i)
    (hdelta : ∀ i, (p : ℤ) ∣ rkummerDelta45 k i)
    (hdelta_z : ∀ i, rkummerDeltaR45 (fun j => (k j : ZMod p)) i = 0)
    (hlin : (S.r_p : ZMod p) ^ 2 * (k 0 : ZMod p) - (S.r_p : ZMod p) * (k 1 : ZMod p) +
      (k 2 : ZMod p) = 0) : False := by
  rcases Nat.lt_succ_iff.mp hdeg_lt |> Nat.le_iff_lt_or_eq.mp with hlt1 | hdeg1
  · have hv : rkummerRat45 a b = ![0, 0, 0, 1] := by
      simp [rkummerRat45, show a.natDegree = 0 by omega]
    have hk0 : k 0 = 0 := by exact_mod_cast (by simpa [hv] using hα 0 : (k 0 : ℚ) = 0)
    have hk1 : k 1 = 0 := by exact_mod_cast (by simpa [hv] using hα 1 : (k 1 : ℚ) = 0)
    have hk2 : k 2 = 0 := by exact_mod_cast (by simpa [hv] using hα 2 : (k 2 : ℚ) = 0)
    have hk3_q : (k 3 : ℚ) = α := by simpa [hv] using hα 3
    have hk3_pos : (0 : ℤ) < k 3 := by exact_mod_cast (hk3_q.symm ▸ hα_pos : (0 : ℚ) < k 3)
    have hk3_abs : (k 3).natAbs = 1 := by
      simpa [IsPrimTuple45, rkummerGcd45, hk0, hk1, hk2] using hprim
    have hk3 : k 3 = 1 := by omega
    exact hp.out.not_dvd_one (Int.ofNat_dvd.mp
      (by simpa [rkummerDelta45, rkummerDelta4_45, hk0, hk1, hk2, hk3] using hdelta 3))
  · set u : ℚ := -a.coeff 0; set y₀ : ℚ := b.coeff 0
    have ha_eq : a = Polynomial.X - Polynomial.C u := by
      have := hred.1.eq_X_add_C hdeg1; simp only [u, map_neg, sub_neg_eq_add]; exact this
    have hb_eq : b = Polynomial.C y₀ := Polynomial.eq_C_of_degree_le_zero (by
      have hda : a.degree = (1 : ℕ) := by rw [Polynomial.degree_eq_natDegree hred.1.ne_zero, hdeg1]
      have hdb : b.degree < (1 : ℕ) := hda ▸ hred.2.2.1
      cases hd : b.degree with
      | bot => simp
      | coe n => rw [hd] at hdb; have := WithBot.coe_lt_coe.mp hdb; simp [show n = 0 by omega])
    have hy0_sq : y₀ ^ 2 = (curvePoly45 ℚ).eval u := by
      have hroot := Polynomial.dvd_iff_isRoot.mp (ha_eq ▸ hred.2.2.2)
      simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, hb_eq,
        Polynomial.eval_C] at hroot; linarith
    have hv : rkummerRat45 a b = ![0, 1, u, u ^ 2] := by simp [rkummerRat45, hdeg1, u]
    have hk0 : k 0 = 0 := by exact_mod_cast (by simpa [hv] using hα 0 : (k 0 : ℚ) = 0)
    have hk1_eq : (k 1 : ℚ) = α := by simpa [hv] using hα 1
    have hk1_ne : (k 1 : ℚ) ≠ 0 := hk1_eq.symm ▸ hα_pos.ne'
    have hk2_q : (k 2 : ℚ) = (k 1 : ℚ) * u := by simpa [hv, hk1_eq] using hα 2
    have hk3_q : (k 3 : ℚ) = (k 1 : ℚ) * u ^ 2 := by simpa [hv, hk1_eq] using hα 3
    by_cases hu_mem : u ∈ ZLoc45 p
    · have hpk1 : ¬ (p : ℤ) ∣ k 1 := fun h1d => by
        have hv1 : 1 ≤ padicValRat p (k 1 : ℚ) := by
          rw [padicValRat.of_int]; simp only [padicValInt]
          exact_mod_cast one_le_padicValNat_of_dvd
            (Int.natAbs_ne_zero.mpr (Int.cast_ne_zero.mp hk1_ne)) (Int.ofNat_dvd_left.mp h1d)
        have hvu : 0 ≤ padicValRat p u := (mem_zloc_iff u).mp hu_mem
        exact not_all_dvd_of_prim hprim (by simp [hk0]) h1d
          (int_dvd_of_val_pos fun h2 => by
            have hu0 : u ≠ 0 := fun h =>
              h2 (Int.cast_eq_zero.mp (show (k 2 : ℚ) = 0 by simp [hk2_q, h]))
            rw [hk2_q, padicValRat.mul hk1_ne hu0]; omega)
          (int_dvd_of_val_pos fun h3 => by
            have hu0 : u ≠ 0 := fun h =>
              h3 (Int.cast_eq_zero.mp (show (k 3 : ℚ) = 0 by simp [hk3_q, h]))
            rw [hk3_q, padicValRat.mul hk1_ne (pow_ne_zero 2 hu0), padicValRat.pow]; omega)
      let uz : ZLoc45 p := ⟨u, hu_mem⟩
      have hk1_z : (k 1 : ZMod p) ≠ 0 := fun h =>
        hpk1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
      have hk2_z : (k 2 : ZMod p) = (k 1 : ZMod p) * redZLoc45 p uz := by
        simpa using congrArg (redZLoc45 p)
          (Subtype.ext hk2_q : (k 2 : ZLoc45 p) = (k 1 : ZLoc45 p) * uz)
      have hu_red : redZLoc45 p uz = (S.r_p : ZMod p) := by
        rw [hk0, Int.cast_zero, mul_zero, zero_sub, hk2_z] at hlin
        exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hlin :
          (k 1 : ZMod p) * (redZLoc45 p uz - (S.r_p : ZMod p)) = 0)).resolve_left hk1_z)
      obtain ⟨e, he⟩ := eval_curve_shift S uz hu_red
      exact sq_ne_p_mul S.hc y₀ e (hy0_sq.trans he)
    · have hvu : padicValRat p u < 0 := by rw [mem_zloc_iff] at hu_mem; omega
      have hu0 : u ≠ 0 := fun h => hu_mem (by simp [h])
      have hv3 : 0 ≤ padicValRat p (k 3 : ℚ) := by rw [padicValRat.of_int]; omega
      have hvk3 : padicValRat p (k 3 : ℚ) = padicValRat p (k 1 : ℚ) + 2 * padicValRat p u := by
        rw [hk3_q, padicValRat.mul hk1_ne (pow_ne_zero 2 hu0), padicValRat.pow]; ring
      have hvk2 : padicValRat p (k 2 : ℚ) = padicValRat p (k 1 : ℚ) + padicValRat p u := by
        rw [hk2_q, padicValRat.mul hk1_ne hu0]
      have hd1 : (p : ℤ) ∣ k 1 := int_dvd_of_val_pos fun _ => by omega
      have hd2 : (p : ℤ) ∣ k 2 := int_dvd_of_val_pos fun _ => by omega
      have hk1_z : (k 1 : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd1
      have hk2_z : (k 2 : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd2
      exact not_all_dvd_of_prim hprim (by simp [hk0]) hd1 hd2
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (eq_zero_of_pow_eq_zero (n := 4) (by
          simpa [rkummerDeltaR45, rkummerDelta4R45, hk0, hk1_z, hk2_z] using hdelta_z 3)))

private lemma bad_prime_nonint_newton {p : ℕ} [hp : Fact p.Prime] (S : BadPrimeSpec p)
    {a b : Polynomial ℚ} {k : Fin 4 → ℤ} (hred : IsReducedMumford45 a b) (hdeg2 : a.natDegree = 2)
    (hprim : IsPrimTuple45 k) (hk0_pos : 0 < k 0)
    (hs1_eq : -a.coeff 1 = (k 1 : ℚ) / (k 0 : ℚ)) (hs2_eq : a.coeff 0 = (k 2 : ℚ) / (k 0 : ℚ))
    (hx4_eq : (1 / 5 : ℚ) * b.coeff 1 ^ 2 - (-a.coeff 1) * ((-a.coeff 1) ^ 2 - a.coeff 0 - 5) =
      (k 3 : ℚ) / (k 0 : ℚ))
    (hk0 : (p : ℤ) ∣ k 0) (hkq_z : rkummerQuarticR45 (fun i => (k i : ZMod p)) = 0)
    (hdelta_z : ∀ i, rkummerDeltaR45 (fun j => (k j : ZMod p)) i = 0)
    (hlin : (S.r_p : ZMod p) ^ 2 * (k 0 : ZMod p) - (S.r_p : ZMod p) * (k 1 : ZMod p) +
      (k 2 : ZMod p) = 0) : False := by
  set s₁ : ℚ := -a.coeff 1; set s₂ : ℚ := a.coeff 0; set b₁ : ℚ := b.coeff 1
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hk0_qne : (k 0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hk0_pos.ne'
  obtain ⟨ha_eq, _, hdiv_poly, _⟩ := mumford_deg2 hred hdeg2
  have hk0_z : (k 0 : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hk0
  by_cases hk1 : (p : ℤ) ∣ k 1
  · have hk1_z : (k 1 : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hk1
    have hk2_z : (k 2 : ZMod p) = 0 := eq_zero_of_pow_eq_zero (n := 4) (by
      simpa [rkummerQuarticR45, hk0_z, hk1_z] using hkq_z)
    have hk3_z : (k 3 : ZMod p) = 0 := eq_zero_of_pow_eq_zero (n := 4) (by
      simpa [rkummerDeltaR45, rkummerDelta4R45, hk0_z, hk1_z, hk2_z] using hdelta_z 3)
    exact not_all_dvd_of_prim hprim hk0 hk1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hk2_z)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hk3_z)
  · have hk1_z : (k 1 : ZMod p) ≠ 0 := fun h => hk1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
    have hk0_nat_ne : (k 0).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk0_pos.ne'
    set m : ℕ := padicValNat p (k 0).natAbs; set u₀ : ℕ := ordCompl[p] (k 0).natAbs
    have hm_pos : 1 ≤ m := one_le_padicValNat_of_dvd hk0_nat_ne (Int.ofNat_dvd_left.mp hk0)
    have hp_ndvd_u0 : ¬ p ∣ u₀ := Nat.not_dvd_ordCompl hp.out hk0_nat_ne
    have hu0_z : ((u₀ : ℤ) : ZMod p) ≠ 0 := fun h =>
      hp_ndvd_u0 ((ZMod.natCast_eq_zero_iff u₀ p).mp (by simpa using h))
    have hu0_qne : (u₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hp_ndvd_u0 (by simp [h]))
    have hk0_fac : k 0 = (p : ℤ) ^ m * (u₀ : ℤ) := by
      have h1 : p ^ m * u₀ = (k 0).natAbs := by
        simpa [m, u₀, Nat.factorization_def _ hp.out] using
          Nat.ordProj_mul_ordCompl_eq_self (k 0).natAbs p
      have h2 : ((k 0).natAbs : ℤ) = k 0 := Int.natAbs_of_nonneg hk0_pos.le
      rw [← h2, ← h1]; push_cast; rfl
    set N : ℤ := k 0 ^ 2 * k 3 + k 1 * (k 1 ^ 2 - k 0 * k 2 - 5 * k 0 ^ 2)
    have hb1_clr : (k 0 : ℚ) ^ 3 * b₁ ^ 2 = ((5 * N : ℤ) : ℚ) := by
      have hb1sq : b₁ ^ 2 = 5 * (((1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)) +
          s₁ * (s₁ ^ 2 - s₂ - 5)) := by ring
      rw [hb1sq, hx4_eq, hs1_eq, hs2_eq]; push_cast [N]; field_simp [hk0_qne]
    have h5N_ndvd : ¬ (p : ℤ) ∣ 5 * N := fun hdvd => by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
      have hN_z : (N : ZMod p) = (k 1 : ZMod p) ^ 3 := by
        simp only [N, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
          hk0_z]; ring
      rw [Int.cast_mul, Int.cast_ofNat, hN_z] at hz
      rcases mul_eq_zero.mp hz with h5z | hk1p
      · exact S.hp5 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp
          ((ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h5z)))
      · exact hk1_z (eq_zero_of_pow_eq_zero hk1p)
    have hb1_ne : b₁ ≠ 0 := fun h => by
      rw [h, zero_pow (by norm_num), mul_zero] at hb1_clr
      exact h5N_ndvd (by rw [Int.cast_eq_zero.mp hb1_clr.symm]; exact dvd_zero _)
    have hval_b1 : 3 * (m : ℤ) + 2 * padicValRat p b₁ = 0 := by
      have h := congrArg (padicValRat p) hb1_clr
      rw [padicValRat.mul (pow_ne_zero 3 hk0_qne) (pow_ne_zero 2 hb1_ne),
        padicValRat.pow, padicValRat.pow, padicValRat.of_int, padicValRat.of_int,
        padicValInt.eq_zero_of_not_dvd h5N_ndvd] at h
      simpa [m, padicValInt] using h
    set t : ℕ := m / 2
    have hm_eq : m = 2 * t := by omega
    have ht_pos : 1 ≤ t := by omega
    let p6tb1sq : ZLoc45 p := ⟨(p : ℚ) ^ (6 * t) * b₁ ^ 2, by
      rw [mem_zloc_iff, padicValRat.mul (pow_ne_zero _ hp0) (pow_ne_zero 2 hb1_ne),
        padicValRat.pow, padicValRat.pow, padicValRat.self hp.out.one_lt]; omega⟩
    obtain ⟨hc1_m, hc1_r⟩ := div_int_mem_zloc (k 1) (u₀ : ℤ) hu0_z
    obtain ⟨hc2_m, hc2_r⟩ := div_int_mem_zloc (k 2) (u₀ : ℤ) hu0_z
    let c₁ : ZLoc45 p := ⟨_, hc1_m⟩; let c₂ : ZLoc45 p := ⟨_, hc2_m⟩
    have hp2t_s1 : (p : ℚ) ^ (2 * t) * s₁ = c₁.1 := by
      change _ = (k 1 : ℚ) / ((u₀ : ℤ) : ℚ)
      rw [hs1_eq, hk0_fac, hm_eq]; push_cast; field_simp [hp0, hu0_qne]
    have hp2t_s2 : (p : ℚ) ^ (2 * t) * s₂ = c₂.1 := by
      change _ = (k 2 : ℚ) / ((u₀ : ℤ) : ℚ)
      rw [hs2_eq, hk0_fac, hm_eq]; push_cast; field_simp [hp0, hu0_qne]
    let p2t : ZLoc45 p := (p : ZLoc45 p) ^ (2 * t)
    have hA0_red : redZLoc45 p (p2t * (S.r_p : ZLoc45 p) ^ 2 - c₁ * (S.r_p : ZLoc45 p) + c₂) =
        0 := by
      simp only [p2t, c₁, c₂, map_add, map_sub, map_mul, map_pow, map_natCast, map_intCast,
        ZMod.natCast_self, zero_pow (by omega : 2 * t ≠ 0), zero_mul, zero_sub, hc1_r, hc2_r]
      rw [hk0_z, mul_zero, zero_sub] at hlin
      linear_combination ((u₀ : ℤ) : ZMod p)⁻¹ * hlin
    have hAp0_red : redZLoc45 p (2 * p2t * (S.r_p : ZLoc45 p) - c₁) ≠ 0 := by
      have : redZLoc45 p (2 * p2t * (S.r_p : ZLoc45 p) - c₁) = -redZLoc45 p c₁ := by
        simp [p2t, zero_pow (by omega : 2 * t ≠ 0)]
      rw [this, hc1_r]; exact neg_ne_zero.mpr (mul_ne_zero hk1_z (inv_ne_zero hu0_z))
    obtain ⟨rN, yN, hrN_red, hAN⟩ := quad_newton_lift p2t c₁ c₂ S.r_p hA0_red hAp0_red (8 * t + 1)
    let qN : ZLoc45 p := 5 * p2t ^ 3 * rN ^ 3 + 5 * p2t ^ 2 * c₁ * rN ^ 2 +
      (5 * p2t * c₁ ^ 2 - 5 * p2t ^ 2 * c₂ - 25 * p2t ^ 3) * rN +
      (5 * c₁ ^ 3 - 10 * p2t * c₁ * c₂ - 25 * p2t ^ 2 * c₁ - p6tb1sq)
    have hqN_val : qN.1 = (p : ℚ) ^ (6 * t) * (mumfordQ45 a b).eval rN.1 := by
      have h6 : (p : ℚ) ^ (6 * t) = ((p : ℚ) ^ (2 * t)) ^ 3 := by rw [← pow_mul]; ring_nf
      simp only [mumfordQ45, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]
      change 5 * ((p : ℚ) ^ (2 * t)) ^ 3 * rN.1 ^ 3 +
        5 * ((p : ℚ) ^ (2 * t)) ^ 2 * c₁.1 * rN.1 ^ 2 + (5 * (p : ℚ) ^ (2 * t) * c₁.1 ^ 2 -
          5 * ((p : ℚ) ^ (2 * t)) ^ 2 * c₂.1 - 25 * ((p : ℚ) ^ (2 * t)) ^ 3) * rN.1 +
        (5 * c₁.1 ^ 3 - 10 * (p : ℚ) ^ (2 * t) * c₁.1 * c₂.1 -
          25 * ((p : ℚ) ^ (2 * t)) ^ 2 * c₁.1 - (p : ℚ) ^ (6 * t) * b₁ ^ 2) = _
      rw [h6, ← hp2t_s1, ← hp2t_s2]; ring
    refine absurd_of_aq_dvd_p2 S hdiv_poly rN (yN * qN) hrN_red ?_
    have ha_A : (p : ℚ) ^ (2 * t) * a.eval rN.1 = (p : ℚ) ^ (8 * t + 1 + 1) * yN.1 := by
      rw [← hAN, ha_eq]; simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      change (p : ℚ) ^ (2 * t) * _ = ((p : ℚ) ^ (2 * t)) * rN.1 ^ 2 - c₁.1 * rN.1 + c₂.1
      rw [← hp2t_s1, ← hp2t_s2]; ring
    have ha_val : a.eval rN.1 = (p : ℚ) ^ (6 * t + 2) * yN.1 := by
      apply mul_left_cancel₀ (pow_ne_zero (2 * t) hp0)
      rw [ha_A, ← mul_assoc, ← pow_add]; congr 2; omega
    change _ = (p : ℚ) ^ 2 * (yN.1 * qN.1)
    rw [ha_val, hqN_val, pow_add]; ring

private lemma bad_prime_elim {p : ℕ} [hp : Fact p.Prime] (S : BadPrimeSpec p)
    {a b : Polynomial ℚ} {k : Fin 4 → ℤ} (hred : IsReducedMumford45 a b)
    (hprim : IsPrimTuple45 k) {α : ℚ} (hα_pos : 0 < α)
    (hα : ∀ i, (k i : ℚ) = α * rkummerRat45 a b i) (hkq : rkummerQuartic45 k = 0)
    (hdouble : DoubleRootData a b p S.r_p → False)
    (hgcd : p ∣ rkummerGcd45 (rkummerDelta45 k)) : False := by
  have hdelta : ∀ i : Fin 4, (p : ℤ) ∣ rkummerDelta45 k i := dvd_of_dvd_rkummerGcd45 hgcd
  have hkq_z : rkummerQuarticR45 (fun i => (k i : ZMod p)) = 0 := by
    have hcast : rkummerQuarticR45 (fun i => (k i : ZMod p)) =
        ((rkummerQuartic45 k : ℤ) : ZMod p) := by
      simp only [rkummerQuarticR45, rkummerQuartic45]; push_cast; rfl
    rw [hcast, hkq, Int.cast_zero]
  have hdelta_z : ∀ i : Fin 4, rkummerDeltaR45 (fun j => (k j : ZMod p)) i = 0 := fun i => by
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hdelta i)
    fin_cases i <;>
      simp only [rkummerDeltaR45, rkummerDelta45, rkummerDelta1R45, rkummerDelta1_45,
        rkummerDelta2R45, rkummerDelta2_45, rkummerDelta3R45, rkummerDelta3_45,
        rkummerDelta4R45, rkummerDelta4_45] at hd ⊢ <;>
      exact_mod_cast hd
  have hlin : (S.r_p : ZMod p) ^ 2 * (k 0 : ZMod p) - (S.r_p : ZMod p) * (k 1 : ZMod p) +
      (k 2 : ZMod p) = 0 := S.hnull _ hkq_z hdelta_z
  rcases Nat.le_iff_lt_or_eq.mp hred.2.1 with hlt2 | hdeg2
  · exact bad_prime_deg_le_one S hred hlt2 hprim hα_pos hα hdelta hdelta_z hlin
  · set s₁ : ℚ := -a.coeff 1; set s₂ : ℚ := a.coeff 0
    set x₄ : ℚ := (1 / 5 : ℚ) * b.coeff 1 ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)
    obtain ⟨ha_eq, _, hdiv_poly, _⟩ := mumford_deg2 hred hdeg2
    have hv : rkummerRat45 a b = ![1, s₁, s₂, x₄] := by simp [rkummerRat45, hdeg2, s₁, s₂, x₄]
    have hk0_eq : (k 0 : ℚ) = α := by simpa [hv] using hα 0
    have hk0_pos : 0 < k 0 := by exact_mod_cast (hk0_eq.symm ▸ hα_pos : (0 : ℚ) < k 0)
    have hk0_qne : (k 0 : ℚ) ≠ 0 := hk0_eq.symm ▸ hα_pos.ne'
    have hs1_eq : s₁ = (k 1 : ℚ) / (k 0 : ℚ) := (eq_div_iff hk0_qne).mpr (by
      have h := hα 1; rw [hv, ← hk0_eq] at h; rw [mul_comm]; simpa using h.symm)
    have hs2_eq : s₂ = (k 2 : ℚ) / (k 0 : ℚ) := (eq_div_iff hk0_qne).mpr (by
      have h := hα 2; rw [hv, ← hk0_eq] at h; rw [mul_comm]; simpa using h.symm)
    have hx4_eq : x₄ = (k 3 : ℚ) / (k 0 : ℚ) := (eq_div_iff hk0_qne).mpr (by
      have h := hα 3; rw [hv, ← hk0_eq] at h; rw [mul_comm]; simpa using h.symm)
    by_cases hk0 : (p : ℤ) ∣ k 0
    · exact bad_prime_nonint_newton S hred hdeg2 hprim hk0_pos hs1_eq hs2_eq hx4_eq
        hk0 hkq_z hdelta_z hlin
    · have hk0_z : (k 0 : ZMod p) ≠ 0 := fun h => hk0 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
      obtain ⟨hs1_m, hs1_r⟩ := div_int_mem_zloc (k 1) (k 0) hk0_z
      obtain ⟨hs2_m, hs2_r⟩ := div_int_mem_zloc (k 2) (k 0) hk0_z
      obtain ⟨hx4_m, hx4_r⟩ := div_int_mem_zloc (k 3) (k 0) hk0_z
      let s₁z : ZLoc45 p := ⟨_, hs1_m⟩; let s₂z : ZLoc45 p := ⟨_, hs2_m⟩
      let x₄z : ZLoc45 p := ⟨_, hx4_m⟩
      by_cases hsimp : 2 * (S.r_p : ZMod p) * (k 0 : ZMod p) - (k 1 : ZMod p) ≠ 0
      · have hA0 : redZLoc45 p (1 * (S.r_p : ZLoc45 p) ^ 2 - s₁z * (S.r_p : ZLoc45 p) + s₂z) =
            0 := by
          simp only [s₁z, s₂z, map_add, map_sub, map_mul, map_pow, map_one, map_intCast,
            hs1_r, hs2_r]
          apply (mul_eq_zero.mp ?_).resolve_right hk0_z
          have hi : (k 0 : ZMod p)⁻¹ * (k 0 : ZMod p) = 1 := inv_mul_cancel₀ hk0_z
          linear_combination hlin - (S.r_p : ZMod p) * (k 1 : ZMod p) * hi + (k 2 : ZMod p) * hi
        have hAp0 : redZLoc45 p (2 * 1 * (S.r_p : ZLoc45 p) - s₁z) ≠ 0 := fun h0z => by
          simp only [s₁z, map_sub, map_mul, map_ofNat, map_one, map_intCast, hs1_r] at h0z
          have hi : (k 0 : ZMod p)⁻¹ * (k 0 : ZMod p) = 1 := inv_mul_cancel₀ hk0_z
          exact hsimp (by linear_combination (k 0 : ZMod p) * h0z + (k 1 : ZMod p) * hi)
        obtain ⟨r₁z, y₁z, hr1_red, ha_r1⟩ := quad_newton_lift 1 s₁z s₂z S.r_p hA0 hAp0 1
        let qr1z : ZLoc45 p := mumfordQZLoc s₁z s₂z x₄z r₁z
        refine absurd_of_aq_dvd_p2 S hdiv_poly r₁z (y₁z * qr1z) hr1_red ?_
        have ha_v : a.eval r₁z.1 = (p : ℚ) ^ 2 * y₁z.1 := by
          rw [ha_eq]; simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
          have h1 : (1 : ℚ) * r₁z.1 ^ 2 - s₁ * r₁z.1 + s₂ = (p : ℚ) ^ 2 * y₁z.1 := by
            simpa [s₁z, s₂z, ← hs1_eq, ← hs2_eq] using ha_r1
          linarith
        change _ = (p : ℚ) ^ 2 * (y₁z.1 * qr1z.1)
        rw [ha_v, mumfordQZLoc_val s₁z s₂z x₄z r₁z hs1_eq.symm hs2_eq.symm hx4_eq.symm]; ring
      · push Not at hsimp
        have hk1_eq : (k 1 : ZMod p) = 2 * (S.r_p : ZMod p) * (k 0 : ZMod p) :=
          (sub_eq_zero.mp hsimp).symm
        have hk2_eq : (k 2 : ZMod p) = (S.r_p : ZMod p) ^ 2 * (k 0 : ZMod p) := by
          rw [hk1_eq] at hlin; linear_combination hlin
        set t : ZMod p := (k 3 : ZMod p) * (k 0 : ZMod p)⁻¹
        have hvec : (fun i => (k i : ZMod p)) =
            fun i => (k 0 : ZMod p) * ![1, 2 * (S.r_p : ZMod p), (S.r_p : ZMod p) ^ 2, t] i := by
          ext i; fin_cases i
          · simp
          · simp [hk1_eq, mul_comm]
          · simp [hk2_eq, mul_comm]
          · simp [t, mul_comm (k 0 : ZMod p), mul_assoc, inv_mul_cancel₀ hk0_z]
        refine hdouble ⟨hdeg2, s₁z, s₂z, x₄z, t, hs1_eq.symm, hs2_eq.symm, hx4_eq.symm,
          by rw [hs1_r, hk1_eq, mul_assoc, mul_inv_cancel₀ hk0_z, mul_one],
          by rw [hs2_r, hk2_eq, mul_assoc, mul_inv_cancel₀ hk0_z, mul_one], hx4_r, fun i => ?_⟩
        have hhom := rkummerDeltaR45_scale (k 0 : ZMod p)
          ![1, 2 * (S.r_p : ZMod p), (S.r_p : ZMod p) ^ 2, t] i
        rw [← hvec, hdelta_z i] at hhom
        exact (mul_eq_zero.mp hhom.symm).resolve_left (pow_ne_zero 4 hk0_z)

/-! ### Prime-specific Nullstellensatz & double-root closures for `p = 29` and `p = 1009` -/

private lemma mod29_null (k : Fin 4 → ZMod 29) (hk : rkummerQuarticR45 k = 0)
    (hd : ∀ i, rkummerDeltaR45 k i = 0) :
    ((4 : ℤ) : ZMod 29) ^ 2 * k 0 - ((4 : ℤ) : ZMod 29) * k 1 + k 2 = 0 := by
  set L : ZMod 29 := ((4 : ℤ) : ZMod 29) ^ 2 * k 0 - ((4 : ℤ) : ZMod 29) * k 1 + k 2
  set M : ZMod 29 := 8 * k 0 + 13 * k 1 + k 3
  have h0 : rkummerDelta1R45 k = 0 := hd 0; have h1 : rkummerDelta2R45 k = 0 := hd 1
  have h2 : rkummerDelta3R45 k = 0 := hd 2; have h3 : rkummerDelta4R45 k = 0 := hd 3
  have hP : M ^ 4 + 4 * L ^ 2 * M ^ 2 + 6 * L ^ 3 * M - 8 * L ^ 4 = 0 := by
    rw [show M ^ 4 + 4 * L ^ 2 * M ^ 2 + 6 * L ^ 3 * M - 8 * L ^ 4 =
      5 * rkummerQuarticR45 k + 8 * rkummerDelta1R45 k +
        13 * rkummerDelta2R45 k + rkummerDelta4R45 k by
      dsimp only [L, M, rkummerQuarticR45, rkummerDelta1R45, rkummerDelta2R45, rkummerDelta4R45]
      grind]; simp [hk, h0, h1, h3]
  have hQ : L * M ^ 3 - 4 * L ^ 2 * M ^ 2 - 2 * L ^ 3 * M - 8 * L ^ 4 = 0 := by
    rw [show L * M ^ 3 - 4 * L ^ 2 * M ^ 2 - 2 * L ^ 3 * M - 8 * L ^ 4 =
      12 * rkummerQuarticR45 k + 4 * rkummerDelta1R45 k -
        rkummerDelta2R45 k - 7 * rkummerDelta3R45 k by
      dsimp only [L, M, rkummerQuarticR45, rkummerDelta1R45, rkummerDelta2R45, rkummerDelta3R45]
      grind]; simp [hk, h0, h1, h2]
  have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  exact eq_zero_of_pow_eq_zero (n := 7) (by grind)

private lemma mod1009_null (k : Fin 4 → ZMod 1009) (hk : rkummerQuarticR45 k = 0)
    (hd : ∀ i, rkummerDeltaR45 k i = 0) :
    ((830 : ℤ) : ZMod 1009) ^ 2 * k 0 - ((830 : ℤ) : ZMod 1009) * k 1 + k 2 = 0 := by
  set L : ZMod 1009 := ((830 : ℤ) : ZMod 1009) ^ 2 * k 0 - ((830 : ℤ) : ZMod 1009) * k 1 + k 2
  set M : ZMod 1009 := 480 * k 0 + 247 * k 1 + k 3
  have h0 : rkummerDelta1R45 k = 0 := hd 0; have h1 : rkummerDelta2R45 k = 0 := hd 1
  have h2 : rkummerDelta3R45 k = 0 := hd 2; have h3 : rkummerDelta4R45 k = 0 := hd 3
  have hP : M ^ 4 - 11 * L ^ 2 * M ^ 2 - 196 * L ^ 3 * M + 398 * L ^ 4 = 0 := by
    rw [show M ^ 4 - 11 * L ^ 2 * M ^ 2 - 196 * L ^ 3 * M + 398 * L ^ 4 =
      486 * rkummerQuarticR45 k + 480 * rkummerDelta1R45 k +
        247 * rkummerDelta2R45 k + rkummerDelta4R45 k by
      dsimp only [L, M, rkummerQuarticR45, rkummerDelta1R45, rkummerDelta2R45, rkummerDelta4R45]
      grind]; simp [hk, h0, h1, h3]
  have hQ : L * M ^ 3 + 179 * L ^ 2 * M ^ 2 - 499 * L ^ 3 * M - 480 * L ^ 4 = 0 := by
    rw [show L * M ^ 3 + 179 * L ^ 2 * M ^ 2 - 499 * L ^ 3 * M - 480 * L ^ 4 =
      (-366) * rkummerQuarticR45 k - 314 * rkummerDelta1R45 k +
        297 * rkummerDelta2R45 k - 252 * rkummerDelta3R45 k by
      dsimp only [L, M, rkummerQuarticR45, rkummerDelta1R45, rkummerDelta2R45, rkummerDelta3R45]
      grind]; simp [hk, h0, h1, h2]
  have : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
  exact eq_zero_of_pow_eq_zero (n := 7) (by grind)

private lemma mod1009_nsq (x : ZMod 1009) (hx : x ^ 2 = 239) : False := by
  have h239 : (239 : ZMod 1009) ^ 504 = -1 := by
    rw [show (504 : ℕ) = 7 * 9 * 8 by rfl, pow_mul, pow_mul]; decide
  have h0 : (0 : ZMod 1009) ^ 2 ≠ 239 := by decide
  have h1n : (1 : ZMod 1009) ≠ -1 := by decide
  have : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
  have h1 : (239 : ZMod 1009) ^ 504 = 1 := by
    rw [← hx, ← pow_mul]; exact ZMod.pow_card_sub_one_eq_one fun h => h0 (h ▸ hx)
  exact h1n (h1.symm.trans h239)

private lemma mod29_double_root [Fact (Nat.Prime 29)] (S : BadPrimeSpec 29) (hSr : S.r_p = 4)
    {a b : Polynomial ℚ} (hred : IsReducedMumford45 a b) (D : DoubleRootData a b 29 4) :
    False := by
  have ht : D.t = 4 := by
    have hd1 : 4 * (D.t - 4) ^ 3 = 0 := by
      rw [show 4 * (D.t - 4) ^ 3 =
        rkummerDelta1R45 ![1, 2 * ((4 : ℤ) : ZMod 29), ((4 : ℤ) : ZMod 29) ^ 2, D.t] by
        simp only [rkummerDelta1R45, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        grind]; exact D.hdt 0
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hd1).resolve_left (by grind)))
  obtain ⟨ha_eq, _, hdiv_poly, _⟩ := mumford_deg2 hred D.hdeg2
  let a4z : ZLoc45 29 := 16 - 4 * D.s₁z + D.s₂z
  let q4z : ZLoc45 29 := mumfordQZLoc D.s₁z D.s₂z D.x₄z 4
  have ha4_r : redZLoc45 29 a4z = 0 := by
    simp only [a4z, map_add, map_sub, map_mul, map_ofNat, D.hs1_r, D.hs2_r]; grind
  have hq4_r : redZLoc45 29 q4z = 0 := by
    simp only [q4z, mumfordQZLoc, map_add, map_sub, map_mul, map_pow, map_ofNat,
      D.hs1_r, D.hs2_r, D.hx4_r, ht]; grind
  let e : ZLoc45 29 := ⟨a4z.1 / 29, mem_div_p_zloc a4z ha4_r⟩ *
    ⟨q4z.1 / 29, mem_div_p_zloc q4z hq4_r⟩
  refine absurd_of_aq_dvd_p2 S hdiv_poly 4 e (by rw [hSr, Int.cast_ofNat, map_ofNat]) ?_
  have ha4_v : a4z.1 = a.eval (4 : ℚ) := by
    rw [ha_eq]; simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    change 16 - 4 * D.s₁z.1 + D.s₂z.1 = _; rw [D.hs1, D.hs2]; ring
  have hq4_v : q4z.1 = (mumfordQ45 a b).eval (4 : ℚ) :=
    mumfordQZLoc_val D.s₁z D.s₂z D.x₄z 4 D.hs1 D.hs2 D.hx4
  change a.eval (4 : ℚ) * (mumfordQ45 a b).eval (4 : ℚ) =
    (29 : ℚ) ^ 2 * (a4z.1 / 29 * (q4z.1 / 29))
  rw [ha4_v, hq4_v]; ring

private lemma mod1009_double_root [Fact (Nat.Prime 1009)] {a b : Polynomial ℚ}
    (D : DoubleRootData a b 1009 830) : False := by
  set w : Fin 4 → ZMod 1009 := ![1, 2 * ((830 : ℤ) : ZMod 1009), ((830 : ℤ) : ZMod 1009) ^ 2, D.t]
  have ht : D.t = 163 := by
    have hsq : (D.t - 163) ^ 2 = 0 := by
      have h1 : rkummerDelta1R45 w = 0 := D.hdt 0; have h4 : rkummerDelta4R45 w = 0 := D.hdt 3
      rw [show (D.t - 163) ^ 2 = (56 * D.t - 316) * rkummerDelta1R45 w - 224 * rkummerDelta4R45 w by
        simp only [w, rkummerDelta1R45, rkummerDelta4R45, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; grind]; simp [h1, h4]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)
  let b₁sqz : ZLoc45 1009 := 5 * (D.x₄z + D.s₁z * (D.s₁z ^ 2 - D.s₂z - 5))
  have hb1sq : b.coeff 1 ^ 2 = b₁sqz.1 := by
    change _ = 5 * (D.x₄z.1 + D.s₁z.1 * (D.s₁z.1 ^ 2 - D.s₂z.1 - 5)); rw [D.hs1, D.hs2, D.hx4]; ring
  let b₁z : ZLoc45 1009 := ⟨b.coeff 1, mem_zloc_of_sq (hb1sq.symm ▸ b₁sqz.2)⟩
  have hred_sq : (redZLoc45 1009 b₁z) ^ 2 = 239 := by
    have h := congrArg (redZLoc45 1009) (Subtype.ext hb1sq : b₁z ^ 2 = b₁sqz)
    rw [map_pow] at h; rw [h]
    simp only [b₁sqz, map_add, map_sub, map_mul, map_pow, map_ofNat, D.hs1_r, D.hs2_r, D.hx4_r, ht]
    grind
  exact mod1009_nsq (redZLoc45 1009 b₁z) hred_sq

/-! ### Main theorem -/

theorem j45_kummer_bad_primes_29_1009 (a b : Polynomial ℚ)
    (hred : IsReducedMumford45 a b) :
    let k := rkummerScaleInt45 (rkummerRat45 a b)
    ¬ (29 ∣ rkummerGcd45 (rkummerDelta45 k)) ∧
    ¬ (1009 ∣ rkummerGcd45 (rkummerDelta45 k)) := by
  intro k
  set v : Fin 4 → ℚ := rkummerRat45 a b
  have hdeg_le : a.natDegree ≤ 2 := hred.2.1
  have hv_ne : v ≠ 0 := by
    intro h0; interval_cases hdeg : a.natDegree
    · simpa [v, rkummerRat45, hdeg] using congrFun h0 3
    · simpa [v, rkummerRat45, hdeg] using congrFun h0 1
    · simpa [v, rkummerRat45, hdeg] using congrFun h0 0
  obtain ⟨hprim, α, hα_pos, hα⟩ := j45_kummer_scale_prim_equiv.1 v hv_ne
  have hv_quartic : rkummerQuarticR45 v = 0 := by
    interval_cases hdeg : a.natDegree
    · simp [v, rkummerRat45, hdeg, rkummerQuarticR45]
    · simp [v, rkummerRat45, hdeg, rkummerQuarticR45]; ring
    · exact (mumford_deg2 hred hdeg).2.2.2
  have hkq : rkummerQuartic45 k = 0 := by
    have hcast : ((rkummerQuartic45 k : ℤ) : ℚ) = α ^ 4 * rkummerQuarticR45 v := by
      have hk_eq : (fun i => (k i : ℚ)) = fun i => α * v i := funext hα
      have h1 : ((rkummerQuartic45 k : ℤ) : ℚ) = rkummerQuarticR45 (fun i => (k i : ℚ)) := by
        simp only [rkummerQuartic45, rkummerQuarticR45]; push_cast; rfl
      rw [h1, hk_eq]; simp only [rkummerQuarticR45]; ring
    exact Int.cast_injective (by rw [hcast, hv_quartic, mul_zero, Int.cast_zero])
  constructor
  · have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
    let S29 : BadPrimeSpec 29 :=
      ⟨by norm_num, 4, 125, by norm_num, by norm_num, by norm_num, mod29_null⟩
    exact bad_prime_elim S29 hred hprim hα_pos hα hkq (mod29_double_root S29 rfl hred)
  · have : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
    exact bad_prime_elim ⟨by norm_num, 830, 164, by norm_num, by norm_num, by norm_num,
      mod1009_null⟩ hred hprim hα_pos hα hkq mod1009_double_root

end SingmastersConjecture

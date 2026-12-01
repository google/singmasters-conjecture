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

public import SingmastersConjecture.Prerequisites.PerronFormula
public import SingmastersConjecture.Prerequisites.ZetaBounds
public import SingmastersConjecture.Statements

/-! # Prime Number Theorem with Super-Polynomial Logarithmic Error Term (`StrongPNT`) -/

@[expose] public section

open Complex Filter MeasureTheory Set Topology SingmastersConjecture.Prerequisites

namespace SingmastersConjecture

private lemma pow_mul_exp_neg_le {a : ℝ} (ha : 0 < a) (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ k * Real.exp (-a * u) ≤ (k.factorial : ℝ) / a ^ k := by
  rw [le_div_iff₀' (pow_pos ha k), ← mul_assoc, ← mul_pow]
  have h := (div_le_iff₀ (by positivity : (0 : ℝ) < k.factorial)).mp
    (Real.pow_div_factorial_le_exp (a * u) (mul_nonneg ha.le hu) k)
  exact (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq
    (by rw [mul_right_comm, ← Real.exp_add]; simp)

private lemma pow_mul_exp_split_le {a κ u b : ℝ} (ha : 0 < a) (hu : 0 ≤ u) (hb : a + κ ≤ b)
    (k : ℕ) : u ^ k * Real.exp (-b * u) ≤ ((k.factorial : ℝ) / a ^ k) * Real.exp (-κ * u) := by
  calc u ^ k * Real.exp (-b * u)
      ≤ u ^ k * Real.exp (-(a + κ) * u) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (pow_nonneg hu k)
    _ = (u ^ k * Real.exp (-a * u)) * Real.exp (-κ * u) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ ((k.factorial : ℝ) / a ^ k) * Real.exp (-κ * u) :=
        mul_le_mul_of_nonneg_right (pow_mul_exp_neg_le ha k hu) (Real.exp_pos _).le

private lemma norm_integral_sub_intervalIntegral_le {f : ℝ → ℂ} (hf : Integrable f) {T B : ℝ}
    (hT : 0 < T) (hbound : ∀ t : ℝ, T ≤ |t| → ‖f t‖ ≤ B * |t|⁻¹ ^ 3) :
    ‖(∫ t : ℝ, f t) - (∫ t : ℝ in (-T)..T, f t)‖ ≤ B / T ^ 2 := by
  have hray : ∀ g : ℝ → ℂ, Integrable g → (∀ u : ℝ, T < u → ‖g u‖ ≤ B * u⁻¹ ^ 3) →
      ‖∫ u : ℝ in Ioi T, g u‖ ≤ B * (2 * T ^ 2)⁻¹ := fun g hg hgb => by
    refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono_on hg.integrableOn.norm
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hT).const_mul B)
      measurableSet_Ioi fun u hu => (hgb u hu).trans_eq ?_).trans_eq ?_
    · rw [Real.rpow_neg (hT.trans hu).le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast,
        inv_pow]
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hT,
        show (-3 : ℝ) + 1 = -2 by norm_num, Real.rpow_neg hT.le,
        show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      field_simp [hT.ne']
  have hsplit : (∫ t : ℝ, f t) - (∫ t : ℝ in (-T)..T, f t) =
      (∫ t : ℝ in Iic (-T), f t) + (∫ t : ℝ in Ioi T, f t) := by
    rw [intervalIntegral.integral_of_le (by linarith), ← setIntegral_union
      (disjoint_left.mpr fun _ h1 h2 => by linarith [mem_Iic.mp h1, mem_Ioi.mp h2])
      measurableSet_Ioi hf.integrableOn hf.integrableOn, ← compl_Ioc]
    linear_combination -MeasureTheory.integral_add_compl (s := Ioc (-T) T) measurableSet_Ioc hf
  rw [hsplit, ← integral_comp_neg_Ioi T f]
  have hl := hray _ hf.comp_neg fun u hu => by
    simpa [abs_of_pos (hT.trans hu)] using
      hbound (-u) (by rw [abs_neg, abs_of_pos (hT.trans hu)]; exact hu.le)
  have hr := hray f hf fun t ht => by
    simpa [abs_of_pos (hT.trans ht)] using hbound t (by rw [abs_of_pos (hT.trans ht)]; exact ht.le)
  exact (norm_add_le _ _).trans ((add_le_add hl hr).trans_eq (by field_simp [hT.ne']; ring))

open scoped LSeries.notation in
private lemma norm_logDeriv_riemannZeta_le_at_re {c : ℝ} (hc : 1 < c) (t : ℝ) :
    ‖- deriv riemannZeta (c + t * I) / riemannZeta (c + t * I)‖ ≤
      ‖- deriv riemannZeta c / riemannZeta c‖ := by
  let Λc : ℕ → ℂ := fun k => ArithmeticFunction.vonMangoldt k
  have hre1 : 1 < ((c : ℂ) + t * I).re := by simpa using hc
  have hre2 : 1 < (c : ℂ).re := by simpa using hc
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre1,
      ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre2, LSeries, LSeries]
  have hs1 : Summable (LSeries.term Λc (c + t * I)) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hre1
  have hs2 : Summable (LSeries.term Λc c) := ArithmeticFunction.LSeriesSummable_vonMangoldt hre2
  refine (norm_tsum_le_tsum_norm hs1.norm).trans
    (((tsum_congr fun n => ?_).trans (Complex.re_tsum hs2).symm).le.trans (Complex.re_le_norm _))
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, ← ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hn, show ((c : ℂ) + t * I).re = c by simp,
      ← Complex.ofReal_cpow hn.le c, ← ofReal_div, ofReal_re]

private noncomputable def perronIntegrand (x : ℝ) (z : ℂ) : ℂ :=
  (- deriv riemannZeta z / riemannZeta z) * ((x : ℂ) ^ (z + 2) * perronKernel z)

private lemma norm_perronIntegrand {x : ℝ} (hx : 0 < x) (σ t : ℝ) :
    ‖perronIntegrand x (σ + t * I)‖ =
      ‖- deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)‖ *
        x ^ (σ + 2) * ‖perronKernel (σ + t * I)‖ := by
  simp [perronIntegrand, Complex.norm_cpow_eq_rpow_re_of_pos hx, mul_assoc]

private lemma add_mul_I_ne_one {a b : ℝ} (h : a ≠ 1 ∨ b ≠ 0) : (a : ℂ) + b * I ≠ 1 := by
  rintro heq; rcases h with ha | hb
  · exact ha (by simpa using congr_arg re heq)
  · exact hb (by simpa using congr_arg im heq)

private lemma differentiableAt_cpow_mul_perronKernel {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (fun w => (x : ℂ) ^ (w + 2) * perronKernel w) z := by
  have hne : ∀ a : ℝ, 0 ≤ a → z + a ≠ 0 := fun a ha h => by
    have := congr_arg re h; simp only [add_re, ofReal_re, zero_re] at this; linarith
  refine ((differentiableAt_const _).cpow (differentiableAt_id.add (differentiableAt_const _))
    (Or.inl (by simpa using hx))).mul ?_
  unfold perronKernel
  exact DifferentiableAt.inv (by fun_prop) (mul_ne_zero
    (mul_ne_zero (by simpa using hne 0 le_rfl) (by simpa using hne 1 zero_le_one))
    (by simpa using hne 2 (by norm_num)))

private lemma integrable_perronIntegrand {x c M_c : ℝ} (hx : 0 < x) (hc : 1 < c)
    (hlogd : ∀ t : ℝ, ‖- deriv riemannZeta (c + t * I) / riemannZeta (c + t * I)‖ ≤ M_c) :
    Integrable (fun t : ℝ => perronIntegrand x (c + t * I)) := by
  have hline : Continuous (fun t : ℝ => (c : ℂ) + t * I) := by fun_prop
  have hne1 : ∀ t : ℝ, (c : ℂ) + t * I ≠ 1 := fun _ => add_mul_I_ne_one (Or.inl hc.ne')
  have hcd := ((differentiableOn_riemannZeta.deriv isOpen_compl_singleton).continuousOn
    |>.comp_continuous hline hne1).neg.div
    (differentiableOn_riemannZeta.continuousOn.comp_continuous hline hne1) fun _ =>
      riemannZeta_ne_zero_of_one_lt_re (by simpa using hc)
  have hcg : Continuous (fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + t * I + 2) * perronKernel (c + t * I)) :=
    continuous_iff_continuousAt.mpr fun _ => (differentiableAt_cpow_mul_perronKernel hx
      (by simpa using zero_lt_one.trans hc)).continuousAt.comp hline.continuousAt
  refine ((integrable_perronKernel (σ := c) (by linarith) (by linarith) (by linarith)).norm
    |>.const_mul (M_c * x ^ (c + 2))).mono' (hcd.mul hcg).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [norm_perronIntegrand hx]; gcongr; exact hlogd t

private lemma norm_perron_rect_shift_le {x σ₁ c T : ℝ} (hx_pos : 0 < x) (hσ₁_pos : 0 < σ₁)
    (hσ₁_lt1 : σ₁ < 1) (hc_gt1 : 1 < c) (hT_pos : 0 < T)
    (hz1_ne : ∀ z ∈ Icc σ₁ c ×ℂ Icc (-T) T, riemannZeta₁ z ≠ 0) :
    ‖(1 / (2 * Real.pi : ℂ)) * (∫ t : ℝ in (-T)..T, perronIntegrand x (c + t * I)) -
        ((x ^ 3 / 6 : ℝ) : ℂ)‖ ≤
      ‖∫ t : ℝ in (-T)..T, perronIntegrand x (σ₁ + t * I)‖ +
      ‖∫ σ : ℝ in σ₁..c, perronIntegrand x (σ + (-T : ℝ) * I)‖ +
      ‖∫ σ : ℝ in σ₁..c, perronIntegrand x (σ + T * I)‖ := by
  let g : ℂ → ℂ := fun z => (x : ℂ) ^ (z + 2) * perronKernel z
  let H : ℂ → ℂ := fun z => dslope g 1 z - (deriv riemannZeta₁ z / riemannZeta₁ z) * g z
  let rectBd (F : ℂ → ℂ) : ℂ :=
    (∫ σ : ℝ in σ₁..c, F (σ + (-T : ℝ) * I)) - (∫ σ : ℝ in σ₁..c, F (σ + T * I)) +
    I * (∫ t : ℝ in (-T)..T, F (c + t * I)) - I * (∫ t : ℝ in (-T)..T, F (σ₁ + t * I))
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hg_diff : DifferentiableOn ℂ g {z : ℂ | 0 < z.re} :=
    fun z hz => (differentiableAt_cpow_mul_perronKernel hx_pos hz).differentiableWithinAt
  have hdslope_diff : DifferentiableOn ℂ (dslope g 1) {z : ℂ | 0 < z.re} :=
    (Complex.differentiableOn_dslope (hopen.mem_nhds (by simp))).mpr hg_diff
  have hH_diff : DifferentiableOn ℂ H (Icc σ₁ c ×ℂ Icc (-T) T) := fun z hz => by
    have hmem := hopen.mem_nhds (by linarith [hz.1.1] : 0 < z.re)
    exact ((hdslope_diff.differentiableAt hmem).sub
      (((differentiable_riemannZeta₁.deriv.differentiableAt).div
        differentiable_riemannZeta₁.differentiableAt (hz1_ne z hz)).mul
        (hg_diff.differentiableAt hmem))).differentiableWithinAt
  have hR_eq : uIcc ((σ₁ : ℂ) + (-T : ℝ) * I).re ((c : ℂ) + T * I).re ×ℂ
      uIcc ((σ₁ : ℂ) + (-T : ℝ) * I).im ((c : ℂ) + T * I).im = Icc σ₁ c ×ℂ Icc (-T) T := by
    simp [uIcc_of_le (by linarith : σ₁ ≤ c), uIcc_of_le (by linarith : -T ≤ T)]
  have hH_zero : rectBd H = 0 := by
    simpa [rectBd, smul_eq_mul] using Complex.integral_boundary_rect_eq_zero_of_differentiableOn H
      (σ₁ + (-T : ℝ) * I) (c + T * I) (hR_eq.symm ▸ hH_diff)
  have hg1 : g 1 = ((x ^ 3 / 6 : ℝ) : ℂ) := by
    dsimp only [g, perronKernel]
    rw [show (1 : ℂ) + 2 = (3 : ℕ) by norm_num, cpow_natCast]; push_cast; ring
  have hline : ∀ (γ : ℝ → ℂ) (α β : ℝ), Continuous γ →
      (∀ u ∈ uIcc α β, γ u ∈ Icc σ₁ c ×ℂ Icc (-T) T ∧ γ u ≠ 1) →
      (∫ u : ℝ in α..β, perronIntegrand x (γ u)) =
        ((x ^ 3 / 6 : ℝ) : ℂ) * (∫ u : ℝ in α..β, (γ u - (1 : ℝ))⁻¹) +
        (∫ u : ℝ in α..β, H (γ u)) := fun γ α β hγ hmem => by
    have hcongr : EqOn (fun u => perronIntegrand x (γ u))
        (fun u => ((x ^ 3 / 6 : ℝ) : ℂ) * (γ u - (1 : ℝ))⁻¹ + H (γ u)) (uIcc α β) := fun u hu => by
      have ⟨hm, hne1⟩ := hmem u hu
      dsimp only [perronIntegrand, H]
      rw [logDeriv_riemannZeta_eq_inv_sub_sub_logDeriv_riemannZeta₁ hne1 (hz1_ne _ hm),
        dslope_of_ne g hne1, slope_def_field, hg1, ofReal_one]; ring
    have hi1 : IntervalIntegrable (fun u => ((x ^ 3 / 6 : ℝ) : ℂ) * (γ u - (1 : ℝ))⁻¹)
        volume α β :=
      (continuousOn_const.mul ((hγ.continuousOn.sub continuousOn_const).inv₀ fun u hu =>
        sub_ne_zero.mpr (by simpa using (hmem u hu).2))).intervalIntegrable
    have hi2 : IntervalIntegrable (fun u => H (γ u)) volume α β :=
      (hH_diff.continuousOn.comp hγ.continuousOn fun u hu => (hmem u hu).1).intervalIntegrable
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul]
  have hhz (y : ℝ) (hy : y ∈ Icc (-T) T) (hne : y ≠ 0) :=
    hline (fun σ => (σ : ℂ) + y * I) σ₁ c (by fun_prop) fun σ hσ => by
      rw [uIcc_of_le (by linarith : σ₁ ≤ c)] at hσ
      exact ⟨⟨by simpa using hσ, by simpa using hy⟩, add_mul_I_ne_one (Or.inr hne)⟩
  have hvt (σ : ℝ) (hσ : σ ∈ Icc σ₁ c) (hne : σ ≠ 1) :=
    hline (fun t => (σ : ℂ) + t * I) (-T) T (by fun_prop) fun t ht => by
      rw [uIcc_of_le (by linarith : -T ≤ T)] at ht
      exact ⟨⟨by simpa using hσ, by simpa using ht⟩, add_mul_I_ne_one (Or.inl hne)⟩
  have hrect : rectBd (perronIntegrand x) = 2 * Real.pi * I * ((x ^ 3 / 6 : ℝ) : ℂ) := by
    dsimp only [rectBd]
    rw [hhz (-T) ⟨le_rfl, by linarith⟩ (neg_ne_zero.mpr hT_pos.ne'),
      hhz T ⟨by linarith, le_rfl⟩ hT_pos.ne', hvt c ⟨by linarith, le_rfl⟩ hc_gt1.ne',
      hvt σ₁ ⟨le_rfl, by linarith⟩ hσ₁_lt1.ne]
    linear_combination ((x ^ 3 / 6 : ℝ) : ℂ) *
      integral_boundary_rect_inv_sub (1 : ℝ) hσ₁_lt1 hc_gt1 hT_pos + hH_zero
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have heq : (1 / (2 * Real.pi : ℂ)) * (∫ t : ℝ in (-T)..T, perronIntegrand x (c + t * I)) -
      ((x ^ 3 / 6 : ℝ) : ℂ) = (2 * Real.pi * I : ℂ)⁻¹ *
      (I * (∫ t : ℝ in (-T)..T, perronIntegrand x (σ₁ + t * I)) -
        (∫ σ : ℝ in σ₁..c, perronIntegrand x (σ + (-T : ℝ) * I)) +
        (∫ σ : ℝ in σ₁..c, perronIntegrand x (σ + T * I))) := by
    apply mul_left_cancel₀ (mul_ne_zero h2pi I_ne_zero)
    rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero h2pi I_ne_zero), one_mul]
    have hc1 : (2 * Real.pi * I : ℂ) * (1 / (2 * Real.pi : ℂ)) = I := by field_simp [h2pi]
    dsimp only [rectBd] at hrect
    linear_combination hrect + (∫ t : ℝ in (-T)..T, perronIntegrand x (c + t * I)) * hc1
  have hinv_le : ‖(2 * Real.pi * I : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, norm_I, mul_one]
    exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have htri3 (a b d : ℂ) : ‖I * a - b + d‖ ≤ ‖a‖ + ‖b‖ + ‖d‖ :=
    (norm_add_le _ _).trans
      (by have h := norm_sub_le (I * a) b; rw [norm_mul, norm_I, one_mul] at h; linarith)
  rw [heq, norm_mul]
  exact (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)).trans
    (by rw [one_mul]; exact htri3 _ _ _)

/-- Contour-shift estimate `|psi2 x - x^3 / 6| ≤ C * x^3 * exp (-κ * (log x)^(1/10))`. -/
theorem exists_psi2_asymp :
    ∃ (C_psi2 κ X₀ : ℝ), 0 < C_psi2 ∧ 0 < κ ∧ 2 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        |psi2 x - x ^ 3 / 6| ≤ C_psi2 * x ^ 3 * Real.exp (-κ * (Real.log x) ^ ((1 : ℝ) / 10)) := by
  obtain ⟨c_zfr, C_zfr, hc_pos, hc_le, hC_pos, hzfr⟩ := exists_zero_free_region
  set κ0 : ℝ := c_zfr / 512; set κ : ℝ := κ0 / 2
  have hκ_pos : 0 < κ := by positivity
  have hκ_lt1 : κ < 1 := by dsimp only [κ, κ0]; linarith
  set X₀ : ℝ := Real.exp (2 ^ (10 : ℕ))
  have hX₀_ge2 : 2 ≤ X₀ := by
    dsimp only [X₀]; have h1 := Real.add_one_le_exp ((2 : ℝ) ^ (10 : ℕ)); norm_num at h1 ⊢; linarith
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set K_c : ℝ := 1 + C_zfr * (Real.log 3) ^ 9; set K_h : ℝ := 1 + C_zfr * 512
  set C_tail : ℝ := (K_c * Real.exp 1) * ((Nat.factorial 10 : ℝ) / (1 : ℝ) ^ 10)
  set C_horiz : ℝ := 4 * (K_h * Real.exp 1) * ((Nat.factorial 9 : ℝ) / (2 : ℝ) ^ 9)
  set J_sq : ℝ := ∫ t : ℝ, (1 + t ^ 2)⁻¹
  have hJ_sq_nn : 0 ≤ J_sq := integral_nonneg fun _ => by positivity
  set K_v : ℝ := (1 / c_zfr + C_zfr) * 512; set K_ker : ℝ := (min ((3 / 4 : ℝ) ^ 2) 1 * (3 / 4))⁻¹
  set C_vert : ℝ := (K_v * K_ker * J_sq) * ((Nat.factorial 9 : ℝ) / κ ^ 9)
  set C_psi2 : ℝ := C_tail + C_horiz + C_vert + 1
  refine ⟨C_psi2, κ, X₀, (by
      dsimp only [C_psi2, C_tail, K_c, C_horiz, K_h, C_vert, K_v, K_ker]; positivity),
    hκ_pos, hX₀_ge2, fun x hx => ?_⟩
  have hx_pos : 0 < x := by linarith [hX₀_ge2.trans hx]
  have hlogx_ge : (2 : ℝ) ^ (10 : ℕ) ≤ Real.log x := by
    rw [← Real.log_exp (2 ^ (10 : ℕ))]; exact Real.log_le_log (Real.exp_pos _) hx
  have hlogx_ge1 : 1 ≤ Real.log x := by norm_num at hlogx_ge; linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  set u : ℝ := (Real.log x) ^ ((1 : ℝ) / 10)
  have hu_pow : u ^ (10 : ℕ) = Real.log x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlogx_pos.le]; norm_num
  have hu_ge2 : 2 ≤ u :=
    le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) (by positivity) (hu_pow.symm ▸ hlogx_ge)
  have hu_pos : 0 < u := by linarith
  set T : ℝ := Real.exp u
  have hT_ge3 : 3 ≤ T := by linarith [Real.add_one_le_exp u]
  have hT_pos : 0 < T := by linarith
  have hlog_add3_ge1 : ∀ y : ℝ, 0 ≤ y → 1 ≤ Real.log (y + 3) := fun y hy => by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlogT3_pos : 0 < Real.log (T + 3) := zero_lt_one.trans_le (hlog_add3_ge1 T hT_pos.le)
  have hlogT3_le : Real.log (T + 3) ≤ 2 * u := by
    rw [← Real.log_exp (2 * u)]; refine Real.log_le_log (by positivity) ?_
    rw [two_mul, Real.exp_add, show Real.exp u = T from rfl]; nlinarith
  have hlogT3_pow9 : (Real.log (T + 3)) ^ 9 ≤ 512 * u ^ 9 :=
    (pow_le_pow_left₀ hlogT3_pos.le hlogT3_le 9).trans_eq (by ring)
  set c : ℝ := 1 + 1 / Real.log x
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos zero_lt_one hlogx_pos]
  have hc_le2 : c ≤ 2 := by dsimp only [c]; linarith [div_le_one_of_le₀ hlogx_ge1 hlogx_pos.le]
  have hxc_eq : x ^ (c + 2) = Real.exp 1 * x ^ 3 := by
    rw [show c + 2 = 1 / Real.log x + (3 : ℕ) by dsimp only [c]; push_cast; ring,
      Real.rpow_add hx_pos, Real.rpow_def_of_pos hx_pos, mul_one_div_cancel hlogx_pos.ne',
      Real.rpow_natCast]
  set σ₁ : ℝ := 1 - c_zfr / (Real.log (T + 3)) ^ 9
  have hσ₁_lt1 : σ₁ < 1 := by dsimp only [σ₁]; linarith [div_pos hc_pos (pow_pos hlogT3_pos 9)]
  have hσ₁_ge : (3 / 4 : ℝ) ≤ σ₁ := by
    dsimp only [σ₁]
    have h1 := one_le_pow₀ (n := 9) (hlog_add3_ge1 T hT_pos.le)
    linarith [(div_le_self hc_pos.le h1).trans hc_le]
  have hxσ₁_le : x ^ (σ₁ + 2) ≤ x ^ 3 * Real.exp (-κ0 * u) := by
    rw [show σ₁ + 2 = (3 : ℕ) + (σ₁ - 1) by push_cast; ring, Real.rpow_add hx_pos,
      Real.rpow_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.rpow_def_of_pos hx_pos, Real.exp_le_exp]
    have h1 : κ0 * u * (Real.log (T + 3)) ^ 9 ≤ Real.log x * c_zfr := by
      calc κ0 * u * (Real.log (T + 3)) ^ 9 ≤ κ0 * u * (512 * u ^ 9) :=
            mul_le_mul_of_nonneg_left hlogT3_pow9 (by positivity)
        _ = Real.log x * c_zfr := by rw [← hu_pow]; dsimp only [κ0]; ring
    have h2 := (le_div_iff₀ (pow_pos hlogT3_pos 9)).mpr h1
    rw [show σ₁ - 1 = -(c_zfr / (Real.log (T + 3)) ^ 9) by dsimp only [σ₁]; ring, mul_neg,
      ← mul_div_assoc]; linarith
  have hlogd_c : ∀ t : ℝ, ‖- deriv riemannZeta (c + t * I) / riemannZeta (c + t * I)‖ ≤
      K_c * Real.log x := fun t => by
    have hzc := hzfr c (by simp only [ofReal_re, ofReal_im, abs_zero, zero_add]
                           linarith [div_pos hc_pos (pow_pos hlog3_pos 9)]) (by simpa using hc_le2)
    have hc_ne1 : (c : ℂ) ≠ 1 := fun h => hc_gt1.ne' (by simpa using congr_arg re h)
    have hinv : ‖((c : ℂ) - 1)⁻¹‖ = Real.log x := by
      rw [show (c : ℂ) - 1 = ((1 / Real.log x : ℝ) : ℂ) by dsimp only [c]; push_cast; ring,
        norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div, inv_inv]
    refine (norm_logDeriv_riemannZeta_le_at_re hc_gt1 t).trans ?_
    rw [logDeriv_riemannZeta_eq_inv_sub_sub_logDeriv_riemannZeta₁ hc_ne1 hzc.1]
    have hb : ‖deriv riemannZeta₁ c / riemannZeta₁ c‖ ≤ C_zfr * (Real.log 3) ^ 9 := by
      simpa using hzc.2.2
    refine (norm_sub_le _ _).trans ?_
    rw [hinv]; dsimp only [K_c]; rw [add_mul, one_mul]
    linarith [hb,
      mul_le_mul_of_nonneg_left hlogx_ge1 (by positivity : 0 ≤ C_zfr * Real.log 3 ^ 9)]
  have htail : ‖(psi2 x : ℂ) - (1 / (2 * Real.pi : ℂ)) *
      (∫ t : ℝ in (-T)..T, perronIntegrand x (c + t * I))‖ ≤
      C_tail * x ^ 3 * Real.exp (-κ * u) := by
    have hp : (psi2 x : ℂ) =
        (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, perronIntegrand x (c + t * I) := by
      simpa only [perronIntegrand, mul_assoc] using
        psi2_eq_perron_integral (by linarith [hX₀_ge2.trans hx]) hc_gt1
    have h2pi_le : ‖(1 / (2 * Real.pi : ℂ))‖ ≤ 1 := by
      rw [one_div, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
    have htb := norm_integral_sub_intervalIntegral_le
      (integrable_perronIntegrand hx_pos hc_gt1 hlogd_c) hT_pos fun t ht => by
        rw [norm_perronIntegrand hx_pos]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (hlogd_c t) (by positivity))
          (norm_perronKernel_le_inv_cube fun h => by rw [h, abs_zero] at ht; linarith)
          (norm_nonneg _) (by dsimp only [K_c]; positivity)
    rw [hp, ← mul_sub, norm_mul]
    refine (mul_le_mul h2pi_le htb (norm_nonneg _) zero_le_one).trans ?_
    rw [one_mul, hxc_eq, ← hu_pow, show T ^ 2 = Real.exp (2 * u) by
      dsimp only [T]; rw [sq, ← Real.exp_add]; ring_nf, div_eq_mul_inv, ← Real.exp_neg,
      show K_c * u ^ 10 * (Real.exp 1 * x ^ 3) * Real.exp (-(2 * u)) =
        (K_c * Real.exp 1) * x ^ 3 * (u ^ 10 * Real.exp (-2 * u)) by ring]
    exact (mul_le_mul_of_nonneg_left
      (pow_mul_exp_split_le (κ := κ) zero_lt_one hu_pos.le (by linarith) 10)
      (by dsimp only [K_c]; positivity)).trans_eq (by dsimp only [C_tail]; ring)
  have hrect_zfr : ∀ z ∈ Icc σ₁ c ×ℂ Icc (-T) T, riemannZeta₁ z ≠ 0 ∧
      ‖deriv riemannZeta₁ z / riemannZeta₁ z‖ ≤ C_zfr * (Real.log (T + 3)) ^ 9 := fun z hz => by
    have hlog_le : Real.log (|z.im| + 3) ≤ Real.log (T + 3) :=
      Real.log_le_log (by positivity) (by linarith [abs_le.mpr hz.2])
    have hlp : 0 < Real.log (|z.im| + 3) := zero_lt_one.trans_le (hlog_add3_ge1 _ (abs_nonneg _))
    have h1 := div_le_div_of_nonneg_left hc_pos.le (pow_pos hlp 9)
      (pow_le_pow_left₀ hlp.le hlog_le 9)
    have h := hzfr z (by linarith [hz.1.1]) (hz.1.2.trans hc_le2)
    exact ⟨h.1, h.2.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlp.le hlog_le 9)
      hC_pos.le)⟩
  have hhoriz : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      ‖∫ σ : ℝ in σ₁..c, perronIntegrand x (σ + (s * T : ℝ) * I)‖ ≤
        (C_horiz / 2) * x ^ 3 * Real.exp (-κ * u) := fun s hs => by
    have hs_abs : |s * T| = T := by rcases hs with rfl | rfl <;> simp [abs_of_pos hT_pos]
    have hs_ne : s * T ≠ 0 := fun h => by rw [h, abs_zero] at hs_abs; linarith
    have hpt : ∀ σ ∈ uIoc σ₁ c, ‖perronIntegrand x (σ + (s * T : ℝ) * I)‖ ≤
        (K_h * u ^ 9) * (Real.exp 1 * x ^ 3) * T⁻¹ ^ 3 := fun σ hσ => by
      rw [uIoc_of_le (by linarith : σ₁ ≤ c)] at hσ
      set z : ℂ := σ + (s * T : ℝ) * I
      have ⟨hz1_ne, hz1_bd⟩ := hrect_zfr z
        ⟨by simpa [z] using ⟨hσ.1.le, hσ.2⟩, by simpa [z] using abs_le.mp (by rw [hs_abs])⟩
      have hinv1 : ‖(z - 1)⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ ((by linarith : 1 ≤ T).trans
          (by simpa [z, hs_abs] using abs_im_le_norm (z - 1)))
      have hlogd_z : ‖- deriv riemannZeta z / riemannZeta z‖ ≤ K_h * u ^ 9 := by
        rw [logDeriv_riemannZeta_eq_inv_sub_sub_logDeriv_riemannZeta₁
          (add_mul_I_ne_one (Or.inr hs_ne)) hz1_ne]
        have hu9 : 1 ≤ u ^ 9 := one_le_pow₀ (by linarith)
        exact (norm_sub_le _ _).trans (by dsimp only [K_h]; nlinarith)
      have hxpow : x ^ (σ + 2) ≤ Real.exp 1 * x ^ 3 :=
        hxc_eq ▸ Real.rpow_le_rpow_of_exponent_le (by linarith [hX₀_ge2.trans hx])
          (by linarith [hσ.2])
      rw [norm_perronIntegrand hx_pos]
      exact mul_le_mul (mul_le_mul hlogd_z hxpow (by positivity) (by dsimp only [K_h]; positivity))
        (by simpa [z, hs_abs] using norm_perronKernel_le_inv_cube (σ := σ) hs_ne)
        (norm_nonneg _) (by dsimp only [K_h]; positivity)
    have hcσ : |c - σ₁| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans
      ((mul_le_mul_of_nonneg_left hcσ (by dsimp only [K_h]; positivity)).trans ?_)
    rw [show T⁻¹ ^ 3 = Real.exp (-3 * u) by
      dsimp only [T]; rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring,
      show (K_h * u ^ 9) * (Real.exp 1 * x ^ 3) * Real.exp (-3 * u) * 2 =
        2 * (K_h * Real.exp 1) * x ^ 3 * (u ^ 9 * Real.exp (-3 * u)) by ring]
    exact (mul_le_mul_of_nonneg_left
      (pow_mul_exp_split_le (κ := κ) (by norm_num : (0 : ℝ) < 2) hu_pos.le (by linarith) 9)
      (by dsimp only [K_h]; positivity)).trans_eq (by dsimp only [C_horiz]; ring)
  have hvert : ‖∫ t : ℝ in (-T)..T, perronIntegrand x (σ₁ + t * I)‖ ≤
      C_vert * x ^ 3 * Real.exp (-κ * u) := by
    have hpt : ∀ t ∈ Ioc (-T) T, ‖perronIntegrand x (σ₁ + t * I)‖ ≤
        (K_v * u ^ 9 * (x ^ 3 * Real.exp (-κ0 * u)) * K_ker) * (1 + t ^ 2)⁻¹ := fun t ht => by
      set z : ℂ := σ₁ + t * I
      have ⟨hz1_ne, hz1_bd⟩ := hrect_zfr z
        ⟨by simp [z, hσ₁_lt1.le.trans hc_gt1.le], by simpa [z] using ⟨ht.1.le, ht.2⟩⟩
      have hden : c_zfr / (Real.log (T + 3)) ^ 9 ≤ ‖z - 1‖ :=
        (abs_re_le_norm (z - 1)).trans_eq' (by
          rw [show (z - 1).re = σ₁ - 1 by simp [z],
            show σ₁ - 1 = -(c_zfr / (Real.log (T + 3)) ^ 9) by dsimp only [σ₁]; ring,
            abs_neg, abs_of_pos (by positivity)])
      have hinv : ‖(z - 1)⁻¹‖ ≤ (1 / c_zfr) * (Real.log (T + 3)) ^ 9 := by
        rw [norm_inv]
        exact (inv_anti₀ (by positivity) hden).trans_eq (by rw [inv_div, one_div, div_eq_inv_mul])
      have hlogd_z : ‖- deriv riemannZeta z / riemannZeta z‖ ≤ K_v * u ^ 9 := by
        rw [logDeriv_riemannZeta_eq_inv_sub_sub_logDeriv_riemannZeta₁
          (add_mul_I_ne_one (Or.inl hσ₁_lt1.ne)) hz1_ne]
        have := mul_le_mul_of_nonneg_left hlogT3_pow9 (by positivity : 0 ≤ 1 / c_zfr + C_zfr)
        exact (norm_sub_le _ _).trans (by dsimp only [K_v]; linarith)
      rw [norm_perronIntegrand hx_pos]
      have h12 := mul_le_mul hlogd_z hxσ₁_le (by positivity) (by dsimp only [K_v]; positivity)
      exact (mul_le_mul h12 (norm_perronKernel_le_of_ge_pos (c := 3 / 4) (by norm_num) hσ₁_ge t)
        (norm_nonneg _) (by dsimp only [K_v]; positivity)).trans_eq (by dsimp only [K_ker]; ring)
    refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Eventually.of_forall hpt)
      (integrable_inv_one_add_sq.const_mul _).intervalIntegrable).trans ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by linarith)]
    refine (mul_le_mul_of_nonneg_left (setIntegral_le_integral integrable_inv_one_add_sq
      (Eventually.of_forall fun _ => by positivity)) (by dsimp only [K_v, K_ker]; positivity)).trans
      ?_
    rw [show (K_v * u ^ 9 * (x ^ 3 * Real.exp (-κ0 * u)) * K_ker) * J_sq =
      (K_v * K_ker * J_sq) * x ^ 3 * (u ^ 9 * Real.exp (-κ0 * u)) by ring]
    exact (mul_le_mul_of_nonneg_left
      (pow_mul_exp_split_le (κ := κ) hκ_pos hu_pos.le (by dsimp only [κ]; linarith) 9)
      (by dsimp only [K_v, K_ker]; positivity)).trans_eq (by dsimp only [C_vert]; ring)
  have hshift := norm_perron_rect_shift_le hx_pos (by linarith) hσ₁_lt1 hc_gt1 hT_pos
    fun z hz => (hrect_zfr z hz).1
  have hbot := hhoriz (-1) (Or.inr rfl)
  have htop := hhoriz 1 (Or.inl rfl)
  simp only [neg_one_mul, one_mul] at hbot htop
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ofReal_sub]
  refine ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add htail hshift)).trans ?_
  have hsum : C_psi2 * x ^ 3 * Real.exp (-κ * u) =
      C_tail * x ^ 3 * Real.exp (-κ * u) + C_vert * x ^ 3 * Real.exp (-κ * u) +
      (C_horiz / 2) * x ^ 3 * Real.exp (-κ * u) + (C_horiz / 2) * x ^ 3 * Real.exp (-κ * u) +
      x ^ 3 * Real.exp (-κ * u) := by dsimp only [C_psi2]; ring
  rw [hsum]; linarith [(by positivity : 0 < x ^ 3 * Real.exp (-κ * u))]

private lemma psi2_eq_sum_max {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : ⌊x⌋₊ ≤ N) :
    psi2 x = ∑ n ∈ Finset.Ioc 0 N,
      ArithmeticFunction.vonMangoldt n * (max (x - (n : ℝ)) 0) ^ 2 / 2 := by
  refine (Finset.sum_congr rfl fun n hn => ?_).trans
    (Finset.sum_subset (Finset.Ioc_subset_Ioc_right hN) fun n hn hnot => ?_)
  · rw [max_eq_left (sub_nonneg.mpr ((Nat.le_floor_iff hx).mp (Finset.mem_Ioc.mp hn).2))]
  · have hlt : x < n := (Nat.floor_lt hx).mp (by simp only [Finset.mem_Ioc] at hn hnot; omega)
    rw [max_eq_right (by linarith)]; ring

private lemma second_diff_max_sq {x h : ℝ} (hh : 0 < h) (u : ℝ) :
    let D := ((max (x + h - u) 0) ^ 2 - 2 * (max (x - u) 0) ^ 2 + (max (x - h - u) 0) ^ 2) / 2
    (0 ≤ D ∧ D ≤ h ^ 2) ∧ (u ≤ x - h → D = h ^ 2) := by
  dsimp only; simp only [max_def]
  split_ifs <;>
    exact ⟨⟨by nlinarith, by nlinarith⟩, fun _ => le_antisymm (by nlinarith) (by nlinarith)⟩

private lemma second_diff_psi2_eq_sum {y h : ℝ} (hy : h ≤ y) (hh : 0 < h) :
    psi2 (y + h) - 2 * psi2 y + psi2 (y - h) = ∑ n ∈ Finset.Ioc 0 ⌊y + h⌋₊,
      ArithmeticFunction.vonMangoldt n * (((max (y + h - (n : ℝ)) 0) ^ 2 -
        2 * (max (y - (n : ℝ)) 0) ^ 2 + (max (y - h - (n : ℝ)) 0) ^ 2) / 2) := by
  rw [psi2_eq_sum_max (by linarith) (N := ⌊y + h⌋₊) le_rfl,
    psi2_eq_sum_max (by linarith) (N := ⌊y + h⌋₊) (Nat.floor_mono (by linarith)),
    psi2_eq_sum_max (by linarith) (N := ⌊y + h⌋₊) (Nat.floor_mono (by linarith)),
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma abs_psi_sub_le_of_psi2_approx {x h E : ℝ} (hh : 0 < h) (hx : 2 * h ≤ x)
    (hE : ∀ y : ℝ, x - 2 * h ≤ y → y ≤ x + 2 * h → |psi2 y - y ^ 3 / 6| ≤ E) :
    |Chebyshev.psi x - x| ≤ h + 4 * E / h ^ 2 := by
  have hsd : ∀ y : ℝ, x - h ≤ y → y ≤ x + h →
      |(psi2 (y + h) - 2 * psi2 y + psi2 (y - h)) - y * h ^ 2| ≤ 4 * E := fun y hy1 hy2 => by
    have e1 := abs_le.mp (hE (y + h) (by linarith) (by linarith))
    have e2 := abs_le.mp (hE y (by linarith) (by linarith))
    have e3 := abs_le.mp (hE (y - h) (by linarith) (by linarith))
    rw [show y * h ^ 2 = (y + h) ^ 3 / 6 - 2 * (y ^ 3 / 6) + (y - h) ^ 3 / 6 by ring]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hup : Chebyshev.psi x * h ^ 2 ≤
      psi2 (x + h + h) - 2 * psi2 (x + h) + psi2 (x + h - h) := by
    rw [second_diff_psi2_eq_sum (by linarith) hh, Chebyshev.psi, Finset.sum_mul]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ioc_subset_Ioc_right (Nat.floor_mono (by linarith))) fun n _ _ =>
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (second_diff_max_sq hh (n : ℝ) (x := x + h)).1.1)
    exact (Finset.sum_congr rfl fun n hn => by
      have hle := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Ioc.mp hn).2
      rw [(second_diff_max_sq hh (n : ℝ) (x := x + h)).2 (by linarith)]).le
  have hlo : psi2 (x - h + h) - 2 * psi2 (x - h) + psi2 (x - h - h) ≤
      Chebyshev.psi x * h ^ 2 := by
    have hfl : ⌊x - h + h⌋₊ = ⌊x⌋₊ := by ring_nf
    rw [second_diff_psi2_eq_sum (by linarith) hh, hfl, Chebyshev.psi, Finset.sum_mul]
    exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
      (second_diff_max_sq hh (n : ℝ) (x := x - h)).1.2 ArithmeticFunction.vonMangoldt_nonneg
  have h1 := (abs_le.mp (hsd (x + h) (by linarith) le_rfl)).2
  have h2 := (abs_le.mp (hsd (x - h) le_rfl (by linarith))).1
  rw [add_mul] at h1; rw [sub_mul] at h2
  have hpos2 : 0 < h ^ 2 := pow_pos hh 2
  refine le_of_mul_le_mul_right ?_ hpos2
  calc |Chebyshev.psi x - x| * h ^ 2
      = |Chebyshev.psi x * h ^ 2 - x * h ^ 2| := by rw [← sub_mul, abs_mul, abs_of_pos hpos2]
    _ ≤ h * h ^ 2 + 4 * E := abs_le.mpr ⟨by linarith, by linarith⟩
    _ = (h + 4 * E / h ^ 2) * h ^ 2 := by field_simp [hh.ne']

/-- Prime Number Theorem with exponential-in-`(log x)^(1/10)` relative error term for large `x`. -/
theorem exists_psi_exp_error :
    ∃ (C₁ κ₁ X₁ : ℝ), 0 < C₁ ∧ 0 < κ₁ ∧ 2 ≤ X₁ ∧
      ∀ x : ℝ, X₁ ≤ x →
        |Chebyshev.psi x - x| ≤ C₁ * x * Real.exp (-κ₁ * (Real.log x) ^ ((1 : ℝ) / 10)) := by
  obtain ⟨C_psi2, κ, X₀, hC_pos, hκ_pos, _, hpsi2⟩ := exists_psi2_asymp
  set κ₁ : ℝ := κ / 6; set U₁ : ℝ := max (Real.log 4 / κ₁) 1
  have hκ₁_pos : 0 < κ₁ := by positivity
  set X₁ : ℝ := max (2 * max X₀ 4) (Real.exp (U₁ ^ (10 : ℕ)))
  have h4_le : 4 ≤ 2 * max X₀ 4 := by linarith [le_max_right X₀ 4]
  refine ⟨1 + 32 * C_psi2, κ₁, X₁, by positivity, hκ₁_pos,
    (by norm_num : (2 : ℝ) ≤ 4).trans (h4_le.trans (le_max_left _ _)), fun x hx => ?_⟩
  have hx_ge4 : 4 ≤ x := h4_le.trans ((le_max_left _ _).trans hx)
  have hx_half : X₀ ≤ x / 2 := by
    linarith [le_max_left X₀ 4, (le_max_left (2 * max X₀ 4) _).trans hx]
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  set u : ℝ := (Real.log x) ^ ((1 : ℝ) / 10)
  have hu_ge : U₁ ≤ u := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) (by positivity) ?_
    rw [← Real.rpow_natCast u, ← Real.rpow_mul hlogx_pos.le,
      show (1 : ℝ) / 10 * (10 : ℕ) = 1 by norm_num, Real.rpow_one, ← Real.log_exp (U₁ ^ (10 : ℕ))]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hx)
  set h : ℝ := x * Real.exp (-κ₁ * u)
  have hh_pos : 0 < h := by positivity
  have hexp_q : Real.exp (-κ₁ * u) ≤ 1 / 4 := by
    have : Real.log 4 ≤ κ₁ * u := by
      simpa [mul_comm] using (div_le_iff₀ hκ₁_pos).mp ((le_max_left _ _).trans hu_ge)
    exact (Real.exp_le_exp.mpr (by linarith : -κ₁ * u ≤ -Real.log 4)).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div])
  have hh_le_q : h ≤ x / 4 := by dsimp only [h]; nlinarith
  have hband : ∀ y : ℝ, x / 2 ≤ y → y ≤ 2 * x →
      |psi2 y - y ^ 3 / 6| ≤ 8 * C_psi2 * x ^ 3 * Real.exp (-3 * κ₁ * u) := fun y hy1 hy2 => by
    have hlogy : (1 / 2 : ℝ) * Real.log x ≤ Real.log y := by
      have hsq := Real.log_le_log hx_pos (by nlinarith : x ≤ y ^ 2)
      rw [Real.log_pow] at hsq; push_cast at hsq; linarith
    have hhalf : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / 10) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num) (by norm_num : (1 : ℝ) / 10 ≤ 1)
    have huy : (1 / 2 : ℝ) * u ≤ (Real.log y) ^ ((1 : ℝ) / 10) :=
      (mul_le_mul_of_nonneg_right hhalf (by positivity)).trans
        ((Real.mul_rpow (by norm_num) hlogx_pos.le).symm.le.trans
          (Real.rpow_le_rpow (by positivity) hlogy (by norm_num)))
    have hy3 : y ^ 3 ≤ 8 * x ^ 3 :=
      (pow_le_pow_left₀ (by linarith : 0 ≤ y) hy2 3).trans_eq (by ring)
    have hexp_y : Real.exp (-κ * (Real.log y) ^ ((1 : ℝ) / 10)) ≤ Real.exp (-3 * κ₁ * u) :=
      Real.exp_le_exp.mpr (by dsimp only [κ₁]; nlinarith)
    exact (hpsi2 y (hx_half.trans hy1)).trans
      ((mul_le_mul (mul_le_mul_of_nonneg_left hy3 hC_pos.le) hexp_y
        (Real.exp_pos _).le (by positivity)).trans_eq (by ring))
  refine (abs_psi_sub_le_of_psi2_approx hh_pos (by linarith) fun y h1 h2 =>
    hband y (by linarith) (by linarith)).trans_eq ?_
  dsimp only [h]
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add,
    show -3 * κ₁ * u = (-κ₁ * u + -κ₁ * u) + -κ₁ * u by ring, Real.exp_add]
  field_simp [hx_pos.ne', (Real.exp_pos _).ne']; ring

/-- **Strong Prime Number Theorem**: `∀ A > 0, ∃ C > 0, ∀ x ≥ 2, |ψ x - x| ≤ C * x / (log x)^A`. -/
theorem strong_pnt : SingmastersConjecture.StrongPNT := by
  intro A hA
  obtain ⟨C₁, κ₁, X₁, hC₁_pos, hκ₁_pos, hX₁_ge2, hlarge⟩ := exists_psi_exp_error
  set k : ℕ := ⌈10 * A⌉₊; set M_exp : ℝ := (k.factorial : ℝ) / κ₁ ^ k
  have hM_pos : 0 < M_exp := by positivity
  set C_large : ℝ := C₁ * (M_exp + 1)
  have hC_large_pos : 0 < C_large := by positivity
  have hlogX₁_pos : 0 < Real.log X₁ := Real.log_pos (by linarith)
  set C_small : ℝ := (Chebyshev.psi X₁ + X₁) * (Real.log X₁) ^ A / 2 + 1
  refine ⟨max C_large C_small, hC_large_pos.trans_le (le_max_left _ _), fun x hx => ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogA_pos : 0 < (Real.log x) ^ A := Real.rpow_pos_of_pos hlogx_pos A
  rcases le_or_gt X₁ x with hbig | hsmall
  · set u : ℝ := (Real.log x) ^ ((1 : ℝ) / 10)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hlogx_pos _
    have hpow_le : u ^ (10 * A) * Real.exp (-κ₁ * u) ≤ M_exp + 1 := by
      rcases le_or_gt 1 u with hu1 | hu1
      · exact (mul_le_mul_of_nonneg_right
          (Real.rpow_natCast u k ▸ Real.rpow_le_rpow_of_exponent_le hu1 (Nat.le_ceil _))
          (Real.exp_pos _).le).trans ((pow_mul_exp_neg_le hκ₁_pos k hu_pos.le).trans (by linarith))
      · exact (mul_le_mul (Real.rpow_le_rpow hu_pos.le hu1.le (by positivity))
          (Real.exp_le_one_iff.mpr (by nlinarith)) (Real.exp_pos _).le (by positivity)).trans
          (by rw [Real.one_rpow, mul_one]; linarith)
    have hexp_le : Real.exp (-κ₁ * u) ≤ (M_exp + 1) / (Real.log x) ^ A := by
      rw [le_div_iff₀ hlogA_pos, mul_comm, show (Real.log x) ^ A = u ^ (10 * A) by
        dsimp only [u]; rw [← Real.rpow_mul hlogx_pos.le]; congr 1; ring]
      exact hpow_le
    refine (hlarge x hbig).trans
      ((mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans ?_)
    rw [show C₁ * x * ((M_exp + 1) / (Real.log x) ^ A) = C_large * x / (Real.log x) ^ A by
      dsimp only [C_large]; ring]
    gcongr; exact le_max_left _ _
  · have habs : |Chebyshev.psi x - x| ≤ Chebyshev.psi X₁ + X₁ :=
      abs_le.mpr ⟨by linarith [Chebyshev.psi_nonneg x, Chebyshev.psi_nonneg X₁],
        by linarith [Chebyshev.psi_mono hsmall.le]⟩
    have hfrac : 2 / (Real.log X₁) ^ A ≤ x / (Real.log x) ^ A :=
      div_le_div₀ (by positivity) hx hlogA_pos
        (Real.rpow_le_rpow hlogx_pos.le (Real.log_le_log hx_pos hsmall.le) hA.le)
    have hC_ge : (Chebyshev.psi X₁ + X₁) * (Real.log X₁) ^ A / 2 ≤ max C_large C_small :=
      (by dsimp only [C_small]; linarith :
        (Chebyshev.psi X₁ + X₁) * (Real.log X₁) ^ A / 2 ≤ C_small).trans (le_max_right _ _)
    refine (habs.trans_eq (by field_simp [(Real.rpow_pos_of_pos hlogX₁_pos A).ne'] :
      Chebyshev.psi X₁ + X₁ =
        ((Chebyshev.psi X₁ + X₁) * (Real.log X₁) ^ A / 2) * (2 / (Real.log X₁) ^ A))).trans ?_
    exact (mul_le_mul hC_ge hfrac (by positivity)
      (hC_large_pos.trans_le (le_max_left _ _)).le).trans_eq (by ring)

end SingmastersConjecture

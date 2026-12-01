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

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# 2-Fold Integrated Perron Formula for the Chebyshev Function
-/

@[expose] public section

open Complex Filter MeasureTheory Set Topology

namespace SingmastersConjecture.Prerequisites

/-- The 2-fold integrated Chebyshev sum `ψ₂(x) = ∑_{1 ≤ n ≤ x} Λ(n) (x - n)^2 / 2`. -/
noncomputable def psi2 (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (x - (n : ℝ)) ^ 2 / 2

/-- The degree-3 Perron kernel `1 / (s (s + 1) (s + 2))`. -/
noncomputable def perronKernel (s : ℂ) : ℂ := (s * (s + 1) * (s + 2))⁻¹

lemma perronKernel_partial_fractions {s : ℂ} (h0 : s ≠ 0) (h1 : s + 1 ≠ 0) (h2 : s + 2 ≠ 0) :
    perronKernel s = (1 / 2 : ℂ) * s⁻¹ - (s + 1)⁻¹ + (1 / 2 : ℂ) * (s + 2)⁻¹ := by
  unfold perronKernel; field_simp [h0, h1, h2]; ring

lemma norm_perronKernel_le_inv_cube {σ t : ℝ} (ht : t ≠ 0) :
    ‖perronKernel ((σ : ℂ) + (t : ℂ) * I)‖ ≤ |t|⁻¹ ^ 3 := by
  have ht0 : 0 < |t| := abs_pos.mpr ht
  have hb {z : ℂ} (hz : z.im = t) : |t| ≤ ‖z‖ := by rw [← hz]; exact abs_im_le_norm z
  rw [perronKernel, norm_inv, inv_pow]
  refine inv_anti₀ (pow_pos ht0 3) ?_
  rw [norm_mul, norm_mul, show |t| ^ 3 = |t| * |t| * |t| by ring]
  exact mul_le_mul (mul_le_mul (hb (by simp)) (hb (by simp)) ht0.le (norm_nonneg _))
    (hb (by simp)) ht0.le (by positivity)

private lemma norm_sq_ge_of_re {z : ℂ} {m d t : ℝ} (hz : z.im = t) (hm1 : m ≤ d ^ 2)
    (hm2 : m ≤ 1) (hd : d ^ 2 ≤ z.re ^ 2) : m * (1 + t ^ 2) ≤ ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hz]; nlinarith [sq_nonneg t]
private lemma inv_triple_norm_le {z₁ z₂ z₃ : ℂ} {m d t : ℝ} (hm : 0 < m) (hd : 0 < d)
    (h1 : m * (1 + t ^ 2) ≤ ‖z₁‖ ^ 2) (h2 : m * (1 + t ^ 2) ≤ ‖z₂‖ ^ 2) (h3 : d ≤ |z₃.re|) :
    ‖(z₁ * z₂ * z₃)⁻¹‖ ≤ (m * d)⁻¹ * (1 + t ^ 2)⁻¹ := by
  have h12 : m * (1 + t ^ 2) ≤ ‖z₁‖ * ‖z₂‖ := le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    (by rw [sq, mul_pow]; exact mul_le_mul h1 h2 (by positivity) (by positivity))
  rw [norm_inv, ← mul_inv]; refine inv_anti₀ (by positivity) ?_; rw [norm_mul, norm_mul]
  nlinarith [mul_le_mul h12 (h3.trans (abs_re_le_norm z₃)) hd.le (by positivity)]

lemma norm_perronKernel_le_const_inv_sq {σ : ℝ} (h0 : σ ≠ 0) (h1 : σ + 1 ≠ 0) (h2 : σ + 2 ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ‖perronKernel ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + t ^ 2)⁻¹ := by
  set d := min |σ| (min |σ + 1| |σ + 2|)
  have hd : 0 < d := lt_min (abs_pos.mpr h0) (lt_min (abs_pos.mpr h1) (abs_pos.mpr h2))
  set m := min (d ^ 2) 1
  have hm : 0 < m := lt_min (pow_pos hd 2) zero_lt_one
  have hsq {u : ℝ} (hu : d ≤ |u|) : d ^ 2 ≤ u ^ 2 := by
    rw [← sq_abs u]; exact pow_le_pow_left₀ hd.le hu 2
  refine ⟨(m * d)⁻¹, by positivity, fun t => inv_triple_norm_le hm hd ?_ ?_ ?_⟩
  · exact norm_sq_ge_of_re (by simp) (min_le_left _ _) (min_le_right _ _)
      (by rw [show ((σ : ℂ) + (t : ℂ) * I).re = σ by simp]; exact hsq (min_le_left _ _))
  · exact norm_sq_ge_of_re (by simp) (min_le_left _ _) (min_le_right _ _)
      (by rw [show ((σ : ℂ) + (t : ℂ) * I + 1).re = σ + 1 by simp]
          exact hsq ((min_le_right _ _).trans (min_le_left _ _)))
  · rw [show ((σ : ℂ) + (t : ℂ) * I + 2).re = σ + 2 by simp]
    exact (min_le_right _ _).trans (min_le_right _ _)

lemma norm_perronKernel_le_of_ge_pos {c σ : ℝ} (hc : 0 < c) (hσ : c ≤ σ) (t : ℝ) :
    ‖perronKernel ((σ : ℂ) + (t : ℂ) * I)‖ ≤ (min (c ^ 2) 1 * c)⁻¹ * (1 + t ^ 2)⁻¹ := by
  refine inv_triple_norm_le (lt_min (pow_pos hc 2) zero_lt_one) hc ?_ ?_ ?_
  · exact norm_sq_ge_of_re (by simp) (min_le_left _ _) (min_le_right _ _)
      (by rw [show ((σ : ℂ) + (t : ℂ) * I).re = σ by simp]; nlinarith)
  · exact norm_sq_ge_of_re (by simp) (min_le_left _ _) (min_le_right _ _)
      (by rw [show ((σ : ℂ) + (t : ℂ) * I + 1).re = σ + 1 by simp]; nlinarith)
  · rw [show ((σ : ℂ) + (t : ℂ) * I + 2).re = σ + 2 by simp]
    exact (by linarith : c ≤ σ + 2).trans (le_abs_self _)

lemma norm_perronKernel_le_of_le_neg_three {R : ℝ} (hR : 3 ≤ R) (t : ℝ) :
    ‖perronKernel (((-R : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ (R - 2)⁻¹ * (1 + t ^ 2)⁻¹ := by
  set s : ℂ := ((-R : ℝ) : ℂ) + (t : ℂ) * I
  have heq : perronKernel s = ((s + 1) * (s + 2) * s)⁻¹ := by unfold perronKernel; ring_nf
  rw [heq, show (R - 2)⁻¹ = ((1 : ℝ) * (R - 2))⁻¹ by rw [one_mul]]
  refine inv_triple_norm_le zero_lt_one (by linarith) ?_ ?_ ?_
  · exact norm_sq_ge_of_re (d := 1) (by simp [s]) (by norm_num) le_rfl
      (by rw [show (s + 1).re = -R + 1 by simp [s]]; nlinarith)
  · exact norm_sq_ge_of_re (d := 1) (by simp [s]) (by norm_num) le_rfl
      (by rw [show (s + 2).re = -R + 2 by simp [s]]; nlinarith)
  · rw [show s.re = -R by simp [s]]; linarith [le_abs_self R, abs_neg R]

lemma integrable_cpow_mul_perronKernel {y σ : ℝ} (hy : 0 < y)
    (h0 : σ ≠ 0) (h1 : σ + 1 ≠ 0) (h2 : σ + 2 ≠ 0) :
    Integrable (fun t : ℝ =>
      (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) * perronKernel ((σ : ℂ) + (t : ℂ) * I)) := by
  obtain ⟨C, _, hC⟩ := norm_perronKernel_le_const_inv_sq h0 h1 h2
  have hpow : Continuous (fun t : ℝ => (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) := by
    simp_rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hy.ne')]; fun_prop
  have hne {z : ℂ} (hz : z.re ≠ 0) : z ≠ 0 := fun h => hz (by simp [h])
  have hker : Continuous (fun t : ℝ => perronKernel ((σ : ℂ) + (t : ℂ) * I)) :=
    Continuous.inv₀ (by fun_prop) fun _ => mul_ne_zero (mul_ne_zero (hne (by simp [h0]))
      (hne (by simp [show σ + 1 ≠ 0 from h1]))) (hne (by simp [show σ + 2 ≠ 0 from h2]))
  refine (integrable_inv_one_add_sq.const_mul (y ^ σ * C)).mono'
    (hpow.mul hker).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy,
    show ((σ : ℂ) + (t : ℂ) * I).re = σ by simp, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC t) (Real.rpow_pos_of_pos hy σ).le

lemma integrable_perronKernel {σ : ℝ} (h0 : σ ≠ 0) (h1 : σ + 1 ≠ 0) (h2 : σ + 2 ≠ 0) :
    Integrable (fun t : ℝ => perronKernel ((σ : ℂ) + (t : ℂ) * I)) := by
  simpa using integrable_cpow_mul_perronKernel zero_lt_one h0 h1 h2
private lemma integral_odd_div_sq_add_sq (u T : ℝ) :
    ∫ y : ℝ in (-T)..T, y / (u ^ 2 + y ^ 2) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -T) (b := T) (fun y => y / (u ^ 2 + y ^ 2))
  simp only [neg_neg, neg_sq, neg_div, intervalIntegral.integral_neg] at h; linarith
private lemma complex_inv_add_mul_I (u v : ℝ) (h : u ^ 2 + v ^ 2 ≠ 0) :
    ((u : ℂ) + (v : ℂ) * I)⁻¹ =
      ((u / (u ^ 2 + v ^ 2) : ℝ) : ℂ) + ((-v / (u ^ 2 + v ^ 2) : ℝ) : ℂ) * I := by
  have hden : (u : ℂ) ^ 2 + (v : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h
  apply inv_eq_of_mul_eq_one_right; push_cast; field_simp [hden]
  linear_combination -(v : ℂ) ^ 2 * Complex.I_sq
private lemma vertical_inv_integral {u : ℝ} (hu : u ≠ 0) (T : ℝ) :
    I * (∫ y : ℝ in (-T)..T, ((u : ℂ) + (y : ℂ) * I)⁻¹) = 2 * I * (Real.arctan (T / u) : ℂ) := by
  have hpos (y : ℝ) : u ^ 2 + y ^ 2 ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg y))
  rw [← intervalIntegral.integral_const_mul]
  have heq : (fun y : ℝ => I * ((u : ℂ) + (y : ℂ) * I)⁻¹) =
      fun y : ℝ => ((y / (u ^ 2 + y ^ 2) : ℝ) : ℂ) + I * ((u / (u ^ 2 + y ^ 2) : ℝ) : ℂ) := by
    ext y; rw [complex_inv_add_mul_I u y (hpos y)]; push_cast
    linear_combination -(y : ℂ) / ((u : ℂ) ^ 2 + (y : ℂ) ^ 2) * Complex.I_mul_I
  have hi1 : IntervalIntegrable (fun y : ℝ => ((y / (u ^ 2 + y ^ 2) : ℝ) : ℂ)) volume (-T) T :=
    (Complex.continuous_ofReal.comp (continuous_id.div (by fun_prop) hpos)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun y : ℝ => I * ((u / (u ^ 2 + y ^ 2) : ℝ) : ℂ)) volume (-T) T :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.div (by fun_prop) hpos))).intervalIntegrable _ _
  rw [heq, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_ofReal,
    integral_odd_div_sq_add_sq, ofReal_zero, zero_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, integral_div_sq_add_sq, neg_div, Real.arctan_neg]
  push_cast; ring

theorem integral_boundary_rect_inv_sub (a : ℝ) {σ₁ σ₂ T : ℝ}
    (hσ₁ : σ₁ < a) (hσ₂ : a < σ₂) (hT : 0 < T) :
    (∫ x : ℝ in σ₁..σ₂, ((x : ℂ) + ((-T : ℝ) : ℂ) * I - (a : ℂ))⁻¹) -
    (∫ x : ℝ in σ₁..σ₂, ((x : ℂ) + (T : ℂ) * I - (a : ℂ))⁻¹) +
    I * (∫ y : ℝ in (-T)..T, ((σ₂ : ℂ) + (y : ℂ) * I - (a : ℂ))⁻¹) -
    I * (∫ y : ℝ in (-T)..T, ((σ₁ : ℂ) + (y : ℂ) * I - (a : ℂ))⁻¹) = 2 * Real.pi * I := by
  set u₁ := a - σ₁; set u₂ := σ₂ - a
  have hu₁ : 0 < u₁ := by linarith
  have hu₂ : 0 < u₂ := by linarith
  have hint {s : ℝ} (hs : s ≠ 0) :
      IntervalIntegrable (fun x : ℝ => ((x : ℂ) + (s : ℂ) * I - (a : ℂ))⁻¹) volume σ₁ σ₂ :=
    (Continuous.inv₀ (by fun_prop) fun _ h => hs (by simpa using congr_arg Complex.im h))
      |>.intervalIntegrable _ _
  have hhoriz : (∫ x : ℝ in σ₁..σ₂, ((x : ℂ) + ((-T : ℝ) : ℂ) * I - (a : ℂ))⁻¹) -
      (∫ x : ℝ in σ₁..σ₂, ((x : ℂ) + (T : ℂ) * I - (a : ℂ))⁻¹) =
      2 * I * ((Real.arctan (u₂ / T) + Real.arctan (u₁ / T) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (hint (neg_ne_zero.mpr hT.ne')) (hint hT.ne')]
    have hdiff : (fun x : ℝ => ((x : ℂ) + ((-T : ℝ) : ℂ) * I - (a : ℂ))⁻¹ -
        ((x : ℂ) + (T : ℂ) * I - (a : ℂ))⁻¹) =
        fun x : ℝ => (2 * I) * ((T / (T ^ 2 + (x - a) ^ 2) : ℝ) : ℂ) := by
      ext x; have hpos : (x - a) ^ 2 + T ^ 2 ≠ 0 := by positivity
      have hs (s : ℝ) : (x : ℂ) + (s : ℂ) * I - (a : ℂ) = ((x - a : ℝ) : ℂ) + (s : ℂ) * I := by
        push_cast; ring
      rw [hs (-T), hs T, complex_inv_add_mul_I (x - a) (-T) (by simpa [neg_sq] using hpos),
        complex_inv_add_mul_I (x - a) T hpos, neg_sq]; push_cast; ring
    rw [hdiff, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_comp_sub_right (fun u => T / (T ^ 2 + u ^ 2)) a,
      integral_div_sq_add_sq, show (σ₁ - a) / T = -(u₁ / T) by dsimp [u₁]; ring, Real.arctan_neg]
    push_cast; dsimp [u₂]; ring
  have hv (σ y : ℝ) : (σ : ℂ) + (y : ℂ) * I - (a : ℂ) = ((σ - a : ℝ) : ℂ) + (y : ℂ) * I := by
    push_cast; ring
  have hright : I * (∫ y : ℝ in (-T)..T, ((σ₂ : ℂ) + (y : ℂ) * I - (a : ℂ))⁻¹) =
      2 * I * (Real.arctan (T / u₂) : ℂ) := by
    simp_rw [hv σ₂]; exact vertical_inv_integral hu₂.ne' T
  have hleft : I * (∫ y : ℝ in (-T)..T, ((σ₁ : ℂ) + (y : ℂ) * I - (a : ℂ))⁻¹) =
      -(2 * I * (Real.arctan (T / u₁) : ℂ)) := by
    simp_rw [hv σ₁]; rw [vertical_inv_integral (by linarith : σ₁ - a ≠ 0) T,
      show T / (σ₁ - a) = -(T / u₁) by rw [show σ₁ - a = -u₁ by dsimp [u₁]; ring, div_neg],
      Real.arctan_neg, ofReal_neg, mul_neg]
  have harc₁ := Real.arctan_inv_of_pos (div_pos hu₁ hT); rw [inv_div] at harc₁
  have harc₂ := Real.arctan_inv_of_pos (div_pos hu₂ hT); rw [inv_div] at harc₂
  have hsum : Real.arctan (u₂ / T) + Real.arctan (u₁ / T) + Real.arctan (T / u₂) +
      Real.arctan (T / u₁) = Real.pi := by linarith
  rw [hhoriz, hright, hleft, show 2 * I * ((Real.arctan (u₂ / T) + Real.arctan (u₁ / T) : ℝ) : ℂ) +
      2 * I * (Real.arctan (T / u₂) : ℂ) - -(2 * I * (Real.arctan (T / u₁) : ℂ)) =
      2 * I * ((Real.arctan (u₂ / T) + Real.arctan (u₁ / T) + Real.arctan (T / u₂) +
        Real.arctan (T / u₁) : ℝ) : ℂ) by push_cast; ring, hsum]; ring

private lemma tendsto_horizontal_perron {y σ₁ σ₂ : ℝ} (hy : 0 < y) (hσ : σ₁ ≤ σ₂) (s_sign : ℝ)
    (hs : s_sign = 1 ∨ s_sign = -1) :
    Tendsto (fun T : ℝ => ∫ x : ℝ in σ₁..σ₂, (y : ℂ) ^ ((x : ℂ) + ((s_sign * T : ℝ) : ℂ) * I) *
      perronKernel ((x : ℂ) + ((s_sign * T : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  set M := max (y ^ σ₁) (y ^ σ₂)
  have hM : 0 ≤ M := (Real.rpow_pos_of_pos hy σ₁).le.trans (le_max_left _ _)
  refine squeeze_zero' (g := fun T => M * (σ₂ - σ₁) * T⁻¹ ^ 3)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hT0 : 0 < T := by linarith
    have hsT : |s_sign * T| = T := by rcases hs with rfl | rfl <;> simp [abs_of_pos hT0]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * T⁻¹ ^ 3) fun x hx => ?_)
      |>.trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hσ)]; ring)
    rw [uIoc_of_le hσ] at hx; rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy,
      show ((x : ℂ) + ((s_sign * T : ℝ) : ℂ) * I).re = x by simp]
    have hyx : y ^ x ≤ M := by
      rcases le_or_gt 1 y with hy1 | hy1
      · exact (Real.rpow_le_rpow_of_exponent_le hy1 hx.2).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hy hy1.le hx.1.le).trans (le_max_left _ _)
    have hker := norm_perronKernel_le_inv_cube (σ := x) (t := s_sign * T)
      (fun h => by rw [h, abs_zero] at hsT; linarith)
    rw [hsT] at hker; exact mul_le_mul hyx hker (norm_nonneg _) hM
  · simpa using (tendsto_const_nhds (x := M * (σ₂ - σ₁))).mul (tendsto_inv_atTop_zero.pow 3)

private lemma perron_rect_limit {y σ₁ σ₂ : ℝ} (hy : 0 < y) (hσ : σ₁ ≤ σ₂)
    (h1 : σ₁ ≠ 0 ∧ σ₁ + 1 ≠ 0 ∧ σ₁ + 2 ≠ 0) (h2 : σ₂ ≠ 0 ∧ σ₂ + 1 ≠ 0 ∧ σ₂ + 2 ≠ 0) {C : ℂ}
    (hrect : ∀ T : ℝ, 0 < T →
      (∫ x in σ₁..σ₂, (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * I) *
        perronKernel ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ x in σ₁..σ₂, (y : ℂ) ^ ((x : ℂ) + (T : ℂ) * I) * perronKernel ((x : ℂ) + (T : ℂ) * I)) +
      I * (∫ t in (-T)..T, (y : ℂ) ^ ((σ₂ : ℂ) + (t : ℂ) * I) *
        perronKernel ((σ₂ : ℂ) + (t : ℂ) * I)) -
      I * (∫ t in (-T)..T, (y : ℂ) ^ ((σ₁ : ℂ) + (t : ℂ) * I) *
        perronKernel ((σ₁ : ℂ) + (t : ℂ) * I)) = C) :
    I * (∫ t : ℝ, (y : ℂ) ^ ((σ₂ : ℂ) + (t : ℂ) * I) * perronKernel ((σ₂ : ℂ) + (t : ℂ) * I)) -
    I * (∫ t : ℝ, (y : ℂ) ^ ((σ₁ : ℂ) + (t : ℂ) * I) * perronKernel ((σ₁ : ℂ) + (t : ℂ) * I)) =
      C := by
  have hbot : Tendsto (fun T : ℝ => ∫ x in σ₁..σ₂, (y : ℂ) ^ ((x : ℂ) + ((-T : ℝ) : ℂ) * I) *
      perronKernel ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    simpa using tendsto_horizontal_perron hy hσ (-1) (Or.inr rfl)
  have htop : Tendsto (fun T : ℝ => ∫ x in σ₁..σ₂, (y : ℂ) ^ ((x : ℂ) + (T : ℂ) * I) *
      perronKernel ((x : ℂ) + (T : ℂ) * I)) atTop (𝓝 0) := by
    simpa using tendsto_horizontal_perron hy hσ 1 (Or.inl rfl)
  have hr := intervalIntegral_tendsto_integral
    (integrable_cpow_mul_perronKernel hy h2.1 h2.2.1 h2.2.2) tendsto_neg_atTop_atBot tendsto_id
  have hl := intervalIntegral_tendsto_integral
    (integrable_cpow_mul_perronKernel hy h1.1 h1.2.1 h1.2.2) tendsto_neg_atTop_atBot tendsto_id
  simpa using tendsto_nhds_unique (((hbot.sub htop).add (hr.const_mul I)).sub (hl.const_mul I))
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT; exact (hrect T hT).symm))
private lemma perron_integral_shift_right {y c R : ℝ} (hy : 0 < y) (hc : 0 < c) (hR : c ≤ R) :
    (∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) * perronKernel ((c : ℂ) + (t : ℂ) * I)) =
    ∫ t : ℝ, (y : ℂ) ^ ((R : ℂ) + (t : ℂ) * I) * perronKernel ((R : ℂ) + (t : ℂ) * I) := by
  have h := perron_rect_limit hy hR ⟨by linarith, by linarith, by linarith⟩
    ⟨by linarith, by linarith, by linarith⟩ (C := 0) fun T _ => by
      have hd : DifferentiableOn ℂ (fun z => (y : ℂ) ^ z * perronKernel z)
          (uIcc ((c : ℂ) + ((-T : ℝ) : ℂ) * I).re ((R : ℂ) + (T : ℂ) * I).re ×ℂ
           uIcc ((c : ℂ) + ((-T : ℝ) : ℂ) * I).im ((R : ℂ) + (T : ℂ) * I).im) := fun z hz => by
        have hre : 0 < z.re := by have h1 := hz.1; simp [uIcc_of_le hR] at h1; linarith
        have hne {w : ℂ} (hw : 0 < w.re) : w ≠ 0 := fun h0 => by simp [h0] at hw
        have hd1 : DifferentiableAt ℂ (fun w : ℂ => (y : ℂ) ^ w) z :=
          (differentiableAt_const _).cpow differentiableAt_id (Or.inl (by simp [hy]))
        have hd2 : DifferentiableAt ℂ perronKernel z := by
          unfold perronKernel; exact DifferentiableAt.inv (by fun_prop) (mul_ne_zero
            (mul_ne_zero (hne hre) (hne (by rw [show (z + 1).re = z.re + 1 by simp]; linarith)))
            (hne (by rw [show (z + 2).re = z.re + 2 by simp]; linarith)))
        exact (hd1.mul hd2).differentiableWithinAt
      simpa [smul_eq_mul] using Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        (fun z => (y : ℂ) ^ z * perronKernel z) ((c : ℂ) + ((-T : ℝ) : ℂ) * I)
        ((R : ℂ) + (T : ℂ) * I) hd
  exact (mul_left_cancel₀ I_ne_zero (sub_eq_zero.mp h)).symm
private lemma perron_integral_shift_left {y c R : ℝ} (hy : 0 < y) (hc : 0 < c) (hR : 3 ≤ R) :
    I * (∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) * perronKernel ((c : ℂ) + (t : ℂ) * I)) -
    I * (∫ t : ℝ, (y : ℂ) ^ (((-R : ℝ) : ℂ) + (t : ℂ) * I) *
      perronKernel (((-R : ℝ) : ℂ) + (t : ℂ) * I)) =
    2 * Real.pi * I * ((((1 - y⁻¹) ^ 2 / 2 : ℝ) : ℂ)) := by
  let g : ℂ → ℂ := fun z => (y : ℂ) ^ z
  have hg_diff : Differentiable ℂ g := fun _ =>
    (differentiableAt_const _).cpow differentiableAt_id (Or.inl (by simp [hy]))
  let H : ℂ → ℂ := fun z =>
    (1 / 2 : ℂ) * dslope g 0 z - dslope g (-1) z + (1 / 2 : ℂ) * dslope g (-2) z
  have hH_diff : Differentiable ℂ H := by
    have hd (a : ℂ) : Differentiable ℂ (dslope g a) := differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope univ_mem).mpr hg_diff.differentiableOn)
    exact ((hd 0).const_mul _).sub (hd (-1)) |>.add ((hd (-2)).const_mul _)
  let P (a : ℝ) (z : ℂ) : ℂ := (z - (a : ℂ))⁻¹
  let F : ℂ → ℂ := fun z => (1 / 2 : ℂ) * P 0 z - ((y⁻¹ : ℝ) : ℂ) * P (-1) z +
    (1 / 2 : ℂ) * ((y⁻¹ ^ 2 : ℝ) : ℂ) * P (-2) z + H z
  have hf_eq {z : ℂ} (h0 : z ≠ 0) (h1 : z + 1 ≠ 0) (h2 : z + 2 ≠ 0) :
      (y : ℂ) ^ z * perronKernel z = F z := by
    have hd0 : dslope g 0 z = (z - 0)⁻¹ * (g z - 1) := by
      rw [dslope_of_ne g h0, slope_def_field, show g 0 = 1 by simp [g], div_eq_inv_mul]
    have hd1 : dslope g (-1) z = (z - (-1))⁻¹ * (g z - ((y⁻¹ : ℝ) : ℂ)) := by
      rw [dslope_of_ne g (fun h => h1 (by rw [h]; ring)), slope_def_field,
        show g (-1) = ((y⁻¹ : ℝ) : ℂ) by simp only [g, cpow_neg, cpow_one, ofReal_inv],
        div_eq_inv_mul]
    have hd2 : dslope g (-2) z = (z - (-2))⁻¹ * (g z - ((y⁻¹ ^ 2 : ℝ) : ℂ)) := by
      rw [dslope_of_ne g (fun h => h2 (by rw [h]; ring)), slope_def_field, show g (-2) =
        ((y⁻¹ ^ 2 : ℝ) : ℂ) by simp only [g, cpow_neg, cpow_ofNat, ofReal_pow, ofReal_inv, inv_pow],
        div_eq_inv_mul]
    dsimp only [F, P, H]; rw [perronKernel_partial_fractions h0 h1 h2, hd0, hd1, hd2,
      show z - ((0 : ℝ) : ℂ) = z by simp, show z - ((-1 : ℝ) : ℂ) = z + 1 by push_cast; ring,
      show z - ((-2 : ℝ) : ℂ) = z + 2 by push_cast; ring, show z - (-1 : ℂ) = z + 1 by ring,
      show z - (-2 : ℂ) = z + 2 by ring, sub_zero]; dsimp only [g]; ring
  refine perron_rect_limit hy (by linarith) ⟨by linarith, by linarith, by linarith⟩
    ⟨by linarith, by linarith, by linarith⟩ fun T hT => ?_
  let rect (q : ℂ → ℂ) : ℂ :=
    (∫ x in (-R)..c, q ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
    (∫ x in (-R)..c, q ((x : ℂ) + (T : ℂ) * I)) +
    I * (∫ t in (-T)..T, q ((c : ℂ) + (t : ℂ) * I)) -
    I * (∫ t in (-T)..T, q (((-R : ℝ) : ℂ) + (t : ℂ) * I))
  change rect (fun z => (y : ℂ) ^ z * perronKernel z) = _
  have hline {γ : ℝ → ℂ} (hγ : Continuous γ)
      (hne : ∀ u, (γ u).im ≠ 0 ∨ ((γ u).re ≠ 0 ∧ (γ u).re ≠ -1 ∧ (γ u).re ≠ -2)) (α β : ℝ) :
      (∫ u in α..β, (y : ℂ) ^ (γ u) * perronKernel (γ u)) =
        (1 / 2 : ℂ) * (∫ u in α..β, P 0 (γ u)) - ((y⁻¹ : ℝ) : ℂ) * (∫ u in α..β, P (-1) (γ u)) +
        (1 / 2 : ℂ) * ((y⁻¹ ^ 2 : ℝ) : ℂ) * (∫ u in α..β, P (-2) (γ u)) + ∫ u in α..β, H (γ u) := by
    have hne_a (a : ℝ) (ha : ∀ u, (γ u).im ≠ 0 ∨ (γ u).re ≠ a) (u : ℝ) : γ u - (a : ℂ) ≠ 0 :=
      fun h => (ha u).elim (fun hi => hi (by simp [sub_eq_zero.mp h]))
        (fun hr => hr (by simp [sub_eq_zero.mp h]))
    have hfγ (u : ℝ) : (y : ℂ) ^ (γ u) * perronKernel (γ u) = F (γ u) := hf_eq
      (by simpa using hne_a 0 (fun v => (hne v).imp_right fun h => h.1) u)
      (by rw [show γ u + 1 = γ u - ((-1 : ℝ) : ℂ) by push_cast; ring]
          exact hne_a (-1) (fun v => (hne v).imp_right fun h => h.2.1) u)
      (by rw [show γ u + 2 = γ u - ((-2 : ℝ) : ℂ) by push_cast; ring]
          exact hne_a (-2) (fun v => (hne v).imp_right fun h => h.2.2) u)
    simp_rw [hfγ]
    have hiP (a : ℝ) (c₀ : ℂ) (ha : ∀ u, (γ u).im ≠ 0 ∨ (γ u).re ≠ a) :
        IntervalIntegrable (fun u => c₀ * P a (γ u)) volume α β :=
      (continuous_const.mul (Continuous.inv₀ (hγ.sub continuous_const) (hne_a a ha)))
        |>.intervalIntegrable _ _
    have hi0 := hiP 0 (1 / 2) fun u => (hne u).imp_right fun h => h.1
    have hi1 := hiP (-1) ((y⁻¹ : ℝ) : ℂ) fun u => (hne u).imp_right fun h => h.2.1
    have hi2 := hiP (-2) ((1 / 2 : ℂ) * ((y⁻¹ ^ 2 : ℝ) : ℂ)) fun u => (hne u).imp_right fun h =>
      h.2.2
    have hiH : IntervalIntegrable (fun u => H (γ u)) volume α β :=
      (hH_diff.continuous.comp hγ).intervalIntegrable _ _
    dsimp only [F]; rw [intervalIntegral.integral_add ((hi0.sub hi1).add hi2) hiH,
      intervalIntegral.integral_add (hi0.sub hi1) hi2, intervalIntegral.integral_sub hi0 hi1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hrect_lin : rect (fun z => (y : ℂ) ^ z * perronKernel z) =
      (1 / 2 : ℂ) * rect (P 0) - ((y⁻¹ : ℝ) : ℂ) * rect (P (-1)) +
        (1 / 2 : ℂ) * ((y⁻¹ ^ 2 : ℝ) : ℂ) * rect (P (-2)) + rect H := by
    dsimp only [rect]
    rw [hline (by fun_prop) (fun _ => Or.inl (by simp; linarith)) (-R) c,
      hline (by fun_prop) (fun _ => Or.inl (by simp; linarith)) (-R) c,
      hline (by fun_prop) (fun _ => Or.inr ⟨by simp; linarith, by simp; linarith,
        by simp; linarith⟩) (-T) T,
      hline (by fun_prop) (fun _ => Or.inr ⟨by simp; linarith, by simp; linarith,
        by simp; linarith⟩) (-T) T]; ring
  have hP (a : ℝ) (h1 : -R < a) (h2 : a < c) : rect (P a) = 2 * Real.pi * I :=
    integral_boundary_rect_inv_sub a h1 h2 hT
  have hH0 : rect H = 0 := by
    simpa [rect, smul_eq_mul] using Complex.integral_boundary_rect_eq_zero_of_differentiableOn H
      (((-R : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * I) ((c : ℂ) + (T : ℂ) * I) hH_diff.differentiableOn
  rw [hrect_lin, hP 0 (by linarith) hc, hP (-1) (by linarith) (by linarith),
    hP (-2) (by linarith) (by linarith), hH0]; push_cast; ring

private lemma norm_perron_line_le {y σ K : ℝ} (hy : 0 < y)
    (hK : ∀ t : ℝ, ‖perronKernel ((σ : ℂ) + (t : ℂ) * I)‖ ≤ K * (1 + t ^ 2)⁻¹) :
    ‖∫ t : ℝ, (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) * perronKernel ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      y ^ σ * K * ∫ t : ℝ, (1 + t ^ 2)⁻¹ := by
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Eventually.of_forall fun _ => norm_nonneg _)
    (integrable_inv_one_add_sq.const_mul (y ^ σ * K)) (Eventually.of_forall fun t => ?_)).trans_eq
    (integral_const_mul _ _))
  dsimp only; rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy,
    show ((σ : ℂ) + (t : ℂ) * I).re = σ by simp, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hK t) (Real.rpow_pos_of_pos hy σ).le

theorem perron_integral_eq {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    (1 / (2 * Real.pi : ℂ)) *
      (∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) * perronKernel ((c : ℂ) + (t : ℂ) * I)) =
    if 1 ≤ y then (((1 - y⁻¹) ^ 2 / 2 : ℝ) : ℂ) else 0 := by
  set J := ∫ t : ℝ, (1 + t ^ 2)⁻¹
  have hJ : 0 ≤ J := integral_nonneg fun _ => by positivity
  by_cases hy1 : 1 ≤ y
  · rw [if_pos hy1]
    have hzero : Tendsto (fun R : ℝ => I * ∫ t : ℝ, (y : ℂ) ^ (((-R : ℝ) : ℂ) + (t : ℂ) * I) *
        perronKernel (((-R : ℝ) : ℂ) + (t : ℂ) * I)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (g := fun R => (R - 2)⁻¹ * J)
        (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
      · filter_upwards [eventually_ge_atTop (3 : ℝ)] with R hR
        rw [norm_mul, Complex.norm_I, one_mul]
        have hyR : y ^ (-R) ≤ 1 :=
          (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith : -R ≤ 0)).trans_eq (Real.rpow_zero y)
        have hR2 : 0 ≤ (R - 2)⁻¹ := inv_nonneg.mpr (by linarith)
        refine (norm_perron_line_le hy (norm_perronKernel_le_of_le_neg_three hR)).trans ?_
        calc y ^ (-R) * (R - 2)⁻¹ * J ≤ 1 * (R - 2)⁻¹ * J := by gcongr
          _ = (R - 2)⁻¹ * J := by ring
      · simpa [sub_eq_add_neg] using (tendsto_inv_atTop_zero.comp
          (tendsto_id.atTop_add (tendsto_const_nhds (x := (-2 : ℝ))))).mul tendsto_const_nhds
    have hconst : Tendsto (fun R : ℝ => I * ∫ t : ℝ, (y : ℂ) ^ (((-R : ℝ) : ℂ) + (t : ℂ) * I) *
        perronKernel (((-R : ℝ) : ℂ) + (t : ℂ) * I)) atTop
        (𝓝 (I * (∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) *
          perronKernel ((c : ℂ) + (t : ℂ) * I)) -
          2 * Real.pi * I * ((((1 - y⁻¹) ^ 2 / 2 : ℝ) : ℂ)))) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop (3 : ℝ)] with R hR
        linear_combination perron_integral_shift_left hy hc hR)
    have hint : (∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) *
        perronKernel ((c : ℂ) + (t : ℂ) * I)) = 2 * Real.pi * ((((1 - y⁻¹) ^ 2 / 2 : ℝ) : ℂ)) :=
      mul_left_cancel₀ I_ne_zero (by linear_combination tendsto_nhds_unique hconst hzero)
    rw [hint]; field_simp [mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)]
  · rw [if_neg hy1]; push Not at hy1; set K := (min (c ^ 2) 1 * c)⁻¹
    have hzero : Tendsto (fun R : ℝ => ∫ t : ℝ, (y : ℂ) ^ ((R : ℂ) + (t : ℂ) * I) *
        perronKernel ((R : ℂ) + (t : ℂ) * I)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (g := fun R => y ^ R * K * J)
        (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
      · filter_upwards [eventually_ge_atTop c] with R hR
        exact norm_perron_line_le hy (norm_perronKernel_le_of_ge_pos hc hR)
      · have hyR : Tendsto (fun R : ℝ => y ^ R) atTop (𝓝 0) := by
          simp_rw [Real.rpow_def_of_pos hy]
          exact Real.tendsto_exp_atBot.comp
            (tendsto_id.const_mul_atTop_of_neg (Real.log_neg hy hy1))
        simpa [mul_assoc] using hyR.mul (tendsto_const_nhds (x := K * J))
    have hconst := tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop c] with R hR; exact perron_integral_shift_right hy hc hR)
    rw [tendsto_nhds_unique hconst hzero, mul_zero]

theorem psi2_eq_perron_integral {x c : ℝ} (hx : 1 ≤ x) (hc : 1 < c) :
    (psi2 x : ℂ) = (1 / (2 * Real.pi : ℂ)) *
      ∫ t : ℝ, (- deriv riemannZeta ((c : ℂ) + (t : ℂ) * I) /
        riemannZeta ((c : ℂ) + (t : ℂ) * I)) * (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 2) *
        perronKernel ((c : ℂ) + (t : ℂ) * I) := by
  have hx_pos : 0 < x := by linarith
  have hc_pos : 0 < c := by linarith
  let F (n : ℕ) (t : ℝ) : ℂ :=
    LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((c : ℂ) + (t : ℂ) * I) n *
      (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 2) * perronKernel ((c : ℂ) + (t : ℂ) * I)
  have hF_eq {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
      F n t = (ArithmeticFunction.vonMangoldt n : ℂ) * (x : ℂ) ^ (2 : ℕ) *
        (((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) *
          perronKernel ((c : ℂ) + (t : ℂ) * I)) := by
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    set s : ℂ := (c : ℂ) + (t : ℂ) * I
    dsimp only [F]; rw [LSeries.term_of_ne_zero hn0]
    have hcpow1 : (x : ℂ) ^ (s + 2) = (x : ℂ) ^ (2 : ℕ) * (x : ℂ) ^ s := by
      rw [cpow_add _ _ (ofReal_ne_zero.mpr hx_pos.ne'), cpow_ofNat, mul_comm]
    have hmul : (x : ℂ) ^ s = (((x / (n : ℝ) : ℝ) : ℂ) ^ s) * (n : ℂ) ^ s := by
      rw [← ofReal_natCast, ← Complex.mul_cpow_ofReal_nonneg (div_pos hx_pos hn_pos).le hn_pos.le,
        ← ofReal_mul, div_mul_cancel₀ _ hn_pos.ne']
    rw [hcpow1, show (((x / (n : ℝ) : ℝ) : ℂ) ^ s) = (x : ℂ) ^ s / (n : ℂ) ^ s by
      rw [hmul, mul_div_cancel_right₀ _ ((cpow_eq_zero_iff _ _).not.mpr
        (not_and.mpr fun h _ => Nat.cast_ne_zero.mpr hn0 h))]]; ring
  have hF_int (n : ℕ) : Integrable (F n) := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [F]
    · rw [show F n = _ from funext (hF_eq (Nat.one_le_iff_ne_zero.mpr hn0))]
      exact (integrable_cpow_mul_perronKernel (div_pos hx_pos (by positivity))
        (by linarith) (by linarith) (by linarith)).const_mul _
  have hF_sum : Summable (fun n : ℕ => ∫ t : ℝ, ‖F n t‖) := by
    set J := ∫ t : ℝ, ‖perronKernel ((c : ℂ) + (t : ℂ) * I)‖
    refine ((ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (c : ℂ))
      (by simpa using hc)).norm.mul_right (x ^ (c + 2) * J)).congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [F]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hnorm (t : ℝ) : ‖F n t‖ =
          (‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (c : ℂ) n‖ *
            x ^ (c + 2)) * ‖perronKernel ((c : ℂ) + (t : ℂ) * I)‖ := by
        dsimp only [F]
        rw [norm_mul, norm_mul, LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0,
          norm_div, norm_div, ← ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
        simp
      simp_rw [hnorm]; rw [integral_const_mul, mul_assoc]
  have htsum (t : ℝ) :
      (- deriv riemannZeta ((c : ℂ) + (t : ℂ) * I) / riemannZeta ((c : ℂ) + (t : ℂ) * I)) *
        (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 2) * perronKernel ((c : ℂ) + (t : ℂ) * I) =
        ∑' n : ℕ, F n t := by
    rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by simpa using hc),
      LSeries, ← tsum_mul_right, ← tsum_mul_right]
  simp_rw [htsum]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum, ← tsum_mul_left]
  have heval (n : ℕ) : (1 / (2 * Real.pi : ℂ)) * (∫ t : ℝ, F n t) =
      if n ∈ Finset.Ioc 0 ⌊x⌋₊ then
        ((ArithmeticFunction.vonMangoldt n * (x - (n : ℝ)) ^ 2 / 2 : ℝ) : ℂ) else 0 := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [F]
    · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      simp_rw [hF_eq hn]
      rw [integral_const_mul, mul_left_comm, perron_integral_eq (div_pos hx_pos hn_pos) hc_pos]
      have hiff : 1 ≤ x / (n : ℝ) ↔ n ∈ Finset.Ioc 0 ⌊x⌋₊ := by
        rw [one_le_div hn_pos, Finset.mem_Ioc, Nat.le_floor_iff hx_pos.le]
        exact ⟨fun h => ⟨hn, h⟩, fun h => h.2⟩
      by_cases hmem : n ∈ Finset.Ioc 0 ⌊x⌋₊
      · rw [if_pos (hiff.mpr hmem), if_pos hmem, mul_assoc, inv_div]
        push_cast; field_simp [ofReal_ne_zero.mpr hx_pos.ne']
      · rw [if_neg (mt hiff.mp hmem), if_neg hmem, mul_zero]
  simp_rw [heval]
  rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊x⌋₊) (fun n hn => if_neg hn), psi2, ofReal_sum]
  exact Finset.sum_congr rfl fun n hn => by rw [if_pos hn]

end SingmastersConjecture.Prerequisites

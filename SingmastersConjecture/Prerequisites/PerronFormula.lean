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

This module establishes:
1. The exact boundary integral of `(z - a)⁻¹` around any rectangle enclosing a real pole `a`
   (`integral_boundary_rect_inv_sub`), proved elementarily via `Real.arctan_inv_of_pos`.
2. The 2-fold Perron kernel `perronKernel s = (s * (s + 1) * (s + 2))⁻¹` and its exact vertical
   line integral (`perron_integral_eq`):
   `(1 / (2 * π)) * ∫ t : ℝ, y^(c + t*I) * perronKernel (c + t*I)` equals `(1 - y⁻¹)^2 / 2`
   for `y ≥ 1` and `0` for `0 < y < 1` (for any `c > 0`).
3. The 2-fold integrated Chebyshev sum
   `psi2 x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n * (x - n)^2 / 2`
   and its representation as an absolutely convergent vertical line integral
   (`psi2_eq_perron_integral`) involving `- deriv riemannZeta s / riemannZeta s`.
-/

@[expose] public section

open Complex Filter MeasureTheory Set Topology

namespace SingmastersConjecture.Prerequisites

/-! ## Section 1: Definitions and Kernel Bounds -/

/-- The 2-fold integrated Chebyshev sum `ψ₂(x) = ∑_{1 ≤ n ≤ x} Λ(n) (x - n)^2 / 2`. -/
noncomputable def psi2 (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (x - (n : ℝ)) ^ 2 / 2

/-- The degree-3 Perron kernel `1 / (s (s + 1) (s + 2))`. -/
noncomputable def perronKernel (s : ℂ) : ℂ :=
  (s * (s + 1) * (s + 2))⁻¹

lemma perronKernel_partial_fractions {s : ℂ} (h0 : s ≠ 0) (h1 : s + 1 ≠ 0) (h2 : s + 2 ≠ 0) :
    perronKernel s = (1 / 2 : ℂ) * s⁻¹ - (s + 1)⁻¹ + (1 / 2 : ℂ) * (s + 2)⁻¹ := by
  unfold perronKernel
  field_simp [h0, h1, h2]
  ring

lemma norm_perronKernel_le_inv_cube {σ t : ℝ} (ht : t ≠ 0) :
    ‖perronKernel ((σ : ℂ) + (t : ℂ) * I)‖ ≤ |t|⁻¹ ^ 3 := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have ht_pos : 0 < |t| := abs_pos.mpr ht
  have h0 : |t| ≤ ‖s‖ := by
    calc |t| = |s.im| := by simp [s]
      _ ≤ ‖s‖ := abs_im_le_norm s
  have h1 : |t| ≤ ‖s + 1‖ := by
    calc |t| = |(s + 1).im| := by simp [s]
      _ ≤ ‖s + 1‖ := abs_im_le_norm (s + 1)
  have h2 : |t| ≤ ‖s + 2‖ := by
    calc |t| = |(s + 2).im| := by simp [s]
      _ ≤ ‖s + 2‖ := abs_im_le_norm (s + 2)
  have hprod : |t| ^ 3 ≤ ‖s * (s + 1) * (s + 2)‖ := by
    rw [norm_mul, norm_mul]
    have h01 : |t| * |t| ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul h0 h1 ht_pos.le (norm_nonneg _)
    have h012 : |t| * |t| * |t| ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ :=
      mul_le_mul h01 h2 ht_pos.le (by positivity)
    calc |t| ^ 3 = |t| * |t| * |t| := by ring
      _ ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ := h012
  rw [perronKernel, norm_inv, inv_pow]
  exact inv_anti₀ (pow_pos ht_pos 3) hprod

private lemma sq_norm_add_mul_I (u t : ℝ) : ‖(u : ℂ) + (t : ℂ) * I‖ ^ 2 = u ^ 2 + t ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, sq]

lemma norm_perronKernel_le_const_inv_sq {σ : ℝ} (h0 : σ ≠ 0) (h1 : σ + 1 ≠ 0) (h2 : σ + 2 ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ‖perronKernel ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + t ^ 2)⁻¹ := by
  set d : ℝ := min |σ| (min |σ + 1| |σ + 2|)
  have hd_pos : 0 < d := lt_min (abs_pos.mpr h0) (lt_min (abs_pos.mpr h1) (abs_pos.mpr h2))
  set m : ℝ := min (d ^ 2) 1
  have hm_pos : 0 < m := lt_min (pow_pos hd_pos 2) zero_lt_one
  refine ⟨(m * d)⁻¹, by positivity, fun t => ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hd0 : d ≤ |σ| := min_le_left _ _
  have hd1 : d ≤ |σ + 1| := (min_le_right _ _).trans (min_le_left _ _)
  have hd2 : d ≤ |σ + 2| := (min_le_right _ _).trans (min_le_right _ _)
  have hsq0 : m * (1 + t ^ 2) ≤ ‖s‖ ^ 2 := by
    rw [sq_norm_add_mul_I]
    have hdsq : d ^ 2 ≤ σ ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ hd_pos.le hd0 2
    have hm1 : m ≤ d ^ 2 := min_le_left _ _
    have hm2 : m ≤ 1 := min_le_right _ _
    nlinarith [sq_nonneg t]
  have hsq1 : m * (1 + t ^ 2) ≤ ‖s + 1‖ ^ 2 := by
    have heq : s + 1 = ((σ + 1 : ℝ) : ℂ) + (t : ℂ) * I := by
      dsimp only [s]; push_cast; ring
    rw [heq, sq_norm_add_mul_I]
    have hdsq : d ^ 2 ≤ (σ + 1) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ hd_pos.le hd1 2
    have hm1 : m ≤ d ^ 2 := min_le_left _ _
    have hm2 : m ≤ 1 := min_le_right _ _
    nlinarith [sq_nonneg t]
  have hprod01 : m * (1 + t ^ 2) ≤ ‖s‖ * ‖s + 1‖ := by
    have hsq : (m * (1 + t ^ 2)) ^ 2 ≤ (‖s‖ * ‖s + 1‖) ^ 2 := by
      calc (m * (1 + t ^ 2)) ^ 2 = (m * (1 + t ^ 2)) * (m * (1 + t ^ 2)) := sq _
        _ ≤ ‖s‖ ^ 2 * ‖s + 1‖ ^ 2 := mul_le_mul hsq0 hsq1 (by positivity) (by positivity)
        _ = (‖s‖ * ‖s + 1‖) ^ 2 := (mul_pow _ _ 2).symm
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have h2_ge : d ≤ ‖s + 2‖ := by
    have heq : s + 2 = ((σ + 2 : ℝ) : ℂ) + (t : ℂ) * I := by
      dsimp only [s]; push_cast; ring
    rw [heq]
    calc d ≤ |σ + 2| := hd2
      _ = |(((σ + 2 : ℝ) : ℂ) + (t : ℂ) * I).re| := by simp
      _ ≤ ‖((σ + 2 : ℝ) : ℂ) + (t : ℂ) * I‖ := abs_re_le_norm _
  have hden : m * d * (1 + t ^ 2) ≤ ‖s * (s + 1) * (s + 2)‖ := by
    rw [norm_mul, norm_mul]
    have hmul := mul_le_mul hprod01 h2_ge hd_pos.le (by positivity)
    linarith
  rw [perronKernel, norm_inv, ← mul_inv]
  exact inv_anti₀ (by positivity) hden

/-- Uniform bound on `‖perronKernel (σ + t * I)‖` for all `σ ≥ c > 0`. -/
lemma norm_perronKernel_le_of_ge_pos {c σ : ℝ} (hc : 0 < c) (hσ : c ≤ σ) (t : ℝ) :
    ‖perronKernel ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      (min (c ^ 2) 1 * c)⁻¹ * (1 + t ^ 2)⁻¹ := by
  set m : ℝ := min (c ^ 2) 1
  have hm_pos : 0 < m := lt_min (pow_pos hc 2) zero_lt_one
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hsq0 : m * (1 + t ^ 2) ≤ ‖s‖ ^ 2 := by
    rw [sq_norm_add_mul_I]
    have hm1 : m ≤ c ^ 2 := min_le_left _ _
    have hm2 : m ≤ 1 := min_le_right _ _
    have hcsq : c ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ hc.le hσ 2
    nlinarith [sq_nonneg t]
  have hsq1 : m * (1 + t ^ 2) ≤ ‖s + 1‖ ^ 2 := by
    have heq : s + 1 = ((σ + 1 : ℝ) : ℂ) + (t : ℂ) * I := by
      dsimp only [s]; push_cast; ring
    rw [heq, sq_norm_add_mul_I]
    have hm1 : m ≤ c ^ 2 := min_le_left _ _
    have hm2 : m ≤ 1 := min_le_right _ _
    have hcsq : c ^ 2 ≤ (σ + 1) ^ 2 := pow_le_pow_left₀ hc.le (by linarith) 2
    nlinarith [sq_nonneg t]
  have hprod01 : m * (1 + t ^ 2) ≤ ‖s‖ * ‖s + 1‖ := by
    have hsq : (m * (1 + t ^ 2)) ^ 2 ≤ (‖s‖ * ‖s + 1‖) ^ 2 := by
      calc (m * (1 + t ^ 2)) ^ 2 = (m * (1 + t ^ 2)) * (m * (1 + t ^ 2)) := sq _
        _ ≤ ‖s‖ ^ 2 * ‖s + 1‖ ^ 2 := mul_le_mul hsq0 hsq1 (by positivity) (by positivity)
        _ = (‖s‖ * ‖s + 1‖) ^ 2 := (mul_pow _ _ 2).symm
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have h2_ge : c ≤ ‖s + 2‖ := by
    have heq : s + 2 = ((σ + 2 : ℝ) : ℂ) + (t : ℂ) * I := by
      dsimp only [s]; push_cast; ring
    rw [heq]
    calc c ≤ |σ + 2| := by rw [abs_of_pos (by linarith)]; linarith
      _ = |(((σ + 2 : ℝ) : ℂ) + (t : ℂ) * I).re| := by simp
      _ ≤ ‖((σ + 2 : ℝ) : ℂ) + (t : ℂ) * I‖ := abs_re_le_norm _
  have hden : m * c * (1 + t ^ 2) ≤ ‖s * (s + 1) * (s + 2)‖ := by
    rw [norm_mul, norm_mul]
    have hmul := mul_le_mul hprod01 h2_ge hc.le (by positivity)
    linarith
  rw [perronKernel, norm_inv, ← mul_inv]
  exact inv_anti₀ (by positivity) hden

/-- Uniform bound on `‖perronKernel (-R + t * I)‖` for `R ≥ 3`. -/
lemma norm_perronKernel_le_of_le_neg_three {R : ℝ} (hR : 3 ≤ R) (t : ℝ) :
    ‖perronKernel (((-R : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ (R - 2)⁻¹ * (1 + t ^ 2)⁻¹ := by
  set s : ℂ := ((-R : ℝ) : ℂ) + (t : ℂ) * I
  have hR2 : 0 < R - 2 := by linarith
  have h0_ge : R - 2 ≤ ‖s‖ := by
    calc R - 2 ≤ |-R| := by rw [abs_neg, abs_of_pos (by linarith)]; linarith
      _ = |s.re| := by simp [s]
      _ ≤ ‖s‖ := abs_re_le_norm s
  have hsq1 : 1 + t ^ 2 ≤ ‖s + 1‖ ^ 2 := by
    have heq : s + 1 = (((-R + 1 : ℝ) : ℂ) + (t : ℂ) * I) := by
      dsimp only [s]; push_cast; ring
    rw [heq, sq_norm_add_mul_I]
    nlinarith
  have hsq2 : 1 + t ^ 2 ≤ ‖s + 2‖ ^ 2 := by
    have heq : s + 2 = (((-R + 2 : ℝ) : ℂ) + (t : ℂ) * I) := by
      dsimp only [s]; push_cast; ring
    rw [heq, sq_norm_add_mul_I]
    nlinarith
  have hprod12 : 1 + t ^ 2 ≤ ‖s + 1‖ * ‖s + 2‖ := by
    have hsq : (1 + t ^ 2) ^ 2 ≤ (‖s + 1‖ * ‖s + 2‖) ^ 2 := by
      rw [mul_pow, sq]
      exact mul_le_mul hsq1 hsq2 (by positivity) (by positivity)
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hden : (R - 2) * (1 + t ^ 2) ≤ ‖s * (s + 1) * (s + 2)‖ := by
    rw [norm_mul, norm_mul, mul_assoc]
    exact mul_le_mul h0_ge hprod12 (by positivity) (norm_nonneg _)
  rw [perronKernel, norm_inv, ← mul_inv]
  exact inv_anti₀ (by positivity) hden

lemma integrable_perronKernel {σ : ℝ} (h0 : σ ≠ 0) (h1 : σ + 1 ≠ 0) (h2 : σ + 2 ≠ 0) :
    Integrable (fun t : ℝ => perronKernel ((σ : ℂ) + (t : ℂ) * I)) := by
  obtain ⟨C, _, hC⟩ := norm_perronKernel_le_const_inv_sq h0 h1 h2
  have hcont : Continuous (fun t : ℝ => perronKernel ((σ : ℂ) + (t : ℂ) * I)) := by
    unfold perronKernel
    refine Continuous.inv₀ (by fun_prop) fun t => ?_
    have hne : ∀ a : ℝ, a ≠ 0 → ((a : ℂ) + (t : ℂ) * I) ≠ 0 := by
      intro a ha h
      have := congr_arg Complex.re h
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero, add_zero, zero_re] at this
      exact ha this
    refine mul_ne_zero (mul_ne_zero (hne σ h0) ?_) ?_
    · convert hne (σ + 1) h1 using 1; push_cast; ring
    · convert hne (σ + 2) h2 using 1; push_cast; ring
  exact (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall hC)

lemma integrable_cpow_mul_perronKernel {y σ : ℝ} (hy : 0 < y)
    (h0 : σ ≠ 0) (h1 : σ + 1 ≠ 0) (h2 : σ + 2 ≠ 0) :
    Integrable (fun t : ℝ =>
      (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) * perronKernel ((σ : ℂ) + (t : ℂ) * I)) := by
  obtain ⟨C, _, hC⟩ := norm_perronKernel_le_const_inv_sq h0 h1 h2
  have hcont_pow : Continuous (fun t : ℝ => (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) := by
    have hne : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
    have heq : (fun t : ℝ => (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ => Complex.exp (Complex.log (y : ℂ) * ((σ : ℂ) + (t : ℂ) * I)) := by
      ext t; exact Complex.cpow_def_of_ne_zero hne _
    rw [heq]
    fun_prop
  have hcont_ker : Continuous (fun t : ℝ => perronKernel ((σ : ℂ) + (t : ℂ) * I)) := by
    unfold perronKernel
    refine Continuous.inv₀ (by fun_prop) fun t => ?_
    have hne : ∀ a : ℝ, a ≠ 0 → ((a : ℂ) + (t : ℂ) * I) ≠ 0 := by
      intro a ha h
      have := congr_arg Complex.re h
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero, add_zero, zero_re] at this
      exact ha this
    refine mul_ne_zero (mul_ne_zero (hne σ h0) ?_) ?_
    · convert hne (σ + 1) h1 using 1; push_cast; ring
    · convert hne (σ + 2) h2 using 1; push_cast; ring
  refine (integrable_inv_one_add_sq.const_mul (y ^ σ * C)).mono'
    (hcont_pow.mul hcont_ker).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
  have hre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
  rw [hre, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC t) (Real.rpow_pos_of_pos hy σ).le

/-! ## Section 2: Rectangle Boundary Integral of `(z - a)⁻¹` -/

private lemma integral_odd_div_sq_add_sq (u T : ℝ) :
    ∫ y : ℝ in (-T)..T, y / (u ^ 2 + y ^ 2) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -T) (b := T)
    (fun y : ℝ => y / (u ^ 2 + y ^ 2))
  simp only [neg_neg, neg_sq, neg_div, intervalIntegral.integral_neg] at h
  linarith

private lemma complex_inv_add_mul_I (u v : ℝ) (h : u ^ 2 + v ^ 2 ≠ 0) :
    ((u : ℂ) + (v : ℂ) * I)⁻¹ =
      ((u / (u ^ 2 + v ^ 2) : ℝ) : ℂ) + ((-v / (u ^ 2 + v ^ 2) : ℝ) : ℂ) * I := by
  have hne : (u : ℂ) + (v : ℂ) * I ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    have him := congr_arg Complex.im h0
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_zero, add_zero, zero_re, add_im, mul_im, zero_im, zero_add] at hre him
    apply h
    rw [hre, him]
    norm_num
  have hden : (u : ℂ) ^ 2 + (v : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h
  apply inv_eq_of_mul_eq_one_right
  push_cast
  field_simp [hden]
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  linear_combination -(v : ℂ) ^ 2 * hI2

/-- Elementary rectangle residue formula for a simple pole at a real point `a`:
the counterclockwise boundary integral of `(z - a)⁻¹` around `[σ₁, σ₂] × [-T, T]`
with `σ₁ < a < σ₂` and `T > 0` equals `2 * π * I`. -/
theorem integral_boundary_rect_inv_sub (a : ℝ) {σ₁ σ₂ T : ℝ}
    (hσ₁ : σ₁ < a) (hσ₂ : a < σ₂) (hT : 0 < T) :
    (∫ x : ℝ in σ₁..σ₂, ((x : ℂ) + ((-T : ℝ) : ℂ) * I - (a : ℂ))⁻¹) -
    (∫ x : ℝ in σ₁..σ₂, ((x : ℂ) + (T : ℂ) * I - (a : ℂ))⁻¹) +
    I * (∫ y : ℝ in (-T)..T, ((σ₂ : ℂ) + (y : ℂ) * I - (a : ℂ))⁻¹) -
    I * (∫ y : ℝ in (-T)..T, ((σ₁ : ℂ) + (y : ℂ) * I - (a : ℂ))⁻¹) =
    2 * Real.pi * I := by
  set u₁ : ℝ := a - σ₁
  set u₂ : ℝ := σ₂ - a
  have hu₁ : 0 < u₁ := by linarith
  have hu₂ : 0 < u₂ := by linarith
  have hhoriz : (∫ x : ℝ in σ₁..σ₂, ((x : ℂ) + ((-T : ℝ) : ℂ) * I - (a : ℂ))⁻¹) -
      (∫ x : ℝ in σ₁..σ₂, ((x : ℂ) + (T : ℂ) * I - (a : ℂ))⁻¹) =
      2 * I * ((Real.arctan (u₂ / T) + Real.arctan (u₁ / T) : ℝ) : ℂ) := by
    have hint_bot : IntervalIntegrable
        (fun x : ℝ => ((x : ℂ) + ((-T : ℝ) : ℂ) * I - (a : ℂ))⁻¹) volume σ₁ σ₂ := by
      refine Continuous.intervalIntegrable ?_ _ _
      refine Continuous.inv₀ (by fun_prop) fun x h => ?_
      have := congr_arg Complex.im h
      simp at this
      linarith
    have hint_top : IntervalIntegrable
        (fun x : ℝ => ((x : ℂ) + (T : ℂ) * I - (a : ℂ))⁻¹) volume σ₁ σ₂ := by
      refine Continuous.intervalIntegrable ?_ _ _
      refine Continuous.inv₀ (by fun_prop) fun x h => ?_
      have := congr_arg Complex.im h
      simp at this
      linarith
    rw [← intervalIntegral.integral_sub hint_bot hint_top]
    have hdiff_eq : (fun x : ℝ => ((x : ℂ) + ((-T : ℝ) : ℂ) * I - (a : ℂ))⁻¹ -
        ((x : ℂ) + (T : ℂ) * I - (a : ℂ))⁻¹) =
        fun x : ℝ => (2 * I) * (((T / (T ^ 2 + (x - a) ^ 2) : ℝ) : ℂ)) := by
      ext x
      have hpos : (x - a) ^ 2 + T ^ 2 ≠ 0 := by positivity
      have h1 : (x : ℂ) + ((-T : ℝ) : ℂ) * I - (a : ℂ) =
          ((x - a : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * I := by push_cast; ring
      have h2 : (x : ℂ) + (T : ℂ) * I - (a : ℂ) =
          ((x - a : ℝ) : ℂ) + (T : ℂ) * I := by push_cast; ring
      rw [h1, h2, complex_inv_add_mul_I (x - a) (-T) (by simpa [neg_sq] using hpos),
        complex_inv_add_mul_I (x - a) T hpos]
      have hden : ((x - a) ^ 2 + (-T) ^ 2 : ℝ) = T ^ 2 + (x - a) ^ 2 := by ring
      have hden2 : ((x - a) ^ 2 + T ^ 2 : ℝ) = T ^ 2 + (x - a) ^ 2 := by ring
      rw [hden, hden2]
      push_cast
      ring
    rw [hdiff_eq, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    congr 1
    have hcomp := intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => T / (T ^ 2 + u ^ 2)) a (a := σ₁) (b := σ₂)
    rw [hcomp, integral_div_sq_add_sq]
    have hneg : (σ₁ - a) / T = -(u₁ / T) := by dsimp only [u₁]; ring
    rw [hneg, Real.arctan_neg]
    congr 1
    dsimp only [u₂]
    ring
  have hright : I * (∫ y : ℝ in (-T)..T, ((σ₂ : ℂ) + (y : ℂ) * I - (a : ℂ))⁻¹) =
      2 * I * ((Real.arctan (T / u₂) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    have heq : (fun y : ℝ => I * ((σ₂ : ℂ) + (y : ℂ) * I - (a : ℂ))⁻¹) =
        fun y : ℝ => ((y / (u₂ ^ 2 + y ^ 2) : ℝ) : ℂ) +
          I * (((u₂ / (u₂ ^ 2 + y ^ 2) : ℝ) : ℂ)) := by
      ext y
      have hpos : u₂ ^ 2 + y ^ 2 ≠ 0 := by positivity
      have hs : (σ₂ : ℂ) + (y : ℂ) * I - (a : ℂ) = (u₂ : ℂ) + (y : ℂ) * I := by
        dsimp only [u₂]; push_cast; ring
      rw [hs, complex_inv_add_mul_I u₂ y hpos]
      push_cast
      have hI2 : I * I = -1 := Complex.I_mul_I
      linear_combination -(y : ℂ) / ((u₂ : ℂ) ^ 2 + (y : ℂ) ^ 2) * hI2
    rw [heq]
    have hint1 : IntervalIntegrable (fun y : ℝ => ((y / (u₂ ^ 2 + y ^ 2) : ℝ) : ℂ))
        volume (-T) T := by
      refine Continuous.intervalIntegrable ?_ _ _
      refine Complex.continuous_ofReal.comp (continuous_id.div (by fun_prop) fun y => ?_)
      positivity
    have hint2 : IntervalIntegrable (fun y : ℝ => I * (((u₂ / (u₂ ^ 2 + y ^ 2) : ℝ) : ℂ)))
        volume (-T) T := by
      refine Continuous.intervalIntegrable ?_ _ _
      refine continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.div (by fun_prop) fun y => ?_))
      positivity
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_ofReal,
      integral_odd_div_sq_add_sq u₂ T, ofReal_zero, zero_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_div_sq_add_sq, neg_div, Real.arctan_neg]
    push_cast
    ring
  have hleft : -(I * (∫ y : ℝ in (-T)..T, ((σ₁ : ℂ) + (y : ℂ) * I - (a : ℂ))⁻¹)) =
      2 * I * ((Real.arctan (T / u₁) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    have heq : (fun y : ℝ => -(I * ((σ₁ : ℂ) + (y : ℂ) * I - (a : ℂ))⁻¹)) =
        fun y : ℝ => ((-y / (u₁ ^ 2 + y ^ 2) : ℝ) : ℂ) +
          I * (((u₁ / (u₁ ^ 2 + y ^ 2) : ℝ) : ℂ)) := by
      ext y
      have hpos : (-u₁) ^ 2 + y ^ 2 ≠ 0 := by nlinarith
      have hs : (σ₁ : ℂ) + (y : ℂ) * I - (a : ℂ) = ((-u₁ : ℝ) : ℂ) + (y : ℂ) * I := by
        dsimp only [u₁]; push_cast; ring
      rw [hs, complex_inv_add_mul_I (-u₁) y hpos]
      have hsq : (-u₁) ^ 2 + y ^ 2 = u₁ ^ 2 + y ^ 2 := by ring
      rw [hsq]
      push_cast
      have hI2 : I * I = -1 := Complex.I_mul_I
      linear_combination (y : ℂ) / ((u₁ : ℂ) ^ 2 + (y : ℂ) ^ 2) * hI2
    rw [heq]
    have hint1 : IntervalIntegrable (fun y : ℝ => ((-y / (u₁ ^ 2 + y ^ 2) : ℝ) : ℂ))
        volume (-T) T := by
      refine Continuous.intervalIntegrable ?_ _ _
      refine Complex.continuous_ofReal.comp (continuous_id.neg.div (by fun_prop) fun y => ?_)
      positivity
    have hint2 : IntervalIntegrable (fun y : ℝ => I * (((u₁ / (u₁ ^ 2 + y ^ 2) : ℝ) : ℂ)))
        volume (-T) T := by
      refine Continuous.intervalIntegrable ?_ _ _
      refine continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.div (by fun_prop) fun y => ?_))
      positivity
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_ofReal]
    have hodd : ∫ y : ℝ in (-T)..T, -y / (u₁ ^ 2 + y ^ 2) = 0 := by
      simp_rw [neg_div]
      rw [intervalIntegral.integral_neg, integral_odd_div_sq_add_sq u₁ T, neg_zero]
    rw [hodd, ofReal_zero, zero_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, integral_div_sq_add_sq, neg_div, Real.arctan_neg]
    push_cast
    ring
  have harc₁ : Real.arctan (u₁ / T) + Real.arctan (T / u₁) = Real.pi / 2 := by
    have h := Real.arctan_inv_of_pos (div_pos hu₁ hT)
    rw [inv_div] at h
    linarith
  have harc₂ : Real.arctan (u₂ / T) + Real.arctan (T / u₂) = Real.pi / 2 := by
    have h := Real.arctan_inv_of_pos (div_pos hu₂ hT)
    rw [inv_div] at h
    linarith
  have hsum_eq :
      (∫ x : ℝ in σ₁..σ₂, ((x : ℂ) + ((-T : ℝ) : ℂ) * I - (a : ℂ))⁻¹) -
      (∫ x : ℝ in σ₁..σ₂, ((x : ℂ) + (T : ℂ) * I - (a : ℂ))⁻¹) +
      I * (∫ y : ℝ in (-T)..T, ((σ₂ : ℂ) + (y : ℂ) * I - (a : ℂ))⁻¹) -
      I * (∫ y : ℝ in (-T)..T, ((σ₁ : ℂ) + (y : ℂ) * I - (a : ℂ))⁻¹) =
      2 * I * (((Real.arctan (u₂ / T) + Real.arctan (T / u₂) +
        (Real.arctan (u₁ / T) + Real.arctan (T / u₁)) : ℝ) : ℂ)) := by
    rw [sub_eq_add_neg _ (I * _), add_assoc, hhoriz, hright, hleft]
    push_cast
    ring
  rw [hsum_eq, harc₁, harc₂]
  push_cast
  ring

/-! ## Section 3: Exact 2-Fold Perron Kernel Integral -/

private lemma tendsto_horizontal_perron {y σ₁ σ₂ : ℝ} (hy : 0 < y) (hσ : σ₁ ≤ σ₂) (s_sign : ℝ)
    (hs : s_sign = 1 ∨ s_sign = -1) :
    Tendsto (fun T : ℝ => ∫ x : ℝ in σ₁..σ₂,
      (y : ℂ) ^ ((x : ℂ) + ((s_sign * T : ℝ) : ℂ) * I) *
        perronKernel ((x : ℂ) + ((s_sign * T : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  set M : ℝ := max (y ^ σ₁) (y ^ σ₂)
  have hM_nn : 0 ≤ M := le_trans (Real.rpow_pos_of_pos hy σ₁).le (le_max_left _ _)
  have hbound : ∀ᶠ T : ℝ in atTop,
      ‖∫ x : ℝ in σ₁..σ₂,
        (y : ℂ) ^ ((x : ℂ) + ((s_sign * T : ℝ) : ℂ) * I) *
          perronKernel ((x : ℂ) + ((s_sign * T : ℝ) : ℂ) * I)‖ ≤
      M * (σ₂ - σ₁) * T⁻¹ ^ 3 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hT_pos : 0 < T := by linarith
    have hsT_abs : |s_sign * T| = T := by
      rcases hs with rfl | rfl <;> simp [abs_of_pos hT_pos]
    have hsT_ne : s_sign * T ≠ 0 := by
      intro h; rw [h, abs_zero] at hsT_abs; linarith
    have hint : ∀ x ∈ Set.Ioc σ₁ σ₂,
        ‖(y : ℂ) ^ ((x : ℂ) + ((s_sign * T : ℝ) : ℂ) * I) *
          perronKernel ((x : ℂ) + ((s_sign * T : ℝ) : ℂ) * I)‖ ≤ M * T⁻¹ ^ 3 := by
      intro x hx
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
      have hre : ((x : ℂ) + ((s_sign * T : ℝ) : ℂ) * I).re = x := by simp
      rw [hre]
      have hyx : y ^ x ≤ M := by
        rcases le_or_gt 1 y with hy1 | hy1
        · exact (Real.rpow_le_rpow_of_exponent_le hy1 hx.2).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_exponent_ge hy hy1.le hx.1.le).trans (le_max_left _ _)
      have hker := norm_perronKernel_le_inv_cube (σ := x) hsT_ne
      rw [hsT_abs] at hker
      exact mul_le_mul hyx hker (norm_nonneg _) hM_nn
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := σ₁) (b := σ₂)
      (C := M * T⁻¹ ^ 3) (fun x hx => by
        rw [uIoc_of_le hσ] at hx
        exact hint x hx)
    rw [abs_of_nonneg (sub_nonneg.mpr hσ)] at hle
    linarith
  have hlim : Tendsto (fun T : ℝ => M * (σ₂ - σ₁) * T⁻¹ ^ 3) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => T⁻¹ ^ 3) atTop (𝓝 ((0 : ℝ) ^ 3)) :=
      tendsto_inv_atTop_zero.pow 3
    simpa using (tendsto_const_nhds (x := M * (σ₂ - σ₁))).mul h1
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hlim

/-- Vertical shift invariance for `y > 0` and `0 < c ≤ R`: since `perronKernel` has no poles in
`Re s > 0`, the vertical line integral along `Re s = c` equals that along `Re s = R`. -/
private lemma perron_integral_shift_right {y c R : ℝ} (hy : 0 < y) (hc : 0 < c) (hR : c ≤ R) :
    (∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) * perronKernel ((c : ℂ) + (t : ℂ) * I)) =
    ∫ t : ℝ, (y : ℂ) ^ ((R : ℂ) + (t : ℂ) * I) * perronKernel ((R : ℂ) + (t : ℂ) * I) := by
  let f : ℂ → ℂ := fun z => (y : ℂ) ^ z * perronKernel z
  have hrect : ∀ T : ℝ, 0 < T →
      (∫ x : ℝ in c..R, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in c..R, f ((x : ℂ) + (T : ℂ) * I)) +
      I * (∫ t : ℝ in (-T)..T, f ((R : ℂ) + (t : ℂ) * I)) -
      I * (∫ t : ℝ in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)) = 0 := by
    intro T hT
    have hdiff : DifferentiableOn ℂ f
        (uIcc ((c : ℂ) + ((-T : ℝ) : ℂ) * I).re ((R : ℂ) + (T : ℂ) * I).re ×ℂ
         uIcc ((c : ℂ) + ((-T : ℝ) : ℂ) * I).im ((R : ℂ) + (T : ℂ) * I).im) := by
      intro z hz
      have hre_pos : 0 < z.re := by
        have h1 := hz.1
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_zero, add_zero, uIcc_of_le hR, Set.mem_preimage, Set.mem_Icc] at h1
        linarith
      have hne0 : z ≠ 0 := fun h => by rw [h, zero_re] at hre_pos; linarith
      have hne1 : z + 1 ≠ 0 := fun h => by
        have := congr_arg Complex.re h; simp at this; linarith
      have hne2 : z + 2 ≠ 0 := fun h => by
        have := congr_arg Complex.re h; simp at this; linarith
      have hd1 : DifferentiableAt ℂ (fun w : ℂ => (y : ℂ) ^ w) z :=
        (differentiableAt_const _).cpow differentiableAt_id (Or.inl (by simpa using hy))
      have hd2 : DifferentiableAt ℂ perronKernel z := by
        unfold perronKernel
        refine DifferentiableAt.inv ?_ (mul_ne_zero (mul_ne_zero hne0 hne1) hne2)
        fun_prop
      exact (hd1.mul hd2).differentiableWithinAt
    have hcg := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ((c : ℂ) + ((-T : ℝ) : ℂ) * I) ((R : ℂ) + (T : ℂ) * I) hdiff
    simpa [smul_eq_mul] using hcg
  have hbot : Tendsto (fun T : ℝ => ∫ x : ℝ in c..R, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by
    simpa [f] using tendsto_horizontal_perron hy hR (-1) (Or.inr rfl)
  have htop : Tendsto (fun T : ℝ => ∫ x : ℝ in c..R, f ((x : ℂ) + (T : ℂ) * I))
      atTop (𝓝 0) := by
    simpa [f] using tendsto_horizontal_perron hy hR 1 (Or.inl rfl)
  have hright_lim : Tendsto (fun T : ℝ => ∫ t : ℝ in (-T)..T, f ((R : ℂ) + (t : ℂ) * I))
      atTop (𝓝 (∫ t : ℝ, f ((R : ℂ) + (t : ℂ) * I))) :=
    intervalIntegral_tendsto_integral
      (integrable_cpow_mul_perronKernel hy (by linarith) (by linarith) (by linarith))
      tendsto_neg_atTop_atBot tendsto_id
  have hleft_lim : Tendsto (fun T : ℝ => ∫ t : ℝ in (-T)..T, f ((c : ℂ) + (t : ℂ) * I))
      atTop (𝓝 (∫ t : ℝ, f ((c : ℂ) + (t : ℂ) * I))) :=
    intervalIntegral_tendsto_integral
      (integrable_cpow_mul_perronKernel hy (by linarith) (by linarith) (by linarith))
      tendsto_neg_atTop_atBot tendsto_id
  have hcomb : Tendsto (fun T : ℝ =>
      (∫ x : ℝ in c..R, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in c..R, f ((x : ℂ) + (T : ℂ) * I)) +
      I * (∫ t : ℝ in (-T)..T, f ((R : ℂ) + (t : ℂ) * I)) -
      I * (∫ t : ℝ in (-T)..T, f ((c : ℂ) + (t : ℂ) * I))) atTop
      (𝓝 (0 - 0 + I * (∫ t : ℝ, f ((R : ℂ) + (t : ℂ) * I)) -
        I * (∫ t : ℝ, f ((c : ℂ) + (t : ℂ) * I)))) :=
    ((hbot.sub htop).add (hright_lim.const_mul I)).sub (hleft_lim.const_mul I)
  have hzero : Tendsto (fun T : ℝ =>
      (∫ x : ℝ in c..R, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in c..R, f ((x : ℂ) + (T : ℂ) * I)) +
      I * (∫ t : ℝ in (-T)..T, f ((R : ℂ) + (t : ℂ) * I)) -
      I * (∫ t : ℝ in (-T)..T, f ((c : ℂ) + (t : ℂ) * I))) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact (hrect T hT).symm)
  have heq := tendsto_nhds_unique hcomb hzero
  simp only [sub_zero, zero_add, sub_eq_zero] at heq
  exact (mul_left_cancel₀ I_ne_zero heq).symm

/-- Vertical shift across the poles `0, -1, -2` from `Re s = c > 0` to `Re s = -R` (`R ≥ 3`). -/
private lemma perron_integral_shift_left {y c R : ℝ} (hy : 0 < y) (hc : 0 < c) (hR : 3 ≤ R) :
    I * (∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) * perronKernel ((c : ℂ) + (t : ℂ) * I)) -
    I * (∫ t : ℝ, (y : ℂ) ^ (((-R : ℝ) : ℂ) + (t : ℂ) * I) *
      perronKernel (((-R : ℝ) : ℂ) + (t : ℂ) * I)) =
    2 * Real.pi * I * ((((1 - y⁻¹) ^ 2 / 2 : ℝ) : ℂ)) := by
  let g : ℂ → ℂ := fun z => (y : ℂ) ^ z
  have hg_diff : Differentiable ℂ g := fun z =>
    (differentiableAt_const _).cpow differentiableAt_id (Or.inl (by simpa using hy))
  let H : ℂ → ℂ := fun z =>
    (1 / 2 : ℂ) * dslope g 0 z - dslope g (-1) z + (1 / 2 : ℂ) * dslope g (-2) z
  have hH_diff : Differentiable ℂ H := by
    have hd : ∀ a : ℂ, Differentiable ℂ (dslope g a) := fun a => by
      rw [← differentiableOn_univ]
      exact (Complex.differentiableOn_dslope univ_mem).mpr hg_diff.differentiableOn
    exact ((hd 0).const_mul _).sub (hd (-1)) |>.add ((hd (-2)).const_mul _)
  have hg0 : g 0 = 1 := by simp [g]
  have hg1 : g (-1) = ((y⁻¹ : ℝ) : ℂ) := by
    simp only [g, cpow_neg, cpow_one, ofReal_inv]
  have hg2 : g (-2) = ((y⁻¹ ^ 2 : ℝ) : ℂ) := by
    simp only [g, cpow_neg, cpow_ofNat, ofReal_pow, ofReal_inv, inv_pow]
  let f : ℂ → ℂ := fun z => (y : ℂ) ^ z * perronKernel z
  have hf_decomp : ∀ z : ℂ, z ≠ 0 → z + 1 ≠ 0 → z + 2 ≠ 0 →
      f z = (1 / 2 : ℂ) * (z - (0 : ℝ))⁻¹ - ((y⁻¹ : ℝ) : ℂ) * (z - ((-1 : ℝ) : ℂ))⁻¹ +
        (1 / 2 : ℂ) * ((y⁻¹ ^ 2 : ℝ) : ℂ) * (z - ((-2 : ℝ) : ℂ))⁻¹ + H z := by
    intro z h0 h1 h2
    have hd0 : dslope g 0 z = (z - 0)⁻¹ * (g z - 1) := by
      rw [dslope_of_ne g h0, slope_def_field, hg0, div_eq_inv_mul]
    have hne1 : z ≠ -1 := fun h => h1 (by rw [h]; ring)
    have hd1 : dslope g (-1) z = (z - (-1))⁻¹ * (g z - ((y⁻¹ : ℝ) : ℂ)) := by
      rw [dslope_of_ne g hne1, slope_def_field, hg1, div_eq_inv_mul]
    have hne2 : z ≠ -2 := fun h => h2 (by rw [h]; ring)
    have hd2 : dslope g (-2) z = (z - (-2))⁻¹ * (g z - ((y⁻¹ ^ 2 : ℝ) : ℂ)) := by
      rw [dslope_of_ne g hne2, slope_def_field, hg2, div_eq_inv_mul]
    dsimp only [f, H]
    rw [perronKernel_partial_fractions h0 h1 h2, hd0, hd1, hd2]
    have hs0 : z - ((0 : ℝ) : ℂ) = z := by simp
    have hs1 : z - ((-1 : ℝ) : ℂ) = z + 1 := by simp [sub_eq_add_neg]
    have hs2 : z - ((-2 : ℝ) : ℂ) = z + 2 := by simp [sub_eq_add_neg]
    have hs1' : z - (-1 : ℂ) = z + 1 := by ring
    have hs2' : z - (-2 : ℂ) = z + 2 := by ring
    rw [hs0, hs1, hs2, hs1', hs2', sub_zero]
    dsimp only [g]
    ring
  have hrect : ∀ T : ℝ, 0 < T →
      (∫ x : ℝ in (-R)..c, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in (-R)..c, f ((x : ℂ) + (T : ℂ) * I)) +
      I * (∫ t : ℝ in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)) -
      I * (∫ t : ℝ in (-T)..T, f (((-R : ℝ) : ℂ) + (t : ℂ) * I)) =
      2 * Real.pi * I * ((((1 - y⁻¹) ^ 2 / 2 : ℝ) : ℂ)) := by
    intro T hT
    let P0 : ℂ → ℂ := fun z => (z - ((0 : ℝ) : ℂ))⁻¹
    let P1 : ℂ → ℂ := fun z => (z - ((-1 : ℝ) : ℂ))⁻¹
    let P2 : ℂ → ℂ := fun z => (z - ((-2 : ℝ) : ℂ))⁻¹
    let F : ℂ → ℂ := fun z =>
      (1 / 2 : ℂ) * P0 z - ((y⁻¹ : ℝ) : ℂ) * P1 z +
        (1 / 2 : ℂ) * ((y⁻¹ ^ 2 : ℝ) : ℂ) * P2 z + H z
    have hbdry_ne : ∀ z : ℂ, (z.im = -T ∨ z.im = T ∨ z.re = c ∨ z.re = -R) →
        z ≠ 0 ∧ z + 1 ≠ 0 ∧ z + 2 ≠ 0 := by
      intro z hz
      rcases hz with him | him | hre | hre
      · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
          (have := congr_arg Complex.im h; simp [him] at this; linarith)
      · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
          (have := congr_arg Complex.im h; simp [him] at this; linarith)
      · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
          (have := congr_arg Complex.re h; simp [hre] at this; linarith)
      · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
          (have := congr_arg Complex.re h; simp [hre] at this; linarith)
    have hfeq_bot : ∀ x : ℝ, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I) = F ((x : ℂ) + ((-T : ℝ) : ℂ) * I) :=
      fun x => by
        obtain ⟨h0, h1, h2⟩ := hbdry_ne ((x : ℂ) + ((-T : ℝ) : ℂ) * I) (Or.inl (by simp))
        exact hf_decomp _ h0 h1 h2
    have hfeq_top : ∀ x : ℝ, f ((x : ℂ) + (T : ℂ) * I) = F ((x : ℂ) + (T : ℂ) * I) :=
      fun x => by
        obtain ⟨h0, h1, h2⟩ := hbdry_ne ((x : ℂ) + (T : ℂ) * I) (Or.inr (Or.inl (by simp)))
        exact hf_decomp _ h0 h1 h2
    have hfeq_right : ∀ t : ℝ, f ((c : ℂ) + (t : ℂ) * I) = F ((c : ℂ) + (t : ℂ) * I) :=
      fun t => by
        obtain ⟨h0, h1, h2⟩ := hbdry_ne ((c : ℂ) + (t : ℂ) * I)
          (Or.inr (Or.inr (Or.inl (by simp))))
        exact hf_decomp _ h0 h1 h2
    have hfeq_left : ∀ t : ℝ, f (((-R : ℝ) : ℂ) + (t : ℂ) * I) =
        F (((-R : ℝ) : ℂ) + (t : ℂ) * I) :=
      fun t => by
        obtain ⟨h0, h1, h2⟩ := hbdry_ne (((-R : ℝ) : ℂ) + (t : ℂ) * I)
          (Or.inr (Or.inr (Or.inr (by simp))))
        exact hf_decomp _ h0 h1 h2
    simp_rw [hfeq_bot, hfeq_top, hfeq_right, hfeq_left]
    -- Split each of the 4 integrals linearly using continuity on the boundary
    have hcont_P : ∀ (a : ℝ) (γ : ℝ → ℂ), Continuous γ →
        (∀ u, γ u ≠ (a : ℂ)) → Continuous (fun u => (γ u - (a : ℂ))⁻¹) :=
      fun a γ hγ hne => Continuous.inv₀ (hγ.sub continuous_const) fun u => sub_ne_zero.mpr (hne u)
    have hne_line : ∀ (a : ℝ) (γ : ℝ → ℂ), (∀ u, (γ u).im ≠ 0 ∨ (γ u).re ≠ a) →
        ∀ u, γ u ≠ (a : ℂ) := by
      intro a γ h u heq
      rcases h u with hi | hr
      · exact hi (by rw [heq, ofReal_im])
      · exact hr (by rw [heq, ofReal_re])
    have hint_lin : ∀ (γ : ℝ → ℂ) (α β : ℝ), Continuous γ →
        (∀ u, (γ u).im ≠ 0 ∨ ((γ u).re ≠ 0 ∧ (γ u).re ≠ -1 ∧ (γ u).re ≠ -2)) →
        (∫ u : ℝ in α..β, F (γ u)) =
          (1 / 2 : ℂ) * (∫ u : ℝ in α..β, P0 (γ u)) -
          ((y⁻¹ : ℝ) : ℂ) * (∫ u : ℝ in α..β, P1 (γ u)) +
          (1 / 2 : ℂ) * ((y⁻¹ ^ 2 : ℝ) : ℂ) * (∫ u : ℝ in α..β, P2 (γ u)) +
          (∫ u : ℝ in α..β, H (γ u)) := by
      intro γ α β hγ hne
      have hi0 : IntervalIntegrable (fun u => (1 / 2 : ℂ) * P0 (γ u)) volume α β :=
        (continuous_const.mul (hcont_P 0 γ hγ
          (hne_line 0 γ fun u => (hne u).imp_right fun h => h.1))).intervalIntegrable _ _
      have hi1 : IntervalIntegrable (fun u => ((y⁻¹ : ℝ) : ℂ) * P1 (γ u)) volume α β :=
        (continuous_const.mul (hcont_P (-1) γ hγ
          (hne_line (-1) γ fun u => (hne u).imp_right fun h => h.2.1))).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun u => (1 / 2 : ℂ) * ((y⁻¹ ^ 2 : ℝ) : ℂ) * P2 (γ u))
          volume α β :=
        (continuous_const.mul (hcont_P (-2) γ hγ
          (hne_line (-2) γ fun u => (hne u).imp_right fun h => h.2.2))).intervalIntegrable _ _
      have hiH : IntervalIntegrable (fun u => H (γ u)) volume α β :=
        (hH_diff.continuous.comp hγ).intervalIntegrable _ _
      dsimp only [F]
      rw [intervalIntegral.integral_add ((hi0.sub hi1).add hi2) hiH,
        intervalIntegral.integral_add (hi0.sub hi1) hi2,
        intervalIntegral.integral_sub hi0 hi1,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    rw [hint_lin (fun x => (x : ℂ) + ((-T : ℝ) : ℂ) * I) (-R) c (by fun_prop)
          (fun _ => Or.inl (by
            simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
              add_zero, zero_add]
            linarith)),
        hint_lin (fun x => (x : ℂ) + (T : ℂ) * I) (-R) c (by fun_prop)
          (fun _ => Or.inl (by
            simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
              add_zero, zero_add]
            linarith)),
        hint_lin (fun t => (c : ℂ) + (t : ℂ) * I) (-T) T (by fun_prop)
          (fun _ => Or.inr ⟨by
            simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
              sub_zero, add_zero]
            linarith, by
            simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
              sub_zero, add_zero]
            linarith, by
            simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
              sub_zero, add_zero]
            linarith⟩),
        hint_lin (fun t => ((-R : ℝ) : ℂ) + (t : ℂ) * I) (-T) T (by fun_prop)
          (fun _ => Or.inr ⟨by
            simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
              sub_zero, add_zero]
            linarith, by
            simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
              sub_zero, add_zero]
            linarith, by
            simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
              sub_zero, add_zero]
            linarith⟩)]
    have hH0 : (∫ x : ℝ in (-R)..c, H ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in (-R)..c, H ((x : ℂ) + (T : ℂ) * I)) +
        I * (∫ t : ℝ in (-T)..T, H ((c : ℂ) + (t : ℂ) * I)) -
        I * (∫ t : ℝ in (-T)..T, H (((-R : ℝ) : ℂ) + (t : ℂ) * I)) = 0 := by
      have hcg := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H
        (((-R : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * I) ((c : ℂ) + (T : ℂ) * I) hH_diff.differentiableOn
      simpa [smul_eq_mul] using hcg
    have hP0 := integral_boundary_rect_inv_sub (0 : ℝ) (σ₁ := -R) (σ₂ := c) (T := T)
      (by linarith) hc hT
    have hP1 := integral_boundary_rect_inv_sub (-1 : ℝ) (σ₁ := -R) (σ₂ := c) (T := T)
      (by linarith) (by linarith) hT
    have hP2 := integral_boundary_rect_inv_sub (-2 : ℝ) (σ₁ := -R) (σ₂ := c) (T := T)
      (by linarith) (by linarith) hT
    have hcomb :
        ((1 / 2 : ℂ) * (∫ u in (-R)..c, P0 ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) -
          ((y⁻¹ : ℝ) : ℂ) * (∫ u in (-R)..c, P1 ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) +
          (1 / 2 : ℂ) * ((y⁻¹ ^ 2 : ℝ) : ℂ) * (∫ u in (-R)..c, P2 ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) +
          (∫ u in (-R)..c, H ((u : ℂ) + ((-T : ℝ) : ℂ) * I))) -
        ((1 / 2 : ℂ) * (∫ u in (-R)..c, P0 ((u : ℂ) + (T : ℂ) * I)) -
          ((y⁻¹ : ℝ) : ℂ) * (∫ u in (-R)..c, P1 ((u : ℂ) + (T : ℂ) * I)) +
          (1 / 2 : ℂ) * ((y⁻¹ ^ 2 : ℝ) : ℂ) * (∫ u in (-R)..c, P2 ((u : ℂ) + (T : ℂ) * I)) +
          (∫ u in (-R)..c, H ((u : ℂ) + (T : ℂ) * I))) +
        I * ((1 / 2 : ℂ) * (∫ u in (-T)..T, P0 ((c : ℂ) + (u : ℂ) * I)) -
          ((y⁻¹ : ℝ) : ℂ) * (∫ u in (-T)..T, P1 ((c : ℂ) + (u : ℂ) * I)) +
          (1 / 2 : ℂ) * ((y⁻¹ ^ 2 : ℝ) : ℂ) * (∫ u in (-T)..T, P2 ((c : ℂ) + (u : ℂ) * I)) +
          (∫ u in (-T)..T, H ((c : ℂ) + (u : ℂ) * I))) -
        I * ((1 / 2 : ℂ) * (∫ u in (-T)..T, P0 (((-R : ℝ) : ℂ) + (u : ℂ) * I)) -
          ((y⁻¹ : ℝ) : ℂ) * (∫ u in (-T)..T, P1 (((-R : ℝ) : ℂ) + (u : ℂ) * I)) +
          (1 / 2 : ℂ) * ((y⁻¹ ^ 2 : ℝ) : ℂ) * (∫ u in (-T)..T, P2 (((-R : ℝ) : ℂ) + (u : ℂ) * I)) +
          (∫ u in (-T)..T, H (((-R : ℝ) : ℂ) + (u : ℂ) * I))) =
        (1 / 2 : ℂ) * ((∫ x in (-R)..c, P0 ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
          (∫ x in (-R)..c, P0 ((x : ℂ) + (T : ℂ) * I)) +
          I * (∫ t in (-T)..T, P0 ((c : ℂ) + (t : ℂ) * I)) -
          I * (∫ t in (-T)..T, P0 (((-R : ℝ) : ℂ) + (t : ℂ) * I))) -
        ((y⁻¹ : ℝ) : ℂ) * ((∫ x in (-R)..c, P1 ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
          (∫ x in (-R)..c, P1 ((x : ℂ) + (T : ℂ) * I)) +
          I * (∫ t in (-T)..T, P1 ((c : ℂ) + (t : ℂ) * I)) -
          I * (∫ t in (-T)..T, P1 (((-R : ℝ) : ℂ) + (t : ℂ) * I))) +
        (1 / 2 : ℂ) * ((y⁻¹ ^ 2 : ℝ) : ℂ) * ((∫ x in (-R)..c, P2 ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
          (∫ x in (-R)..c, P2 ((x : ℂ) + (T : ℂ) * I)) +
          I * (∫ t in (-T)..T, P2 ((c : ℂ) + (t : ℂ) * I)) -
          I * (∫ t in (-T)..T, P2 (((-R : ℝ) : ℂ) + (t : ℂ) * I))) +
        ((∫ x in (-R)..c, H ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
          (∫ x in (-R)..c, H ((x : ℂ) + (T : ℂ) * I)) +
          I * (∫ t in (-T)..T, H ((c : ℂ) + (t : ℂ) * I)) -
          I * (∫ t in (-T)..T, H (((-R : ℝ) : ℂ) + (t : ℂ) * I))) := by
      ring
    rw [hcomb]
    dsimp only [P0, P1, P2]
    rw [hP0, hP1, hP2, hH0]
    push_cast
    ring
  have hbot : Tendsto (fun T : ℝ => ∫ x : ℝ in (-R)..c, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by
    simpa [f] using tendsto_horizontal_perron hy (by linarith : -R ≤ c) (-1) (Or.inr rfl)
  have htop : Tendsto (fun T : ℝ => ∫ x : ℝ in (-R)..c, f ((x : ℂ) + (T : ℂ) * I))
      atTop (𝓝 0) := by
    simpa [f] using tendsto_horizontal_perron hy (by linarith : -R ≤ c) 1 (Or.inl rfl)
  have hright_lim : Tendsto (fun T : ℝ => ∫ t : ℝ in (-T)..T, f ((c : ℂ) + (t : ℂ) * I))
      atTop (𝓝 (∫ t : ℝ, f ((c : ℂ) + (t : ℂ) * I))) :=
    intervalIntegral_tendsto_integral
      (integrable_cpow_mul_perronKernel hy (by linarith) (by linarith) (by linarith))
      tendsto_neg_atTop_atBot tendsto_id
  have hleft_lim : Tendsto (fun T : ℝ => ∫ t : ℝ in (-T)..T, f (((-R : ℝ) : ℂ) + (t : ℂ) * I))
      atTop (𝓝 (∫ t : ℝ, f (((-R : ℝ) : ℂ) + (t : ℂ) * I))) :=
    intervalIntegral_tendsto_integral
      (integrable_cpow_mul_perronKernel hy (by linarith) (by linarith) (by linarith))
      tendsto_neg_atTop_atBot tendsto_id
  have hlim1 : Tendsto (fun T : ℝ =>
      (∫ x : ℝ in (-R)..c, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in (-R)..c, f ((x : ℂ) + (T : ℂ) * I)) +
      I * (∫ t : ℝ in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)) -
      I * (∫ t : ℝ in (-T)..T, f (((-R : ℝ) : ℂ) + (t : ℂ) * I))) atTop
      (𝓝 (0 - 0 + I * (∫ t : ℝ, f ((c : ℂ) + (t : ℂ) * I)) -
        I * (∫ t : ℝ, f (((-R : ℝ) : ℂ) + (t : ℂ) * I)))) :=
    ((hbot.sub htop).add (hright_lim.const_mul I)).sub (hleft_lim.const_mul I)
  have hlim2 : Tendsto (fun T : ℝ =>
      (∫ x : ℝ in (-R)..c, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in (-R)..c, f ((x : ℂ) + (T : ℂ) * I)) +
      I * (∫ t : ℝ in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)) -
      I * (∫ t : ℝ in (-T)..T, f (((-R : ℝ) : ℂ) + (t : ℂ) * I))) atTop
      (𝓝 (2 * Real.pi * I * ((((1 - y⁻¹) ^ 2 / 2 : ℝ) : ℂ)))) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact (hrect T hT).symm)
  have heq := tendsto_nhds_unique hlim1 hlim2
  simpa [f] using heq

/-- **2-Fold Integrated Perron Kernel Identity**: for any `y > 0` and `c > 0`,
`(1 / (2 * π)) * ∫ t : ℝ, y^(c + t*I) / ((c + t*I) (c + t*I + 1) (c + t*I + 2))`
equals `(1 - y⁻¹)^2 / 2` if `1 ≤ y`, and `0` if `0 < y < 1`. -/
theorem perron_integral_eq {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    (1 / (2 * Real.pi : ℂ)) *
      (∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) * perronKernel ((c : ℂ) + (t : ℂ) * I)) =
    if 1 ≤ y then (((1 - y⁻¹) ^ 2 / 2 : ℝ) : ℂ) else 0 := by
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  by_cases hy1 : 1 ≤ y
  · rw [if_pos hy1]
    have hshift : ∀ R : ℝ, 3 ≤ R →
        I * (∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) *
          perronKernel ((c : ℂ) + (t : ℂ) * I)) -
        2 * Real.pi * I * ((((1 - y⁻¹) ^ 2 / 2 : ℝ) : ℂ)) =
        I * (∫ t : ℝ, (y : ℂ) ^ (((-R : ℝ) : ℂ) + (t : ℂ) * I) *
          perronKernel (((-R : ℝ) : ℂ) + (t : ℂ) * I)) := by
      intro R hR
      linear_combination perron_integral_shift_left hy hc hR
    have hleft_zero : Tendsto (fun R : ℝ =>
        I * (∫ t : ℝ, (y : ℂ) ^ (((-R : ℝ) : ℂ) + (t : ℂ) * I) *
          perronKernel (((-R : ℝ) : ℂ) + (t : ℂ) * I))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      set J : ℝ := ∫ t : ℝ, (1 + t ^ 2)⁻¹
      have hbound : ∀ᶠ R : ℝ in atTop,
          ‖I * (∫ t : ℝ, (y : ℂ) ^ (((-R : ℝ) : ℂ) + (t : ℂ) * I) *
            perronKernel (((-R : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤ (R - 2)⁻¹ * J := by
        filter_upwards [eventually_ge_atTop (3 : ℝ)] with R hR
        rw [norm_mul, Complex.norm_I, one_mul]
        calc ‖∫ t : ℝ, (y : ℂ) ^ (((-R : ℝ) : ℂ) + (t : ℂ) * I) *
              perronKernel (((-R : ℝ) : ℂ) + (t : ℂ) * I)‖
            ≤ ∫ t : ℝ, ‖(y : ℂ) ^ (((-R : ℝ) : ℂ) + (t : ℂ) * I) *
              perronKernel (((-R : ℝ) : ℂ) + (t : ℂ) * I)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ t : ℝ, (R - 2)⁻¹ * (1 + t ^ 2)⁻¹ := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                (integrable_inv_one_add_sq.const_mul _) (Eventually.of_forall fun t => ?_)
              dsimp only
              rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
              have hre : (((-R : ℝ) : ℂ) + (t : ℂ) * I).re = -R := by simp
              rw [hre]
              have hyR : y ^ (-R) ≤ 1 := calc
                y ^ (-R) ≤ y ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
                _ = 1 := Real.rpow_zero y
              have hker := norm_perronKernel_le_of_le_neg_three hR t
              calc y ^ (-R) * ‖perronKernel (((-R : ℝ) : ℂ) + (t : ℂ) * I)‖
                  ≤ 1 * ((R - 2)⁻¹ * (1 + t ^ 2)⁻¹) :=
                    mul_le_mul hyR hker (norm_nonneg _) zero_le_one
                _ = (R - 2)⁻¹ * (1 + t ^ 2)⁻¹ := one_mul _
          _ = (R - 2)⁻¹ * J := integral_const_mul _ _
      have hlim : Tendsto (fun R : ℝ => (R - 2)⁻¹ * J) atTop (𝓝 0) := by
        have h1 : Tendsto (fun R : ℝ => (R - 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (-2 : ℝ))))
        simpa using h1.mul tendsto_const_nhds
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hlim
    have hconst : Tendsto (fun R : ℝ =>
        I * (∫ t : ℝ, (y : ℂ) ^ (((-R : ℝ) : ℂ) + (t : ℂ) * I) *
          perronKernel (((-R : ℝ) : ℂ) + (t : ℂ) * I))) atTop
        (𝓝 (I * (∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) *
          perronKernel ((c : ℂ) + (t : ℂ) * I)) -
          2 * Real.pi * I * ((((1 - y⁻¹) ^ 2 / 2 : ℝ) : ℂ)))) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop (3 : ℝ)] with R hR
        exact hshift R hR)
    have hdiff0 := tendsto_nhds_unique hconst hleft_zero
    have hIeq : I * (∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) *
        perronKernel ((c : ℂ) + (t : ℂ) * I)) =
        I * (2 * Real.pi * ((((1 - y⁻¹) ^ 2 / 2 : ℝ) : ℂ))) := by
      linear_combination hdiff0
    have hint_eq := mul_left_cancel₀ I_ne_zero hIeq
    rw [hint_eq]
    field_simp [h2pi]
  · rw [if_neg hy1]
    push Not at hy1
    have hright_zero : Tendsto (fun R : ℝ =>
        ∫ t : ℝ, (y : ℂ) ^ ((R : ℂ) + (t : ℂ) * I) *
          perronKernel ((R : ℂ) + (t : ℂ) * I)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      set C : ℝ := (min (c ^ 2) 1 * c)⁻¹
      set J : ℝ := ∫ t : ℝ, (1 + t ^ 2)⁻¹
      have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
      have hbound : ∀ᶠ R : ℝ in atTop,
          ‖∫ t : ℝ, (y : ℂ) ^ ((R : ℂ) + (t : ℂ) * I) *
            perronKernel ((R : ℂ) + (t : ℂ) * I)‖ ≤ y ^ R * (C * J) := by
        filter_upwards [eventually_ge_atTop c] with R hR
        calc ‖∫ t : ℝ, (y : ℂ) ^ ((R : ℂ) + (t : ℂ) * I) *
              perronKernel ((R : ℂ) + (t : ℂ) * I)‖
            ≤ ∫ t : ℝ, ‖(y : ℂ) ^ ((R : ℂ) + (t : ℂ) * I) *
              perronKernel ((R : ℂ) + (t : ℂ) * I)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ t : ℝ, (y ^ R * C) * (1 + t ^ 2)⁻¹ := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                (integrable_inv_one_add_sq.const_mul _) (Eventually.of_forall fun t => ?_)
              dsimp only
              rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
              have hre : ((R : ℂ) + (t : ℂ) * I).re = R := by simp
              rw [hre, mul_assoc]
              exact mul_le_mul_of_nonneg_left (norm_perronKernel_le_of_ge_pos hc hR t)
                (Real.rpow_pos_of_pos hy R).le
          _ = y ^ R * (C * J) := by rw [integral_const_mul, mul_assoc]
      have hlim : Tendsto (fun R : ℝ => y ^ R * (C * J)) atTop (𝓝 0) := by
        have hlog : Real.log y < 0 := Real.log_neg hy hy1
        have h1 : Tendsto (fun R : ℝ => y ^ R) atTop (𝓝 0) := by
          have heq : (fun R : ℝ => y ^ R) = fun R : ℝ => Real.exp (Real.log y * R) := by
            ext R; exact Real.rpow_def_of_pos hy R
          rw [heq]
          exact Real.tendsto_exp_atBot.comp
            (tendsto_id.const_mul_atTop_of_neg hlog)
        simpa using h1.mul tendsto_const_nhds
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hlim
    have hconst : Tendsto (fun R : ℝ =>
        ∫ t : ℝ, (y : ℂ) ^ ((R : ℂ) + (t : ℂ) * I) *
          perronKernel ((R : ℂ) + (t : ℂ) * I)) atTop
        (𝓝 (∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) *
          perronKernel ((c : ℂ) + (t : ℂ) * I))) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop c] with R hR
        exact perron_integral_shift_right hy hc hR)
    have hint0 := tendsto_nhds_unique hconst hright_zero
    rw [hint0, mul_zero]

/-! ## Section 4: 2-Fold Integrated Perron Formula for `psi2` -/

open scoped LSeries.notation in
/-- **2-Fold Integrated Perron Formula**: for `x ≥ 1` and `c > 1`, `(psi2 x : ℂ)` equals
`(1 / (2 * π)) * ∫ t : ℝ, (-ζ'(c + it) / ζ(c + it)) * x^(c + it + 2) * perronKernel (c + it)`. -/
theorem psi2_eq_perron_integral {x c : ℝ} (hx : 1 ≤ x) (hc : 1 < c) :
    (psi2 x : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, (- deriv riemannZeta ((c : ℂ) + (t : ℂ) * I) /
                    riemannZeta ((c : ℂ) + (t : ℂ) * I)) *
                  (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 2) *
                  perronKernel ((c : ℂ) + (t : ℂ) * I) := by
  have hx_pos : 0 < x := by linarith
  have hc_pos : 0 < c := by linarith
  let F : ℕ → ℝ → ℂ := fun n t =>
    LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((c : ℂ) + (t : ℂ) * I) n *
      (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 2) *
      perronKernel ((c : ℂ) + (t : ℂ) * I)
  have hF_eq : ∀ (n : ℕ), 1 ≤ n → ∀ t : ℝ,
      F n t = (ArithmeticFunction.vonMangoldt n : ℂ) * (x : ℂ) ^ (2 : ℕ) *
        (((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) *
          perronKernel ((c : ℂ) + (t : ℂ) * I)) := by
    intro n hn t
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hxn_pos : 0 < x / (n : ℝ) := div_pos hx_pos hn_pos
    dsimp only [F]
    rw [LSeries.term_of_ne_zero hn0]
    have hx_ne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx_pos.ne'
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    set s : ℂ := (c : ℂ) + (t : ℂ) * I
    have hcpow1 : (x : ℂ) ^ (s + 2) = (x : ℂ) ^ (2 : ℕ) * (x : ℂ) ^ s := by
      rw [cpow_add _ _ hx_ne, cpow_ofNat, mul_comm]
    have hcpow2 : (((x / (n : ℝ) : ℝ) : ℂ) ^ s) = (x : ℂ) ^ s / (n : ℂ) ^ s := by
      have hmul : (x : ℂ) ^ s = (((x / (n : ℝ) : ℝ) : ℂ) ^ s) * (n : ℂ) ^ s := by
        rw [← ofReal_natCast, ← Complex.mul_cpow_ofReal_nonneg hxn_pos.le hn_pos.le]
        congr 1
        rw [← ofReal_mul, div_mul_cancel₀ _ hn_pos.ne']
      rw [hmul, mul_div_cancel_right₀]
      exact (cpow_eq_zero_iff _ _).not.mpr (not_and.mpr fun h _ => hn_ne h)
    rw [hcpow1, hcpow2]
    ring
  have hF0 : ∀ t : ℝ, F 0 t = 0 := fun t => by simp [F]
  have hF_int : ∀ n : ℕ, Integrable (F n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · have h0 : F 0 = 0 := funext hF0
      rw [h0]
      exact integrable_zero _ _ _
    · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have heq : F n = fun t : ℝ =>
          ((ArithmeticFunction.vonMangoldt n : ℂ) * (x : ℂ) ^ (2 : ℕ)) *
            (((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) *
              perronKernel ((c : ℂ) + (t : ℂ) * I)) := by
        ext t; exact hF_eq n hn t
      rw [heq]
      exact (integrable_cpow_mul_perronKernel (div_pos hx_pos (by exact_mod_cast hn))
        (by linarith) (by linarith) (by linarith)).const_mul _
  have hF_sum : Summable (fun n : ℕ => ∫ t : ℝ, ‖F n t‖) := by
    set J : ℝ := ∫ t : ℝ, ‖perronKernel ((c : ℂ) + (t : ℂ) * I)‖
    have hLsum : Summable (fun n : ℕ =>
        ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (c : ℂ) n‖) :=
      (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (c : ℂ)) (by simpa using hc)).norm
    refine (hLsum.mul_right (x ^ (c + 2) * J)).congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [hF0]
    · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hterm_norm : ∀ t : ℝ, ‖F n t‖ =
          (‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (c : ℂ) n‖ *
            x ^ (c + 2)) * ‖perronKernel ((c : ℂ) + (t : ℂ) * I)‖ := by
        intro t
        dsimp only [F]
        rw [norm_mul, norm_mul, LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0,
          norm_div, norm_div, ← ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
        have hre1 : ((c : ℂ) + (t : ℂ) * I).re = c := by simp
        have hre2 : (c : ℂ).re = c := by simp
        have hre3 : ((c : ℂ) + (t : ℂ) * I + 2).re = c + 2 := by simp
        rw [hre1, hre2, hre3]
      simp_rw [hterm_norm]
      rw [integral_const_mul, mul_assoc]
  have htsum_pt : ∀ t : ℝ,
      (- deriv riemannZeta ((c : ℂ) + (t : ℂ) * I) / riemannZeta ((c : ℂ) + (t : ℂ) * I)) *
        (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 2) *
        perronKernel ((c : ℂ) + (t : ℂ) * I) = ∑' n : ℕ, F n t := by
    intro t
    have hre : 1 < ((c : ℂ) + (t : ℂ) * I).re := by simpa using hc
    rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre, LSeries,
      ← tsum_mul_right, ← tsum_mul_right]
  simp_rw [htsum_pt]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum, ← tsum_mul_left]
  have heval : ∀ n : ℕ, (1 / (2 * Real.pi : ℂ)) * (∫ t : ℝ, F n t) =
      if n ∈ Finset.Ioc 0 ⌊x⌋₊ then
        ((ArithmeticFunction.vonMangoldt n * (x - (n : ℝ)) ^ 2 / 2 : ℝ) : ℂ)
      else 0 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [hF0]
    · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hfun : F n = fun t : ℝ =>
          ((ArithmeticFunction.vonMangoldt n : ℂ) * (x : ℂ) ^ (2 : ℕ)) *
            (((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) *
              perronKernel ((c : ℂ) + (t : ℂ) * I)) := by
        ext t; exact hF_eq n hn t
      rw [hfun, integral_const_mul, mul_left_comm,
        perron_integral_eq (div_pos hx_pos hn_pos) hc_pos]
      have hiff : 1 ≤ x / (n : ℝ) ↔ n ∈ Finset.Ioc 0 ⌊x⌋₊ := by
        rw [one_le_div hn_pos, Finset.mem_Ioc, Nat.le_floor_iff hx_pos.le]
        exact ⟨fun h => ⟨hn, h⟩, fun h => h.2⟩
      by_cases hmem : n ∈ Finset.Ioc 0 ⌊x⌋₊
      · rw [if_pos (hiff.mpr hmem), if_pos hmem]
        have halg : (x : ℂ) ^ (2 : ℕ) * (((1 - (x / (n : ℝ))⁻¹) ^ 2 / 2 : ℝ) : ℂ) =
            (((x - (n : ℝ)) ^ 2 / 2 : ℝ) : ℂ) := by
          rw [inv_div]
          push_cast
          field_simp [ofReal_ne_zero.mpr hx_pos.ne']
        rw [mul_assoc, halg]
        push_cast
        ring
      · rw [if_neg (mt hiff.mp hmem), if_neg hmem, mul_zero]
  simp_rw [heval]
  rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊x⌋₊) (fun n hn => by rw [if_neg hn])]
  rw [psi2, ofReal_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [if_pos hn]

end SingmastersConjecture.Prerequisites

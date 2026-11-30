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

/-!
# Prime Number Theorem with Super-Polynomial Logarithmic Error Term (`StrongPNT`)

This module combines the elementary zero-free region (`ZetaBounds.lean`) and the 2-fold
integrated Perron formula (`PerronFormula.lean`) to prove `SingmastersConjecture.StrongPNT`:
for every `A > 0`, there exists `C > 0` such that
`|Chebyshev.psi x - x| ≤ C * x / (Real.log x) ^ A` for all `x ≥ 2`.

## Proof Outline
1. Truncate the vertical line integral for `psi2 x` along `Re s = c = 1 + 1 / log x` at height
   `T = exp ((log x)^(1/10))`, bounding the tail `|t| > T` via `‖-ζ'/ζ(c + it)‖ ≤ ‖-ζ'/ζ(c)‖`.
2. Shift the finite rectangle `[σ₁, c] × [-T, T]` to `σ₁ = 1 - c_zfr / (log (T + 3))^9` inside
   the zero-free region, picking up the simple pole at `s = 1` with residue `x^3 / 6` via
   `riemannZeta₁` and `integral_boundary_rect_inv_sub`.
3. Bound the horizontal and left vertical segments to obtain
   `|psi2 x - x^3 / 6| ≤ C * x^3 * exp (-κ' * (log x)^(1/10))`.
4. Apply the elementary second-difference identity for `(max (x - n) 0)^2 / 2` to sandwich
   `Chebyshev.psi x` between second differences of `psi2` of step
   `h = x * exp (-κ'' * (log x)^(1/10))`,
   yielding `|Chebyshev.psi x - x| ≤ C' * x * exp (-κ'' * (log x)^(1/10))`, and hence `StrongPNT`.
-/

@[expose] public section

open Complex Filter MeasureTheory Set Topology
open SingmastersConjecture.Prerequisites

namespace SingmastersConjecture

/-! ## Section 1: Elementary Exponential Decay and Tail Integral Bounds -/

/-- Explicit factorial bound: `u ^ k * exp (-a * u) ≤ k! / a ^ k` for `a > 0` and `u ≥ 0`. -/
private lemma pow_mul_exp_neg_le {a : ℝ} (ha : 0 < a) (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ k * Real.exp (-a * u) ≤ (k.factorial : ℝ) / a ^ k := by
  have h1 : (a * u) ^ k / (k.factorial : ℝ) ≤ Real.exp (a * u) :=
    Real.pow_div_factorial_le_exp (a * u) (mul_nonneg ha.le hu) k
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have h2 : a ^ k * u ^ k ≤ (k.factorial : ℝ) * Real.exp (a * u) := by
    rw [← mul_pow]
    exact (div_le_iff₀ hfac).mp h1 |>.trans_eq (mul_comm _ _)
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-a * u)).le
  have hexp : Real.exp (a * u) * Real.exp (-a * u) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [mul_assoc (k.factorial : ℝ), hexp, mul_one, mul_assoc] at h3
  exact (le_div_iff₀' (pow_pos ha k)).mpr h3

/-- Tail bound for a vertical line integral whose integrand decays as `B * |t|⁻¹ ^ 3`
for `|t| ≥ T`. -/
private lemma norm_integral_sub_intervalIntegral_le {f : ℝ → ℂ} (hf : Integrable f)
    {T B : ℝ} (hT : 0 < T)
    (hbound : ∀ t : ℝ, T ≤ |t| → ‖f t‖ ≤ B * |t|⁻¹ ^ 3) :
    ‖(∫ t : ℝ, f t) - (∫ t : ℝ in (-T)..T, f t)‖ ≤ B / T ^ 2 := by
  have hIoc : (∫ t : ℝ in (-T)..T, f t) = ∫ t : ℝ in Set.Ioc (-T) T, f t :=
    intervalIntegral.integral_of_le (by linarith)
  have hsplit : (∫ t : ℝ, f t) - (∫ t : ℝ in (-T)..T, f t) =
      ∫ t : ℝ in (Set.Ioc (-T) T)ᶜ, f t := by
    rw [hIoc]
    have hadd := MeasureTheory.integral_add_compl (s := Set.Ioc (-T) T) measurableSet_Ioc hf
    linear_combination -hadd
  have hcompl : (Set.Ioc (-T) T)ᶜ = Set.Iic (-T) ∪ Set.Ioi T := by
    ext t
    simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
    push Not
    constructor
    · intro h
      rcases le_or_gt t (-T) with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (h h1)
    · rintro (h1 | h2) hlt
      · linarith
      · exact h2
  have hdisj : Disjoint (Set.Iic (-T)) (Set.Ioi T) :=
    Set.disjoint_left.mpr fun t ht1 ht2 => by
      simp only [Set.mem_Iic, Set.mem_Ioi] at ht1 ht2
      linarith
  rw [hsplit, hcompl, setIntegral_union hdisj measurableSet_Ioi hf.integrableOn hf.integrableOn]
  have hint_pos : IntegrableOn (fun t : ℝ => t ^ (-3 : ℝ)) (Set.Ioi T) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hT
  have hval_pos : ∫ t : ℝ in Set.Ioi T, t ^ (-3 : ℝ) = (2 * T ^ 2)⁻¹ := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hT]
    have h1 : (-3 : ℝ) + 1 = -2 := by norm_num
    rw [h1, Real.rpow_neg hT.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp [hT.ne']
  have hright : ‖∫ t : ℝ in Set.Ioi T, f t‖ ≤ B * (2 * T ^ 2)⁻¹ := by
    calc ‖∫ t : ℝ in Set.Ioi T, f t‖
        ≤ ∫ t : ℝ in Set.Ioi T, ‖f t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ in Set.Ioi T, B * t ^ (-3 : ℝ) := by
          refine setIntegral_mono_on hf.integrableOn.norm (hint_pos.const_mul B)
            measurableSet_Ioi fun t ht => ?_
          have ht_pos : 0 < t := hT.trans ht
          have h1 := hbound t (by rw [abs_of_pos ht_pos]; exact ht.le)
          refine h1.trans_eq ?_
          rw [abs_of_pos ht_pos, Real.rpow_neg ht_pos.le,
            show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
      _ = B * ∫ t : ℝ in Set.Ioi T, t ^ (-3 : ℝ) := integral_const_mul _ _
      _ = B * (2 * T ^ 2)⁻¹ := by rw [hval_pos]
  have hleft : ‖∫ t : ℝ in Set.Iic (-T), f t‖ ≤ B * (2 * T ^ 2)⁻¹ := by
    rw [← integral_comp_neg_Ioi T f]
    have hfneg : IntegrableOn (fun u : ℝ => f (-u)) (Set.Ioi T) :=
      (hf.comp_neg).integrableOn
    calc ‖∫ u : ℝ in Set.Ioi T, f (-u)‖
        ≤ ∫ u : ℝ in Set.Ioi T, ‖f (-u)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ in Set.Ioi T, B * u ^ (-3 : ℝ) := by
          refine setIntegral_mono_on hfneg.norm (hint_pos.const_mul B)
            measurableSet_Ioi fun u hu => ?_
          have hu_pos : 0 < u := hT.trans hu
          have h1 := hbound (-u) (by rw [abs_neg, abs_of_pos hu_pos]; exact hu.le)
          refine h1.trans_eq ?_
          rw [abs_neg, abs_of_pos hu_pos, Real.rpow_neg hu_pos.le,
            show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
      _ = B * ∫ u : ℝ in Set.Ioi T, u ^ (-3 : ℝ) := integral_const_mul _ _
      _ = B * (2 * T ^ 2)⁻¹ := by rw [hval_pos]
  calc ‖(∫ t : ℝ in Set.Iic (-T), f t) + (∫ t : ℝ in Set.Ioi T, f t)‖
      ≤ ‖∫ t : ℝ in Set.Iic (-T), f t‖ + ‖∫ t : ℝ in Set.Ioi T, f t‖ := norm_add_le _ _
    _ ≤ B * (2 * T ^ 2)⁻¹ + B * (2 * T ^ 2)⁻¹ := add_le_add hleft hright
    _ = B / T ^ 2 := by field_simp [hT.ne']; ring

open scoped LSeries.notation in
/-- On `Re s = c > 1`, `‖-ζ'(c + it) / ζ(c + it)‖ ≤ ‖-ζ'(c) / ζ(c)‖` by the Dirichlet series
with nonnegative coefficients `Λ(n) ≥ 0`. -/
private lemma norm_logDeriv_riemannZeta_le_at_re {c : ℝ} (hc : 1 < c) (t : ℝ) :
    ‖- deriv riemannZeta ((c : ℂ) + (t : ℂ) * I) /
        riemannZeta ((c : ℂ) + (t : ℂ) * I)‖ ≤
      ‖- deriv riemannZeta (c : ℂ) / riemannZeta (c : ℂ)‖ := by
  have hre1 : 1 < ((c : ℂ) + (t : ℂ) * I).re := by simpa using hc
  have hre2 : 1 < (c : ℂ).re := by simpa using hc
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre1,
      ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre2, LSeries, LSeries]
  have hsum1 : Summable (fun n : ℕ =>
      LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
        ((c : ℂ) + (t : ℂ) * I) n) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hre1
  have hsum2 : Summable (fun n : ℕ =>
      LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (c : ℂ) n) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hre2
  have hterm_eq : ∀ n : ℕ,
      ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
          ((c : ℂ) + (t : ℂ) * I) n‖ =
        (LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (c : ℂ) n).re := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0, norm_div,
        Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        ← ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        show ((c : ℂ) + (t : ℂ) * I).re = c by simp,
        ← Complex.ofReal_cpow hn_pos.le c, ← ofReal_div, ofReal_re]
  calc ‖∑' n : ℕ, LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
          ((c : ℂ) + (t : ℂ) * I) n‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
          ((c : ℂ) + (t : ℂ) * I) n‖ := norm_tsum_le_tsum_norm hsum1.norm
    _ = ∑' n : ℕ, (LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (c : ℂ) n).re :=
        tsum_congr hterm_eq
    _ = (∑' n : ℕ, LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (c : ℂ) n).re :=
        (Complex.re_tsum hsum2).symm
    _ ≤ ‖∑' n : ℕ, LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (c : ℂ) n‖ :=
        Complex.re_le_norm _

/-! ## Section 2: Contour Shift Asymptotic for `psi2 x` -/

/-- Integrand of the 2-fold integrated Perron formula for `psi2 x`. -/
private noncomputable def perronIntegrand (x : ℝ) (z : ℂ) : ℂ :=
  (- deriv riemannZeta z / riemannZeta z) * ((x : ℂ) ^ (z + 2) * perronKernel z)

/-- Integrability of `perronIntegrand x` along `Re s = c > 1` with a uniform log-derivative
bound `M_c`. -/
private lemma integrable_perronIntegrand {x c M_c : ℝ} (hx_pos : 0 < x) (hc_gt1 : 1 < c)
    (hlogd : ∀ t : ℝ, ‖- deriv riemannZeta ((c : ℂ) + (t : ℂ) * I) /
        riemannZeta ((c : ℂ) + (t : ℂ) * I)‖ ≤ M_c) :
    Integrable (fun t : ℝ => perronIntegrand x ((c : ℂ) + (t : ℂ) * I)) := by
  have hcont_line : Continuous (fun t : ℝ => (c : ℂ) + (t : ℂ) * I) := by fun_prop
  have hne1 : ∀ t : ℝ, ((c : ℂ) + (t : ℂ) * I) ≠ 1 := fun t h => by
    have := congr_arg Complex.re h
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_zero, add_zero, one_re] at this
    linarith
  have hcont_logd : Continuous (fun t : ℝ =>
      - deriv riemannZeta ((c : ℂ) + (t : ℂ) * I) / riemannZeta ((c : ℂ) + (t : ℂ) * I)) := by
    have hd_cont : ContinuousOn (deriv riemannZeta) ({1}ᶜ : Set ℂ) :=
      (differentiableOn_riemannZeta.deriv isOpen_compl_singleton).continuousOn
    have hz_cont : ContinuousOn riemannZeta ({1}ᶜ : Set ℂ) :=
      differentiableOn_riemannZeta.continuousOn
    refine Continuous.div ?_ ?_ fun t =>
      riemannZeta_ne_zero_of_one_lt_re (by simpa using hc_gt1)
    · exact (hd_cont.comp_continuous hcont_line hne1).neg
    · exact hz_cont.comp_continuous hcont_line hne1
  have hcont_g : Continuous (fun t : ℝ =>
      (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 2) * perronKernel ((c : ℂ) + (t : ℂ) * I)) := by
    have hpow : Continuous (fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 2)) := by
      have hxne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx_pos.ne'
      have heq : (fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 2)) =
          fun t : ℝ => Complex.exp (Complex.log (x : ℂ) * ((c : ℂ) + (t : ℂ) * I + 2)) := by
        ext t; exact Complex.cpow_def_of_ne_zero hxne _
      rw [heq]; fun_prop
    have hker : Continuous (fun t : ℝ => perronKernel ((c : ℂ) + (t : ℂ) * I)) := by
      unfold perronKernel
      refine Continuous.inv₀ (by fun_prop) fun t => ?_
      have hne : ∀ a : ℝ, 0 < a → ((a : ℂ) + (t : ℂ) * I) ≠ 0 := fun a ha h => by
        have := congr_arg Complex.re h
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_zero, add_zero, zero_re] at this
        linarith
      refine mul_ne_zero (mul_ne_zero (hne c (by linarith)) ?_) ?_
      · convert hne (c + 1) (by linarith) using 1; push_cast; ring
      · convert hne (c + 2) (by linarith) using 1; push_cast; ring
    exact hpow.mul hker
  have hker_int :=
    (integrable_perronKernel (σ := c) (by linarith) (by linarith) (by linarith)).norm
  refine (hker_int.const_mul (M_c * x ^ (c + 2))).mono'
    (hcont_logd.mul hcont_g).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  dsimp only [perronIntegrand]
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos,
    show ((c : ℂ) + (t : ℂ) * I + 2).re = c + 2 by simp, ← mul_assoc]
  have h1 := mul_le_mul_of_nonneg_right (hlogd t) (Real.rpow_pos_of_pos hx_pos (c + 2)).le
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- Cauchy rectangle shift of `perronIntegrand x` from `Re s = c` to `Re s = σ₁` on `[-T, T]`,
picking up the simple pole at `s = 1` with residue `x ^ 3 / 6`. -/
private lemma perron_rect_shift {x σ₁ c T : ℝ} (hx_pos : 0 < x)
    (hσ₁_pos : 0 < σ₁) (hσ₁_lt1 : σ₁ < 1) (hc_gt1 : 1 < c) (hT_pos : 0 < T)
    (hz1_ne : ∀ z ∈ Set.Icc σ₁ c ×ℂ Set.Icc (-T) T, riemannZeta₁ z ≠ 0) :
    (1 / (2 * Real.pi : ℂ)) *
      (∫ t : ℝ in (-T)..T, perronIntegrand x ((c : ℂ) + (t : ℂ) * I)) -
      ((x ^ 3 / 6 : ℝ) : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        (∫ t : ℝ in (-T)..T, perronIntegrand x ((σ₁ : ℂ) + (t : ℂ) * I)) -
      (1 / (2 * Real.pi * I : ℂ)) *
        (∫ σ : ℝ in σ₁..c, perronIntegrand x ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) +
      (1 / (2 * Real.pi * I : ℂ)) *
        (∫ σ : ℝ in σ₁..c, perronIntegrand x ((σ : ℂ) + (T : ℂ) * I)) := by
  let g : ℂ → ℂ := fun z => (x : ℂ) ^ (z + 2) * perronKernel z
  let H : ℂ → ℂ := fun z => dslope g 1 z - (deriv riemannZeta₁ z / riemannZeta₁ z) * g z
  have hg_diff : DifferentiableOn ℂ g {z : ℂ | 0 < z.re} := by
    intro z hz
    have hzr : 0 < z.re := hz
    have hne0 : z ≠ 0 := fun h => by rw [h, zero_re] at hzr; linarith
    have hne1 : z + 1 ≠ 0 := fun h => by
      have := congr_arg Complex.re h
      simp only [add_re, one_re, zero_re] at this
      linarith
    have hne2 : z + 2 ≠ 0 := fun h => by
      have := congr_arg Complex.re h
      simp only [add_re, re_ofNat, zero_re] at this
      linarith
    have hd1 : DifferentiableAt ℂ (fun w : ℂ => (x : ℂ) ^ (w + 2)) z :=
      (differentiableAt_const _).cpow (differentiableAt_id.add (differentiableAt_const _))
        (Or.inl (by simpa using hx_pos))
    have hd2 : DifferentiableAt ℂ perronKernel z := by
      unfold perronKernel
      exact DifferentiableAt.inv (by fun_prop) (mul_ne_zero (mul_ne_zero hne0 hne1) hne2)
    exact (hd1.mul hd2).differentiableWithinAt
  have hdslope_diff : DifferentiableOn ℂ (dslope g 1) {z : ℂ | 0 < z.re} :=
    (Complex.differentiableOn_dslope
      ((isOpen_lt continuous_const continuous_re).mem_nhds (by simp))).mpr hg_diff
  let R_rect : Set ℂ :=
    uIcc ((σ₁ : ℂ) + ((-T : ℝ) : ℂ) * I).re ((c : ℂ) + (T : ℂ) * I).re ×ℂ
    uIcc ((σ₁ : ℂ) + ((-T : ℝ) : ℂ) * I).im ((c : ℂ) + (T : ℂ) * I).im
  have hR_eq : R_rect = Set.Icc σ₁ c ×ℂ Set.Icc (-T) T := by
    dsimp only [R_rect]
    have hre1 : ((σ₁ : ℂ) + ((-T : ℝ) : ℂ) * I).re = σ₁ := by simp
    have hre2 : ((c : ℂ) + (T : ℂ) * I).re = c := by simp
    have him1 : ((σ₁ : ℂ) + ((-T : ℝ) : ℂ) * I).im = -T := by simp
    have him2 : ((c : ℂ) + (T : ℂ) * I).im = T := by simp
    rw [hre1, hre2, him1, him2, uIcc_of_le (by linarith : σ₁ ≤ c),
      uIcc_of_le (by linarith : -T ≤ T)]
  have hH_diff : DifferentiableOn ℂ H R_rect := by
    rw [hR_eq]
    intro z hz
    have hzr : 0 < z.re := by linarith [hz.1.1]
    have hne := hz1_ne z hz
    have hd1 : DifferentiableAt ℂ (dslope g 1) z :=
      hdslope_diff.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds hzr)
    have hd2 : DifferentiableAt ℂ g z :=
      hg_diff.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds hzr)
    have hd3 : DifferentiableAt ℂ (fun w => deriv riemannZeta₁ w / riemannZeta₁ w) z :=
      (differentiable_riemannZeta₁.deriv.differentiableAt).div
        differentiable_riemannZeta₁.differentiableAt hne
    exact (hd1.sub (hd3.mul hd2)).differentiableWithinAt
  have hH_zero : (∫ σ : ℝ in σ₁..c, H ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ σ : ℝ in σ₁..c, H ((σ : ℂ) + (T : ℂ) * I)) +
      I * (∫ t : ℝ in (-T)..T, H ((c : ℂ) + (t : ℂ) * I)) -
      I * (∫ t : ℝ in (-T)..T, H ((σ₁ : ℂ) + (t : ℂ) * I)) = 0 := by
    have hcg := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H
      ((σ₁ : ℂ) + ((-T : ℝ) : ℂ) * I) ((c : ℂ) + (T : ℂ) * I) hH_diff
    simpa [smul_eq_mul] using hcg
  have hg1 : g 1 = ((x ^ 3 / 6 : ℝ) : ℂ) := by
    dsimp only [g, perronKernel]
    have hpow : (x : ℂ) ^ ((1 : ℂ) + 2) = (x : ℂ) ^ (3 : ℕ) := by
      rw [show (1 : ℂ) + 2 = (3 : ℕ) by norm_num, cpow_natCast]
    rw [hpow]
    push_cast
    ring
  have hdecomp : ∀ z : ℂ, z ∈ Set.Icc σ₁ c ×ℂ Set.Icc (-T) T → z ≠ 1 →
      perronIntegrand x z = ((x ^ 3 / 6 : ℝ) : ℂ) * (z - (1 : ℝ))⁻¹ + H z := by
    intro z hz hz1
    have hne := hz1_ne z hz
    dsimp only [perronIntegrand, H]
    rw [logDeriv_riemannZeta_eq_inv_sub_sub_logDeriv_riemannZeta₁ hz1 hne,
      dslope_of_ne g hz1, slope_def_field, hg1, ofReal_one]
    dsimp only [g]
    ring
  have hP1 := integral_boundary_rect_inv_sub (1 : ℝ) hσ₁_lt1 hc_gt1 hT_pos
  have hline_split : ∀ (γ : ℝ → ℂ) (α β : ℝ), Continuous γ →
      (∀ u ∈ uIcc α β, γ u ∈ Set.Icc σ₁ c ×ℂ Set.Icc (-T) T ∧ γ u ≠ 1) →
      (∫ u : ℝ in α..β, perronIntegrand x (γ u)) =
        ((x ^ 3 / 6 : ℝ) : ℂ) * (∫ u : ℝ in α..β, (γ u - (1 : ℝ))⁻¹) +
        (∫ u : ℝ in α..β, H (γ u)) := by
    intro γ α β hγ hmem
    have hcongr : EqOn (fun u => perronIntegrand x (γ u))
        (fun u => ((x ^ 3 / 6 : ℝ) : ℂ) * (γ u - (1 : ℝ))⁻¹ + H (γ u)) (uIcc α β) := by
      intro u hu
      exact hdecomp (γ u) (hmem u hu).1 (hmem u hu).2
    rw [intervalIntegral.integral_congr hcongr]
    have hi1 : IntervalIntegrable (fun u => ((x ^ 3 / 6 : ℝ) : ℂ) * (γ u - (1 : ℝ))⁻¹)
        volume α β := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.mul (ContinuousOn.inv₀ (hγ.continuousOn.sub continuousOn_const)
        fun u hu => sub_ne_zero.mpr ?_)
      simpa using (hmem u hu).2
    have hi2 : IntervalIntegrable (fun u => H (γ u)) volume α β := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (hH_diff.continuousOn.comp hγ.continuousOn fun u hu => ?_)
      rw [hR_eq]
      exact (hmem u hu).1
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
  have hF_bot := hline_split (fun σ => (σ : ℂ) + ((-T : ℝ) : ℂ) * I) σ₁ c (by fun_prop)
    (fun σ hσ => by
      rw [uIcc_of_le (by linarith : σ₁ ≤ c)] at hσ
      refine ⟨⟨by simpa using hσ, by simp [hT_pos.le]⟩, fun h => ?_⟩
      have := congr_arg Complex.im h
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add, one_im] at this
      linarith)
  have hF_top := hline_split (fun σ => (σ : ℂ) + (T : ℂ) * I) σ₁ c (by fun_prop)
    (fun σ hσ => by
      rw [uIcc_of_le (by linarith : σ₁ ≤ c)] at hσ
      refine ⟨⟨by simpa using hσ, by simp [hT_pos.le]⟩, fun h => ?_⟩
      have := congr_arg Complex.im h
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add, one_im] at this
      linarith)
  have hF_right := hline_split (fun t => (c : ℂ) + (t : ℂ) * I) (-T) T (by fun_prop)
    (fun t ht => by
      rw [uIcc_of_le (by linarith : -T ≤ T)] at ht
      refine ⟨⟨by simp [hσ₁_lt1.le.trans hc_gt1.le], by simpa using ht⟩, fun h => ?_⟩
      have := congr_arg Complex.re h
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero, add_zero, one_re] at this
      linarith)
  have hF_left := hline_split (fun t => (σ₁ : ℂ) + (t : ℂ) * I) (-T) T (by fun_prop)
    (fun t ht => by
      rw [uIcc_of_le (by linarith : -T ≤ T)] at ht
      refine ⟨⟨by simp [hσ₁_lt1.le.trans hc_gt1.le], by simpa using ht⟩, fun h => ?_⟩
      have := congr_arg Complex.re h
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero, add_zero, one_re] at this
      linarith)
  have hrect_F : (∫ σ : ℝ in σ₁..c, perronIntegrand x ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ σ : ℝ in σ₁..c, perronIntegrand x ((σ : ℂ) + (T : ℂ) * I)) +
      I * (∫ t : ℝ in (-T)..T, perronIntegrand x ((c : ℂ) + (t : ℂ) * I)) -
      I * (∫ t : ℝ in (-T)..T, perronIntegrand x ((σ₁ : ℂ) + (t : ℂ) * I)) =
      2 * Real.pi * I * ((x ^ 3 / 6 : ℝ) : ℂ) := by
    rw [hF_bot, hF_top, hF_right, hF_left]
    linear_combination ((x ^ 3 / 6 : ℝ) : ℂ) * hP1 + hH_zero
  have h2piI : (2 * Real.pi * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hdiv := congr_arg (fun z : ℂ => (1 / (2 * Real.pi * I : ℂ)) * z) hrect_F
  have hsimp : (1 / (2 * Real.pi * I : ℂ)) * (2 * Real.pi * I * ((x ^ 3 / 6 : ℝ) : ℂ)) =
      ((x ^ 3 / 6 : ℝ) : ℂ) := by
    field_simp [h2piI]
  have hIdiv : (1 / (2 * Real.pi * I : ℂ)) * I = 1 / (2 * Real.pi : ℂ) := by
    field_simp [h2pi, I_ne_zero]
  rw [hsimp] at hdiv
  linear_combination (hdiv -
    (∫ t : ℝ in (-T)..T, perronIntegrand x ((c : ℂ) + (t : ℂ) * I)) * hIdiv +
    (∫ t : ℝ in (-T)..T, perronIntegrand x ((σ₁ : ℂ) + (t : ℂ) * I)) * hIdiv)

/-- **Main contour-shift estimate for `psi2`**: there exist `C > 0`, `κ > 0`, and `X₀ ≥ 2` such
that `|psi2 x - x^3 / 6| ≤ C * x^3 * exp (-κ * (log x)^(1/10))` for all `x ≥ X₀`. -/
theorem exists_psi2_asymp :
    ∃ (C_psi2 κ X₀ : ℝ), 0 < C_psi2 ∧ 0 < κ ∧ 2 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        |psi2 x - x ^ 3 / 6| ≤ C_psi2 * x ^ 3 * Real.exp (-κ * (Real.log x) ^ ((1 : ℝ) / 10)) := by
  obtain ⟨c_zfr, C_zfr, hc_pos, hc_le, hC_pos, hzfr⟩ := exists_zero_free_region
  set κ0 : ℝ := c_zfr / 512
  have hκ0_pos : 0 < κ0 := by dsimp only [κ0]; positivity
  have hκ0_lt1 : κ0 < 1 := by dsimp only [κ0]; linarith
  set κ : ℝ := κ0 / 2
  have hκ_pos : 0 < κ := half_pos hκ0_pos
  have hκ_lt1 : κ < 1 := by dsimp only [κ]; linarith
  set X₀ : ℝ := Real.exp (2 ^ (10 : ℕ))
  have hX₀_ge2 : 2 ≤ X₀ := by
    dsimp only [X₀]
    have h1 := Real.add_one_le_exp ((2 : ℝ) ^ (10 : ℕ))
    norm_num at h1 ⊢
    linarith
  set K_c : ℝ := 1 + C_zfr * (Real.log 3) ^ 9
  have hK_c_pos : 0 < K_c := by
    have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    positivity
  set C_tail : ℝ := (K_c * Real.exp 1) * ((Nat.factorial 10 : ℝ) / (1 : ℝ) ^ 10)
  set K_h : ℝ := 1 + C_zfr * 512
  set C_horiz : ℝ := 4 * (K_h * Real.exp 1) * ((Nat.factorial 9 : ℝ) / (2 : ℝ) ^ 9)
  set J_sq : ℝ := ∫ t : ℝ, (1 + t ^ 2)⁻¹
  have hJ_sq_nn : 0 ≤ J_sq := integral_nonneg fun t => by positivity
  set K_v : ℝ := (1 / c_zfr + C_zfr) * 512
  set K_ker : ℝ := (min ((3 / 4 : ℝ) ^ 2) 1 * (3 / 4))⁻¹
  set C_vert : ℝ := (K_v * K_ker * J_sq) * ((Nat.factorial 9 : ℝ) / κ ^ 9)
  set C_psi2 : ℝ := C_tail + C_horiz + C_vert + 1
  have hC_psi2_pos : 0 < C_psi2 := by
    have h1 : 0 ≤ C_tail := by dsimp only [C_tail]; positivity
    have h2 : 0 ≤ C_horiz := by dsimp only [C_horiz, K_h]; positivity
    have h3 : 0 ≤ C_vert := by dsimp only [C_vert, K_v, K_ker]; positivity
    linarith
  refine ⟨C_psi2, κ, X₀, hC_psi2_pos, hκ_pos, hX₀_ge2, fun x hx => ?_⟩
  have hx_ge2 : 2 ≤ x := hX₀_ge2.trans hx
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : (2 : ℝ) ^ (10 : ℕ) ≤ Real.log x := by
    calc (2 : ℝ) ^ (10 : ℕ) = Real.log (Real.exp (2 ^ (10 : ℕ))) := (Real.log_exp _).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos _) hx
  have hlogx_ge1 : 1 ≤ Real.log x := by norm_num at hlogx_ge; linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  set u : ℝ := (Real.log x) ^ ((1 : ℝ) / 10)
  have hu_pow : u ^ (10 : ℕ) = Real.log x := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlogx_pos.le]
    norm_num
  have hu_ge2 : 2 ≤ u := by
    have hpow : (2 : ℝ) ^ (10 : ℕ) ≤ u ^ (10 : ℕ) := by rw [hu_pow]; exact hlogx_ge
    exact le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) (Real.rpow_nonneg hlogx_pos.le _) hpow
  have hu_pos : 0 < u := by linarith
  set T : ℝ := Real.exp u
  have hT_ge3 : 3 ≤ T := by
    have h1 : (1 : ℝ) + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    linarith
  have hT_pos : 0 < T := by linarith
  have hlogT3_le : Real.log (T + 3) ≤ 2 * u := by
    have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlog2 : Real.log 2 ≤ 1 := by
      calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2le
        _ = 1 := Real.log_exp 1
    have hle : T + 3 ≤ 2 * T := by linarith
    calc Real.log (T + 3) ≤ Real.log (2 * T) := Real.log_le_log (by positivity) hle
      _ = Real.log 2 + Real.log T := Real.log_mul (by norm_num) hT_pos.ne'
      _ = Real.log 2 + u := by rw [Real.log_exp]
      _ ≤ 2 * u := by linarith
  have hlogT3_ge1 : 1 ≤ Real.log (T + 3) := by
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have he : Real.exp 1 ≤ T + 3 := by linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (T + 3) := Real.log_le_log (Real.exp_pos 1) he
  have hlogT3_pos : 0 < Real.log (T + 3) := by linarith
  have hlogT3_pow9 : (Real.log (T + 3)) ^ 9 ≤ 512 * u ^ 9 := by
    have h := pow_le_pow_left₀ hlogT3_pos.le hlogT3_le 9
    rw [mul_pow] at h
    norm_num at h
    exact h
  set c : ℝ := 1 + 1 / Real.log x
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos zero_lt_one hlogx_pos]
  have hc_le2 : c ≤ 2 := by
    dsimp only [c]
    have : 1 / Real.log x ≤ 1 := div_le_one_of_le₀ hlogx_ge1 hlogx_pos.le
    linarith
  have hxc_eq : x ^ (c + 2) = Real.exp 1 * x ^ 3 := by
    have h1 : x ^ (c + 2) = x ^ (3 : ℝ) * x ^ (1 / Real.log x) := by
      rw [← Real.rpow_add hx_pos]
      congr 1; dsimp only [c]; ring
    have h2 : x ^ (1 / Real.log x) = Real.exp 1 := by
      rw [Real.rpow_def_of_pos hx_pos, mul_one_div_cancel hlogx_pos.ne']
    rw [h1, h2, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_comm]
  set σ₁ : ℝ := 1 - c_zfr / (Real.log (T + 3)) ^ 9
  have hσ₁_lt1 : σ₁ < 1 := by
    dsimp only [σ₁]
    linarith [div_pos hc_pos (pow_pos hlogT3_pos 9)]
  have hσ₁_ge : (3 / 4 : ℝ) ≤ σ₁ := by
    dsimp only [σ₁]
    have h1 : c_zfr / (Real.log (T + 3)) ^ 9 ≤ 1 / 4 :=
      (div_le_self hc_pos.le (one_le_pow₀ hlogT3_ge1)).trans hc_le
    linarith
  have hxσ₁_le : x ^ (σ₁ + 2) ≤ x ^ 3 * Real.exp (-κ0 * u) := by
    have hsplit : x ^ (σ₁ + 2) = x ^ (3 : ℝ) * x ^ (σ₁ - 1) := by
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    rw [hsplit, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.rpow_def_of_pos hx_pos]
    apply Real.exp_le_exp.mpr
    have hdiv : κ0 * u ≤ (c_zfr / (Real.log (T + 3)) ^ 9) * Real.log x := by
      have hrew : (c_zfr / (Real.log (T + 3)) ^ 9) * Real.log x =
          (c_zfr * u ^ 10) / (Real.log (T + 3)) ^ 9 := by
        rw [← hu_pow]; ring
      rw [hrew, le_div_iff₀ (pow_pos hlogT3_pos 9)]
      have h1 : κ0 * u * (Real.log (T + 3)) ^ 9 ≤ κ0 * u * (512 * u ^ 9) :=
        mul_le_mul_of_nonneg_left hlogT3_pow9 (by positivity)
      have h2 : κ0 * u * (512 * u ^ 9) = c_zfr * u ^ 10 := by
        dsimp only [κ0]; ring
      linarith
    have hsub : σ₁ - 1 = -(c_zfr / (Real.log (T + 3)) ^ 9) := by dsimp only [σ₁]; ring
    rw [hsub]
    linarith
  -- Step 1: Bound `‖-ζ'(c + it)/ζ(c + it)‖ ≤ K_c * log x` and integrability
  have hlogd_c : ∀ t : ℝ, ‖- deriv riemannZeta ((c : ℂ) + (t : ℂ) * I) /
      riemannZeta ((c : ℂ) + (t : ℂ) * I)‖ ≤ K_c * Real.log x := by
    intro t
    have h1 := norm_logDeriv_riemannZeta_le_at_re hc_gt1 t
    have hzc := hzfr (c : ℂ) (by
      simp only [ofReal_re, ofReal_im, abs_zero, zero_add]
      have hpos : 0 < c_zfr / (Real.log 3) ^ 9 := by
        have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
        positivity
      linarith) (by simpa using hc_le2)
    have hc_ne1 : (c : ℂ) ≠ 1 := by
      intro h; have := congr_arg Complex.re h
      simp only [ofReal_re, one_re] at this; linarith
    rw [logDeriv_riemannZeta_eq_inv_sub_sub_logDeriv_riemannZeta₁ hc_ne1 hzc.1] at h1
    have hinv : ‖((c : ℂ) - 1)⁻¹‖ = Real.log x := by
      have hsub : (c : ℂ) - 1 = ((1 / Real.log x : ℝ) : ℂ) := by
        dsimp only [c]; push_cast; ring
      rw [hsub, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div, inv_inv]
    have htri : ‖((c : ℂ) - 1)⁻¹ - deriv riemannZeta₁ (c : ℂ) / riemannZeta₁ (c : ℂ)‖ ≤
        Real.log x + C_zfr * (Real.log 3) ^ 9 := by
      calc ‖((c : ℂ) - 1)⁻¹ - deriv riemannZeta₁ (c : ℂ) / riemannZeta₁ (c : ℂ)‖
          ≤ ‖((c : ℂ) - 1)⁻¹‖ + ‖deriv riemannZeta₁ (c : ℂ) / riemannZeta₁ (c : ℂ)‖ :=
            norm_sub_le _ _
        _ ≤ Real.log x + C_zfr * (Real.log 3) ^ 9 := by
            rw [hinv]
            have hb := hzc.2.2
            simp only [ofReal_im, abs_zero, zero_add] at hb
            linarith
    have h3 : Real.log x + C_zfr * (Real.log 3) ^ 9 ≤ K_c * Real.log x := by
      dsimp only [K_c]
      have hnn : 0 ≤ C_zfr * (Real.log 3) ^ 9 := by
        have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
        positivity
      nlinarith
    exact h1.trans (htri.trans h3)
  have hF_int : Integrable (fun t : ℝ => perronIntegrand x ((c : ℂ) + (t : ℂ) * I)) :=
    integrable_perronIntegrand hx_pos hc_gt1 hlogd_c
  -- Step 2: Tail estimate for `|t| ≥ T`
  have htail : ‖(psi2 x : ℂ) -
      (1 / (2 * Real.pi : ℂ)) *
        (∫ t : ℝ in (-T)..T, perronIntegrand x ((c : ℂ) + (t : ℂ) * I))‖ ≤
      C_tail * x ^ 3 * Real.exp (-κ * u) := by
    have hperron := psi2_eq_perron_integral (by linarith : 1 ≤ x) hc_gt1
    have hperron' : (psi2 x : ℂ) = (1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, perronIntegrand x ((c : ℂ) + (t : ℂ) * I) := by
      simpa only [perronIntegrand, mul_assoc] using hperron
    rw [hperron']
    have hfactor : (1 / (2 * Real.pi : ℂ)) *
          (∫ t : ℝ, perronIntegrand x ((c : ℂ) + (t : ℂ) * I)) -
        (1 / (2 * Real.pi : ℂ)) *
          (∫ t : ℝ in (-T)..T, perronIntegrand x ((c : ℂ) + (t : ℂ) * I)) =
        (1 / (2 * Real.pi : ℂ)) *
          ((∫ t : ℝ, perronIntegrand x ((c : ℂ) + (t : ℂ) * I)) -
            (∫ t : ℝ in (-T)..T, perronIntegrand x ((c : ℂ) + (t : ℂ) * I))) := by ring
    rw [hfactor, norm_mul]
    have h2pi_le : ‖(1 / (2 * Real.pi : ℂ))‖ ≤ 1 := by
      rw [one_div, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
    have hB : 0 ≤ K_c * Real.log x * x ^ (c + 2) := by positivity
    have htbound := norm_integral_sub_intervalIntegral_le hF_int hT_pos fun t ht => by
      have ht_ne : t ≠ 0 := by intro h; rw [h, abs_zero] at ht; linarith
      dsimp only [perronIntegrand]
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos,
        show ((c : ℂ) + (t : ℂ) * I + 2).re = c + 2 by simp, ← mul_assoc]
      have h1 := mul_le_mul_of_nonneg_right (hlogd_c t) (Real.rpow_pos_of_pos hx_pos (c + 2)).le
      exact mul_le_mul h1 (norm_perronKernel_le_inv_cube ht_ne) (norm_nonneg _) hB
    have hT2 : T ^ 2 = Real.exp (2 * u) := by
      dsimp only [T]; rw [sq, ← Real.exp_add]; ring_nf
    have hdec : u ^ 10 * Real.exp (-2 * u) ≤
        ((Nat.factorial 10 : ℝ) / (1 : ℝ) ^ 10) * Real.exp (-κ * u) := by
      have h1 : Real.exp (-2 * u) = Real.exp (-(1 : ℝ) * u) * Real.exp (-u) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-u) ≤ Real.exp (-κ * u) :=
        Real.exp_le_exp.mpr (by
          have hku : κ * u ≤ 1 * u := mul_le_mul_of_nonneg_right hκ_lt1.le hu_pos.le
          linarith)
      have h3 := pow_mul_exp_neg_le zero_lt_one 10 hu_pos.le
      calc u ^ 10 * Real.exp (-2 * u)
          = (u ^ 10 * Real.exp (-(1 : ℝ) * u)) * Real.exp (-u) := by rw [h1, mul_assoc]
        _ ≤ ((Nat.factorial 10 : ℝ) / (1 : ℝ) ^ 10) * Real.exp (-κ * u) :=
            mul_le_mul h3 h2 (Real.exp_pos _).le (by positivity)
    calc ‖(1 / (2 * Real.pi : ℂ))‖ *
          ‖(∫ t : ℝ, perronIntegrand x ((c : ℂ) + (t : ℂ) * I)) -
            (∫ t : ℝ in (-T)..T, perronIntegrand x ((c : ℂ) + (t : ℂ) * I))‖
        ≤ 1 * (K_c * Real.log x * x ^ (c + 2) / T ^ 2) :=
          mul_le_mul h2pi_le htbound (norm_nonneg _) zero_le_one
      _ = (K_c * Real.exp 1) * x ^ 3 * (u ^ 10 * Real.exp (-2 * u)) := by
          rw [one_mul, hxc_eq, ← hu_pow, hT2, div_eq_mul_inv, ← Real.exp_neg]
          ring_nf
      _ ≤ (K_c * Real.exp 1) * x ^ 3 *
            (((Nat.factorial 10 : ℝ) / (1 : ℝ) ^ 10) * Real.exp (-κ * u)) :=
          mul_le_mul_of_nonneg_left hdec (by positivity)
      _ = C_tail * x ^ 3 * Real.exp (-κ * u) := by dsimp only [C_tail]; ring
  -- Step 3: Zero-free region on `[σ₁, c] × [-T, T]` and Cauchy rectangle shift
  have hrect_zfr : ∀ z : ℂ, z ∈ Set.Icc σ₁ c ×ℂ Set.Icc (-T) T →
      riemannZeta₁ z ≠ 0 ∧
        ‖deriv riemannZeta₁ z / riemannZeta₁ z‖ ≤ C_zfr * (Real.log (T + 3)) ^ 9 := by
    intro z hz
    have hzim : |z.im| ≤ T := abs_le.mpr hz.2
    have hlog_le : Real.log (|z.im| + 3) ≤ Real.log (T + 3) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog_pos : 0 < Real.log (|z.im| + 3) := by
      have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have he : Real.exp 1 ≤ |z.im| + 3 := by linarith [abs_nonneg z.im]
      have : 1 ≤ Real.log (|z.im| + 3) := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (|z.im| + 3) := Real.log_le_log (Real.exp_pos 1) he
      linarith
    have hre_lo : 1 - c_zfr / (Real.log (|z.im| + 3)) ^ 9 ≤ z.re := by
      have h1 : c_zfr / (Real.log (T + 3)) ^ 9 ≤ c_zfr / (Real.log (|z.im| + 3)) ^ 9 :=
        div_le_div_of_nonneg_left hc_pos.le (pow_pos hlog_pos 9)
          (pow_le_pow_left₀ hlog_pos.le hlog_le 9)
      linarith [hz.1.1]
    have hre_hi : z.re ≤ 2 := hz.1.2.trans hc_le2
    have h := hzfr z hre_lo hre_hi
    refine ⟨h.1, h.2.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_pos.le hlog_le 9) hC_pos.le
  have hshift := perron_rect_shift hx_pos (by linarith : 0 < σ₁) hσ₁_lt1 hc_gt1 hT_pos
    (fun z hz => (hrect_zfr z hz).1)
  -- Step 4: Bound horizontal segments `t = ±T`
  have hhoriz_bound : ∀ s_sign : ℝ, (s_sign = 1 ∨ s_sign = -1) →
      ‖(1 / (2 * Real.pi * I : ℂ)) *
        (∫ σ : ℝ in σ₁..c, perronIntegrand x ((σ : ℂ) + ((s_sign * T : ℝ) : ℂ) * I))‖ ≤
        (C_horiz / 2) * x ^ 3 * Real.exp (-κ * u) := by
    intro s_sign hs
    have hsT_abs : |s_sign * T| = T := by
      rcases hs with rfl | rfl <;> simp [abs_of_pos hT_pos]
    have hsT_ne : s_sign * T ≠ 0 := by
      intro h; rw [h, abs_zero] at hsT_abs; linarith
    have hnorm_2piI : ‖(1 / (2 * Real.pi * I : ℂ))‖ ≤ 1 := by
      rw [one_div, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
    have hpt : ∀ σ ∈ Set.uIoc σ₁ c,
        ‖perronIntegrand x ((σ : ℂ) + ((s_sign * T : ℝ) : ℂ) * I)‖ ≤
          (K_h * u ^ 9) * (Real.exp 1 * x ^ 3) * T⁻¹ ^ 3 := by
      intro σ hσ
      rw [uIoc_of_le (by linarith : σ₁ ≤ c)] at hσ
      set z : ℂ := (σ : ℂ) + ((s_sign * T : ℝ) : ℂ) * I
      have hz_mem : z ∈ Set.Icc σ₁ c ×ℂ Set.Icc (-T) T := by
        refine ⟨by simpa [z] using ⟨hσ.1.le, hσ.2⟩, ?_⟩
        have him : z.im = s_sign * T := by simp [z]
        rw [Set.mem_preimage, him]
        exact abs_le.mp (by rw [hsT_abs])
      have hz_ne1 : z ≠ 1 := by
        intro h; have := congr_arg Complex.im h
        simp only [z, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add, one_im] at this
        exact hsT_ne this
      have ⟨hz1_ne, hz1_bd⟩ := hrect_zfr z hz_mem
      have hlogd_z : ‖- deriv riemannZeta z / riemannZeta z‖ ≤ K_h * u ^ 9 := by
        rw [logDeriv_riemannZeta_eq_inv_sub_sub_logDeriv_riemannZeta₁ hz_ne1 hz1_ne]
        have hinv1 : ‖(z - 1)⁻¹‖ ≤ 1 := by
          rw [norm_inv]
          have hden : 1 ≤ ‖z - 1‖ := by
            calc (1 : ℝ) ≤ T := by linarith
              _ = |s_sign * T| := hsT_abs.symm
              _ = |(z - 1).im| := by simp [z]
              _ ≤ ‖z - 1‖ := abs_im_le_norm _
          exact inv_le_one_of_one_le₀ hden
        have hu9 : 1 ≤ u ^ 9 := one_le_pow₀ (by linarith)
        calc ‖(z - 1)⁻¹ - deriv riemannZeta₁ z / riemannZeta₁ z‖
            ≤ ‖(z - 1)⁻¹‖ + ‖deriv riemannZeta₁ z / riemannZeta₁ z‖ := norm_sub_le _ _
          _ ≤ 1 + C_zfr * (Real.log (T + 3)) ^ 9 := add_le_add hinv1 hz1_bd
          _ ≤ 1 * u ^ 9 + C_zfr * (512 * u ^ 9) := by
              have := mul_le_mul_of_nonneg_left hlogT3_pow9 hC_pos.le
              linarith
          _ = K_h * u ^ 9 := by dsimp only [K_h]; ring
      have hxpow : ‖(x : ℂ) ^ (z + 2)‖ ≤ Real.exp 1 * x ^ 3 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, show (z + 2).re = σ + 2 by simp [z],
          ← hxc_eq]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hσ.2])
      have hker : ‖perronKernel z‖ ≤ T⁻¹ ^ 3 := by
        simpa [z, hsT_abs] using norm_perronKernel_le_inv_cube (σ := σ) hsT_ne
      dsimp only [perronIntegrand]
      rw [norm_mul, norm_mul, ← mul_assoc]
      have h12 := mul_le_mul hlogd_z hxpow (norm_nonneg _) (by dsimp only [K_h]; positivity)
      exact mul_le_mul h12 hker (norm_nonneg _) (by dsimp only [K_h]; positivity)
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |c - σ₁| ≤ 2 := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hT3 : T⁻¹ ^ 3 = Real.exp (-3 * u) := by
      dsimp only [T]
      rw [← Real.exp_neg, ← Real.exp_nat_mul]
      congr 1; ring
    have hdec : u ^ 9 * Real.exp (-3 * u) ≤
        ((Nat.factorial 9 : ℝ) / (2 : ℝ) ^ 9) * Real.exp (-κ * u) := by
      have h1 : Real.exp (-3 * u) = Real.exp (-(2 : ℝ) * u) * Real.exp (-u) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-u) ≤ Real.exp (-κ * u) :=
        Real.exp_le_exp.mpr (by
          have hku : κ * u ≤ 1 * u := mul_le_mul_of_nonneg_right hκ_lt1.le hu_pos.le
          linarith)
      have h3 := pow_mul_exp_neg_le (by norm_num : (0 : ℝ) < 2) 9 hu_pos.le
      calc u ^ 9 * Real.exp (-3 * u)
          = (u ^ 9 * Real.exp (-(2 : ℝ) * u)) * Real.exp (-u) := by rw [h1, mul_assoc]
        _ ≤ ((Nat.factorial 9 : ℝ) / (2 : ℝ) ^ 9) * Real.exp (-κ * u) :=
            mul_le_mul h3 h2 (Real.exp_pos _).le (by positivity)
    rw [norm_mul]
    calc ‖(1 / (2 * Real.pi * I : ℂ))‖ *
          ‖∫ σ : ℝ in σ₁..c, perronIntegrand x ((σ : ℂ) + ((s_sign * T : ℝ) : ℂ) * I)‖
        ≤ 1 * ((K_h * u ^ 9) * (Real.exp 1 * x ^ 3) * T⁻¹ ^ 3 * |c - σ₁|) :=
          mul_le_mul hnorm_2piI hint_le (norm_nonneg _) zero_le_one
      _ ≤ (K_h * u ^ 9) * (Real.exp 1 * x ^ 3) * T⁻¹ ^ 3 * 2 := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left hlen (by dsimp only [K_h]; positivity)
      _ = 2 * (K_h * Real.exp 1) * x ^ 3 * (u ^ 9 * Real.exp (-3 * u)) := by
          rw [hT3]; ring
      _ ≤ 2 * (K_h * Real.exp 1) * x ^ 3 *
            (((Nat.factorial 9 : ℝ) / (2 : ℝ) ^ 9) * Real.exp (-κ * u)) :=
          mul_le_mul_of_nonneg_left hdec (by dsimp only [K_h]; positivity)
      _ = (C_horiz / 2) * x ^ 3 * Real.exp (-κ * u) := by
          dsimp only [C_horiz]; ring
  -- Step 5: Bound left vertical segment `Re s = σ₁`, `t ∈ [-T, T]`
  have hvert_bound : ‖(1 / (2 * Real.pi : ℂ)) *
      (∫ t : ℝ in (-T)..T, perronIntegrand x ((σ₁ : ℂ) + (t : ℂ) * I))‖ ≤
      C_vert * x ^ 3 * Real.exp (-κ * u) := by
    have h2pi_le : ‖(1 / (2 * Real.pi : ℂ))‖ ≤ 1 := by
      rw [one_div, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
    have hpt : ∀ t ∈ Set.Ioc (-T) T,
        ‖perronIntegrand x ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤
          (K_v * u ^ 9 * (x ^ 3 * Real.exp (-κ0 * u)) * K_ker) * (1 + t ^ 2)⁻¹ := by
      intro t ht
      set z : ℂ := (σ₁ : ℂ) + (t : ℂ) * I
      have hz_mem : z ∈ Set.Icc σ₁ c ×ℂ Set.Icc (-T) T :=
        ⟨by simp [z, hσ₁_lt1.le.trans hc_gt1.le], by simpa [z] using ⟨ht.1.le, ht.2⟩⟩
      have hz_ne1 : z ≠ 1 := by
        intro h; have := congr_arg Complex.re h
        simp only [z, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_zero, add_zero, one_re] at this
        linarith
      have ⟨hz1_ne, hz1_bd⟩ := hrect_zfr z hz_mem
      have hlogd_z : ‖- deriv riemannZeta z / riemannZeta z‖ ≤ K_v * u ^ 9 := by
        rw [logDeriv_riemannZeta_eq_inv_sub_sub_logDeriv_riemannZeta₁ hz_ne1 hz1_ne]
        have hinv : ‖(z - 1)⁻¹‖ ≤ (1 / c_zfr) * (Real.log (T + 3)) ^ 9 := by
          rw [norm_inv]
          have hden : c_zfr / (Real.log (T + 3)) ^ 9 ≤ ‖z - 1‖ := by
            have hre_sub : |(z - 1).re| = c_zfr / (Real.log (T + 3)) ^ 9 := by
              have : (z - 1).re = -(c_zfr / (Real.log (T + 3)) ^ 9) := by
                simp only [z, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
                  I_im, mul_one, sub_zero, add_zero, one_re, σ₁]
                ring
              rw [this, abs_neg, abs_of_pos (div_pos hc_pos (pow_pos hlogT3_pos 9))]
            exact hre_sub.symm.le.trans (abs_re_le_norm _)
          calc ‖z - 1‖⁻¹ ≤ (c_zfr / (Real.log (T + 3)) ^ 9)⁻¹ :=
                inv_anti₀ (div_pos hc_pos (pow_pos hlogT3_pos 9)) hden
            _ = (1 / c_zfr) * (Real.log (T + 3)) ^ 9 := by
                rw [inv_div, one_div, div_eq_inv_mul]
        calc ‖(z - 1)⁻¹ - deriv riemannZeta₁ z / riemannZeta₁ z‖
            ≤ ‖(z - 1)⁻¹‖ + ‖deriv riemannZeta₁ z / riemannZeta₁ z‖ := norm_sub_le _ _
          _ ≤ (1 / c_zfr) * (Real.log (T + 3)) ^ 9 + C_zfr * (Real.log (T + 3)) ^ 9 :=
              add_le_add hinv hz1_bd
          _ = (1 / c_zfr + C_zfr) * (Real.log (T + 3)) ^ 9 := by ring
          _ ≤ (1 / c_zfr + C_zfr) * (512 * u ^ 9) :=
              mul_le_mul_of_nonneg_left hlogT3_pow9 (by positivity)
          _ = K_v * u ^ 9 := by dsimp only [K_v]; ring
      have hxpow : ‖(x : ℂ) ^ (z + 2)‖ ≤ x ^ 3 * Real.exp (-κ0 * u) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, show (z + 2).re = σ₁ + 2 by simp [z]]
        exact hxσ₁_le
      have hker : ‖perronKernel z‖ ≤ K_ker * (1 + t ^ 2)⁻¹ :=
        norm_perronKernel_le_of_ge_pos (c := 3 / 4) (by norm_num) hσ₁_ge t
      dsimp only [perronIntegrand]
      rw [norm_mul, norm_mul, ← mul_assoc]
      have h12 := mul_le_mul hlogd_z hxpow (norm_nonneg _) (by dsimp only [K_v]; positivity)
      have h123 := mul_le_mul h12 hker (norm_nonneg _) (by dsimp only [K_v]; positivity)
      linarith
    have hint_rhs : IntervalIntegrable
        (fun t : ℝ => (K_v * u ^ 9 * (x ^ 3 * Real.exp (-κ0 * u)) * K_ker) * (1 + t ^ 2)⁻¹)
        volume (-T) T :=
      (integrable_inv_one_add_sq.const_mul _).intervalIntegrable
    have hnorm_int : ‖∫ t : ℝ in (-T)..T, perronIntegrand x ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤
        (K_v * u ^ 9 * (x ^ 3 * Real.exp (-κ0 * u)) * K_ker) * J_sq := by
      calc ‖∫ t : ℝ in (-T)..T, perronIntegrand x ((σ₁ : ℂ) + (t : ℂ) * I)‖
          ≤ ∫ t : ℝ in (-T)..T,
              (K_v * u ^ 9 * (x ^ 3 * Real.exp (-κ0 * u)) * K_ker) * (1 + t ^ 2)⁻¹ :=
            intervalIntegral.norm_integral_le_of_norm_le (by linarith)
              (Eventually.of_forall hpt) hint_rhs
        _ = (K_v * u ^ 9 * (x ^ 3 * Real.exp (-κ0 * u)) * K_ker) *
              (∫ t : ℝ in (-T)..T, (1 + t ^ 2)⁻¹) := intervalIntegral.integral_const_mul _ _
        _ ≤ (K_v * u ^ 9 * (x ^ 3 * Real.exp (-κ0 * u)) * K_ker) * J_sq := by
            refine mul_le_mul_of_nonneg_left ?_ (by dsimp only [K_v, K_ker]; positivity)
            rw [intervalIntegral.integral_of_le (by linarith)]
            exact setIntegral_le_integral integrable_inv_one_add_sq
              (Eventually.of_forall fun t => by positivity)
    have hdec : u ^ 9 * Real.exp (-κ0 * u) ≤
        ((Nat.factorial 9 : ℝ) / κ ^ 9) * Real.exp (-κ * u) := by
      have h1 : Real.exp (-κ0 * u) = Real.exp (-κ * u) * Real.exp (-κ * u) := by
        rw [← Real.exp_add]; congr 1; dsimp only [κ]; ring
      rw [h1, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_mul_exp_neg_le hκ_pos 9 hu_pos.le)
        (Real.exp_pos _).le
    rw [norm_mul]
    calc ‖(1 / (2 * Real.pi : ℂ))‖ *
          ‖∫ t : ℝ in (-T)..T, perronIntegrand x ((σ₁ : ℂ) + (t : ℂ) * I)‖
        ≤ 1 * ((K_v * u ^ 9 * (x ^ 3 * Real.exp (-κ0 * u)) * K_ker) * J_sq) :=
          mul_le_mul h2pi_le hnorm_int (norm_nonneg _) zero_le_one
      _ = (K_v * K_ker * J_sq) * x ^ 3 * (u ^ 9 * Real.exp (-κ0 * u)) := by ring
      _ ≤ (K_v * K_ker * J_sq) * x ^ 3 *
            (((Nat.factorial 9 : ℝ) / κ ^ 9) * Real.exp (-κ * u)) :=
          mul_le_mul_of_nonneg_left hdec (by dsimp only [K_v, K_ker]; positivity)
      _ = C_vert * x ^ 3 * Real.exp (-κ * u) := by dsimp only [C_vert]; ring
  -- Step 6: Combine all bounds
  have hbot_bd : ‖(1 / (2 * Real.pi * I : ℂ)) *
      (∫ σ : ℝ in σ₁..c, perronIntegrand x ((σ : ℂ) + ((-T : ℝ) : ℂ) * I))‖ ≤
      (C_horiz / 2) * x ^ 3 * Real.exp (-κ * u) := by
    simpa using hhoriz_bound (-1) (Or.inr rfl)
  have htop_bd : ‖(1 / (2 * Real.pi * I : ℂ)) *
      (∫ σ : ℝ in σ₁..c, perronIntegrand x ((σ : ℂ) + (T : ℂ) * I))‖ ≤
      (C_horiz / 2) * x ^ 3 * Real.exp (-κ * u) := by
    simpa using hhoriz_bound 1 (Or.inl rfl)
  have hdiff_complex : ‖(psi2 x : ℂ) - ((x ^ 3 / 6 : ℝ) : ℂ)‖ ≤
      C_psi2 * x ^ 3 * Real.exp (-κ * u) := by
    have hsplit : (psi2 x : ℂ) - ((x ^ 3 / 6 : ℝ) : ℂ) =
        ((psi2 x : ℂ) -
          (1 / (2 * Real.pi : ℂ)) *
            (∫ t : ℝ in (-T)..T, perronIntegrand x ((c : ℂ) + (t : ℂ) * I))) +
        ((1 / (2 * Real.pi : ℂ)) *
            (∫ t : ℝ in (-T)..T, perronIntegrand x ((σ₁ : ℂ) + (t : ℂ) * I)) -
          (1 / (2 * Real.pi * I : ℂ)) *
            (∫ σ : ℝ in σ₁..c, perronIntegrand x ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) +
          (1 / (2 * Real.pi * I : ℂ)) *
            (∫ σ : ℝ in σ₁..c, perronIntegrand x ((σ : ℂ) + (T : ℂ) * I))) := by
      rw [← hshift]; ring
    rw [hsplit]
    have htri : ‖((psi2 x : ℂ) -
          (1 / (2 * Real.pi : ℂ)) *
            (∫ t : ℝ in (-T)..T, perronIntegrand x ((c : ℂ) + (t : ℂ) * I))) +
        ((1 / (2 * Real.pi : ℂ)) *
            (∫ t : ℝ in (-T)..T, perronIntegrand x ((σ₁ : ℂ) + (t : ℂ) * I)) -
          (1 / (2 * Real.pi * I : ℂ)) *
            (∫ σ : ℝ in σ₁..c, perronIntegrand x ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) +
          (1 / (2 * Real.pi * I : ℂ)) *
            (∫ σ : ℝ in σ₁..c, perronIntegrand x ((σ : ℂ) + (T : ℂ) * I)))‖ ≤
        ‖(psi2 x : ℂ) -
          (1 / (2 * Real.pi : ℂ)) *
            (∫ t : ℝ in (-T)..T, perronIntegrand x ((c : ℂ) + (t : ℂ) * I))‖ +
        ‖(1 / (2 * Real.pi : ℂ)) *
            (∫ t : ℝ in (-T)..T, perronIntegrand x ((σ₁ : ℂ) + (t : ℂ) * I))‖ +
        ‖(1 / (2 * Real.pi * I : ℂ)) *
            (∫ σ : ℝ in σ₁..c, perronIntegrand x ((σ : ℂ) + ((-T : ℝ) : ℂ) * I))‖ +
        ‖(1 / (2 * Real.pi * I : ℂ)) *
            (∫ σ : ℝ in σ₁..c, perronIntegrand x ((σ : ℂ) + (T : ℂ) * I))‖ := by
      calc ‖_ + (_ - _ + _)‖
          ≤ ‖_‖ + ‖_ - _ + _‖ := norm_add_le _ _
        _ ≤ ‖_‖ + (‖_ - _‖ + ‖_‖) := by gcongr; exact norm_add_le _ _
        _ ≤ ‖_‖ + ((‖_‖ + ‖_‖) + ‖_‖) := by gcongr; exact norm_sub_le _ _
        _ = _ := by ring
    have h4 : ‖(psi2 x : ℂ) -
          (1 / (2 * Real.pi : ℂ)) *
            (∫ t : ℝ in (-T)..T, perronIntegrand x ((c : ℂ) + (t : ℂ) * I))‖ +
        ‖(1 / (2 * Real.pi : ℂ)) *
            (∫ t : ℝ in (-T)..T, perronIntegrand x ((σ₁ : ℂ) + (t : ℂ) * I))‖ +
        ‖(1 / (2 * Real.pi * I : ℂ)) *
            (∫ σ : ℝ in σ₁..c, perronIntegrand x ((σ : ℂ) + ((-T : ℝ) : ℂ) * I))‖ +
        ‖(1 / (2 * Real.pi * I : ℂ)) *
            (∫ σ : ℝ in σ₁..c, perronIntegrand x ((σ : ℂ) + (T : ℂ) * I))‖ ≤
        (C_tail + C_horiz + C_vert) * (x ^ 3 * Real.exp (-κ * u)) := by
      have hadd := add_le_add (add_le_add (add_le_add htail hvert_bound) hbot_bd) htop_bd
      exact hadd.trans_eq (by ring)
    have hsum : (C_tail + C_horiz + C_vert) * (x ^ 3 * Real.exp (-κ * u)) ≤
        C_psi2 * x ^ 3 * Real.exp (-κ * u) := by
      rw [mul_assoc C_psi2]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      dsimp only [C_psi2]
      linarith only []
    exact htri.trans (h4.trans hsum)
  rw [← ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hdiff_complex
  exact hdiff_complex

/-! ## Section 3: Monotone Finite Differencing (`psi2` → `Chebyshev.psi`) -/

private lemma psi2_eq_sum_max {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : ⌊x⌋₊ ≤ N) :
    psi2 x = ∑ n ∈ Finset.Ioc 0 N,
      ArithmeticFunction.vonMangoldt n * (max (x - (n : ℝ)) 0) ^ 2 / 2 := by
  calc psi2 x
      = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
          ArithmeticFunction.vonMangoldt n * (max (x - (n : ℝ)) 0) ^ 2 / 2 := by
        unfold psi2
        refine Finset.sum_congr rfl fun n hn => ?_
        have hle : (n : ℝ) ≤ x := (Nat.le_floor_iff hx).mp (Finset.mem_Ioc.mp hn).2
        rw [max_eq_left (by linarith)]
    _ = ∑ n ∈ Finset.Ioc 0 N,
          ArithmeticFunction.vonMangoldt n * (max (x - (n : ℝ)) 0) ^ 2 / 2 := by
        refine Finset.sum_subset (Finset.Ioc_subset_Ioc_right hN) fun n hn hnot => ?_
        have hgt : ⌊x⌋₊ < n := by
          simp only [Finset.mem_Ioc] at hn hnot
          omega
        have hlt : x < (n : ℝ) := (Nat.floor_lt hx).mp hgt
        rw [max_eq_right (by linarith)]
        ring

private lemma second_diff_max_sq {x h : ℝ} (hh : 0 < h) (u : ℝ) :
    let D := ((max (x + h - u) 0) ^ 2 - 2 * (max (x - u) 0) ^ 2 + (max (x - h - u) 0) ^ 2) / 2
    (0 ≤ D ∧ D ≤ h ^ 2) ∧ (u ≤ x - h → D = h ^ 2) ∧ (x + h < u → D = 0) := by
  dsimp only
  rcases le_or_gt u (x - h) with h1 | h1
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    refine ⟨⟨by nlinarith, by nlinarith⟩, fun _ => by ring, fun hgt => by linarith⟩
  · rcases le_or_gt u x with h2 | h2
    · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
      refine ⟨⟨by nlinarith, by nlinarith⟩, fun hle => by linarith, fun hgt => by linarith⟩
    · rcases le_or_gt u (x + h) with h3 | h3
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
        refine ⟨⟨by nlinarith, by nlinarith⟩, fun hle => by linarith, fun hgt => by linarith⟩
      · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
        refine ⟨⟨by norm_num, by nlinarith⟩, fun hle => by linarith, fun _ => by norm_num⟩

private lemma psi_le_second_diff_psi2 {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    Chebyshev.psi x ≤ (psi2 (x + 2 * h) - 2 * psi2 (x + h) + psi2 x) / h ^ 2 := by
  set N : ℕ := ⌊x + 2 * h⌋₊
  have h1 : ⌊x + 2 * h⌋₊ ≤ N := le_rfl
  have h2 : ⌊x + h⌋₊ ≤ N := Nat.floor_mono (by linarith)
  have h3 : ⌊x⌋₊ ≤ N := Nat.floor_mono (by linarith)
  rw [psi2_eq_sum_max (by linarith) h1, psi2_eq_sum_max (by linarith) h2,
    psi2_eq_sum_max hx h3, le_div_iff₀ (pow_pos hh 2)]
  have hcomb : (∑ n ∈ Finset.Ioc 0 N,
        ArithmeticFunction.vonMangoldt n * (max (x + 2 * h - (n : ℝ)) 0) ^ 2 / 2) -
      2 * (∑ n ∈ Finset.Ioc 0 N,
        ArithmeticFunction.vonMangoldt n * (max (x + h - (n : ℝ)) 0) ^ 2 / 2) +
      (∑ n ∈ Finset.Ioc 0 N,
        ArithmeticFunction.vonMangoldt n * (max (x - (n : ℝ)) 0) ^ 2 / 2) =
      ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n *
        (((max ((x + h) + h - (n : ℝ)) 0) ^ 2 - 2 * (max ((x + h) - (n : ℝ)) 0) ^ 2 +
          (max ((x + h) - h - (n : ℝ)) 0) ^ 2) / 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    have he1 : x + 2 * h - (n : ℝ) = (x + h) + h - (n : ℝ) := by ring
    have he2 : x - (n : ℝ) = (x + h) - h - (n : ℝ) := by ring
    rw [he1, he2]
    ring
  rw [hcomb, Chebyshev.psi, Finset.sum_mul]
  calc ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * h ^ 2
      = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n *
          (((max ((x + h) + h - (n : ℝ)) 0) ^ 2 - 2 * (max ((x + h) - (n : ℝ)) 0) ^ 2 +
            (max ((x + h) - h - (n : ℝ)) 0) ^ 2) / 2) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hle : (n : ℝ) ≤ (x + h) - h := by
          have := (Nat.le_floor_iff hx).mp (Finset.mem_Ioc.mp hn).2
          linarith
        rw [(second_diff_max_sq hh (n : ℝ) (x := x + h)).2.1 hle]
    _ ≤ ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n *
          (((max ((x + h) + h - (n : ℝ)) 0) ^ 2 - 2 * (max ((x + h) - (n : ℝ)) 0) ^ 2 +
            (max ((x + h) - h - (n : ℝ)) 0) ^ 2) / 2) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right h3)
          fun n _ _ => ?_
        exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (second_diff_max_sq hh (n : ℝ) (x := x + h)).1.1

private lemma second_diff_psi2_le_psi {x h : ℝ} (hx : 2 * h ≤ x) (hh : 0 < h) :
    (psi2 x - 2 * psi2 (x - h) + psi2 (x - 2 * h)) / h ^ 2 ≤ Chebyshev.psi x := by
  set N : ℕ := ⌊x⌋₊
  have h1 : ⌊x⌋₊ ≤ N := le_rfl
  have h2 : ⌊x - h⌋₊ ≤ N := Nat.floor_mono (by linarith)
  have h3 : ⌊x - 2 * h⌋₊ ≤ N := Nat.floor_mono (by linarith)
  rw [psi2_eq_sum_max (by linarith) h1, psi2_eq_sum_max (by linarith) h2,
    psi2_eq_sum_max (by linarith) h3, div_le_iff₀ (pow_pos hh 2)]
  have hcomb : (∑ n ∈ Finset.Ioc 0 N,
        ArithmeticFunction.vonMangoldt n * (max (x - (n : ℝ)) 0) ^ 2 / 2) -
      2 * (∑ n ∈ Finset.Ioc 0 N,
        ArithmeticFunction.vonMangoldt n * (max (x - h - (n : ℝ)) 0) ^ 2 / 2) +
      (∑ n ∈ Finset.Ioc 0 N,
        ArithmeticFunction.vonMangoldt n * (max (x - 2 * h - (n : ℝ)) 0) ^ 2 / 2) =
      ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n *
        (((max ((x - h) + h - (n : ℝ)) 0) ^ 2 - 2 * (max ((x - h) - (n : ℝ)) 0) ^ 2 +
          (max ((x - h) - h - (n : ℝ)) 0) ^ 2) / 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    have he1 : x - (n : ℝ) = (x - h) + h - (n : ℝ) := by ring
    have he2 : x - 2 * h - (n : ℝ) = (x - h) - h - (n : ℝ) := by ring
    rw [he1, he2]
    ring
  rw [hcomb, Chebyshev.psi, Finset.sum_mul]
  refine Finset.sum_le_sum fun n _ => ?_
  exact mul_le_mul_of_nonneg_left (second_diff_max_sq hh (n : ℝ) (x := x - h)).1.2
    ArithmeticFunction.vonMangoldt_nonneg

/-! ## Section 4: Proof of `StrongPNT` -/

/-- Prime Number Theorem with exponential-in-`(log x)^(1/10)` relative error term for large `x`. -/
theorem exists_psi_exp_error :
    ∃ (C₁ κ₁ X₁ : ℝ), 0 < C₁ ∧ 0 < κ₁ ∧ 2 ≤ X₁ ∧
      ∀ x : ℝ, X₁ ≤ x →
        |Chebyshev.psi x - x| ≤ C₁ * x * Real.exp (-κ₁ * (Real.log x) ^ ((1 : ℝ) / 10)) := by
  obtain ⟨C_psi2, κ, X₀, hC_pos, hκ_pos, hX₀_ge2, hpsi2⟩ := exists_psi2_asymp
  set κ₁ : ℝ := κ / 6
  have hκ₁_pos : 0 < κ₁ := by dsimp only [κ₁]; positivity
  -- Choose X₁ large enough that X₁ / 2 ≥ max X₀ 4 and exp (-κ₁ * (log X₁)^(1/10)) ≤ 1/4
  set U₁ : ℝ := max ((Real.log 4) / κ₁) 1
  have hU₁_pos : 0 < U₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set X₁ : ℝ := max (2 * max X₀ 4) (Real.exp (U₁ ^ (10 : ℕ)))
  have hX₁_ge2 : 2 ≤ X₁ := by
    have : 2 ≤ 2 * max X₀ 4 := by linarith [le_max_right X₀ 4]
    exact this.trans (le_max_left _ _)
  refine ⟨1 + 32 * C_psi2, κ₁, X₁, by positivity, hκ₁_pos, hX₁_ge2, fun x hx => ?_⟩
  have hx_ge4 : 4 ≤ x := by
    have : 4 ≤ 2 * max X₀ 4 := by linarith [le_max_right X₀ 4]
    exact this.trans ((le_max_left _ _).trans hx)
  have hx_half_ge : X₀ ≤ x / 2 := by
    have : 2 * X₀ ≤ 2 * max X₀ 4 := by linarith [le_max_left X₀ 4]
    linarith [this.trans ((le_max_left _ _).trans hx)]
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  set u : ℝ := (Real.log x) ^ ((1 : ℝ) / 10)
  have hu_ge : U₁ ≤ u := by
    have hlog_ge : U₁ ^ (10 : ℕ) ≤ Real.log x := by
      calc U₁ ^ (10 : ℕ) = Real.log (Real.exp (U₁ ^ (10 : ℕ))) := (Real.log_exp _).symm
        _ ≤ Real.log x := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hx)
    have hu_pow : u ^ (10 : ℕ) = Real.log x := by
      dsimp only [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlogx_pos.le]
      norm_num
    rw [← hu_pow] at hlog_ge
    exact le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) (Real.rpow_nonneg hlogx_pos.le _) hlog_ge
  set h : ℝ := x * Real.exp (-κ₁ * u)
  have hh_pos : 0 < h := by positivity
  have hexp_le_q : Real.exp (-κ₁ * u) ≤ 1 / 4 := by
    have h1 : Real.log 4 ≤ κ₁ * u := by
      have : Real.log 4 / κ₁ ≤ u := (le_max_left _ _).trans hu_ge
      exact (div_le_iff₀ hκ₁_pos).mp this |>.trans_eq (mul_comm _ _)
    calc Real.exp (-κ₁ * u) ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hh_le_q : h ≤ x / 4 := by
    dsimp only [h]; nlinarith
  -- Error bound on `psi2 y` for any `y ∈ [x/2, 2*x]`
  have hpsi2_band : ∀ y : ℝ, x / 2 ≤ y → y ≤ 2 * x →
      |psi2 y - y ^ 3 / 6| ≤ 8 * C_psi2 * x ^ 3 * Real.exp (-3 * κ₁ * u) := by
    intro y hy_lo hy_hi
    have hy_ge : X₀ ≤ y := hx_half_ge.trans hy_lo
    have hy_pos : 0 < y := by linarith
    have hlog2_le : Real.log 2 ≤ Real.log x / 2 := by
      have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ x := by norm_num; linarith
      have hlog4 := Real.log_le_log (by norm_num) h4
      rw [Real.log_pow] at hlog4
      norm_num at hlog4
      linarith
    have hlogy_ge : (1 / 2 : ℝ) * Real.log x ≤ Real.log y := by
      calc (1 / 2 : ℝ) * Real.log x ≤ Real.log x - Real.log 2 := by linarith
        _ = Real.log (x / 2) := (Real.log_div hx_pos.ne' (by norm_num)).symm
        _ ≤ Real.log y := Real.log_le_log (by positivity) hy_lo
    have huy_ge : (1 / 2 : ℝ) * u ≤ (Real.log y) ^ ((1 : ℝ) / 10) := by
      have hhalf : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / 10) := by
        calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / 10) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      calc (1 / 2 : ℝ) * u ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / 10) * u :=
            mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg hlogx_pos.le _)
        _ = ((1 / 2 : ℝ) * Real.log x) ^ ((1 : ℝ) / 10) :=
            (Real.mul_rpow (by norm_num) hlogx_pos.le).symm
        _ ≤ (Real.log y) ^ ((1 : ℝ) / 10) :=
            Real.rpow_le_rpow (by positivity) hlogy_ge (by norm_num)
    have hexp_y : Real.exp (-κ * (Real.log y) ^ ((1 : ℝ) / 10)) ≤ Real.exp (-3 * κ₁ * u) := by
      apply Real.exp_le_exp.mpr
      have h3k : -3 * κ₁ = -(κ / 2) := by dsimp only [κ₁]; ring
      rw [h3k]
      nlinarith
    have hy3 : y ^ 3 ≤ 8 * x ^ 3 := by
      have h := pow_le_pow_left₀ hy_pos.le hy_hi 3
      rw [mul_pow] at h
      norm_num at h
      exact h
    calc |psi2 y - y ^ 3 / 6|
        ≤ C_psi2 * y ^ 3 * Real.exp (-κ * (Real.log y) ^ ((1 : ℝ) / 10)) := hpsi2 y hy_ge
      _ ≤ C_psi2 * (8 * x ^ 3) * Real.exp (-3 * κ₁ * u) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hy3 hC_pos.le) hexp_y (Real.exp_pos _).le
            (by positivity)
      _ = 8 * C_psi2 * x ^ 3 * Real.exp (-3 * κ₁ * u) := by ring
  -- Upper bound on `Chebyshev.psi x - x`
  have hupper : Chebyshev.psi x - x ≤ (1 + 32 * C_psi2) * x * Real.exp (-κ₁ * u) := by
    have hsd := psi_le_second_diff_psi2 hx_pos.le hh_pos
    have hmain : ((x + 2 * h) ^ 3 / 6 - 2 * ((x + h) ^ 3 / 6) + x ^ 3 / 6) / h ^ 2 = x + h := by
      field_simp [hh_pos.ne']
      ring
    have he1 := hpsi2_band (x + 2 * h) (by linarith) (by linarith)
    have he2 := hpsi2_band (x + h) (by linarith) (by linarith)
    have he3 := hpsi2_band x (by linarith) (by linarith)
    have hdiff_num : (psi2 (x + 2 * h) - 2 * psi2 (x + h) + psi2 x) -
        ((x + 2 * h) ^ 3 / 6 - 2 * ((x + h) ^ 3 / 6) + x ^ 3 / 6) ≤
        32 * C_psi2 * x ^ 3 * Real.exp (-3 * κ₁ * u) := by
      have h1 := (abs_le.mp he1).2
      have h2 := (abs_le.mp he2).1
      have h3 := (abs_le.mp he3).2
      linarith
    have hdiv_err : (32 * C_psi2 * x ^ 3 * Real.exp (-3 * κ₁ * u)) / h ^ 2 =
        32 * C_psi2 * x * Real.exp (-κ₁ * u) := by
      dsimp only [h]
      have hexp2 : Real.exp (-κ₁ * u) ^ 2 = Real.exp (-2 * κ₁ * u) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hexp3 : Real.exp (-3 * κ₁ * u) = Real.exp (-2 * κ₁ * u) * Real.exp (-κ₁ * u) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [mul_pow, hexp2, hexp3]
      field_simp [hx_pos.ne', (Real.exp_pos (-2 * κ₁ * u)).ne']
    have hstep : (psi2 (x + 2 * h) - 2 * psi2 (x + h) + psi2 x) / h ^ 2 - (x + h) ≤
        32 * C_psi2 * x * Real.exp (-κ₁ * u) := by
      calc (psi2 (x + 2 * h) - 2 * psi2 (x + h) + psi2 x) / h ^ 2 - (x + h)
          = ((psi2 (x + 2 * h) - 2 * psi2 (x + h) + psi2 x) -
              ((x + 2 * h) ^ 3 / 6 - 2 * ((x + h) ^ 3 / 6) + x ^ 3 / 6)) / h ^ 2 := by
            rw [sub_div, hmain]
        _ ≤ (32 * C_psi2 * x ^ 3 * Real.exp (-3 * κ₁ * u)) / h ^ 2 :=
            div_le_div_of_nonneg_right hdiff_num (pow_nonneg hh_pos.le 2)
        _ = 32 * C_psi2 * x * Real.exp (-κ₁ * u) := hdiv_err
    have : Chebyshev.psi x - x ≤ h + 32 * C_psi2 * x * Real.exp (-κ₁ * u) := by linarith
    calc Chebyshev.psi x - x ≤ h + 32 * C_psi2 * x * Real.exp (-κ₁ * u) := this
      _ = (1 + 32 * C_psi2) * x * Real.exp (-κ₁ * u) := by dsimp only [h]; ring
  -- Lower bound on `Chebyshev.psi x - x`
  have hlower : -((1 + 32 * C_psi2) * x * Real.exp (-κ₁ * u)) ≤ Chebyshev.psi x - x := by
    have hsd := second_diff_psi2_le_psi (by linarith : 2 * h ≤ x) hh_pos
    have hmain : (x ^ 3 / 6 - 2 * ((x - h) ^ 3 / 6) + (x - 2 * h) ^ 3 / 6) / h ^ 2 = x - h := by
      field_simp [hh_pos.ne']
      ring
    have he1 := hpsi2_band x (by linarith) (by linarith)
    have he2 := hpsi2_band (x - h) (by linarith) (by linarith)
    have he3 := hpsi2_band (x - 2 * h) (by linarith) (by linarith)
    have hdiff_num : -(32 * C_psi2 * x ^ 3 * Real.exp (-3 * κ₁ * u)) ≤
        (psi2 x - 2 * psi2 (x - h) + psi2 (x - 2 * h)) -
        (x ^ 3 / 6 - 2 * ((x - h) ^ 3 / 6) + (x - 2 * h) ^ 3 / 6) := by
      have h1 := (abs_le.mp he1).1
      have h2 := (abs_le.mp he2).2
      have h3 := (abs_le.mp he3).1
      linarith
    have hdiv_err : (32 * C_psi2 * x ^ 3 * Real.exp (-3 * κ₁ * u)) / h ^ 2 =
        32 * C_psi2 * x * Real.exp (-κ₁ * u) := by
      dsimp only [h]
      have hexp2 : Real.exp (-κ₁ * u) ^ 2 = Real.exp (-2 * κ₁ * u) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hexp3 : Real.exp (-3 * κ₁ * u) = Real.exp (-2 * κ₁ * u) * Real.exp (-κ₁ * u) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [mul_pow, hexp2, hexp3]
      field_simp [hx_pos.ne', (Real.exp_pos (-2 * κ₁ * u)).ne']
    have hstep : -(32 * C_psi2 * x * Real.exp (-κ₁ * u)) ≤
        (psi2 x - 2 * psi2 (x - h) + psi2 (x - 2 * h)) / h ^ 2 - (x - h) := by
      calc -(32 * C_psi2 * x * Real.exp (-κ₁ * u))
          = (-(32 * C_psi2 * x ^ 3 * Real.exp (-3 * κ₁ * u))) / h ^ 2 := by
            rw [neg_div, hdiv_err]
        _ ≤ ((psi2 x - 2 * psi2 (x - h) + psi2 (x - 2 * h)) -
              (x ^ 3 / 6 - 2 * ((x - h) ^ 3 / 6) + (x - 2 * h) ^ 3 / 6)) / h ^ 2 :=
            div_le_div_of_nonneg_right hdiff_num (pow_nonneg hh_pos.le 2)
        _ = (psi2 x - 2 * psi2 (x - h) + psi2 (x - 2 * h)) / h ^ 2 - (x - h) := by
            rw [sub_div, hmain]
    have : -(h + 32 * C_psi2 * x * Real.exp (-κ₁ * u)) ≤ Chebyshev.psi x - x := by linarith
    have heq : h + 32 * C_psi2 * x * Real.exp (-κ₁ * u) =
        (1 + 32 * C_psi2) * x * Real.exp (-κ₁ * u) := by dsimp only [h]; ring
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- **Strong Prime Number Theorem** (`SingmastersConjecture.StrongPNT`):
for every `A > 0`, there exists `C > 0` such that
`|Chebyshev.psi x - x| ≤ C * x / (Real.log x) ^ A` for all `x ≥ 2`. -/
theorem strong_pnt : SingmastersConjecture.StrongPNT := by
  intro A hA
  obtain ⟨C₁, κ₁, X₁, hC₁_pos, hκ₁_pos, hX₁_ge2, hlarge⟩ := exists_psi_exp_error
  set k : ℕ := ⌈10 * A⌉₊
  have hk_ge : 10 * A ≤ (k : ℝ) := Nat.le_ceil (10 * A)
  set M_exp : ℝ := (k.factorial : ℝ) / κ₁ ^ k
  have hM_exp_pos : 0 < M_exp := by dsimp only [M_exp]; positivity
  set C_large : ℝ := C₁ * (M_exp + 1)
  have hC_large_pos : 0 < C_large := by positivity
  have hlogX₁_pos : 0 < Real.log X₁ := Real.log_pos (by linarith)
  set C_small : ℝ := (Chebyshev.psi X₁ + X₁) * (Real.log X₁) ^ A / 2 + 1
  have hC_small_pos : 0 < C_small := by
    have h1 := Chebyshev.psi_nonneg X₁
    have h2 : 0 < (Real.log X₁) ^ A := Real.rpow_pos_of_pos hlogX₁_pos A
    positivity
  refine ⟨max C_large C_small, lt_of_lt_of_le hC_large_pos (le_max_left _ _), fun x hx => ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogA_pos : 0 < (Real.log x) ^ A := Real.rpow_pos_of_pos hlogx_pos A
  by_cases hbig : X₁ ≤ x
  · have h1 := hlarge x hbig
    set u : ℝ := (Real.log x) ^ ((1 : ℝ) / 10)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hlogx_pos _
    have hlogA_eq : (Real.log x) ^ A = u ^ (10 * A) := by
      dsimp only [u]
      rw [← Real.rpow_mul hlogx_pos.le]
      congr 1; ring
    have hpow_le : u ^ (10 * A) * Real.exp (-κ₁ * u) ≤ M_exp + 1 := by
      by_cases hu1 : 1 ≤ u
      · have hle : u ^ (10 * A) ≤ u ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 hk_ge
        rw [Real.rpow_natCast] at hle
        have h2 := pow_mul_exp_neg_le hκ₁_pos k hu_pos.le
        calc u ^ (10 * A) * Real.exp (-κ₁ * u)
            ≤ u ^ k * Real.exp (-κ₁ * u) := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
          _ ≤ M_exp := h2
          _ ≤ M_exp + 1 := by linarith
      · push Not at hu1
        have hle1 : u ^ (10 * A) ≤ 1 := by
          calc u ^ (10 * A) ≤ (1 : ℝ) ^ (10 * A) :=
                Real.rpow_le_rpow hu_pos.le hu1.le (by positivity)
            _ = 1 := Real.one_rpow _
        have hle2 : Real.exp (-κ₁ * u) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        calc u ^ (10 * A) * Real.exp (-κ₁ * u)
            ≤ 1 * 1 := mul_le_mul hle1 hle2 (Real.exp_pos _).le zero_le_one
          _ = 1 := mul_one 1
          _ ≤ M_exp + 1 := by linarith
    have hexp_le : Real.exp (-κ₁ * u) ≤ (M_exp + 1) / (Real.log x) ^ A := by
      rw [le_div_iff₀ hlogA_pos, hlogA_eq, mul_comm]
      exact hpow_le
    calc |Chebyshev.psi x - x|
        ≤ C₁ * x * Real.exp (-κ₁ * u) := h1
      _ ≤ C₁ * x * ((M_exp + 1) / (Real.log x) ^ A) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = C_large * x / (Real.log x) ^ A := by dsimp only [C_large]; ring
      _ ≤ max C_large C_small * x / (Real.log x) ^ A := by
          gcongr; exact le_max_left _ _
  · push Not at hbig
    have hpsi_le : Chebyshev.psi x ≤ Chebyshev.psi X₁ := Chebyshev.psi_mono hbig.le
    have habs_le : |Chebyshev.psi x - x| ≤ Chebyshev.psi X₁ + X₁ := by
      have hnn := Chebyshev.psi_nonneg x
      rw [abs_le]
      constructor <;> linarith
    have hlog_le : (Real.log x) ^ A ≤ (Real.log X₁) ^ A :=
      Real.rpow_le_rpow hlogx_pos.le (Real.log_le_log hx_pos hbig.le) hA.le
    have hfrac_ge : 2 / (Real.log X₁) ^ A ≤ x / (Real.log x) ^ A :=
      div_le_div₀ (by positivity) hx hlogA_pos hlog_le
    have hC_ge : (Chebyshev.psi X₁ + X₁) * (Real.log X₁) ^ A / 2 ≤ max C_large C_small :=
      (by dsimp only [C_small]; linarith :
        (Chebyshev.psi X₁ + X₁) * (Real.log X₁) ^ A / 2 ≤ C_small).trans (le_max_right _ _)
    calc |Chebyshev.psi x - x|
        ≤ Chebyshev.psi X₁ + X₁ := habs_le
      _ = ((Chebyshev.psi X₁ + X₁) * (Real.log X₁) ^ A / 2) * (2 / (Real.log X₁) ^ A) := by
          have hpos : (Real.log X₁) ^ A ≠ 0 := (Real.rpow_pos_of_pos hlogX₁_pos A).ne'
          field_simp [hpos]
      _ ≤ max C_large C_small * (x / (Real.log x) ^ A) :=
          mul_le_mul hC_ge hfrac_ge (by positivity)
            (lt_of_lt_of_le hC_large_pos (le_max_left _ _)).le
      _ = max C_large C_small * x / (Real.log x) ^ A := by ring

end SingmastersConjecture

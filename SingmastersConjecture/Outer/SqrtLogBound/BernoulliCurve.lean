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

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.NumberTheory.BernoulliPolynomials
public import SingmastersConjecture.Analytic.LogFactorial
public import SingmastersConjecture.Outer.StrongGlobalBound.ComplexCurve

/-!
# Macroscopic Holomorphic Bernoulli-Truncated Curve `nKC`

This module constructs the finite `(K + 1)`-step Picard approximation `nKC L K z` to the
Bernoulli-truncated implicit binomial curve, and establishes:
- Complex holomorphy and sharp Binet–Gudermann bounds for `binetJC`, its first two derivatives,
  and `logFactC` on the open right half-plane `{u : ℂ | 0 < u.re}`;
- Faulhaber–Bernoulli polynomials `faulhaberCoeff r` with exact natural evaluations and
  uniform complex norm bounds;
- Holomorphy, real-axis symmetry, asymptotic expansion `F0C L z + (z - 1) / 2`, and explicit
  disk bounds for `F0C`, `y0C`, `yKC`, and `nKC`;
- Real integer accuracy `abs_nat_sub_nKC_re_le` at binomial solutions `Nat.choose n m = t`;
- Local Step C recentered perturbation bounds `localPerturb1` and `localPerturb2`.
-/

@[expose] public section

open Real Filter Topology Metric
open scoped BigOperators

namespace SingmastersConjecture.Outer.SqrtLogBound

/-! ## Section 1: Complex Binet–Gudermann Series and `logFactC` on `{u : ℂ | 0 < u.re}` -/

private noncomputable def gudermannTermDerivC (u : ℂ) : ℂ :=
  Complex.log (1 + 1 / u) - 1 / (2 * u) - 1 / (2 * (u + 1))

private noncomputable def gudermannTermDeriv2C (u : ℂ) : ℂ :=
  1 / (2 * u ^ 2 * (u + 1) ^ 2)

private lemma mem_slitPlane_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ∈ Complex.slitPlane :=
  Or.inl hz

private lemma ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by
  intro h0; rw [h0] at hz; simp at hz

private lemma one_add_inv_re_pos {u : ℂ} (hu : 0 < u.re) : 0 < (1 + 1 / u).re := by
  have hu0 : u ≠ 0 := ne_zero_of_re_pos hu
  have hns : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu0
  simp only [Complex.add_re, Complex.one_re, one_div, Complex.inv_re]
  positivity

private lemma hasDerivAt_log_one_add_invC {u : ℂ} (hu : 0 < u.re) :
    HasDerivAt (fun w : ℂ => Complex.log (1 + 1 / w)) (-(1 / (u * (u + 1)))) u := by
  have hu0 : u ≠ 0 := ne_zero_of_re_pos hu
  have hu1 : u + 1 ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
  have hinv : HasDerivAt (fun w : ℂ => 1 / w) (-(1 / u ^ 2)) u := by
    have h := (hasDerivAt_id u).fun_inv hu0
    refine (h.congr_of_eventuallyEq
      (Eventually.of_forall fun w => by simp [one_div])).congr_deriv ?_
    simp only [id_eq]
    field_simp [hu0]
  have hinner : HasDerivAt (fun w : ℂ => 1 + 1 / w) (-(1 / u ^ 2)) u := hinv.const_add 1
  have hcomp := (Complex.hasDerivAt_log (mem_slitPlane_of_re_pos (one_add_inv_re_pos hu))).comp
    u hinner
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  field_simp [hu0, hu1]

private lemma hasDerivAt_gudermannTermC {u : ℂ} (hu : 0 < u.re) :
    HasDerivAt gudermannTermC (gudermannTermDerivC u) u := by
  have hu0 : u ≠ 0 := ne_zero_of_re_pos hu
  have hu1 : u + 1 ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
  have h1 : HasDerivAt (fun w : ℂ => w + 1 / 2) 1 u := (hasDerivAt_id u).add_const (1 / 2)
  have h2 := hasDerivAt_log_one_add_invC hu
  have hprod := (h1.mul h2).sub_const 1
  refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  unfold gudermannTermDerivC
  field_simp [hu0, hu1]
  ring

private lemma hasDerivAt_gudermannTermDerivC {u : ℂ} (hu : 0 < u.re) :
    HasDerivAt gudermannTermDerivC (gudermannTermDeriv2C u) u := by
  have hu0 : u ≠ 0 := ne_zero_of_re_pos hu
  have hu1 : u + 1 ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
  have h1 := hasDerivAt_log_one_add_invC hu
  have h2 : HasDerivAt (fun w : ℂ => 1 / (2 * w)) (-(1 / (2 * u ^ 2))) u := by
    have h := ((hasDerivAt_id u).const_mul (2 : ℂ)).fun_inv (mul_ne_zero two_ne_zero hu0)
    refine (h.congr_of_eventuallyEq
      (Eventually.of_forall fun w => by simp [one_div])).congr_deriv ?_
    simp only [id_eq]
    field_simp [hu0]
  have h3 : HasDerivAt (fun w : ℂ => 1 / (2 * (w + 1))) (-(1 / (2 * (u + 1) ^ 2))) u := by
    have h := (((hasDerivAt_id u).add_const 1).const_mul (2 : ℂ)).fun_inv
      (mul_ne_zero two_ne_zero hu1)
    refine (h.congr_of_eventuallyEq
      (Eventually.of_forall fun w => by simp [one_div])).congr_deriv ?_
    simp only [id_eq]
    field_simp [hu1]
  refine ((h1.sub h2).sub h3).congr_deriv ?_
  unfold gudermannTermDeriv2C
  field_simp [hu0, hu1]
  ring

private lemma norm_gudermannTermDeriv2C_le {u : ℂ} (hu : 0 < u.re) :
    ‖gudermannTermDeriv2C u‖ ≤ Analytic.gudermannTermDeriv2 u.re := by
  unfold gudermannTermDeriv2C Analytic.gudermannTermDeriv2
  rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, norm_pow]
  have h1 : u.re ≤ ‖u‖ := Complex.re_le_norm u
  have h2 : u.re + 1 ≤ ‖u + 1‖ := by
    simpa [Complex.add_re, Complex.one_re] using Complex.re_le_norm (u + 1)
  have hden : 2 * u.re ^ 2 * (u.re + 1) ^ 2 ≤ 2 * ‖u‖ ^ 2 * ‖u + 1‖ ^ 2 := by
    have hs1 : u.re ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ hu.le h1 2
    have hs2 : (u.re + 1) ^ 2 ≤ ‖u + 1‖ ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
    nlinarith [sq_nonneg u.re, sq_nonneg (u.re + 1)]
  exact one_div_le_one_div_of_le (by positivity) hden

private lemma tendsto_inv_add_ofReal (u : ℂ) :
    Tendsto (fun T : ℝ => 1 / (u + (T : ℂ))) atTop (𝓝 (0 : ℂ)) := by
  refine squeeze_zero_norm' (a := fun T : ℝ => 1 / (T - ‖u‖)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (‖u‖ + 1)] with T hT
    have hT0 : 0 < T := by linarith [norm_nonneg u]
    have hsub_pos : 0 < T - ‖u‖ := by linarith
    have hnorm_ge : T - ‖u‖ ≤ ‖u + (T : ℂ)‖ := by
      have h1 := norm_sub_norm_le (T : ℂ) (-u)
      simp only [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hT0] at h1
      rw [add_comm] at h1
      linarith
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le hsub_pos hnorm_ge
  · exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop (-‖u‖) tendsto_id)

private lemma tendsto_gudermannTermDerivC_shift (u : ℂ) :
    Tendsto (fun T : ℝ => gudermannTermDerivC (u + (T : ℂ))) atTop (𝓝 (0 : ℂ)) := by
  have hinv0 := tendsto_inv_add_ofReal u
  have hinv1 : Tendsto (fun T : ℝ => 1 / (u + (T : ℂ) + 1)) atTop (𝓝 (0 : ℂ)) := by
    have h := tendsto_inv_add_ofReal (u + 1)
    refine h.congr fun T => ?_
    ring_nf
  have hlog : Tendsto (fun T : ℝ => Complex.log (1 + 1 / (u + (T : ℂ)))) atTop (𝓝 (0 : ℂ)) := by
    have hc : ContinuousAt Complex.log (1 : ℂ) :=
      (Complex.hasDerivAt_log (mem_slitPlane_of_re_pos (by norm_num))).continuousAt
    have h1 : Tendsto (fun T : ℝ => (1 : ℂ) + 1 / (u + (T : ℂ))) atTop (𝓝 (1 : ℂ)) := by
      simpa using tendsto_const_nhds.add hinv0
    have h2 : Tendsto (Complex.log ∘ fun T : ℝ => (1 : ℂ) + 1 / (u + (T : ℂ))) atTop (𝓝 (0 : ℂ)) :=
      by simpa [Complex.log_one] using hc.tendsto.comp h1
    exact h2
  have h2 : Tendsto (fun T : ℝ => 1 / (2 * (u + (T : ℂ)))) atTop (𝓝 (0 : ℂ)) := by
    have h := hinv0.const_mul ((2 : ℂ)⁻¹)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  have h3 : Tendsto (fun T : ℝ => 1 / (2 * (u + (T : ℂ) + 1))) atTop (𝓝 (0 : ℂ)) := by
    have h := hinv1.const_mul ((2 : ℂ)⁻¹)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  unfold gudermannTermDerivC
  simpa using (hlog.sub h2).sub h3

private lemma tendsto_gudermannTermC_shift (u : ℂ) :
    Tendsto (fun T : ℝ => gudermannTermC (u + (T : ℂ))) atTop (𝓝 (0 : ℂ)) := by
  refine squeeze_zero_norm' (a := fun T : ℝ => 3 / (T - ‖u‖)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (‖u‖ + 2)] with T hT
    set w : ℂ := u + (T : ℂ)
    have hT0 : 0 < T := by linarith [norm_nonneg u]
    have hsub_pos : 0 < T - ‖u‖ := by linarith
    have hw_ge : T - ‖u‖ ≤ ‖w‖ := by
      have h1 := norm_sub_norm_le (T : ℂ) (-u)
      simp only [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hT0] at h1
      rw [add_comm] at h1
      exact h1
    have hw_ge2 : 2 ≤ ‖w‖ := by linarith
    have hw_pos : 0 < ‖w‖ := by linarith
    have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
    set v : ℂ := 1 / w
    have hv_norm : ‖v‖ = 1 / ‖w‖ := by simp [v]
    have hv_le : ‖v‖ ≤ 1 / 2 := by rw [hv_norm, div_le_iff₀ hw_pos]; linarith
    have hv_lt1 : ‖v‖ < 1 := by linarith
    have htay := Complex.norm_log_sub_logTaylor_le 1 hv_lt1
    have htay_eq : Complex.logTaylor 2 v = v := by
      simp [Complex.logTaylor_succ, Complex.logTaylor_zero]
    rw [htay_eq] at htay
    have hinv_le : (1 - ‖v‖)⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
    have hR : ‖Complex.log (1 + v) - v‖ ≤ 1 / ‖w‖ ^ 2 := by
      refine htay.trans ?_
      have hpow : ‖v‖ ^ (1 + 1) = 1 / ‖w‖ ^ 2 := by rw [hv_norm, one_div_pow]
      have hden : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
      rw [hpow, hden]
      have hnn : 0 ≤ 1 / ‖w‖ ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hinv_le hnn
      linarith
    have hsplit : gudermannTermC w = 1 / (2 * w) + (w + 1 / 2) * (Complex.log (1 + v) - v) := by
      unfold gudermannTermC
      change (w + 1 / 2) * Complex.log (1 + v) - 1 = _
      have hm : (w + 1 / 2) * v - 1 = 1 / (2 * w) := by simp only [v]; field_simp [hw_ne]; ring
      linear_combination hm
    rw [hsplit]
    have h1 : ‖1 / (2 * w)‖ = 1 / (2 * ‖w‖) := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat]
    have hw_half : ‖w + 1 / 2‖ ≤ 2 * ‖w‖ := by
      calc ‖w + 1 / 2‖ ≤ ‖w‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
        _ = ‖w‖ + 1 / 2 := by norm_num
        _ ≤ 2 * ‖w‖ := by linarith
    have h2 : ‖(w + 1 / 2) * (Complex.log (1 + v) - v)‖ ≤ 2 / ‖w‖ := by
      rw [norm_mul]
      calc ‖w + 1 / 2‖ * ‖Complex.log (1 + v) - v‖
          ≤ (2 * ‖w‖) * (1 / ‖w‖ ^ 2) := mul_le_mul hw_half hR (norm_nonneg _) (by positivity)
        _ = 2 / ‖w‖ := by field_simp [hw_pos.ne']
    have h3 : ‖1 / (2 * w) + (w + 1 / 2) * (Complex.log (1 + v) - v)‖ ≤ 3 / ‖w‖ := by
      have := norm_add_le (1 / (2 * w)) ((w + 1 / 2) * (Complex.log (1 + v) - v))
      have hhalf : 1 / (2 * ‖w‖) ≤ 1 / ‖w‖ :=
        div_le_div_of_nonneg_left (by norm_num) hw_pos (by linarith)
      linarith [show 1 / ‖w‖ + 2 / ‖w‖ = 3 / ‖w‖ by ring]
    exact h3.trans (div_le_div_of_nonneg_left (by norm_num) hsub_pos hw_ge)
  · have h : Tendsto (fun T : ℝ => (3 : ℝ) / (T - ‖u‖)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (by simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-‖u‖) tendsto_id)
    exact h

private lemma norm_gudermannTermDerivC_le {u : ℂ} (hu : 0 < u.re) :
    ‖gudermannTermDerivC u‖ ≤ -Analytic.gudermannTermDeriv u.re := by
  have hT : ∀ T : ℝ, 0 ≤ T →
      ‖gudermannTermDerivC (u + (T : ℂ)) - gudermannTermDerivC u‖ ≤
        Analytic.gudermannTermDeriv (u.re + T) - Analytic.gudermannTermDeriv u.re := by
    intro T hT0
    have hderivC : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun s : ℝ => gudermannTermDerivC (u + (s : ℂ)))
          (gudermannTermDeriv2C (u + (t : ℂ))) t := by
      intro t ht
      rw [Set.uIcc_of_le hT0] at ht
      have hre : 0 < (u + (t : ℂ)).re := by simp; linarith [ht.1]
      have hc := (hasDerivAt_gudermannTermDerivC hre).comp_const_add u
      simpa [add_comm] using hc.comp_ofReal
    have hcontC : ContinuousOn (fun t : ℝ => gudermannTermDeriv2C (u + (t : ℂ)))
        (Set.uIcc (0 : ℝ) T) := by
      rw [Set.uIcc_of_le hT0]
      intro t ht
      have hre : 0 < (u + (t : ℂ)).re := by simp; linarith [ht.1]
      have h0 : u + (t : ℂ) ≠ 0 := ne_zero_of_re_pos hre
      have h1 : u + (t : ℂ) + 1 ≠ 0 := ne_zero_of_re_pos (by simp; linarith [ht.1])
      have hden : 2 * (u + (t : ℂ)) ^ 2 * (u + (t : ℂ) + 1) ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 h0)) (pow_ne_zero 2 h1)
      have hc : ContinuousAt (fun s : ℝ => gudermannTermDeriv2C (u + (s : ℂ))) t := by
        unfold gudermannTermDeriv2C
        refine continuousAt_const.div ?_ hden
        have hlin : ContinuousAt (fun s : ℝ => u + (s : ℂ)) t :=
          continuousAt_const.add Complex.continuous_ofReal.continuousAt
        exact (continuousAt_const.mul (hlin.pow 2)).mul ((hlin.add continuousAt_const).pow 2)
      exact hc.continuousWithinAt
    have hftcC : ∫ t in (0 : ℝ)..T, gudermannTermDeriv2C (u + (t : ℂ)) =
        gudermannTermDerivC (u + (T : ℂ)) - gudermannTermDerivC u := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderivC
        (hcontC.intervalIntegrable)
      simpa using h
    have hderivR : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun s : ℝ => Analytic.gudermannTermDeriv (u.re + s))
          (Analytic.gudermannTermDeriv2 (u.re + t)) t := by
      intro t ht
      rw [Set.uIcc_of_le hT0] at ht
      have hre : 0 < u.re + t := by linarith [ht.1]
      have h := (Analytic.hasDerivAt_gudermannTermDeriv hre).comp_const_add u.re
      simpa using h
    have hcontR : ContinuousOn (fun t : ℝ => Analytic.gudermannTermDeriv2 (u.re + t))
        (Set.uIcc (0 : ℝ) T) := by
      rw [Set.uIcc_of_le hT0]
      intro t ht
      have hre : 0 < u.re + t := by linarith [ht.1]
      have hc : ContinuousAt (fun s : ℝ => Analytic.gudermannTermDeriv2 (u.re + s)) t := by
        unfold Analytic.gudermannTermDeriv2
        refine continuousAt_const.div ?_ (by positivity)
        have hlin : ContinuousAt (fun s : ℝ => u.re + s) t :=
          continuousAt_const.add continuousAt_id
        exact (continuousAt_const.mul (hlin.pow 2)).mul ((hlin.add continuousAt_const).pow 2)
      exact hc.continuousWithinAt
    have hftcR : ∫ t in (0 : ℝ)..T, Analytic.gudermannTermDeriv2 (u.re + t) =
        Analytic.gudermannTermDeriv (u.re + T) - Analytic.gudermannTermDeriv u.re := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderivR
        (hcontR.intervalIntegrable)
      simpa using h
    rw [← hftcC, ← hftcR]
    refine (intervalIntegral.norm_integral_le_integral_norm hT0).trans ?_
    refine intervalIntegral.integral_mono_on hT0 (hcontC.norm.intervalIntegrable)
      (hcontR.intervalIntegrable) fun t ht => ?_
    have hre : 0 < (u + (t : ℂ)).re := by simp; linarith [ht.1]
    simpa [Complex.add_re, Complex.ofReal_re] using norm_gudermannTermDeriv2C_le hre
  have hlhs : Tendsto (fun T : ℝ => ‖gudermannTermDerivC (u + (T : ℂ)) - gudermannTermDerivC u‖)
      atTop (𝓝 ‖gudermannTermDerivC u‖) := by
    have h := ((tendsto_gudermannTermDerivC_shift u).sub
      (tendsto_const_nhds (x := gudermannTermDerivC u))).norm
    simpa using h
  have hrhs : Tendsto (fun T : ℝ => Analytic.gudermannTermDeriv (u.re + T) -
      Analytic.gudermannTermDeriv u.re) atTop (𝓝 (-Analytic.gudermannTermDeriv u.re)) := by
    have hshift : Tendsto (fun T : ℝ => u.re + T) atTop atTop :=
      tendsto_atTop_add_const_left atTop u.re tendsto_id
    have h := (Analytic.tendsto_gudermannTermDeriv_atTop.comp hshift).sub
      (tendsto_const_nhds (x := Analytic.gudermannTermDeriv u.re))
    simpa using h
  exact le_of_tendsto_of_tendsto hlhs hrhs (eventually_ge_atTop (0 : ℝ) |>.mono hT)

private lemma norm_gudermannTermC_le {u : ℂ} (hu : 0 < u.re) :
    ‖gudermannTermC u‖ ≤ Analytic.gudermannTerm u.re := by
  have hT : ∀ T : ℝ, 0 ≤ T →
      ‖gudermannTermC (u + (T : ℂ)) - gudermannTermC u‖ ≤
        Analytic.gudermannTerm u.re - Analytic.gudermannTerm (u.re + T) := by
    intro T hT0
    have hderivC : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun s : ℝ => gudermannTermC (u + (s : ℂ)))
          (gudermannTermDerivC (u + (t : ℂ))) t := by
      intro t ht
      rw [Set.uIcc_of_le hT0] at ht
      have hre : 0 < (u + (t : ℂ)).re := by simp; linarith [ht.1]
      have hc := (hasDerivAt_gudermannTermC hre).comp_const_add u
      simpa [add_comm] using hc.comp_ofReal
    have hcontC : ContinuousOn (fun t : ℝ => gudermannTermDerivC (u + (t : ℂ)))
        (Set.uIcc (0 : ℝ) T) := by
      rw [Set.uIcc_of_le hT0]
      intro t ht
      have hre : 0 < (u + (t : ℂ)).re := by simp; linarith [ht.1]
      have hc := ((hasDerivAt_gudermannTermDerivC hre).comp_const_add u).comp_ofReal
      simpa [add_comm] using hc.continuousAt.continuousWithinAt
    have hftcC : ∫ t in (0 : ℝ)..T, gudermannTermDerivC (u + (t : ℂ)) =
        gudermannTermC (u + (T : ℂ)) - gudermannTermC u := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderivC
        (hcontC.intervalIntegrable)
      simpa using h
    have hderivR : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun s : ℝ => -Analytic.gudermannTerm (u.re + s))
          (-Analytic.gudermannTermDeriv (u.re + t)) t := by
      intro t ht
      rw [Set.uIcc_of_le hT0] at ht
      have hre : 0 < u.re + t := by linarith [ht.1]
      exact ((Analytic.hasDerivAt_gudermannTerm hre).comp_const_add u.re).fun_neg
    have hcontR : ContinuousOn (fun t : ℝ => -Analytic.gudermannTermDeriv (u.re + t))
        (Set.uIcc (0 : ℝ) T) := by
      rw [Set.uIcc_of_le hT0]
      intro t ht
      have hre : 0 < u.re + t := by linarith [ht.1]
      have h := ((Analytic.hasDerivAt_gudermannTermDeriv hre).comp t
        ((hasDerivAt_id t).const_add u.re)).neg
      exact h.continuousAt.continuousWithinAt
    have hftcR : ∫ t in (0 : ℝ)..T, -Analytic.gudermannTermDeriv (u.re + t) =
        Analytic.gudermannTerm u.re - Analytic.gudermannTerm (u.re + T) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderivR
        (hcontR.intervalIntegrable)
      simpa [sub_eq_add_neg, add_comm] using h
    rw [← hftcC, ← hftcR]
    refine (intervalIntegral.norm_integral_le_integral_norm hT0).trans ?_
    refine intervalIntegral.integral_mono_on hT0 (hcontC.norm.intervalIntegrable)
      (hcontR.intervalIntegrable) fun t ht => ?_
    have hre : 0 < (u + (t : ℂ)).re := by simp; linarith [ht.1]
    simpa [Complex.add_re, Complex.ofReal_re] using norm_gudermannTermDerivC_le hre
  have hlhs : Tendsto (fun T : ℝ => ‖gudermannTermC (u + (T : ℂ)) - gudermannTermC u‖)
      atTop (𝓝 ‖gudermannTermC u‖) := by
    have h := ((tendsto_gudermannTermC_shift u).sub
      (tendsto_const_nhds (x := gudermannTermC u))).norm
    simpa using h
  have hrhs : Tendsto (fun T : ℝ => Analytic.gudermannTerm u.re -
      Analytic.gudermannTerm (u.re + T)) atTop (𝓝 (Analytic.gudermannTerm u.re)) := by
    have hshift : Tendsto (fun T : ℝ => u.re + T) atTop atTop :=
      tendsto_atTop_add_const_left atTop u.re tendsto_id
    have h := (tendsto_const_nhds (x := Analytic.gudermannTerm u.re)).sub
      (Analytic.tendsto_gudermannTerm_atTop.comp hshift)
    simpa using h
  exact le_of_tendsto_of_tendsto hlhs hrhs (eventually_ge_atTop (0 : ℝ) |>.mono hT)

private lemma hasSum_gudermannBoundDeriv2_shift {y : ℝ} (hy : 0 < y) :
    HasSum (fun k : ℕ => Analytic.gudermannBoundDeriv2 (y + (k : ℝ))) (1 / (6 * y ^ 3)) := by
  have hnn : ∀ k : ℕ, 0 ≤ Analytic.gudermannBoundDeriv2 (y + (k : ℝ)) := fun k => by
    unfold Analytic.gudermannBoundDeriv2
    have h1 : 0 < (y + (k : ℝ)) ^ 3 := by positivity
    have h2 : (y + (k : ℝ)) ^ 3 ≤ (y + (k : ℝ) + 1) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hsum : ∀ N : ℕ, (∑ k ∈ Finset.range N, Analytic.gudermannBoundDeriv2 (y + (k : ℝ))) =
      1 / (6 * y ^ 3) - 1 / (6 * (y + (N : ℝ)) ^ 3) := fun N => by
    let a : ℕ → ℝ := fun k => 1 / (6 * (y + (k : ℝ)) ^ 3)
    have hstep : ∀ k : ℕ, Analytic.gudermannBoundDeriv2 (y + (k : ℝ)) = a k - a (k + 1) :=
      fun k => by
        simp only [Analytic.gudermannBoundDeriv2, a, Nat.cast_add, Nat.cast_one, add_assoc]
    simp_rw [hstep, Finset.sum_range_sub']
    simp [a]
  simp_rw [hsum]
  have hzero : Tendsto (fun N : ℕ => 1 / (6 * (y + (N : ℝ)) ^ 3)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    refine Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 6) ?_
    exact (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp
      (tendsto_atTop_add_const_left atTop y tendsto_natCast_atTop_atTop)
  simpa using tendsto_const_nhds.sub hzero

private lemma summable_gudermannTermC_shift {u : ℂ} (hu : 0 < u.re) :
    Summable (fun k : ℕ => ‖gudermannTermC (u + (k : ℂ))‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => by
      have hre : 0 < (u + (k : ℂ)).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) k]
      simpa [Complex.add_re, Complex.natCast_re] using norm_gudermannTermC_le hre)
    (Analytic.summable_gudermannTerm_shift hu)

private lemma summable_gudermannTermDerivC_shift {u : ℂ} (hu : 0 < u.re) :
    Summable (fun k : ℕ => ‖gudermannTermDerivC (u + (k : ℂ))‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => by
      have hre : 0 < (u + (k : ℂ)).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) k]
      simpa [Complex.add_re, Complex.natCast_re] using norm_gudermannTermDerivC_le hre)
    (Analytic.summable_gudermannTermDeriv_shift hu).neg

private lemma summable_gudermannTermDeriv2C_shift {u : ℂ} (hu : 0 < u.re) :
    Summable (fun k : ℕ => ‖gudermannTermDeriv2C (u + (k : ℂ))‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => by
      have hre : 0 < (u + (k : ℂ)).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) k]
      have h1 := norm_gudermannTermDeriv2C_le hre
      have h2 := Analytic.gudermannTermDeriv2_lt_gudermannBoundDeriv2 hre
      simpa [Complex.add_re, Complex.natCast_re] using h1.trans h2.le)
    (hasSum_gudermannBoundDeriv2_shift hu).summable

/-- Sharp Binet–Gudermann upper bound `‖binetJC u‖ ≤ 1 / (12 * u.re)` on `{u : ℂ | 0 < u.re}`. -/
lemma norm_binetJC_le {u : ℂ} (hu : 0 < u.re) : ‖binetJC u‖ ≤ 1 / (12 * u.re) := by
  have hsn := summable_gudermannTermC_shift hu
  have hreal := Analytic.summable_gudermannTerm_shift hu
  calc ‖binetJC u‖ ≤ ∑' k : ℕ, ‖gudermannTermC (u + (k : ℂ))‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' k : ℕ, Analytic.gudermannTerm (u.re + (k : ℝ)) :=
        hsn.tsum_le_tsum (fun k => by
          have hre : 0 < (u + (k : ℂ)).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) k]
          simpa [Complex.add_re, Complex.natCast_re] using norm_gudermannTermC_le hre) hreal
    _ = Analytic.binetJ u.re := rfl
    _ ≤ 1 / (12 * u.re) := (Analytic.binetJ_lt hu).le

private lemma isPreconnected_re_gt (y₀ : ℝ) : IsPreconnected {z : ℂ | y₀ < z.re} := by
  refine Convex.isPreconnected ?_
  intro x hx y hy a b ha hb hab
  change y₀ < (a • x + b • y).re
  have hx' : y₀ < x.re := hx
  have hy' : y₀ < y.re := hy
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; linarith
  · have h1 : a * y₀ < a * x.re := mul_lt_mul_of_pos_left hx' ha'
    have h2 : b * y₀ ≤ b * y.re := mul_le_mul_of_nonneg_left hy'.le hb
    have h3 : a * y₀ + b * y₀ = y₀ := by rw [← add_mul, hab, one_mul]
    linarith

private lemma hasDerivAt_binetJC {u : ℂ} (hu : 0 < u.re) :
    HasDerivAt binetJC (∑' k : ℕ, gudermannTermDerivC (u + (k : ℂ))) u := by
  set y₀ : ℝ := u.re / 2
  have hy₀ : 0 < y₀ := by positivity
  set c : ℝ := min y₀ 1
  have hc_pos : 0 < c := lt_min hy₀ zero_lt_one
  have hc_le1 : c ≤ 1 := min_le_right y₀ 1
  have hc_ley₀ : c ≤ y₀ := min_le_left y₀ 1
  have hU_open : IsOpen {z : ℂ | y₀ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected {z : ℂ | y₀ < z.re} := isPreconnected_re_gt y₀
  have hu_mem : u ∈ {z : ℂ | y₀ < z.re} := by simp [y₀]; linarith
  have hu_summ : Summable (fun k : ℕ => (1 / (12 * c ^ 2)) * (1 / ((k : ℝ) + 1) ^ 2)) :=
    (Analytic.summable_one_div_succ_pow (p := 2) (by norm_num)).mul_left (1 / (12 * c ^ 2))
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (k : ℕ) (z : ℂ) => gudermannTermC (z + (k : ℂ)))
    (g' := fun (k : ℕ) (z : ℂ) => gudermannTermDerivC (z + (k : ℂ)))
    hu_summ hU_open hU_conn (fun k z hz => ?_) (fun k z hz => ?_) hu_mem
    (summable_gudermannTermC_shift hu).of_norm hu_mem
  · have hzre : 0 < (z + (k : ℂ)).re := by
      have : y₀ < z.re := hz
      simp; linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (hasDerivAt_gudermannTermC hzre).comp_add_const z (k : ℂ)
  · have hzgt : y₀ < z.re := hz
    have hzre : 0 < (z + (k : ℂ)).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 := norm_gudermannTermDerivC_le hzre
    have h2 := Analytic.gudermannBoundDeriv_lt_gudermannTermDeriv hzre
    have h3 : -Analytic.gudermannBoundDeriv (z.re + (k : ℝ)) ≤
        1 / (12 * (z.re + (k : ℝ)) ^ 2) := by
      unfold Analytic.gudermannBoundDeriv
      have : 0 ≤ 1 / (12 * (z.re + (k : ℝ) + 1) ^ 2) := by positivity
      linarith
    have hlin : c * ((k : ℝ) + 1) ≤ z.re + (k : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hsq : (c * ((k : ℝ) + 1)) ^ 2 ≤ (z.re + (k : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlin 2
    simp only [Complex.add_re, Complex.natCast_re] at h1 h2
    calc ‖gudermannTermDerivC (z + (k : ℂ))‖
        ≤ -Analytic.gudermannTermDeriv (z.re + (k : ℝ)) := h1
      _ ≤ -Analytic.gudermannBoundDeriv (z.re + (k : ℝ)) := by linarith
      _ ≤ 1 / (12 * (z.re + (k : ℝ)) ^ 2) := h3
      _ ≤ 1 / (12 * (c * ((k : ℝ) + 1)) ^ 2) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = 1 / (12 * c ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by field_simp

private lemma hasDerivAt_deriv_binetJC {u : ℂ} (hu : 0 < u.re) :
    HasDerivAt (deriv binetJC) (∑' k : ℕ, gudermannTermDeriv2C (u + (k : ℂ))) u := by
  set y₀ : ℝ := u.re / 2
  have hy₀ : 0 < y₀ := by positivity
  set c : ℝ := min y₀ 1
  have hc_pos : 0 < c := lt_min hy₀ zero_lt_one
  have hc_le1 : c ≤ 1 := min_le_right y₀ 1
  have hc_ley₀ : c ≤ y₀ := min_le_left y₀ 1
  have hU_open : IsOpen {z : ℂ | y₀ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected {z : ℂ | y₀ < z.re} := isPreconnected_re_gt y₀
  have hu_mem : u ∈ {z : ℂ | y₀ < z.re} := by simp [y₀]; linarith
  have hu_summ : Summable (fun k : ℕ => (1 / c ^ 2) * (1 / ((k : ℝ) + 1) ^ 2)) :=
    (Analytic.summable_one_div_succ_pow (p := 2) (by norm_num)).mul_left (1 / c ^ 2)
  have hd : HasDerivAt (fun z : ℂ => ∑' k : ℕ, gudermannTermDerivC (z + (k : ℂ)))
      (∑' k : ℕ, gudermannTermDeriv2C (u + (k : ℂ))) u := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (k : ℕ) (z : ℂ) => gudermannTermDerivC (z + (k : ℂ)))
      (g' := fun (k : ℕ) (z : ℂ) => gudermannTermDeriv2C (z + (k : ℂ)))
      hu_summ hU_open hU_conn (fun k z hz => ?_) (fun k z hz => ?_) hu_mem
      (summable_gudermannTermDerivC_shift hu).of_norm hu_mem
    · have hzre : 0 < (z + (k : ℂ)).re := by
        have : y₀ < z.re := hz
        simp; linarith [Nat.cast_nonneg (α := ℝ) k]
      exact (hasDerivAt_gudermannTermDerivC hzre).comp_add_const z (k : ℂ)
    · have hzgt : y₀ < z.re := hz
      have hzre : 0 < (z + (k : ℂ)).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) k]
      have h1 := norm_gudermannTermDeriv2C_le hzre
      simp only [Complex.add_re, Complex.natCast_re, Analytic.gudermannTermDeriv2] at h1
      have hlin : c * ((k : ℝ) + 1) ≤ z.re + (k : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hsq : (c * ((k : ℝ) + 1)) ^ 2 ≤ (z.re + (k : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlin 2
      have hge1 : 1 ≤ 2 * (z.re + (k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hden : (c * ((k : ℝ) + 1)) ^ 2 ≤
          2 * (z.re + (k : ℝ)) ^ 2 * (z.re + (k : ℝ) + 1) ^ 2 := by
        nlinarith [sq_nonneg (z.re + (k : ℝ))]
      calc ‖gudermannTermDeriv2C (z + (k : ℂ))‖
          ≤ 1 / (2 * (z.re + (k : ℝ)) ^ 2 * (z.re + (k : ℝ) + 1) ^ 2) := h1
        _ ≤ 1 / (c * ((k : ℝ) + 1)) ^ 2 := one_div_le_one_div_of_le (by positivity) hden
        _ = 1 / c ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) := by field_simp
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hu] with z hz
  exact (hasDerivAt_binetJC hz).deriv

/-- Holomorphy of `binetJC` on the entire open right half-plane `{u : ℂ | 0 < u.re}`. -/
lemma differentiableOn_binetJC : DifferentiableOn ℂ binetJC {u : ℂ | 0 < u.re} := fun _ hu =>
  (hasDerivAt_binetJC hu).differentiableAt.differentiableWithinAt

/-- Sharp first-derivative bound `‖deriv binetJC u‖ ≤ 1 / (12 * u.re ^ 2)` on `{u : ℂ | 0 < u.re}`.
-/
lemma norm_deriv_binetJC_le {u : ℂ} (hu : 0 < u.re) :
    ‖deriv binetJC u‖ ≤ 1 / (12 * u.re ^ 2) := by
  rw [(hasDerivAt_binetJC hu).deriv]
  have hsn := summable_gudermannTermDerivC_shift hu
  have hreal := (Analytic.summable_gudermannTermDeriv_shift hu).neg
  calc ‖∑' k : ℕ, gudermannTermDerivC (u + (k : ℂ))‖
      ≤ ∑' k : ℕ, ‖gudermannTermDerivC (u + (k : ℂ))‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' k : ℕ, -Analytic.gudermannTermDeriv (u.re + (k : ℝ)) :=
        hsn.tsum_le_tsum (fun k => by
          have hre : 0 < (u + (k : ℂ)).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) k]
          simpa [Complex.add_re, Complex.natCast_re] using norm_gudermannTermDerivC_le hre) hreal
    _ = -Analytic.binetJDeriv u.re := by unfold Analytic.binetJDeriv; rw [tsum_neg]
    _ ≤ 1 / (12 * u.re ^ 2) := by linarith [Analytic.neg_inv_lt_binetJDeriv hu]

/-- Sharp Binet trigamma bound `‖deriv (deriv binetJC) u‖ ≤ 1 / (6 * u.re ^ 3)` on
`{u : ℂ | 0 < u.re}`. -/
lemma norm_deriv2_binetJC_le {u : ℂ} (hu : 0 < u.re) :
    ‖deriv (deriv binetJC) u‖ ≤ 1 / (6 * u.re ^ 3) := by
  rw [(hasDerivAt_deriv_binetJC hu).deriv]
  have hsn := summable_gudermannTermDeriv2C_shift hu
  have hbd := hasSum_gudermannBoundDeriv2_shift hu
  calc ‖∑' k : ℕ, gudermannTermDeriv2C (u + (k : ℂ))‖
      ≤ ∑' k : ℕ, ‖gudermannTermDeriv2C (u + (k : ℂ))‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' k : ℕ, Analytic.gudermannBoundDeriv2 (u.re + (k : ℝ)) :=
        hsn.tsum_le_tsum (fun k => by
          have hre : 0 < (u + (k : ℂ)).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) k]
          have h1 := norm_gudermannTermDeriv2C_le hre
          have h2 := Analytic.gudermannTermDeriv2_lt_gudermannBoundDeriv2 hre
          simpa [Complex.add_re, Complex.natCast_re] using h1.trans h2.le) hbd.summable
    _ = 1 / (6 * u.re ^ 3) := hbd.tsum_eq

private lemma hasDerivAt_logFactC {z : ℂ} (hz : -1 < z.re) :
    HasDerivAt logFactC
      (Complex.log (z + 1) - 1 / (2 * (z + 1)) + deriv binetJC (z + 1)) z := by
  have hz1 : 0 < (z + 1).re := by simp; linarith
  have hz1_ne : z + 1 ≠ 0 := ne_zero_of_re_pos hz1
  have hshift : HasDerivAt (fun w : ℂ => w + 1) 1 z := (hasDerivAt_id z).add_const 1
  have hlog : HasDerivAt (fun w : ℂ => Complex.log (w + 1)) (1 / (z + 1)) z := by
    have h := (Complex.hasDerivAt_log (mem_slitPlane_of_re_pos hz1)).comp z hshift
    exact h.congr_deriv (by simp [one_div])
  have hprod : HasDerivAt (fun w : ℂ => (w + 1 / 2) * Complex.log (w + 1))
      (1 * Complex.log (z + 1) + (z + 1 / 2) * (1 / (z + 1))) z :=
    ((hasDerivAt_id z).add_const (1 / 2)).mul hlog
  have hJ : HasDerivAt (fun w : ℂ => binetJC (w + 1)) (deriv binetJC (z + 1)) z := by
    have h := (hasDerivAt_binetJC hz1).comp_add_const z (1 : ℂ)
    rw [← (hasDerivAt_binetJC hz1).deriv] at h
    exact h
  have hfull := ((hprod.sub hshift).add hJ).add_const ((1 - Analytic.binetJ 1 : ℝ) : ℂ)
  refine hfull.congr_deriv ?_
  field_simp [hz1_ne]
  ring

private lemma hasDerivAt_deriv_logFactC {z : ℂ} (hz : -1 < z.re) :
    HasDerivAt (deriv logFactC)
      (1 / (z + 1) + 1 / (2 * (z + 1) ^ 2) + deriv (deriv binetJC) (z + 1)) z := by
  have hz1 : 0 < (z + 1).re := by simp; linarith
  have hz1_ne : z + 1 ≠ 0 := ne_zero_of_re_pos hz1
  have hshift : HasDerivAt (fun w : ℂ => w + 1) 1 z := (hasDerivAt_id z).add_const 1
  have hlog : HasDerivAt (fun w : ℂ => Complex.log (w + 1)) (1 / (z + 1)) z := by
    have h := (Complex.hasDerivAt_log (mem_slitPlane_of_re_pos hz1)).comp_add_const z (1 : ℂ)
    exact h.congr_deriv (by simp [one_div])
  have hinv : HasDerivAt (fun w : ℂ => 1 / (2 * (w + 1))) (-(1 / (2 * (z + 1) ^ 2))) z := by
    have h := (hshift.const_mul (2 : ℂ)).fun_inv (mul_ne_zero two_ne_zero hz1_ne)
    refine (h.congr_of_eventuallyEq
      (Eventually.of_forall fun w => by simp [one_div])).congr_deriv ?_
    field_simp [hz1_ne]
  have hJ : HasDerivAt (fun w : ℂ => deriv binetJC (w + 1)) (deriv (deriv binetJC) (z + 1)) z := by
    have h := (hasDerivAt_deriv_binetJC hz1).comp_add_const z (1 : ℂ)
    rw [← (hasDerivAt_deriv_binetJC hz1).deriv] at h
    exact h
  have hd : HasDerivAt
      (fun w : ℂ => Complex.log (w + 1) - 1 / (2 * (w + 1)) + deriv binetJC (w + 1))
      (1 / (z + 1) + 1 / (2 * (z + 1) ^ 2) + deriv (deriv binetJC) (z + 1)) z := by
    refine ((hlog.sub hinv).add hJ).congr_deriv ?_
    ring
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
  exact (hasDerivAt_logFactC hw).deriv

/-- Holomorphy of `logFactC` on `{z : ℂ | -1 < z.re}`. -/
lemma differentiableOn_logFactC : DifferentiableOn ℂ logFactC {z : ℂ | -1 < z.re} := fun _ hz =>
  (hasDerivAt_logFactC hz).differentiableAt.differentiableWithinAt

/-- Agreement of `logFactC` with `Analytic.logFact` on real `x > -1`. -/
lemma logFactC_ofReal {x : ℝ} (hx : -1 < x) :
    logFactC (x : ℂ) = (Analytic.logFact x : ℂ) := by
  have hx1 : 0 < x + 1 := by linarith
  have hJ : binetJC ((x : ℂ) + 1) = (Analytic.binetJ (x + 1) : ℂ) := by
    unfold binetJC Analytic.binetJ
    have hterm : ∀ k : ℕ, gudermannTermC (((x : ℂ) + 1) + (k : ℂ)) =
        ((Analytic.gudermannTerm (x + 1 + (k : ℝ)) : ℝ) : ℂ) := fun k => by
      unfold gudermannTermC Analytic.gudermannTerm
      have hpos : 0 < 1 + 1 / (x + 1 + (k : ℝ)) := by positivity
      have hcast : (1 + 1 / (((x : ℂ) + 1) + (k : ℂ))) =
          ((1 + 1 / (x + 1 + (k : ℝ)) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, ← Complex.ofReal_log hpos.le]
      push_cast; ring
    simp_rw [hterm]
    exact (Complex.ofReal_tsum _).symm
  unfold logFactC Analytic.logFact Analytic.logGamma Analytic.stirlingMain
  rw [hJ, show ((x : ℂ) + 1) = ((x + 1 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log hx1.le]
  simp only [Real.log_one]
  push_cast
  ring

/-! ## Section 2: Faulhaber–Bernoulli Polynomials `faulhaberCoeff` -/

private lemma abs_bernoulli_le_factorial (n : ℕ) :
    |(bernoulli n : ℝ)| ≤ (n.factorial : ℝ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp [bernoulli_zero]
    · norm_num [bernoulli_one]
    · set N : ℕ := m + 2
      have hsumQ := sum_bernoulli (N + 1)
      have hne1 : N + 1 ≠ 1 := by omega
      rw [if_neg hne1, Finset.sum_range_succ, Nat.choose_succ_self_right] at hsumQ
      have hsumR : (∑ k ∈ Finset.range N, (((N + 1).choose k : ℕ) : ℝ) * (bernoulli k : ℝ)) +
          ((N + 1 : ℕ) : ℝ) * (bernoulli N : ℝ) = 0 := by
        have h := congrArg (fun q : ℚ => (q : ℝ)) hsumQ
        push_cast at h ⊢
        exact h
      have hmul : ((N + 1 : ℕ) : ℝ) * (bernoulli N : ℝ) =
          -∑ k ∈ Finset.range N, (((N + 1).choose k : ℕ) : ℝ) * (bernoulli k : ℝ) := by
        linarith
      have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have habs : ((N + 1 : ℕ) : ℝ) * |(bernoulli N : ℝ)| ≤
          ∑ k ∈ Finset.range N, (((N + 1).choose k : ℕ) : ℝ) * (k.factorial : ℝ) := by
        calc ((N + 1 : ℕ) : ℝ) * |(bernoulli N : ℝ)|
            = |((N + 1 : ℕ) : ℝ) * (bernoulli N : ℝ)| := by
              rw [abs_mul, abs_of_pos hN1_pos]
          _ = |∑ k ∈ Finset.range N, (((N + 1).choose k : ℕ) : ℝ) * (bernoulli k : ℝ)| := by
              rw [hmul, abs_neg]
          _ ≤ ∑ k ∈ Finset.range N, |(((N + 1).choose k : ℕ) : ℝ) * (bernoulli k : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range N, (((N + 1).choose k : ℕ) : ℝ) * (k.factorial : ℝ) := by
              refine Finset.sum_le_sum fun k hk => ?_
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              exact mul_le_mul_of_nonneg_left (ih k (Finset.mem_range.mp hk)) (Nat.cast_nonneg _)
      have hterm : ∀ k ∈ Finset.range N,
          (((N + 1).choose k : ℕ) : ℝ) * (k.factorial : ℝ) =
            ((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ) * (1 / ((N + 1 - k).factorial : ℝ)) := by
        intro k hk
        have hkN : k ≤ N + 1 := by have := Finset.mem_range.mp hk; omega
        have hch : (((N + 1).choose k : ℕ) : ℝ) * (k.factorial : ℝ) *
            ((N + 1 - k).factorial : ℝ) = ((N + 1).factorial : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkN
        have hfac : ((N + 1).factorial : ℝ) = ((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hne : ((N + 1 - k).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [hfac] at hch
        field_simp [hne]
        linarith
      have hsum_eq : (∑ k ∈ Finset.range N, (((N + 1).choose k : ℕ) : ℝ) * (k.factorial : ℝ)) =
          ((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ) *
            ∑ k ∈ Finset.range N, (1 / ((N + 1 - k).factorial : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl hterm
      have htail_le : (∑ k ∈ Finset.range N, (1 / ((N + 1 - k).factorial : ℝ))) ≤ 1 := by
        have hrefl : (∑ k ∈ Finset.range N, (1 / ((N + 1 - k).factorial : ℝ))) =
            ∑ k ∈ Finset.range N, (1 / ((k + 2).factorial : ℝ)) := by
          rw [← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' : k < N := Finset.mem_range.mp hk
          rw [show N + 1 - (N - 1 - k) = k + 2 by omega]
        rw [hrefl]
        have htele : (∑ k ∈ Finset.range N,
            (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ))) =
            1 - 1 / ((N + 1 : ℕ) : ℝ) := by
          let a : ℕ → ℝ := fun k => 1 / ((k + 1 : ℕ) : ℝ)
          have hst : ∀ k : ℕ, 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) = a k - a (k + 1) :=
            fun _ => rfl
          simp_rw [hst, Finset.sum_range_sub']
          simp [a]
        have hle_sum : (∑ k ∈ Finset.range N, (1 / ((k + 2).factorial : ℝ))) ≤
            ∑ k ∈ Finset.range N, (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have heq : 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) =
              1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
            have h1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have h2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [h1, h2]
            push_cast
            ring
          rw [heq]
          refine one_div_le_one_div_of_le (by positivity) ?_
          have hfac_ge : (k + 1) * (k + 2) ≤ (k + 2).factorial := by
            have hkpos : 1 ≤ k.factorial := Nat.factorial_pos k
            have h1 : (k + 2).factorial = (k + 2) * ((k + 1) * k.factorial) := by
              rw [Nat.factorial_succ, Nat.factorial_succ]
            rw [h1]
            nlinarith
          exact_mod_cast hfac_ge
        have hposN : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
        linarith
      rw [hsum_eq] at habs
      have hfac_nn : (0 : ℝ) ≤ (N.factorial : ℝ) := Nat.cast_nonneg _
      have hprod : ((N + 1 : ℕ) : ℝ) * |(bernoulli N : ℝ)| ≤
          ((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ) := by
        calc ((N + 1 : ℕ) : ℝ) * |(bernoulli N : ℝ)|
            ≤ ((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ) *
                ∑ k ∈ Finset.range N, (1 / ((N + 1 - k).factorial : ℝ)) := habs
          _ ≤ ((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left htail_le (mul_nonneg hN1_pos.le hfac_nn)
          _ = ((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ) := mul_one _
      exact le_of_mul_le_mul_left hprod hN1_pos

/-- Rational Faulhaber–Bernoulli polynomial `(B_{r+1}(X) - B_{r+1}(0)) / (r (r + 1) X)`. -/
noncomputable def faulhaberCoeffQ (r : ℕ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range (r + 1),
    Polynomial.monomial i
      ((Polynomial.bernoulli (r + 1)).coeff (i + 1) / ((r : ℚ) * ((r : ℚ) + 1)))

/-- The degree-`r` Faulhaber–Bernoulli polynomial
`c_r(z) = (B_{r+1}(z) - B_{r+1}(0)) / (r (r + 1) z)`. -/
noncomputable def faulhaberCoeff (r : ℕ) : Polynomial ℂ :=
  (faulhaberCoeffQ r).map (algebraMap ℚ ℂ)

private lemma coeff_faulhaberCoeffQ (r i : ℕ) :
    (faulhaberCoeffQ r).coeff i =
      if i ≤ r then (Polynomial.bernoulli (r + 1)).coeff (i + 1) / ((r : ℚ) * ((r : ℚ) + 1))
      else 0 := by
  unfold faulhaberCoeffQ
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  split_ifs with hi
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi; simp [hbi]
    · intro hi'; exact absurd (Finset.mem_range.mpr (by omega)) hi'
  · refine Finset.sum_eq_zero fun b hb => ?_
    have hbr : b ≤ r := by have := Finset.mem_range.mp hb; omega
    have hbi : b ≠ i := by omega
    simp [hbi]

private lemma X_mul_faulhaberCoeffQ {r : ℕ} (hr : 1 ≤ r) :
    Polynomial.X * (Polynomial.C ((r : ℚ) * ((r : ℚ) + 1)) * faulhaberCoeffQ r) =
      Polynomial.bernoulli (r + 1) - Polynomial.C (bernoulli (r + 1)) := by
  have hr_ne : (r : ℚ) * ((r : ℚ) + 1) ≠ 0 := by
    have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hr1 : (r : ℚ) + 1 ≠ 0 := by positivity
    exact mul_ne_zero hr0 hr1
  ext k
  cases k with
  | zero =>
    simp [Polynomial.coeff_bernoulli]
  | succ i =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, coeff_faulhaberCoeffQ,
      Polynomial.coeff_sub, Polynomial.coeff_C_succ, sub_zero]
    split_ifs with hi
    · field_simp [hr_ne]
    · rw [mul_zero, Polynomial.coeff_bernoulli, if_neg (by omega)]

/-- Exact evaluation of `faulhaberCoeff r` at positive natural numbers `m ≥ 1`:
`(faulhaberCoeff r).eval (m : ℂ) = (∑ j ∈ Finset.range m, (j : ℂ) ^ r) / ((r : ℂ) * (m : ℂ))`. -/
lemma eval_faulhaberCoeff_nat {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    (faulhaberCoeff r).eval (m : ℂ) =
      (∑ j ∈ Finset.range m, (j : ℂ) ^ r) / ((r : ℂ) * (m : ℂ)) := by
  have hQ : (faulhaberCoeffQ r).eval (m : ℚ) =
      (∑ j ∈ Finset.range m, (j : ℚ) ^ r) / ((r : ℚ) * (m : ℚ)) := by
    have hev := congrArg (Polynomial.eval (m : ℚ)) (X_mul_faulhaberCoeffQ hr)
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_sub] at hev
    have hpow := Polynomial.sum_range_pow_eq_bernoulli_sub m r
    have hmul : ((m : ℚ) * ((r : ℚ) * ((r : ℚ) + 1)) * (faulhaberCoeffQ r).eval (m : ℚ)) =
        ((r : ℚ) + 1) * ∑ j ∈ Finset.range m, (j : ℚ) ^ r := by
      have h1 : (m : ℚ) * ((r : ℚ) * ((r : ℚ) + 1) * (faulhaberCoeffQ r).eval (m : ℚ)) =
          ((r : ℚ) + 1) * ∑ j ∈ Finset.range m, (j : ℚ) ^ r := by
        rw [hev, ← hpow]
      linarith
    have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hr1 : (r : ℚ) + 1 ≠ 0 := by positivity
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [eq_div_iff (mul_ne_zero hr0 hm0)]
    have hcancel : ((r : ℚ) + 1) * ((faulhaberCoeffQ r).eval (m : ℚ) * ((r : ℚ) * (m : ℚ))) =
        ((r : ℚ) + 1) * ∑ j ∈ Finset.range m, (j : ℚ) ^ r := by
      linarith
    exact mul_left_cancel₀ hr1 hcancel
  have hmap : (faulhaberCoeff r).eval (m : ℂ) = (((faulhaberCoeffQ r).eval (m : ℚ) : ℚ) : ℂ) := by
    unfold faulhaberCoeff
    have hmC : (m : ℂ) = algebraMap ℚ ℂ (m : ℚ) := by simp
    rw [hmC, Polynomial.eval_map_apply]
    rfl
  rw [hmap, hQ]
  push_cast
  rfl

/-- Exact formula for the first Faulhaber coefficient: `faulhaberCoeff 1 = (X - 1) / 2`. -/
lemma faulhaberCoeff_one :
    faulhaberCoeff 1 = Polynomial.C (1 / 2 : ℂ) * (Polynomial.X - 1) := by
  have hQ : faulhaberCoeffQ 1 = Polynomial.C (1 / 2 : ℚ) * (Polynomial.X - 1) := by
    ext k
    rw [coeff_faulhaberCoeffQ, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X,
      Polynomial.coeff_one]
    rcases k with _ | _ | k
    · simp [Polynomial.coeff_bernoulli, bernoulli_one]
      norm_num
    · simp [Polynomial.coeff_bernoulli, bernoulli_zero]
      norm_num
    · simp
  unfold faulhaberCoeff
  rw [hQ, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_one]
  norm_num

/-- `faulhaberCoeff r` has real coefficients, so it maps reals to reals. -/
lemma im_eval_faulhaberCoeff_ofReal (r : ℕ) (x : ℝ) :
    ((faulhaberCoeff r).eval (x : ℂ)).im = 0 := by
  unfold faulhaberCoeff
  have hcomp : algebraMap ℚ ℂ = (algebraMap ℝ ℂ).comp (algebraMap ℚ ℝ) := by
    ext q; simp
  rw [hcomp, ← Polynomial.map_map]
  have hx : (x : ℂ) = algebraMap ℝ ℂ x := rfl
  rw [hx, Polynomial.eval_map_apply]
  simp

private lemma factorial_le_factorial_mul_pow (a d : ℕ) :
    (a + d).factorial ≤ a.factorial * (a + d) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : (a + (d + 1)).factorial = (a + d + 1) * (a + d).factorial := by
      rw [← add_assoc, Nat.factorial_succ]
    rw [hstep]
    calc (a + d + 1) * (a + d).factorial
        ≤ (a + d + 1) * (a.factorial * (a + d) ^ d) := Nat.mul_le_mul_left _ ih
      _ ≤ (a + d + 1) * (a.factorial * (a + d + 1) ^ d) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d))
      _ = a.factorial * (a + (d + 1)) ^ (d + 1) := by rw [← add_assoc, pow_succ']; ring

/-- Sharp uniform complex bound `‖(faulhaberCoeff r).eval z‖ ≤ (max ‖z‖ (2 * r)) ^ r / r`
for `r ≥ 1`. -/
lemma norm_eval_faulhaberCoeff_le_div {r : ℕ} (hr : 1 ≤ r) (z : ℂ) :
    ‖(faulhaberCoeff r).eval z‖ ≤ (max ‖z‖ (2 * (r : ℝ))) ^ r / (r : ℝ) := by
  set M : ℝ := max ‖z‖ (2 * (r : ℝ))
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by linarith
  have hM_ge_z : ‖z‖ ≤ M := le_max_left _ _
  have hM_ge_2r : 2 * (r : ℝ) ≤ M := le_max_right _ _
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg z) hM_ge_z
  have hM_ge_r1 : ((r + 1 : ℕ) : ℝ) ≤ M := by
    have : ((r + 1 : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by
      push_cast
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    exact this.trans hM_ge_2r
  unfold faulhaberCoeff faulhaberCoeffQ
  rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
  calc ‖∑ i ∈ Finset.range (r + 1),
          ((Polynomial.monomial i
            ((Polynomial.bernoulli (r + 1)).coeff (i + 1) / ((r : ℚ) * ((r : ℚ) + 1)))).map
            (algebraMap ℚ ℂ)).eval z‖
      ≤ ∑ i ∈ Finset.range (r + 1),
          ‖((Polynomial.monomial i
            ((Polynomial.bernoulli (r + 1)).coeff (i + 1) / ((r : ℚ) * ((r : ℚ) + 1)))).map
            (algebraMap ℚ ℂ)).eval z‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (r + 1), M ^ r / ((r : ℝ) * ((r : ℝ) + 1)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hir : i ≤ r := by have := Finset.mem_range.mp hi; omega
        rw [Polynomial.map_monomial, Polynomial.eval_monomial, norm_mul, norm_pow]
        have hcoeff : (Polynomial.bernoulli (r + 1)).coeff (i + 1) =
            bernoulli (r - i) * ((r + 1).choose (i + 1) : ℚ) := by
          rw [Polynomial.coeff_bernoulli, if_pos (by omega)]
          have hsub : r + 1 - (i + 1) = r - i := by omega
          rw [hsub]
        rw [hcoeff]
        have hnorm_rat : ‖algebraMap ℚ ℂ
            (bernoulli (r - i) * ((r + 1).choose (i + 1) : ℚ) / ((r : ℚ) * ((r : ℚ) + 1)))‖ =
            |(bernoulli (r - i) : ℝ)| * (((r + 1).choose (i + 1) : ℕ) : ℝ) /
              ((r : ℝ) * ((r : ℝ) + 1)) := by
          have hcast : algebraMap ℚ ℂ
              (bernoulli (r - i) * ((r + 1).choose (i + 1) : ℚ) / ((r : ℚ) * ((r : ℚ) + 1))) =
              (((bernoulli (r - i) : ℝ) * (((r + 1).choose (i + 1) : ℕ) : ℝ) /
                ((r : ℝ) * ((r : ℝ) + 1)) : ℝ) : ℂ) := by
            simp [map_div₀, map_mul]
          have hch_abs : |(((r + 1).choose (i + 1) : ℕ) : ℝ)| =
              (((r + 1).choose (i + 1) : ℕ) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
          rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, hch_abs,
            abs_of_pos (mul_pos hr_pos hr1_pos)]
        rw [hnorm_rat]
        have hB : |(bernoulli (r - i) : ℝ)| ≤ ((r - i).factorial : ℝ) :=
          abs_bernoulli_le_factorial (r - i)
        have hch_fac : ((r - i).factorial : ℝ) * (((r + 1).choose (i + 1) : ℕ) : ℝ) ≤
            ((r + 1 : ℕ) : ℝ) ^ (r - i) := by
          have h1 : (((r + 1).choose (i + 1) : ℕ) : ℝ) * ((i + 1).factorial : ℝ) *
              ((r - i).factorial : ℝ) = ((r + 1).factorial : ℝ) := by
            have hsub : r + 1 - (i + 1) = r - i := by omega
            rw [← hsub]
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : i + 1 ≤ r + 1)
          have h2 : (r + 1).factorial ≤ (i + 1).factorial * (r + 1) ^ (r - i) := by
            have hadd : i + 1 + (r - i) = r + 1 := by omega
            have := factorial_le_factorial_mul_pow (i + 1) (r - i)
            rwa [hadd] at this
          have h2R : ((r + 1).factorial : ℝ) ≤
              ((i + 1).factorial : ℝ) * ((r + 1 : ℕ) : ℝ) ^ (r - i) := by
            exact_mod_cast h2
          have hifac_pos : (0 : ℝ) < ((i + 1).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_pos (i + 1)
          have h3 : ((i + 1).factorial : ℝ) *
              (((r - i).factorial : ℝ) * (((r + 1).choose (i + 1) : ℕ) : ℝ)) ≤
              ((i + 1).factorial : ℝ) * ((r + 1 : ℕ) : ℝ) ^ (r - i) := by
            linarith
          exact le_of_mul_le_mul_left h3 hifac_pos
        have hnum : |(bernoulli (r - i) : ℝ)| * (((r + 1).choose (i + 1) : ℕ) : ℝ) *
            ‖z‖ ^ i ≤ M ^ r := by
          calc |(bernoulli (r - i) : ℝ)| * (((r + 1).choose (i + 1) : ℕ) : ℝ) * ‖z‖ ^ i
              ≤ ((r - i).factorial : ℝ) * (((r + 1).choose (i + 1) : ℕ) : ℝ) * ‖z‖ ^ i := by
                gcongr
            _ ≤ ((r + 1 : ℕ) : ℝ) ^ (r - i) * ‖z‖ ^ i := by gcongr
            _ ≤ M ^ (r - i) * M ^ i := by
                gcongr
            _ = M ^ r := by rw [← pow_add, Nat.sub_add_cancel hir]
        calc |(bernoulli (r - i) : ℝ)| * (((r + 1).choose (i + 1) : ℕ) : ℝ) /
              ((r : ℝ) * ((r : ℝ) + 1)) * ‖z‖ ^ i
            = (|(bernoulli (r - i) : ℝ)| * (((r + 1).choose (i + 1) : ℕ) : ℝ) * ‖z‖ ^ i) /
                ((r : ℝ) * ((r : ℝ) + 1)) := by ring
          _ ≤ M ^ r / ((r : ℝ) * ((r : ℝ) + 1)) :=
              div_le_div_of_nonneg_right hnum (mul_pos hr_pos hr1_pos).le
    _ = ((r + 1 : ℕ) : ℝ) * (M ^ r / ((r : ℝ) * ((r : ℝ) + 1))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = M ^ r / (r : ℝ) := by
        push_cast
        field_simp [hr_pos.ne', hr1_pos.ne']

/-- Uniform complex polynomial bound
`‖(faulhaberCoeff r).eval z‖ ≤ 2 * (max ‖z‖ (2 * r)) ^ r` for `r ≥ 1`. -/
lemma norm_eval_faulhaberCoeff_le (r : ℕ) (hr : 1 ≤ r) (z : ℂ) :
    ‖(faulhaberCoeff r).eval z‖ ≤ 2 * (max ‖z‖ (2 * (r : ℝ))) ^ r := by
  have h1 := norm_eval_faulhaberCoeff_le_div hr z
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hM_nn : 0 ≤ (max ‖z‖ (2 * (r : ℝ))) ^ r :=
    pow_nonneg (le_trans (norm_nonneg z) (le_max_left _ _)) r
  calc ‖(faulhaberCoeff r).eval z‖ ≤ (max ‖z‖ (2 * (r : ℝ))) ^ r / (r : ℝ) := h1
    _ ≤ (max ‖z‖ (2 * (r : ℝ))) ^ r / 1 :=
        div_le_div_of_nonneg_left hM_nn zero_lt_one hr1
    _ ≤ 2 * (max ‖z‖ (2 * (r : ℝ))) ^ r := by linarith

/-! ## Section 3: Macroscopic Holomorphic Curve `F0C`, `y0C`, `yKC`, `nKC` -/

/-- Leading macroscopic curve `F0C L z = exp ((L + logFactC z) / z)`. -/
noncomputable def F0C (L : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (((L : ℂ) + logFactC z) / z)

/-- Reciprocal leading curve `y0C L z = (F0C L z)⁻¹`. -/
noncomputable def y0C (L : ℝ) (z : ℂ) : ℂ :=
  (F0C L z)⁻¹

/-- One Bernoulli-truncated Picard step
`T(y) = y0C L z * exp (-∑_{r=1}^K c_r(z) y^r)`. -/
noncomputable def picardStep (L : ℝ) (K : ℕ) (z y : ℂ) : ℂ :=
  y0C L z * Complex.exp (-∑ r ∈ Finset.Icc 1 K, (faulhaberCoeff r).eval z * y ^ r)

/-- Finite `(K + 1)`-step Picard iterate `yKC L K z = (picardStep L K z)^[K + 1] (y0C L z)`. -/
noncomputable def yKC (L : ℝ) (K : ℕ) (z : ℂ) : ℂ :=
  (picardStep L K z)^[K + 1] (y0C L z)

/-- Macroscopic holomorphic Bernoulli-truncated curve `nKC L K z = (yKC L K z)⁻¹`. -/
noncomputable def nKC (L : ℝ) (K : ℕ) (z : ℂ) : ℂ :=
  (yKC L K z)⁻¹

/-- `F0C L z` is everywhere nonzero. -/
lemma F0C_ne_zero (L : ℝ) (z : ℂ) : F0C L z ≠ 0 :=
  Complex.exp_ne_zero _

/-- `y0C L z` is everywhere nonzero. -/
lemma y0C_ne_zero (L : ℝ) (z : ℂ) : y0C L z ≠ 0 :=
  inv_ne_zero (F0C_ne_zero L z)

private lemma picardIter_ne_zero (L : ℝ) (K : ℕ) (z : ℂ) :
    ∀ j : ℕ, (picardStep L K z)^[j] (y0C L z) ≠ 0
  | 0 => y0C_ne_zero L z
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    exact mul_ne_zero (y0C_ne_zero L z) (Complex.exp_ne_zero _)

/-- `yKC L K z` is everywhere nonzero. -/
lemma yKC_ne_zero (L : ℝ) (K : ℕ) (z : ℂ) : yKC L K z ≠ 0 :=
  picardIter_ne_zero L K z (K + 1)

/-- `nKC L K z` is everywhere nonzero. -/
lemma nKC_ne_zero (L : ℝ) (K : ℕ) (z : ℂ) : nKC L K z ≠ 0 :=
  inv_ne_zero (yKC_ne_zero L K z)

/-- Holomorphy of `F0C L` on any domain `Ω ⊆ {z : ℂ | 0 < z.re}`. -/
lemma differentiableOn_F0C (L : ℝ) {Ω : Set ℂ} (hre : ∀ z ∈ Ω, 0 < z.re) :
    DifferentiableOn ℂ (F0C L) Ω := by
  intro z hz
  have hzre : 0 < z.re := hre z hz
  have hlf : DifferentiableAt ℂ logFactC z := (hasDerivAt_logFactC (by linarith)).differentiableAt
  have hdiv : DifferentiableAt ℂ (fun w : ℂ => ((L : ℂ) + logFactC w) / w) z :=
    ((differentiableAt_const _).add hlf).div differentiableAt_id (ne_zero_of_re_pos hzre)
  exact hdiv.cexp.differentiableWithinAt

/-- Holomorphy of `y0C L` on any domain `Ω ⊆ {z : ℂ | 0 < z.re}`. -/
lemma differentiableOn_y0C (L : ℝ) {Ω : Set ℂ} (hre : ∀ z ∈ Ω, 0 < z.re) :
    DifferentiableOn ℂ (y0C L) Ω :=
  (differentiableOn_F0C L hre).inv (fun z _ => F0C_ne_zero L z)

private lemma differentiableOn_picardIter (L : ℝ) (K : ℕ) {Ω : Set ℂ}
    (hre : ∀ z ∈ Ω, 0 < z.re) :
    ∀ j : ℕ, DifferentiableOn ℂ (fun z => (picardStep L K z)^[j] (y0C L z)) Ω
  | 0 => differentiableOn_y0C L hre
  | j + 1 => by
    have ih := differentiableOn_picardIter L K hre j
    have hy0 := differentiableOn_y0C L hre
    have hsum : DifferentiableOn ℂ
        (fun z => ∑ r ∈ Finset.Icc 1 K,
          (faulhaberCoeff r).eval z * ((picardStep L K z)^[j] (y0C L z)) ^ r) Ω := by
      refine DifferentiableOn.fun_sum fun r _ => ?_
      exact (faulhaberCoeff r).differentiable.differentiableOn.mul (ih.pow r)
    have hstep : (fun z => (picardStep L K z)^[j + 1] (y0C L z)) =
        fun z => y0C L z * Complex.exp (-∑ r ∈ Finset.Icc 1 K,
          (faulhaberCoeff r).eval z * ((picardStep L K z)^[j] (y0C L z)) ^ r) := by
      ext z; exact Function.iterate_succ_apply' (picardStep L K z) j (y0C L z)
    rw [hstep]
    exact hy0.mul hsum.neg.cexp

/-- Holomorphy of `yKC L K` on any domain `Ω ⊆ {z : ℂ | 0 < z.re}`. -/
lemma differentiableOn_yKC (L : ℝ) (K : ℕ) {Ω : Set ℂ} (hre : ∀ z ∈ Ω, 0 < z.re) :
    DifferentiableOn ℂ (yKC L K) Ω :=
  differentiableOn_picardIter L K hre (K + 1)

/-- Holomorphy of `nKC L K` on any domain `Ω ⊆ {z : ℂ | 0 < z.re}`. -/
lemma differentiableOn_nKC (L : ℝ) (K : ℕ) {Ω : Set ℂ} (hre : ∀ z ∈ Ω, 0 < z.re) :
    DifferentiableOn ℂ (nKC L K) Ω :=
  (differentiableOn_yKC L K hre).inv (fun z _ => yKC_ne_zero L K z)

/-- Real evaluation of `F0C L` at positive real `x > 0`. -/
lemma F0C_ofReal (L : ℝ) {x : ℝ} (hx : 0 < x) :
    F0C L (x : ℂ) = (Real.exp ((L + Analytic.logFact x) / x) : ℂ) := by
  unfold F0C
  rw [logFactC_ofReal (by linarith : -1 < x)]
  rw [← Complex.ofReal_add, ← Complex.ofReal_div, Complex.ofReal_exp]

/-- Real evaluation of `y0C L` at positive real `x > 0`. -/
lemma y0C_ofReal (L : ℝ) {x : ℝ} (hx : 0 < x) :
    y0C L (x : ℂ) = (Real.exp (-((L + Analytic.logFact x) / x)) : ℂ) := by
  unfold y0C
  rw [F0C_ofReal L hx, ← Complex.ofReal_inv, Real.exp_neg]

private lemma picardIter_ofReal_im_zero_and_re_pos (L : ℝ) (K : ℕ) {x : ℝ} (hx : 0 < x) :
    ∀ j : ℕ, ((picardStep L K (x : ℂ))^[j] (y0C L (x : ℂ))).im = 0 ∧
      0 < ((picardStep L K (x : ℂ))^[j] (y0C L (x : ℂ))).re
  | 0 => by
    simp only [Function.iterate_zero, id_eq]
    rw [y0C_ofReal L hx]
    simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
    exact Real.exp_pos _
  | j + 1 => by
    obtain ⟨him, _⟩ := picardIter_ofReal_im_zero_and_re_pos L K hx j
    set y := (picardStep L K (x : ℂ))^[j] (y0C L (x : ℂ))
    have hy_eq : y = (y.re : ℂ) := Complex.ext rfl (by simpa using him)
    have hsum_im : (∑ r ∈ Finset.Icc 1 K, (faulhaberCoeff r).eval (x : ℂ) * y ^ r).im = 0 := by
      rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hc := im_eval_faulhaberCoeff_ofReal r x
      have hyr : (y ^ r).im = 0 := by
        rw [hy_eq, ← Complex.ofReal_pow, Complex.ofReal_im]
      simp [Complex.mul_im, hc, hyr]
    set S := ∑ r ∈ Finset.Icc 1 K, (faulhaberCoeff r).eval (x : ℂ) * y ^ r
    have hS_eq : S = (S.re : ℂ) := Complex.ext rfl (by simpa using hsum_im)
    rw [Function.iterate_succ_apply']
    unfold picardStep
    change (y0C L (x : ℂ) * Complex.exp (-S)).im = 0 ∧ 0 < (y0C L (x : ℂ) * Complex.exp (-S)).re
    rw [y0C_ofReal L hx, hS_eq, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
    positivity

/-- Reality of `yKC L K` on positive reals `x > 0`. -/
lemma im_yKC_ofReal (L : ℝ) (K : ℕ) {x : ℝ} (hx : 0 < x) :
    (yKC L K (x : ℂ)).im = 0 :=
  (picardIter_ofReal_im_zero_and_re_pos L K hx (K + 1)).1

/-- Positivity of `(yKC L K x).re` on positive reals `x > 0`. -/
lemma re_yKC_ofReal_pos (L : ℝ) (K : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < (yKC L K (x : ℂ)).re :=
  (picardIter_ofReal_im_zero_and_re_pos L K hx (K + 1)).2

/-- Reality of `nKC L K` on positive reals `x > 0`. -/
lemma im_nKC_ofReal (L : ℝ) (K : ℕ) {x : ℝ} (hx : 0 < x) :
    (nKC L K (x : ℂ)).im = 0 := by
  unfold nKC
  rw [Complex.inv_im, im_yKC_ofReal L K hx]
  simp

/-- Positivity of `(nKC L K x).re` on positive reals `x > 0`. -/
lemma re_nKC_ofReal_pos (L : ℝ) (K : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < (nKC L K (x : ℂ)).re := by
  unfold nKC
  rw [Complex.inv_re]
  exact div_pos (re_yKC_ofReal_pos L K hx) (Complex.normSq_pos.mpr (yKC_ne_zero L K (x : ℂ)))

/-! ### Explicit Complex Bounds on `F0C` and `y0C` -/

private lemma re_logFactC_div_bounds {z : ℂ} (hz : 1 < z.re) :
    Real.log ‖z‖ - 3 ≤ (logFactC z / z).re ∧
      (logFactC z / z).re ≤ Real.log ‖z‖ + 2 := by
  have hz_re_pos : 0 < z.re := by linarith
  have hz_ne : z ≠ 0 := ne_zero_of_re_pos hz_re_pos
  have hz_norm_ge : 1 < ‖z‖ := lt_of_lt_of_le hz (Complex.re_le_norm z)
  have hz_norm_pos : 0 < ‖z‖ := by linarith
  have hz1_re : 2 < (z + 1).re := by simp; linarith
  have hz1_norm_ge : ‖z‖ ≤ ‖z + 1‖ := by
    have hsq : Complex.normSq z ≤ Complex.normSq (z + 1) := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
        Complex.one_im, add_zero]
      nlinarith
    simpa only [Complex.norm_def] using Real.sqrt_le_sqrt hsq
  have hz1_norm_le : ‖z + 1‖ ≤ 2 * ‖z‖ := by
    calc ‖z + 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_add_le z 1
      _ = ‖z‖ + 1 := by simp
      _ ≤ 2 * ‖z‖ := by linarith
  have hlog_lo : Real.log ‖z‖ ≤ Real.log ‖z + 1‖ := Real.log_le_log hz_norm_pos hz1_norm_ge
  have hlog_nn : 0 ≤ Real.log ‖z‖ := Real.log_nonneg hz_norm_ge.le
  have hlog_hi : Real.log ‖z + 1‖ ≤ Real.log ‖z‖ + 1 := by
    have h1 : Real.log ‖z + 1‖ ≤ Real.log (2 * ‖z‖) :=
      Real.log_le_log (by linarith) hz1_norm_le
    rw [Real.log_mul two_ne_zero hz_norm_pos.ne'] at h1
    linarith [Real.log_two_lt_d9]
  have hsplit : logFactC z / z =
      (1 + 1 / (2 * z)) * Complex.log (z + 1) - 1 +
        (binetJC (z + 1) - (Analytic.binetJ 1 : ℂ)) / z := by
    unfold logFactC
    push_cast
    field_simp [hz_ne]
    ring
  rw [hsplit]
  have hJ1_pos : 0 < Analytic.binetJ 1 := Analytic.binetJ_pos zero_lt_one
  have hJ1_lt : Analytic.binetJ 1 < 1 / 12 := by simpa using Analytic.binetJ_lt zero_lt_one
  have hJz_le : ‖binetJC (z + 1)‖ ≤ 1 / 24 := by
    have h1 := norm_binetJC_le (u := z + 1) (by linarith)
    calc ‖binetJC (z + 1)‖ ≤ 1 / (12 * (z + 1).re) := h1
      _ ≤ 1 / (12 * 2) := one_div_le_one_div_of_le (by norm_num) (by linarith)
      _ = 1 / 24 := by norm_num
  have hrem_norm : ‖(binetJC (z + 1) - (Analytic.binetJ 1 : ℂ)) / z‖ ≤ 1 / 8 := by
    rw [norm_div]
    have hnum : ‖binetJC (z + 1) - (Analytic.binetJ 1 : ℂ)‖ ≤ 1 / 8 := by
      calc ‖binetJC (z + 1) - (Analytic.binetJ 1 : ℂ)‖
          ≤ ‖binetJC (z + 1)‖ + ‖(Analytic.binetJ 1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖binetJC (z + 1)‖ + |Analytic.binetJ 1| := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ = ‖binetJC (z + 1)‖ + Analytic.binetJ 1 := by rw [abs_of_pos hJ1_pos]
        _ ≤ 1 / 24 + 1 / 12 := by linarith
        _ = 1 / 8 := by norm_num
    calc ‖binetJC (z + 1) - (Analytic.binetJ 1 : ℂ)‖ / ‖z‖
        ≤ (1 / 8) / 1 := div_le_div₀ (by norm_num) hnum zero_lt_one hz_norm_ge.le
      _ = 1 / 8 := by norm_num
  have hrem_re : |((binetJC (z + 1) - (Analytic.binetJ 1 : ℂ)) / z).re| ≤ 1 / 8 :=
    (Complex.abs_re_le_norm _).trans hrem_norm
  have hinv_re : (1 / (2 * z)).re = z.re / (2 * ‖z‖ ^ 2) := by
    rw [one_div, mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im, Complex.normSq_eq_norm_sq]
    simp only [Complex.re_ofNat, Complex.im_ofNat, Complex.norm_ofNat, neg_zero, zero_div,
      zero_mul, sub_zero, Complex.inv_re, Complex.normSq_eq_norm_sq]
    ring
  have hinv_im : (1 / (2 * z)).im = -(z.im / (2 * ‖z‖ ^ 2)) := by
    rw [one_div, mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.normSq_eq_norm_sq]
    simp only [Complex.re_ofNat, Complex.im_ofNat, Complex.norm_ofNat, neg_zero, zero_div,
      zero_mul, add_zero, Complex.inv_im, Complex.normSq_eq_norm_sq]
    ring
  have hre_main : ((1 + 1 / (2 * z)) * Complex.log (z + 1) - 1 +
      (binetJC (z + 1) - (Analytic.binetJ 1 : ℂ)) / z).re =
      (1 + z.re / (2 * ‖z‖ ^ 2)) * Real.log ‖z + 1‖ +
        (z.im / (2 * ‖z‖ ^ 2)) * Complex.arg (z + 1) - 1 +
        ((binetJC (z + 1) - (Analytic.binetJ 1 : ℂ)) / z).re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.one_re,
      Complex.one_im, Complex.log_re, Complex.log_im, hinv_re, hinv_im, zero_add]
    ring
  rw [hre_main]
  have him_term : |(z.im / (2 * ‖z‖ ^ 2)) * Complex.arg (z + 1)| ≤ 1 := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * ‖z‖ ^ 2)]
    have harg : |Complex.arg (z + 1)| ≤ 2 := by
      have hpi : |Complex.arg (z + 1)| ≤ Real.pi / 2 :=
        Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith)
      linarith [Real.pi_lt_four]
    have him_le : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    calc |z.im| / (2 * ‖z‖ ^ 2) * |Complex.arg (z + 1)|
        ≤ (‖z‖ / (2 * ‖z‖ ^ 2)) * 2 :=
          mul_le_mul (div_le_div_of_nonneg_right him_le (by positivity)) harg
            (abs_nonneg _) (by positivity)
      _ = 1 / ‖z‖ := by field_simp [hz_norm_pos.ne']
      _ ≤ 1 := by rw [div_le_one hz_norm_pos]; exact hz_norm_ge.le
  have hre_div_nn : 0 ≤ z.re / (2 * ‖z‖ ^ 2) := by positivity
  have hre_div_mul : z.re / (2 * ‖z‖ ^ 2) * Real.log ‖z + 1‖ ≤ 1 / 2 := by
    have hle1 : z.re / (2 * ‖z‖ ^ 2) ≤ 1 / (2 * ‖z‖) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := Complex.re_le_norm z
      nlinarith
    have hlog_le_norm : Real.log ‖z + 1‖ ≤ ‖z‖ := by
      linarith [Real.log_le_sub_one_of_pos hz_norm_pos]
    calc z.re / (2 * ‖z‖ ^ 2) * Real.log ‖z + 1‖
        ≤ (1 / (2 * ‖z‖)) * ‖z‖ :=
          mul_le_mul hle1 hlog_le_norm (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp [hz_norm_pos.ne']
  have him_bounds := abs_le.mp him_term
  have hrem_bounds := abs_le.mp hrem_re
  constructor
  · have h1 : Real.log ‖z‖ ≤ (1 + z.re / (2 * ‖z‖ ^ 2)) * Real.log ‖z + 1‖ := by
      nlinarith
    linarith
  · linarith

/-- Explicit upper bound on `‖F0C L z‖` for `1 < z.re`. -/
lemma norm_F0C_le (L : ℝ) {z : ℂ} (hz : 1 < z.re) :
    ‖F0C L z‖ ≤ 8 * ‖z‖ * Real.exp (L * (1 / z).re) := by
  have hz_pos : 0 < ‖z‖ := lt_trans zero_lt_one (lt_of_lt_of_le hz (Complex.re_le_norm z))
  unfold F0C
  rw [Complex.norm_exp]
  have hre : (((L : ℂ) + logFactC z) / z).re = L * (1 / z).re + (logFactC z / z).re := by
    rw [add_div, Complex.add_re]
    congr 1
    rw [show (L : ℂ) / z = (L : ℂ) * (1 / z) by ring, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre]
  have hhi := (re_logFactC_div_bounds hz).2
  have hexp2 : Real.exp 2 ≤ 8 := by
    have h := Real.exp_one_lt_d9
    have heq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [heq]
    nlinarith [Real.exp_pos 1]
  calc Real.exp (L * (1 / z).re + (logFactC z / z).re)
      ≤ Real.exp (L * (1 / z).re + (Real.log ‖z‖ + 2)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp 2 * Real.exp (Real.log ‖z‖) * Real.exp (L * (1 / z).re) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ = Real.exp 2 * ‖z‖ * Real.exp (L * (1 / z).re) := by rw [Real.exp_log hz_pos]
    _ ≤ 8 * ‖z‖ * Real.exp (L * (1 / z).re) := by
        gcongr

/-- Explicit lower bound on `‖F0C L z‖` for `1 < z.re`. -/
lemma norm_F0C_ge (L : ℝ) {z : ℂ} (hz : 1 < z.re) :
    (‖z‖ / 21) * Real.exp (L * (1 / z).re) ≤ ‖F0C L z‖ := by
  have hz_pos : 0 < ‖z‖ := lt_trans zero_lt_one (lt_of_lt_of_le hz (Complex.re_le_norm z))
  unfold F0C
  rw [Complex.norm_exp]
  have hre : (((L : ℂ) + logFactC z) / z).re = L * (1 / z).re + (logFactC z / z).re := by
    rw [add_div, Complex.add_re]
    congr 1
    rw [show (L : ℂ) / z = (L : ℂ) * (1 / z) by ring, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre]
  have hlo := (re_logFactC_div_bounds hz).1
  have hexp3 : Real.exp 3 ≤ 21 := by
    have h := Real.exp_one_lt_d9
    have heq : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [heq]
    have h2 : Real.exp 1 * Real.exp 1 < 2.7182818286 * 2.7182818286 :=
      mul_lt_mul'' h h (Real.exp_pos 1).le (Real.exp_pos 1).le
    nlinarith [Real.exp_pos 1]
  have hinv3 : (1 / 21 : ℝ) ≤ Real.exp (-3) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos 3) hexp3
  calc (‖z‖ / 21) * Real.exp (L * (1 / z).re)
      = (1 / 21 : ℝ) * ‖z‖ * Real.exp (L * (1 / z).re) := by ring
    _ ≤ Real.exp (-3) * ‖z‖ * Real.exp (L * (1 / z).re) := by gcongr
    _ = Real.exp (-3) * Real.exp (Real.log ‖z‖) * Real.exp (L * (1 / z).re) := by
        rw [Real.exp_log hz_pos]
    _ = Real.exp (L * (1 / z).re + (Real.log ‖z‖ - 3)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (L * (1 / z).re + (logFactC z / z).re) := Real.exp_le_exp.mpr (by linarith)

/-- Explicit upper bound on `‖y0C L z‖` for `1 < z.re`. -/
lemma norm_y0C_le (L : ℝ) {z : ℂ} (hz : 1 < z.re) :
    ‖y0C L z‖ ≤ (21 / ‖z‖) * Real.exp (-L * (1 / z).re) := by
  have hz_pos : 0 < ‖z‖ := lt_trans zero_lt_one (lt_of_lt_of_le hz (Complex.re_le_norm z))
  unfold y0C
  rw [norm_inv]
  have hge := norm_F0C_ge L hz
  have hpos : 0 < (‖z‖ / 21) * Real.exp (L * (1 / z).re) := by positivity
  calc ‖F0C L z‖⁻¹ ≤ ((‖z‖ / 21) * Real.exp (L * (1 / z).re))⁻¹ := inv_anti₀ hpos hge
    _ = (21 / ‖z‖) * Real.exp (-L * (1 / z).re) := by
        rw [mul_inv, inv_div, ← Real.exp_neg, neg_mul]

/-- Explicit lower bound on `‖y0C L z‖` for `1 < z.re`. -/
lemma norm_y0C_ge (L : ℝ) {z : ℂ} (hz : 1 < z.re) :
    (1 / (8 * ‖z‖)) * Real.exp (-L * (1 / z).re) ≤ ‖y0C L z‖ := by
  have hz_pos : 0 < ‖z‖ := lt_trans zero_lt_one (lt_of_lt_of_le hz (Complex.re_le_norm z))
  unfold y0C
  rw [norm_inv]
  have hle := norm_F0C_le L hz
  have hF_pos : 0 < ‖F0C L z‖ := norm_pos_iff.mpr (F0C_ne_zero L z)
  calc (1 / (8 * ‖z‖)) * Real.exp (-L * (1 / z).re)
      = (8 * ‖z‖ * Real.exp (L * (1 / z).re))⁻¹ := by
        rw [mul_inv, one_div, ← Real.exp_neg, neg_mul]
    _ ≤ ‖F0C L z‖⁻¹ := inv_anti₀ hF_pos hle

/-- Geometry of a closed disk `‖u - u0‖ ≤ η * u0` (`0 < u0`, `0 ≤ η < 1`) in the right half-plane,
giving exact Möbius bounds on `z = 1 / u`. -/
lemma disk_inv_bounds {u0 η : ℝ} (hu0 : 0 < u0) (hη0 : 0 ≤ η) (hη1 : η < 1)
    {u : ℂ} (hu : u ∈ closedBall (u0 : ℂ) (η * u0)) :
    (1 - η) * u0 ≤ u.re ∧ (1 - η) * u0 ≤ ‖u‖ ∧ ‖u‖ ≤ (1 + η) * u0 ∧
    1 / ((1 + η) * u0) ≤ (1 / u).re ∧ (1 / u).re ≤ 1 / ((1 - η) * u0) ∧
    Real.sqrt (1 - η ^ 2) * ‖u‖ ≤ u.re := by
  rw [mem_closedBall, dist_eq_norm] at hu
  have hre_diff : |u.re - u0| ≤ η * u0 := by
    simpa [Complex.sub_re] using (Complex.abs_re_le_norm (u - (u0 : ℂ))).trans hu
  have hre_lo : (1 - η) * u0 ≤ u.re := by linarith [(abs_le.mp hre_diff).1]
  have hre_hi : u.re ≤ (1 + η) * u0 := by linarith [(abs_le.mp hre_diff).2]
  have hnorm_lo : (1 - η) * u0 ≤ ‖u‖ := hre_lo.trans (Complex.re_le_norm u)
  have hnorm_hi : ‖u‖ ≤ (1 + η) * u0 := by
    calc ‖u‖ = ‖(u0 : ℂ) + (u - (u0 : ℂ))‖ := by ring_nf
      _ ≤ ‖(u0 : ℂ)‖ + ‖u - (u0 : ℂ)‖ := norm_add_le _ _
      _ = u0 + ‖u - (u0 : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
      _ ≤ (1 + η) * u0 := by linarith
  have hnorm_pos : 0 < ‖u‖ := lt_of_lt_of_le (by nlinarith) hnorm_lo
  have hsq_eq : ‖u - (u0 : ℂ)‖ ^ 2 = ‖u‖ ^ 2 - 2 * u0 * u.re + u0 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
      Complex.ofReal_im, sub_zero]
    ring
  have hsq_le : ‖u‖ ^ 2 + (1 - η ^ 2) * u0 ^ 2 ≤ 2 * u0 * u.re := by
    have h1 : ‖u - (u0 : ℂ)‖ ^ 2 ≤ (η * u0) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hu 2
    rw [hsq_eq] at h1
    nlinarith
  have hinv_re_eq : (1 / u).re = u.re / ‖u‖ ^ 2 := by
    rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq]
  have hinv_lo : 1 / ((1 + η) * u0) ≤ (1 / u).re := by
    rw [hinv_re_eq, div_le_div_iff₀ (by positivity) (sq_pos_of_pos hnorm_pos)]
    have hpos1 : 0 < (1 - η) * u0 := by nlinarith
    have h1 : (1 - η) * u0 * u.re ≤ (1 - η ^ 2) * u0 ^ 2 := by
      have := mul_le_mul_of_nonneg_left hre_hi hpos1.le
      nlinarith
    nlinarith
  have hinv_hi : (1 / u).re ≤ 1 / ((1 - η) * u0) := by
    rw [hinv_re_eq, div_le_div_iff₀ (sq_pos_of_pos hnorm_pos) (by positivity)]
    have h1 : u.re ≤ ‖u‖ := Complex.re_le_norm u
    have hmul := mul_le_mul h1 hnorm_lo (by nlinarith) (norm_nonneg u)
    nlinarith
  have hsqrt_le : Real.sqrt (1 - η ^ 2) * ‖u‖ ≤ u.re := by
    have h1η : 0 ≤ 1 - η ^ 2 := by nlinarith
    have ham : 2 * Real.sqrt (1 - η ^ 2) * u0 * ‖u‖ ≤ ‖u‖ ^ 2 + (1 - η ^ 2) * u0 ^ 2 := by
      have hsq := sq_nonneg (‖u‖ - Real.sqrt (1 - η ^ 2) * u0)
      have hsr : Real.sqrt (1 - η ^ 2) ^ 2 = 1 - η ^ 2 := Real.sq_sqrt h1η
      nlinarith
    nlinarith
  exact ⟨hre_lo, hnorm_lo, hnorm_hi, hinv_lo, hinv_hi, hsqrt_le⟩

/-- Upper bounds on `‖F0C L z‖` and `‖y0C L z‖` on a complex disk `‖z - x0‖ ≤ c * x0`. -/
lemma norm_F0C_y0C_disk_bounds {L x0 c : ℝ} (hL : 0 ≤ L) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hx0 : 1 < (1 - c) * x0) {z : ℂ} (hz : z ∈ closedBall (x0 : ℂ) (c * x0)) :
    1 < z.re ∧
    ‖F0C L z‖ ≤ 8 * (1 + c) * x0 * Real.exp (L / ((1 - c) * x0)) ∧
    ‖y0C L z‖ ≤ (21 / ((1 - c) * x0)) * Real.exp (-L / ((1 + c) * x0)) := by
  have hx0_pos : 0 < x0 := by nlinarith
  obtain ⟨hre_lo, hnorm_lo, hnorm_hi, hinv_lo, hinv_hi, _⟩ := disk_inv_bounds hx0_pos hc0 hc1 hz
  have hzre : 1 < z.re := lt_of_lt_of_le hx0 hre_lo
  refine ⟨hzre, ?_, ?_⟩
  · calc ‖F0C L z‖ ≤ 8 * ‖z‖ * Real.exp (L * (1 / z).re) := norm_F0C_le L hzre
      _ ≤ 8 * ((1 + c) * x0) * Real.exp (L * (1 / ((1 - c) * x0))) := by
          gcongr
      _ = 8 * (1 + c) * x0 * Real.exp (L / ((1 - c) * x0)) := by ring_nf
  · calc ‖y0C L z‖ ≤ (21 / ‖z‖) * Real.exp (-L * (1 / z).re) := norm_y0C_le L hzre
      _ ≤ (21 / ((1 - c) * x0)) * Real.exp (-L * (1 / ((1 + c) * x0))) :=
          mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by linarith) hnorm_lo)
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hinv_lo (by linarith)))
            (Real.exp_pos _).le (by positivity)
      _ = (21 / ((1 - c) * x0)) * Real.exp (-L / ((1 + c) * x0)) := by ring_nf

/-- Upper bounds on `‖F0C L (1 / u)‖` and `‖y0C L (1 / u)‖` on a reciprocal disk
`‖u - u_star‖ ≤ η * u_star`. -/
lemma norm_F0C_y0C_inv_disk_bounds {L u_star η : ℝ} (hL : 0 ≤ L) (hu : 0 < u_star)
    (hη0 : 0 ≤ η) (hη1 : η < 1) (hx : 1 < (1 / u_star) / (1 + η))
    {u : ℂ} (hu_mem : u ∈ closedBall (u_star : ℂ) (η * u_star)) :
    1 < (1 / u).re ∧
    ‖1 / u‖ ≤ (1 / u_star) / (1 - η) ∧
    ‖F0C L (1 / u)‖ ≤ (8 * (1 / u_star) / (1 - η)) * Real.exp ((1 + η) * (L * u_star)) ∧
    ‖y0C L (1 / u)‖ ≤ (21 * (1 + η) * u_star) * Real.exp (-(1 - η) * (L * u_star)) := by
  obtain ⟨hre_lo, hnorm_lo, hnorm_hi, hinv_lo, _, _⟩ := disk_inv_bounds hu hη0 hη1 hu_mem
  have hu_re_hi : u.re ≤ (1 + η) * u_star := (Complex.re_le_norm u).trans hnorm_hi
  have h1u_re : 1 < (1 / u).re := by
    have heq : 1 / ((1 + η) * u_star) = (1 / u_star) / (1 + η) := by
      field_simp [hu.ne', show 1 + η ≠ 0 by linarith]
    linarith
  have h1u_norm_hi : ‖1 / u‖ ≤ (1 / u_star) / (1 - η) := by
    rw [norm_div, norm_one]
    calc 1 / ‖u‖ ≤ 1 / ((1 - η) * u_star) := one_div_le_one_div_of_le (by nlinarith) hnorm_lo
      _ = (1 / u_star) / (1 - η) := by field_simp [hu.ne', show 1 - η ≠ 0 by linarith]
  have h1u_norm_lo : (1 / u_star) / (1 + η) ≤ ‖1 / u‖ := by
    rw [norm_div, norm_one]
    calc (1 / u_star) / (1 + η) = 1 / ((1 + η) * u_star) := by
          field_simp [hu.ne', show 1 + η ≠ 0 by linarith]
      _ ≤ 1 / ‖u‖ := one_div_le_one_div_of_le (by nlinarith) hnorm_hi
  have hinv_inv : 1 / (1 / u) = u := one_div_one_div u
  refine ⟨h1u_re, h1u_norm_hi, ?_, ?_⟩
  · calc ‖F0C L (1 / u)‖ ≤ 8 * ‖1 / u‖ * Real.exp (L * (1 / (1 / u)).re) := norm_F0C_le L h1u_re
      _ = 8 * ‖1 / u‖ * Real.exp (L * u.re) := by rw [hinv_inv]
      _ ≤ 8 * ((1 / u_star) / (1 - η)) * Real.exp (L * ((1 + η) * u_star)) := by
          gcongr
      _ = (8 * (1 / u_star) / (1 - η)) * Real.exp ((1 + η) * (L * u_star)) := by ring_nf
  · calc ‖y0C L (1 / u)‖ ≤ (21 / ‖1 / u‖) * Real.exp (-L * (1 / (1 / u)).re) :=
          norm_y0C_le L h1u_re
      _ = (21 / ‖1 / u‖) * Real.exp (-L * u.re) := by rw [hinv_inv]
      _ ≤ (21 / ((1 / u_star) / (1 + η))) * Real.exp (-L * ((1 - η) * u_star)) :=
          mul_le_mul
            (div_le_div_of_nonneg_left (by norm_num) (by positivity) h1u_norm_lo)
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hre_lo (by linarith)))
            (Real.exp_pos _).le (by positivity)
      _ = (21 * (1 + η) * u_star) * Real.exp (-(1 - η) * (L * u_star)) := by
          field_simp [hu.ne', show 1 + η ≠ 0 by linarith]

/-! ### Picard Contraction and Asymptotic Expansion `norm_nKC_sub_F0C_le` -/

private lemma real_exp_le_inv_one_sub {x : ℝ} (hx : x < 1) :
    Real.exp x ≤ (1 - x)⁻¹ := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := by linarith
  have hmul : (1 - x) * Real.exp x ≤ 1 := by
    calc (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [inv_eq_one_div, le_div_iff₀ hpos]
  linarith

private lemma geom_sum_le_two {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (n : ℕ) :
    (∑ k ∈ Finset.range n, q ^ k) ≤ 2 := by
  have h1q : (1 / 2 : ℝ) ≤ 1 - q := by linarith
  have hq1 : q ≠ 1 := by linarith
  rw [geom_sum_eq hq1]
  have hnum : 1 - q ^ n ≤ 1 := by linarith [pow_nonneg hq0 n]
  calc (q ^ n - 1) / (q - 1) = (1 - q ^ n) / (1 - q) := by
        field_simp [show 1 - q ≠ 0 by linarith]; ring
    _ ≤ 1 / (1 / 2) := div_le_div₀ zero_le_one hnum (by norm_num) h1q
    _ = 2 := by norm_num

private lemma norm_faulhaberSum_le {K : ℕ} {z y : ℂ} {R : ℝ}
    (hRz : ‖z‖ ≤ R) (hRK : 2 * (K : ℝ) ≤ R) (hRy : R * ‖y‖ ≤ 1 / 2) :
    ‖∑ r ∈ Finset.Icc 1 K, (faulhaberCoeff r).eval z * y ^ r‖ ≤ 2 * R * ‖y‖ := by
  have hR_nn : 0 ≤ R := le_trans (norm_nonneg z) hRz
  set q : ℝ := R * ‖y‖
  have hq0 : 0 ≤ q := mul_nonneg hR_nn (norm_nonneg y)
  have hterm : ∀ r ∈ Finset.Icc 1 K, ‖(faulhaberCoeff r).eval z * y ^ r‖ ≤ q ^ r := fun r hr => by
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrK : r ≤ K := (Finset.mem_Icc.mp hr).2
    have hmax : max ‖z‖ (2 * (r : ℝ)) ≤ R := by
      refine max_le hRz ?_
      have : (r : ℝ) ≤ (K : ℝ) := by exact_mod_cast hrK
      linarith
    have h1 := norm_eval_faulhaberCoeff_le_div hr1 z
    have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have hc : ‖(faulhaberCoeff r).eval z‖ ≤ R ^ r := by
      calc ‖(faulhaberCoeff r).eval z‖
          ≤ (max ‖z‖ (2 * (r : ℝ))) ^ r / (r : ℝ) := h1
        _ ≤ (max ‖z‖ (2 * (r : ℝ))) ^ r / 1 :=
            div_le_div_of_nonneg_left
              (pow_nonneg (le_trans (norm_nonneg z) (le_max_left _ _)) r) zero_lt_one hr_ge1
        _ = (max ‖z‖ (2 * (r : ℝ))) ^ r := div_one _
        _ ≤ R ^ r := pow_le_pow_left₀ (le_trans (norm_nonneg z) (le_max_left _ _)) hmax r
    rw [norm_mul, norm_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg y) r)
  calc ‖∑ r ∈ Finset.Icc 1 K, (faulhaberCoeff r).eval z * y ^ r‖
      ≤ ∑ r ∈ Finset.Icc 1 K, ‖(faulhaberCoeff r).eval z * y ^ r‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ Finset.Icc 1 K, q ^ r := Finset.sum_le_sum hterm
    _ = q * ∑ j ∈ Finset.range K, q ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
        · intro r hr; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega)
        · intro r₁ hr₁ r₂ hr₂ h
          have := Finset.mem_Icc.mp hr₁; have := Finset.mem_Icc.mp hr₂; omega
        · intro j hj
          exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩,
            by omega⟩
        · intro r hr
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          rw [← pow_succ', Nat.sub_add_cancel hr1]
    _ ≤ q * 2 := mul_le_mul_of_nonneg_left (geom_sum_le_two hq0 hRy K) hq0
    _ = 2 * R * ‖y‖ := by simp only [q]; ring

private lemma norm_picardIter_le {L : ℝ} {K : ℕ} {z : ℂ}
    (hsmall : 16 * max ‖z‖ (2 * (K : ℝ)) * ‖y0C L z‖ ≤ 1 / 4) :
    ∀ j : ℕ, ‖(picardStep L K z)^[j] (y0C L z)‖ ≤ 2 * ‖y0C L z‖
  | 0 => by simp; linarith [norm_nonneg (y0C L z)]
  | j + 1 => by
    have ih := norm_picardIter_le hsmall j
    set R : ℝ := max ‖z‖ (2 * (K : ℝ))
    have hR_nn : 0 ≤ R := le_trans (norm_nonneg z) (le_max_left _ _)
    set y := (picardStep L K z)^[j] (y0C L z)
    have hRy : R * ‖y‖ ≤ 1 / 2 := by
      have : R * ‖y‖ ≤ R * (2 * ‖y0C L z‖) := mul_le_mul_of_nonneg_left ih hR_nn
      linarith
    have hS := norm_faulhaberSum_le (K := K) (z := z) (y := y)
      (le_max_left _ _) (le_max_right _ _) hRy
    have hS_le : ‖∑ r ∈ Finset.Icc 1 K, (faulhaberCoeff r).eval z * y ^ r‖ ≤ 1 / 2 := by
      linarith [mul_le_mul_of_nonneg_left ih hR_nn]
    rw [Function.iterate_succ_apply']
    unfold picardStep
    rw [norm_mul]
    have hexp : ‖Complex.exp (-∑ r ∈ Finset.Icc 1 K, (faulhaberCoeff r).eval z * y ^ r)‖ ≤ 2 := by
      calc ‖Complex.exp (-∑ r ∈ Finset.Icc 1 K, (faulhaberCoeff r).eval z * y ^ r)‖
          ≤ Real.exp ‖-∑ r ∈ Finset.Icc 1 K, (faulhaberCoeff r).eval z * y ^ r‖ :=
            Complex.norm_exp_le_exp_norm _
        _ = Real.exp ‖∑ r ∈ Finset.Icc 1 K, (faulhaberCoeff r).eval z * y ^ r‖ := by rw [norm_neg]
        _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hS_le
        _ ≤ (1 - (1 / 2 : ℝ))⁻¹ := real_exp_le_inv_one_sub (by norm_num)
        _ = 2 := by norm_num
    calc ‖y0C L z‖ * ‖Complex.exp (-∑ r ∈ Finset.Icc 1 K, (faulhaberCoeff r).eval z * y ^ r)‖
        ≤ ‖y0C L z‖ * 2 := mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
      _ = 2 * ‖y0C L z‖ := by ring

/-- Asymptotic complex remainder bound for `nKC`:
`‖nKC L K z - F0C L z - (z - 1) / 2‖ ≤ 80 * (max ‖z‖ (2 * K)) ^ 2 * ‖y0C L z‖` for `K ≥ 1`. -/
lemma norm_nKC_sub_F0C_le (L : ℝ) (K : ℕ) (hK : 1 ≤ K) {z : ℂ}
    (hsmall : 16 * max ‖z‖ (2 * (K : ℝ)) * ‖y0C L z‖ ≤ 1 / 4) :
    ‖nKC L K z - F0C L z - (z - 1) / 2‖ ≤
      80 * (max ‖z‖ (2 * (K : ℝ))) ^ 2 * ‖y0C L z‖ := by
  set R : ℝ := max ‖z‖ (2 * (K : ℝ))
  have hR_nn : 0 ≤ R := le_trans (norm_nonneg z) (le_max_left _ _)
  have hF0_ne : F0C L z ≠ 0 := F0C_ne_zero L z
  have hy0_pos : 0 < ‖y0C L z‖ := norm_pos_iff.mpr (y0C_ne_zero L z)
  have hF0_norm : ‖F0C L z‖ = ‖y0C L z‖⁻¹ := by simp [y0C]
  set yK : ℂ := (picardStep L K z)^[K] (y0C L z)
  set S : ℂ := ∑ r ∈ Finset.Icc 1 K, (faulhaberCoeff r).eval z * yK ^ r
  have hyK_norm : ‖yK‖ ≤ 2 * ‖y0C L z‖ := norm_picardIter_le hsmall K
  have hRyK : R * ‖yK‖ ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hyK_norm hR_nn; linarith
  have hS_norm : ‖S‖ ≤ 4 * R * ‖y0C L z‖ := by
    have h1 := norm_faulhaberSum_le (K := K) (z := z) (y := yK)
      (le_max_left _ _) (le_max_right _ _) hRyK
    have h2 : 2 * R * ‖yK‖ ≤ 2 * R * (2 * ‖y0C L z‖) :=
      mul_le_mul_of_nonneg_left hyK_norm (by positivity)
    linarith
  have hS_le1 : ‖S‖ ≤ 1 := by linarith
  have hnKC_eq : nKC L K z = F0C L z * Complex.exp S := by
    unfold nKC yKC
    rw [Function.iterate_succ_apply']
    change (picardStep L K z yK)⁻¹ = F0C L z * Complex.exp S
    unfold picardStep y0C
    rw [mul_inv, inv_inv, Complex.exp_neg, inv_inv, mul_comm]
  have hS_split : S = (z - 1) / 2 * yK +
      ∑ r ∈ Finset.Icc 2 K, (faulhaberCoeff r).eval z * yK ^ r := by
    have hIcc : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1not : (1 : ℕ) ∉ Finset.Icc 2 K := by simp
    simp only [S, hIcc, Finset.sum_insert h1not, faulhaberCoeff_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, pow_one]
    ring
  have hdecomp : nKC L K z - F0C L z - (z - 1) / 2 =
      F0C L z * (Complex.exp S - 1 - S) +
      (z - 1) / 2 * (F0C L z * yK - 1) +
      F0C L z * ∑ r ∈ Finset.Icc 2 K, (faulhaberCoeff r).eval z * yK ^ r := by
    rw [hnKC_eq, hS_split]
    ring
  rw [hdecomp]
  -- Term 1: `‖F0C L z * (exp S - 1 - S)‖ ≤ 16 * R^2 * ‖y0C L z‖`
  have ht1 : ‖F0C L z * (Complex.exp S - 1 - S)‖ ≤ 16 * R ^ 2 * ‖y0C L z‖ := by
    rw [norm_mul, hF0_norm]
    have hexp := Complex.norm_exp_sub_one_sub_id_le hS_le1
    have hsq : ‖S‖ ^ 2 ≤ (4 * R * ‖y0C L z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hS_norm 2
    calc ‖y0C L z‖⁻¹ * ‖Complex.exp S - 1 - S‖
        ≤ ‖y0C L z‖⁻¹ * (4 * R * ‖y0C L z‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (hexp.trans hsq) (inv_nonneg.mpr hy0_pos.le)
      _ = 16 * R ^ 2 * ‖y0C L z‖ := by field_simp [hy0_pos.ne']; ring
  -- Term 2: `‖(z - 1) / 2 * (F0C L z * yK - 1)‖ ≤ 8 * R^2 * ‖y0C L z‖`
  have ht2 : ‖(z - 1) / 2 * (F0C L z * yK - 1)‖ ≤ 8 * R ^ 2 * ‖y0C L z‖ := by
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    set yprev : ℂ := (picardStep L (K' + 1) z)^[K'] (y0C L z)
    set Sprev : ℂ := ∑ r ∈ Finset.Icc 1 (K' + 1), (faulhaberCoeff r).eval z * yprev ^ r
    have hyprev_norm : ‖yprev‖ ≤ 2 * ‖y0C L z‖ := norm_picardIter_le hsmall K'
    have hRyprev : R * ‖yprev‖ ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hyprev_norm hR_nn; linarith
    have hSprev_norm : ‖Sprev‖ ≤ 4 * R * ‖y0C L z‖ := by
      have h1 := norm_faulhaberSum_le (K := K' + 1) (z := z) (y := yprev)
        (le_max_left _ _) (le_max_right _ _) hRyprev
      have h2 : 2 * R * ‖yprev‖ ≤ 2 * R * (2 * ‖y0C L z‖) :=
        mul_le_mul_of_nonneg_left hyprev_norm (by positivity)
      linarith
    have hFyK : F0C L z * yK - 1 = Complex.exp (-Sprev) - 1 := by
      have hyK_eq : yK = y0C L z * Complex.exp (-Sprev) := by
        exact Function.iterate_succ_apply' (picardStep L (K' + 1) z) K' (y0C L z)
      rw [hyK_eq, ← mul_assoc]
      unfold y0C
      rw [mul_inv_cancel₀ hF0_ne, one_mul]
    have hdiff : ‖F0C L z * yK - 1‖ ≤ 8 * R * ‖y0C L z‖ := by
      rw [hFyK]
      have hneg1 : ‖-Sprev‖ ≤ 1 := by rw [norm_neg]; linarith
      calc ‖Complex.exp (-Sprev) - 1‖ ≤ 2 * ‖-Sprev‖ := Complex.norm_exp_sub_one_le hneg1
        _ = 2 * ‖Sprev‖ := by rw [norm_neg]
        _ ≤ 8 * R * ‖y0C L z‖ := by linarith
    have hc1 : ‖(z - 1) / 2‖ ≤ R := by
      have h1 : ‖(z - 1) / 2‖ = ‖(faulhaberCoeff 1).eval z‖ := by
        rw [faulhaberCoeff_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_one]
        congr 1; ring
      rw [h1]
      have h2 := norm_eval_faulhaberCoeff_le_div (r := 1) le_rfl z
      simp only [Nat.cast_one, pow_one, div_one, mul_one] at h2
      refine h2.trans (max_le (le_max_left _ _) ?_)
      have h2K : (2 : ℝ) ≤ 2 * ((K' + 1 : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((K' + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K' + 1)
        linarith
      exact h2K.trans (le_max_right _ _)
    rw [norm_mul]
    calc ‖(z - 1) / 2‖ * ‖F0C L z * yK - 1‖
        ≤ R * (8 * R * ‖y0C L z‖) := mul_le_mul hc1 hdiff (norm_nonneg _) hR_nn
      _ = 8 * R ^ 2 * ‖y0C L z‖ := by ring
  -- Term 3: `‖F0C L z * ∑ r ∈ Icc 2 K, c_r(z) * yK^r‖ ≤ 8 * R^2 * ‖y0C L z‖`
  have ht3 : ‖F0C L z * ∑ r ∈ Finset.Icc 2 K, (faulhaberCoeff r).eval z * yK ^ r‖ ≤
      8 * R ^ 2 * ‖y0C L z‖ := by
    rw [norm_mul, hF0_norm]
    set q : ℝ := R * ‖yK‖
    have hq0 : 0 ≤ q := mul_nonneg hR_nn (norm_nonneg _)
    have hq_le : q ≤ 2 * R * ‖y0C L z‖ := by
      have := mul_le_mul_of_nonneg_left hyK_norm hR_nn; linarith
    have htail : ‖∑ r ∈ Finset.Icc 2 K, (faulhaberCoeff r).eval z * yK ^ r‖ ≤
        8 * R ^ 2 * ‖y0C L z‖ ^ 2 := by
      have hterm : ∀ r ∈ Finset.Icc 2 K, ‖(faulhaberCoeff r).eval z * yK ^ r‖ ≤ q ^ r :=
        fun r hr => by
          have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
          have hrK : r ≤ K := (Finset.mem_Icc.mp hr).2
          have hmax : max ‖z‖ (2 * (r : ℝ)) ≤ R := by
            refine max_le (le_max_left _ _) ?_
            have : (r : ℝ) ≤ (K : ℝ) := by exact_mod_cast hrK
            linarith [le_max_right ‖z‖ (2 * (K : ℝ))]
          have h1 := norm_eval_faulhaberCoeff_le_div (by omega : 1 ≤ r) z
          have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
          have hc : ‖(faulhaberCoeff r).eval z‖ ≤ R ^ r := by
            calc ‖(faulhaberCoeff r).eval z‖
                ≤ (max ‖z‖ (2 * (r : ℝ))) ^ r / (r : ℝ) := h1
              _ ≤ (max ‖z‖ (2 * (r : ℝ))) ^ r / 1 :=
                  div_le_div_of_nonneg_left
                    (pow_nonneg (le_trans (norm_nonneg z) (le_max_left _ _)) r) zero_lt_one hr_ge1
              _ = (max ‖z‖ (2 * (r : ℝ))) ^ r := div_one _
              _ ≤ R ^ r := pow_le_pow_left₀ (le_trans (norm_nonneg z) (le_max_left _ _)) hmax r
          rw [norm_mul, norm_pow, mul_pow]
          exact mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg _) r)
      calc ‖∑ r ∈ Finset.Icc 2 K, (faulhaberCoeff r).eval z * yK ^ r‖
          ≤ ∑ r ∈ Finset.Icc 2 K, ‖(faulhaberCoeff r).eval z * yK ^ r‖ := norm_sum_le _ _
        _ ≤ ∑ r ∈ Finset.Icc 2 K, q ^ r := Finset.sum_le_sum hterm
        _ = q ^ 2 * ∑ j ∈ Finset.range (K - 1), q ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun r _ => r - 2) ?_ ?_ ?_ ?_
            · intro r hr; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega)
            · intro r₁ hr₁ r₂ hr₂ h
              have := Finset.mem_Icc.mp hr₁; have := Finset.mem_Icc.mp hr₂; omega
            · intro j hj
              exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩,
                by omega⟩
            · intro r hr
              have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
              rw [← pow_add, show 2 + (r - 2) = r by omega]
        _ ≤ q ^ 2 * 2 := mul_le_mul_of_nonneg_left (geom_sum_le_two hq0 hRyK (K - 1)) (sq_nonneg q)
        _ ≤ (2 * R * ‖y0C L z‖) ^ 2 * 2 := by
            gcongr
        _ = 8 * R ^ 2 * ‖y0C L z‖ ^ 2 := by ring
    calc ‖y0C L z‖⁻¹ * ‖∑ r ∈ Finset.Icc 2 K, (faulhaberCoeff r).eval z * yK ^ r‖
        ≤ ‖y0C L z‖⁻¹ * (8 * R ^ 2 * ‖y0C L z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left htail (inv_nonneg.mpr hy0_pos.le)
      _ = 8 * R ^ 2 * ‖y0C L z‖ := by field_simp [hy0_pos.ne']
  have htri : ‖F0C L z * (Complex.exp S - 1 - S) + (z - 1) / 2 * (F0C L z * yK - 1) +
      F0C L z * ∑ r ∈ Finset.Icc 2 K, (faulhaberCoeff r).eval z * yK ^ r‖ ≤
      ‖F0C L z * (Complex.exp S - 1 - S)‖ + ‖(z - 1) / 2 * (F0C L z * yK - 1)‖ +
      ‖F0C L z * ∑ r ∈ Finset.Icc 2 K, (faulhaberCoeff r).eval z * yK ^ r‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hnn : 0 ≤ R ^ 2 * ‖y0C L z‖ := mul_nonneg (sq_nonneg R) hy0_pos.le
  linarith

/-- Uniform upper bound on `‖nKC L K z‖` on a complex disk `‖z - x0‖ ≤ c * x0`. -/
lemma norm_nKC_le_of_disk {L x0 c : ℝ} {K : ℕ} (hK : 1 ≤ K) (hL : 0 ≤ L) (hc0 : 0 ≤ c)
    (hc1 : c < 1) (hx0 : 1 < (1 - c) * x0) {z : ℂ} (hz : z ∈ closedBall (x0 : ℂ) (c * x0))
    (hsmall : 16 * max ‖z‖ (2 * (K : ℝ)) * ‖y0C L z‖ ≤ 1 / 4) :
    ‖nKC L K z‖ ≤ 10 * (1 + c) * x0 * Real.exp (L / ((1 - c) * x0)) := by
  have hx0_pos : 0 < x0 := by nlinarith
  obtain ⟨hz_re, hF0_le, _⟩ := norm_F0C_y0C_disk_bounds hL hc0 hc1 hx0 hz
  obtain ⟨_, _, hz_norm_hi, _, _, _⟩ := disk_inv_bounds hx0_pos hc0 hc1 hz
  have hrem := norm_nKC_sub_F0C_le L K hK hsmall
  set R : ℝ := max ‖z‖ (2 * (K : ℝ))
  have hR_nn : 0 ≤ R := le_trans (norm_nonneg z) (le_max_left _ _)
  have hy0_pos : 0 < ‖y0C L z‖ := norm_pos_iff.mpr (y0C_ne_zero L z)
  have hF0_norm : ‖F0C L z‖ = ‖y0C L z‖⁻¹ := by simp [y0C]
  have hRy0 : R * ‖y0C L z‖ ≤ 1 / 64 := by linarith
  have htail : 80 * R ^ 2 * ‖y0C L z‖ ≤ (1 / 8 : ℝ) * ‖F0C L z‖ := by
    have heq : 80 * R ^ 2 * ‖y0C L z‖ = 80 * (R * ‖y0C L z‖) ^ 2 * ‖F0C L z‖ := by
      rw [hF0_norm]; field_simp [hy0_pos.ne']
    rw [heq]
    have hsq : (R * ‖y0C L z‖) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hR_nn hy0_pos.le) hRy0 2
    have h80 : 80 * (R * ‖y0C L z‖) ^ 2 ≤ 1 / 8 := by nlinarith
    exact mul_le_mul_of_nonneg_right h80 (norm_nonneg _)
  have hlin : ‖(z - 1) / 2‖ ≤ (1 + c) * x0 * Real.exp (L / ((1 - c) * x0)) := by
    have h1 : ‖(z - 1) / 2‖ ≤ ‖z‖ := by
      rw [norm_div, Complex.norm_ofNat]
      have hz1 : 1 ≤ ‖z‖ := le_of_lt (lt_of_lt_of_le hz_re (Complex.re_le_norm z))
      have hsub : ‖z - 1‖ ≤ ‖z‖ + 1 := by
        calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le z 1
          _ = ‖z‖ + 1 := by simp
      linarith
    have hexp1 : 1 ≤ Real.exp (L / ((1 - c) * x0)) :=
      Real.one_le_exp (div_nonneg hL (by linarith))
    have hcx_nn : 0 ≤ (1 + c) * x0 := by positivity
    calc ‖(z - 1) / 2‖ ≤ (1 + c) * x0 := h1.trans hz_norm_hi
      _ = (1 + c) * x0 * 1 := (mul_one _).symm
      _ ≤ (1 + c) * x0 * Real.exp (L / ((1 - c) * x0)) := mul_le_mul_of_nonneg_left hexp1 hcx_nn
  have htri : ‖nKC L K z‖ ≤ ‖nKC L K z - F0C L z - (z - 1) / 2‖ + ‖F0C L z‖ + ‖(z - 1) / 2‖ := by
    have heq : nKC L K z = (nKC L K z - F0C L z - (z - 1) / 2) + F0C L z + (z - 1) / 2 := by ring
    conv_lhs => rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-! ## Section 4: Real Integer Solution Accuracy `abs_nat_sub_nKC_re_le` -/

private lemma neg_log_one_sub_taylor_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (K : ℕ) :
    0 ≤ -Real.log (1 - x) - ∑ r ∈ Finset.Icc 1 K, x ^ r / (r : ℝ) ∧
    -Real.log (1 - x) - ∑ r ∈ Finset.Icc 1 K, x ^ r / (r : ℝ) ≤
      x ^ (K + 1) / (((K : ℝ) + 1) * (1 - x)) := by
  let f : ℝ → ℝ := fun t => -Real.log (1 - t) - ∑ r ∈ Finset.Icc 1 K, t ^ r / (r : ℝ)
  have hf0 : f 0 = 0 := by
    simp only [f, sub_zero, Real.log_one, neg_zero, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    rw [zero_pow (by omega), zero_div]
  have hf_deriv : ∀ t : ℝ, t < 1 → HasDerivAt f (t ^ K / (1 - t)) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := by linarith
    have hlog : HasDerivAt (fun s : ℝ => -Real.log (1 - s)) (1 / (1 - t)) t := by
      have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have hc := ((Real.hasDerivAt_log h1t).comp t hsub).fun_neg
      refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
      field_simp [h1t]
    have hsum : HasDerivAt (fun s : ℝ => ∑ r ∈ Finset.Icc 1 K, s ^ r / (r : ℝ))
        (∑ r ∈ Finset.Icc 1 K, t ^ (r - 1)) t := by
      refine HasDerivAt.fun_sum fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpow := (hasDerivAt_pow r t).div_const (r : ℝ)
      refine hpow.congr_deriv ?_
      field_simp [hr0]
    have hgeom : ∑ r ∈ Finset.Icc 1 K, t ^ (r - 1) = ∑ j ∈ Finset.range K, t ^ j := by
      refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
      · intro r hr; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega)
      · intro r₁ hr₁ r₂ hr₂ h
        have := Finset.mem_Icc.mp hr₁; have := Finset.mem_Icc.mp hr₂; omega
      · intro j hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩,
          by omega⟩
      · intro _ _; rfl
    have hdiff_eq : 1 / (1 - t) - ∑ r ∈ Finset.Icc 1 K, t ^ (r - 1) = t ^ K / (1 - t) := by
      rw [hgeom, geom_sum_eq (by linarith : t ≠ 1)]
      field_simp [h1t, show t - 1 ≠ 0 by linarith]
      ring
    exact (hlog.sub hsum).congr_deriv hdiff_eq
  have hlo : 0 ≤ f x := by
    have hmono : MonotoneOn f (Set.Icc 0 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
      · intro t ht
        exact (hf_deriv t (by linarith [ht.2])).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hf_deriv t (by linarith [ht.2])).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hf_deriv t (by linarith [ht.2])).deriv]
        exact div_nonneg (pow_nonneg ht.1.le K) (by linarith [ht.2])
    rw [← hf0]
    exact hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  have hhi : f x ≤ x ^ (K + 1) / (((K : ℝ) + 1) * (1 - x)) := by
    let g : ℝ → ℝ := fun t => t ^ (K + 1) / (((K : ℝ) + 1) * (1 - x)) - f t
    have hg0 : g 0 = 0 := by simp [g, hf0]
    have hg_deriv : ∀ t : ℝ, t < 1 →
        HasDerivAt g (t ^ K / (1 - x) - t ^ K / (1 - t)) t := by
      intro t ht
      have hK1 : ((K : ℝ) + 1) ≠ 0 := by positivity
      have h1x : 1 - x ≠ 0 := by linarith
      have hpow : HasDerivAt (fun s : ℝ => s ^ (K + 1) / (((K : ℝ) + 1) * (1 - x)))
          (t ^ K / (1 - x)) t := by
        have h := (hasDerivAt_pow (K + 1) t).div_const (((K : ℝ) + 1) * (1 - x))
        refine h.congr_deriv ?_
        push_cast
        field_simp [hK1, h1x]
      exact hpow.sub (hf_deriv t ht)
    have hmono : MonotoneOn g (Set.Icc 0 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
      · intro t ht
        exact (hg_deriv t (by linarith [ht.2])).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hg_deriv t (by linarith [ht.2])).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hg_deriv t (by linarith [ht.2])).deriv]
        have hle : t ^ K / (1 - t) ≤ t ^ K / (1 - x) :=
          div_le_div_of_nonneg_left (pow_nonneg ht.1.le K) (by linarith) (by linarith [ht.2])
        linarith
    have hgx : 0 ≤ g x := by
      rw [← hg0]
      exact hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    dsimp only [g] at hgx
    linarith
  exact ⟨hlo, hhi⟩

private noncomputable def picardStepR (y0 : ℝ) (K m : ℕ) (y : ℝ) : ℝ :=
  y0 * Real.exp (-∑ r ∈ Finset.Icc 1 K,
    ((∑ j ∈ Finset.range m, (j : ℝ) ^ r) / ((r : ℝ) * (m : ℝ))) * y ^ r)

private lemma picardIter_nat_eq_ofReal (L : ℝ) (K m : ℕ) (hm : 1 ≤ m) :
    ∀ j : ℕ, (picardStep L K (m : ℂ))^[j] (y0C L (m : ℂ)) =
      ((picardStepR (Real.exp (-((L + Analytic.logFact (m : ℝ)) / (m : ℝ)))) K m)^[j]
        (Real.exp (-((L + Analytic.logFact (m : ℝ)) / (m : ℝ)))) : ℂ)
  | 0 => by
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    simpa using y0C_ofReal L hmpos
  | j + 1 => by
    have ih := picardIter_nat_eq_ofReal L K m hm j
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    set y : ℝ := (picardStepR (Real.exp (-((L + Analytic.logFact (m : ℝ)) / (m : ℝ)))) K m)^[j]
      (Real.exp (-((L + Analytic.logFact (m : ℝ)) / (m : ℝ))))
    unfold picardStep picardStepR
    have hmC : (m : ℂ) = ((m : ℝ) : ℂ) := by simp
    rw [hmC, y0C_ofReal L hmpos, ← hmC]
    have hsum : (∑ r ∈ Finset.Icc 1 K, (faulhaberCoeff r).eval (m : ℂ) * (y : ℂ) ^ r) =
        ((∑ r ∈ Finset.Icc 1 K,
          ((∑ j ∈ Finset.range m, (j : ℝ) ^ r) / ((r : ℝ) * (m : ℝ))) * y ^ r : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      rw [eval_faulhaberCoeff_nat hr1 hm]
    rw [hsum, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul]

private lemma contractive_iter_dist_le {T : ℝ → ℝ} {y0 ystar q δ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hδ0 : 0 ≤ δ) {I : Set ℝ}
    (hy0 : y0 ∈ I) (hystar : ystar ∈ I) (hmap : ∀ y ∈ I, T y ∈ I)
    (hlip : ∀ y₁ ∈ I, ∀ y₂ ∈ I, |T y₁ - T y₂| ≤ q * |y₁ - y₂|)
    (hfix : |T ystar - ystar| ≤ δ) :
    ∀ j : ℕ, |T^[j] y0 - ystar| ≤ q ^ j * |y0 - ystar| + δ / (1 - q) := by
  have hmem : ∀ j : ℕ, T^[j] y0 ∈ I := by
    intro j
    induction j with
    | zero => simpa using hy0
    | succ j ih => rw [Function.iterate_succ_apply']; exact hmap _ ih
  intro j
  induction j with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
    have : 0 ≤ δ / (1 - q) := div_nonneg hδ0 (by linarith)
    linarith
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have htri : |T (T^[j] y0) - ystar| ≤
        |T (T^[j] y0) - T ystar| + |T ystar - ystar| := by
      simpa using abs_sub_le (T (T^[j] y0)) (T ystar) ystar
    have h1 := hlip (T^[j] y0) (hmem j) ystar hystar
    have hq_mul : q * (q ^ j * |y0 - ystar| + δ / (1 - q)) + δ =
        q ^ (j + 1) * |y0 - ystar| + δ / (1 - q) := by
      rw [pow_succ']
      field_simp [show 1 - q ≠ 0 by linarith]
      ring
    have hstep := mul_le_mul_of_nonneg_left ih hq0
    linarith

/-- Real integer solution accuracy of `nKC` at any binomial solution `Nat.choose n m = t`
with `2 ≤ t`, `2 ≤ m`, `16 * m ≤ n`. -/
lemma abs_nat_sub_nKC_re_le {t m n K : ℕ} (ht : 2 ≤ t) (hm : 2 ≤ m) (hmn : 16 * m ≤ n)
    (hchoose : Nat.choose n m = t) :
    |(n : ℝ) - (nKC (Real.log (t : ℝ)) K (m : ℂ)).re| ≤
      256 * (n : ℝ) * (8 * (m : ℝ) / (n : ℝ)) ^ (K + 1) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have h16m_le : 16 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  set L : ℝ := Real.log (t : ℝ)
  set y0 : ℝ := Real.exp (-((L + Analytic.logFact (m : ℝ)) / (m : ℝ)))
  set ytrue : ℝ := 1 / (n : ℝ)
  have hytrue_pos : 0 < ytrue := by positivity
  -- Exact identity relating `y0` and `ytrue = 1 / n`
  have hprod_eq : (t : ℝ) * (m.factorial : ℝ) =
      (n : ℝ) ^ m * ∏ j ∈ Finset.range m, (1 - (j : ℝ) / (n : ℝ)) := by
    have hdesc : n.choose m * m.factorial = n.descFactorial m := by
      rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
    rw [hchoose] at hdesc
    have hdesc_prod : n.descFactorial m = ∏ j ∈ Finset.range m, (n - j) :=
      Nat.descFactorial_eq_prod_range n m
    have hcast : ((t : ℝ) * (m.factorial : ℝ)) = ∏ j ∈ Finset.range m, ((n : ℝ) - (j : ℝ)) := by
      have h1 : ((t * m.factorial : ℕ) : ℝ) = ((∏ j ∈ Finset.range m, (n - j) : ℕ) : ℝ) := by
        exact_mod_cast hdesc.trans hdesc_prod
      push_cast at h1
      rw [h1]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hj_le : j ≤ n := by have := Finset.mem_range.mp hj; omega
      exact Nat.cast_sub hj_le
    rw [hcast]
    have hfac : ∀ j ∈ Finset.range m, (n : ℝ) - (j : ℝ) = (n : ℝ) * (1 - (j : ℝ) / (n : ℝ)) := by
      intro j _; field_simp [hn_pos.ne']
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hlog_eq : L + Analytic.logFact (m : ℝ) =
      (m : ℝ) * Real.log (n : ℝ) +
        ∑ j ∈ Finset.range m, Real.log (1 - (j : ℝ) / (n : ℝ)) := by
    rw [Analytic.logFact_nat m]
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hprod_pos : ∀ j ∈ Finset.range m, (0 : ℝ) < 1 - (j : ℝ) / (n : ℝ) := by
      intro j hj
      have hj_lt : (j : ℝ) < (n : ℝ) := by exact_mod_cast (by have := Finset.mem_range.mp hj; omega)
      have : (j : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr hj_lt
      linarith
    have hlog_lhs : L + Real.log (m.factorial : ℝ) = Real.log ((t : ℝ) * (m.factorial : ℝ)) :=
      (Real.log_mul ht_pos.ne' hfac_pos.ne').symm
    rw [hlog_lhs, hprod_eq, Real.log_mul (pow_ne_zero m hn_pos.ne')
      (Finset.prod_ne_zero_iff.mpr fun j hj => (hprod_pos j hj).ne'),
      Real.log_pow, Real.log_prod fun j hj => (hprod_pos j hj).ne']
  have hy0_eq : y0 = ytrue *
      Real.exp ((1 / (m : ℝ)) * ∑ j ∈ Finset.range m, (-Real.log (1 - (j : ℝ) / (n : ℝ)))) := by
    have hdiv : -((L + Analytic.logFact (m : ℝ)) / (m : ℝ)) =
        -Real.log (n : ℝ) +
          (1 / (m : ℝ)) * ∑ j ∈ Finset.range m, (-Real.log (1 - (j : ℝ) / (n : ℝ))) := by
      rw [hlog_eq, Finset.sum_neg_distrib]
      field_simp [hm_pos.ne']
      ring
    dsimp only [y0, ytrue]
    rw [hdiv, Real.exp_add, Real.exp_neg, Real.exp_log hn_pos]
    simp only [one_div]
  -- Bounds `ytrue ≤ y0 ≤ 2 * ytrue`
  have hlog_term_bounds : ∀ j ∈ Finset.range m,
      0 ≤ -Real.log (1 - (j : ℝ) / (n : ℝ)) ∧
      -Real.log (1 - (j : ℝ) / (n : ℝ)) ≤ 1 / 15 := by
    intro j hj
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) / (n : ℝ) := by positivity
    have hj_le : (j : ℝ) / (n : ℝ) ≤ 1 / 16 := by
      have : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj_lt.le
      rw [div_le_iff₀ hn_pos]; linarith
    have h1j_pos : 0 < 1 - (j : ℝ) / (n : ℝ) := by linarith
    constructor
    · have := Real.log_nonpos h1j_pos.le (by linarith)
      linarith
    · have h1 : Real.log ((1 - (j : ℝ) / (n : ℝ))⁻¹) ≤ (1 - (j : ℝ) / (n : ℝ))⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr h1j_pos)
      rw [Real.log_inv] at h1
      have h2 : (1 - (j : ℝ) / (n : ℝ))⁻¹ ≤ 16 / 15 := by
        rw [inv_eq_one_div, div_le_iff₀ h1j_pos]; linarith
      linarith
  have havg_nn : 0 ≤ (1 / (m : ℝ)) * ∑ j ∈ Finset.range m, (-Real.log (1 - (j : ℝ) / (n : ℝ))) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j hj => (hlog_term_bounds j hj).1)
  have havg_le : (1 / (m : ℝ)) * ∑ j ∈ Finset.range m, (-Real.log (1 - (j : ℝ) / (n : ℝ))) ≤
      1 / 15 := by
    have hsum_le : ∑ j ∈ Finset.range m, (-Real.log (1 - (j : ℝ) / (n : ℝ))) ≤ (m : ℝ) * (1 / 15) :=
      calc ∑ j ∈ Finset.range m, (-Real.log (1 - (j : ℝ) / (n : ℝ)))
          ≤ ∑ _j ∈ Finset.range m, (1 / 15 : ℝ) :=
            Finset.sum_le_sum fun j hj => (hlog_term_bounds j hj).2
        _ = (m : ℝ) * (1 / 15) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (1 / (m : ℝ)) * ∑ j ∈ Finset.range m, (-Real.log (1 - (j : ℝ) / (n : ℝ)))
        ≤ (1 / (m : ℝ)) * ((m : ℝ) * (1 / 15)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 1 / 15 := by field_simp [hm_pos.ne']
  have hytrue_le_y0 : ytrue ≤ y0 := by
    rw [hy0_eq]
    have h1 : 1 ≤ Real.exp
        ((1 / (m : ℝ)) * ∑ j ∈ Finset.range m, (-Real.log (1 - (j : ℝ) / (n : ℝ)))) :=
      Real.one_le_exp havg_nn
    nlinarith
  have hy0_le_2ytrue : y0 ≤ 2 * ytrue := by
    rw [hy0_eq]
    have hexp : Real.exp
        ((1 / (m : ℝ)) * ∑ j ∈ Finset.range m, (-Real.log (1 - (j : ℝ) / (n : ℝ)))) ≤ 2 := by
      calc Real.exp ((1 / (m : ℝ)) * ∑ j ∈ Finset.range m, (-Real.log (1 - (j : ℝ) / (n : ℝ))))
          ≤ Real.exp (1 / 15) := Real.exp_le_exp.mpr havg_le
        _ ≤ (1 - (1 / 15 : ℝ))⁻¹ := real_exp_le_inv_one_sub (by norm_num)
        _ ≤ 2 := by norm_num
    nlinarith
  have hmy0_le : (m : ℝ) * y0 ≤ 1 / 8 := by
    have h1 : (m : ℝ) * y0 ≤ (m : ℝ) * (2 * ytrue) :=
      mul_le_mul_of_nonneg_left hy0_le_2ytrue hm_pos.le
    have h2 : (m : ℝ) * (2 * ytrue) = 2 * (m : ℝ) / (n : ℝ) := by simp only [ytrue]; ring
    have h3 : 2 * (m : ℝ) / (n : ℝ) ≤ 1 / 8 := by rw [div_le_iff₀ hn_pos]; linarith
    linarith
  -- Real Picard map `T := picardStepR y0 K m` properties on `I = Set.Icc 0 y0`
  let T : ℝ → ℝ := picardStepR y0 K m
  let cR : ℕ → ℝ := fun r => (∑ j ∈ Finset.range m, (j : ℝ) ^ r) / ((r : ℝ) * (m : ℝ))
  have hcR_nn : ∀ r : ℕ, 0 ≤ cR r := fun r => by
    dsimp only [cR]
    exact div_nonneg (Finset.sum_nonneg fun j _ => pow_nonneg (Nat.cast_nonneg j) r)
      (mul_nonneg (Nat.cast_nonneg r) hm_pos.le)
  have hcR_le : ∀ r : ℕ, 1 ≤ r → cR r ≤ (m : ℝ) ^ r / (r : ℝ) := fun r hr => by
    dsimp only [cR]
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hsum : ∑ j ∈ Finset.range m, (j : ℝ) ^ r ≤ (m : ℝ) * (m : ℝ) ^ r := by
      calc ∑ j ∈ Finset.range m, (j : ℝ) ^ r
          ≤ ∑ _j ∈ Finset.range m, (m : ℝ) ^ r := Finset.sum_le_sum fun j hj =>
            pow_le_pow_left₀ (Nat.cast_nonneg j)
              (by exact_mod_cast (Finset.mem_range.mp hj).le) r
        _ = (m : ℝ) * (m : ℝ) ^ r := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (∑ j ∈ Finset.range m, (j : ℝ) ^ r) / ((r : ℝ) * (m : ℝ))
        ≤ ((m : ℝ) * (m : ℝ) ^ r) / ((r : ℝ) * (m : ℝ)) :=
          div_le_div_of_nonneg_right hsum (mul_pos hr_pos hm_pos).le
      _ = (m : ℝ) ^ r / (r : ℝ) := by field_simp [hm_pos.ne', hr_pos.ne']
  have hS_bounds : ∀ y ∈ Set.Icc (0 : ℝ) y0,
      0 ≤ ∑ r ∈ Finset.Icc 1 K, cR r * y ^ r ∧
      ∑ r ∈ Finset.Icc 1 K, cR r * y ^ r ≤ 1 / 4 := by
    intro y hy
    constructor
    · exact Finset.sum_nonneg fun r _ => mul_nonneg (hcR_nn r) (pow_nonneg hy.1 r)
    · set u : ℝ := (m : ℝ) * y0
      have hu0 : 0 ≤ u := mul_nonneg hm_pos.le (le_trans hytrue_pos.le hytrue_le_y0)
      have hu_le : u ≤ 1 / 2 := by linarith
      calc ∑ r ∈ Finset.Icc 1 K, cR r * y ^ r
          ≤ ∑ r ∈ Finset.Icc 1 K, u ^ r := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
            have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
            have hc1 : cR r ≤ (m : ℝ) ^ r := by
              calc cR r ≤ (m : ℝ) ^ r / (r : ℝ) := hcR_le r hr1
                _ ≤ (m : ℝ) ^ r / 1 :=
                    div_le_div_of_nonneg_left (pow_nonneg hm_pos.le r) zero_lt_one hr_ge1
                _ = (m : ℝ) ^ r := div_one _
            rw [mul_pow]
            exact mul_le_mul hc1 (pow_le_pow_left₀ hy.1 hy.2 r)
              (pow_nonneg hy.1 r) (pow_nonneg hm_pos.le r)
        _ = u * ∑ j ∈ Finset.range K, u ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
            · intro r hr; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega)
            · intro r₁ hr₁ r₂ hr₂ h
              have := Finset.mem_Icc.mp hr₁; have := Finset.mem_Icc.mp hr₂; omega
            · intro j hj
              exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩,
                by omega⟩
            · intro r hr
              have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
              rw [← pow_succ', Nat.sub_add_cancel hr1]
        _ ≤ u * 2 := mul_le_mul_of_nonneg_left (geom_sum_le_two hu0 hu_le K) hu0
        _ ≤ 1 / 4 := by linarith
  have hT_map : ∀ y ∈ Set.Icc (0 : ℝ) y0, T y ∈ Set.Icc (0 : ℝ) y0 := by
    intro y hy
    obtain ⟨hS0, _⟩ := hS_bounds y hy
    have hexp_le1 : Real.exp (-∑ r ∈ Finset.Icc 1 K, cR r * y ^ r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    refine ⟨mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le, ?_⟩
    exact mul_le_of_le_one_right (Real.exp_pos _).le hexp_le1
  -- Real Lipschitz bound on `[0, y0]` with `q = 4 * m / n ≤ 1 / 4`
  set q : ℝ := 4 * (m : ℝ) / (n : ℝ)
  have hq0 : 0 ≤ q := by positivity
  have hq_le : q ≤ 1 / 4 := by rw [div_le_iff₀ hn_pos]; linarith
  have hT_lip : ∀ y₁ ∈ Set.Icc (0 : ℝ) y0, ∀ y₂ ∈ Set.Icc (0 : ℝ) y0,
      |T y₁ - T y₂| ≤ q * |y₁ - y₂| := by
    intro y₁ hy₁ y₂ hy₂
    set S₁ : ℝ := ∑ r ∈ Finset.Icc 1 K, cR r * y₁ ^ r
    set S₂ : ℝ := ∑ r ∈ Finset.Icc 1 K, cR r * y₂ ^ r
    have hS1_nn : 0 ≤ S₁ := (hS_bounds y₁ hy₁).1
    have hS2_nn : 0 ≤ S₂ := (hS_bounds y₂ hy₂).1
    have hexp_lip : |Real.exp (-S₁) - Real.exp (-S₂)| ≤ |S₁ - S₂| := by
      have hconv : Convex ℝ (Set.Ici (0 : ℝ)) := convex_Ici 0
      have hbd := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s : ℝ => Real.exp (-s)) (f' := fun s : ℝ => -Real.exp (-s))
        (C := 1)
        (fun s _ => ((hasDerivAt_id s).fun_neg.exp.congr_deriv (by simp)).hasDerivWithinAt)
        (fun s hs => by
          rw [Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ici.mp hs]))
        hS2_nn hS1_nn
      simpa only [Real.norm_eq_abs, one_mul] using hbd
    have hS_lip : |S₁ - S₂| ≤ 2 * (m : ℝ) * |y₁ - y₂| := by
      have hsub : S₁ - S₂ = ∑ r ∈ Finset.Icc 1 K, cR r * (y₁ ^ r - y₂ ^ r) := by
        simp only [S₁, S₂, ← Finset.sum_sub_distrib, ← mul_sub]
      rw [hsub]
      have hpow_diff : ∀ r : ℕ, 1 ≤ r →
          |y₁ ^ r - y₂ ^ r| ≤ (r : ℝ) * y0 ^ (r - 1) * |y₁ - y₂| := by
        intro r hr
        have hconv : Convex ℝ (Set.Icc (0 : ℝ) y0) := convex_Icc 0 y0
        have hbd := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun s : ℝ => s ^ r) (f' := fun s : ℝ => (r : ℝ) * s ^ (r - 1))
          (C := (r : ℝ) * y0 ^ (r - 1))
          (fun s _ => (hasDerivAt_pow r s).hasDerivWithinAt)
          (fun s hs => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg r)
              (pow_nonneg hs.1 (r - 1)))]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 (r - 1))
              (Nat.cast_nonneg r))
          hy₂ hy₁
        simpa only [Real.norm_eq_abs] using hbd
      set u : ℝ := (m : ℝ) * y0
      have hu0 : 0 ≤ u := mul_nonneg hm_pos.le (le_trans hytrue_pos.le hytrue_le_y0)
      calc |∑ r ∈ Finset.Icc 1 K, cR r * (y₁ ^ r - y₂ ^ r)|
          ≤ ∑ r ∈ Finset.Icc 1 K, |cR r * (y₁ ^ r - y₂ ^ r)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ Finset.Icc 1 K, (m : ℝ) * u ^ (r - 1) * |y₁ - y₂| := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
            have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
            rw [abs_mul, abs_of_nonneg (hcR_nn r)]
            calc cR r * |y₁ ^ r - y₂ ^ r|
                ≤ ((m : ℝ) ^ r / (r : ℝ)) * ((r : ℝ) * y0 ^ (r - 1) * |y₁ - y₂|) :=
                  mul_le_mul (hcR_le r hr1) (hpow_diff r hr1) (abs_nonneg _) (by positivity)
              _ = (m : ℝ) ^ r * y0 ^ (r - 1) * |y₁ - y₂| := by field_simp [hr_pos.ne']
              _ = (m : ℝ) * u ^ (r - 1) * |y₁ - y₂| := by
                  have hpow_m : (m : ℝ) ^ r = (m : ℝ) * (m : ℝ) ^ (r - 1) := by
                    rw [← pow_succ', Nat.sub_add_cancel hr1]
                  rw [hpow_m, mul_pow]; ring
        _ = (m : ℝ) * (∑ j ∈ Finset.range K, u ^ j) * |y₁ - y₂| := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
            congr 2
            refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
            · intro r hr; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega)
            · intro r₁ hr₁ r₂ hr₂ h
              have := Finset.mem_Icc.mp hr₁; have := Finset.mem_Icc.mp hr₂; omega
            · intro j hj
              exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩,
                by omega⟩
            · intro _ _; rfl
        _ ≤ (m : ℝ) * 2 * |y₁ - y₂| := by
            gcongr
            exact geom_sum_le_two hu0 (by linarith) K
        _ = 2 * (m : ℝ) * |y₁ - y₂| := by ring
    have hTdiff : T y₁ - T y₂ = y0 * (Real.exp (-S₁) - Real.exp (-S₂)) := by
      dsimp only [T, picardStepR, S₁, S₂, cR]
      rw [mul_sub]
    rw [hTdiff, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h2my0 : y0 * (2 * (m : ℝ)) ≤ q := by
      have h1 : 2 * (m : ℝ) * y0 ≤ 2 * (m : ℝ) * (2 * ytrue) :=
        mul_le_mul_of_nonneg_left hy0_le_2ytrue (by positivity)
      have h2 : 2 * (m : ℝ) * (2 * ytrue) = q := by simp only [ytrue, q]; ring
      linarith
    calc y0 * |Real.exp (-S₁) - Real.exp (-S₂)|
        ≤ y0 * |S₁ - S₂| := mul_le_mul_of_nonneg_left hexp_lip (Real.exp_pos _).le
      _ ≤ y0 * (2 * (m : ℝ) * |y₁ - y₂|) := mul_le_mul_of_nonneg_left hS_lip (Real.exp_pos _).le
      _ = (y0 * (2 * (m : ℝ))) * |y₁ - y₂| := by ring
      _ ≤ q * |y₁ - y₂| := mul_le_mul_of_nonneg_right h2my0 (abs_nonneg _)
  -- Tail defect at `ytrue = 1 / n`
  set τ : ℝ := (1 / (m : ℝ)) * ∑ j ∈ Finset.range m,
      (-Real.log (1 - (j : ℝ) / (n : ℝ)) -
        ∑ r ∈ Finset.Icc 1 K, ((j : ℝ) / (n : ℝ)) ^ r / (r : ℝ))
  have hT_ytrue : T ytrue = ytrue * Real.exp τ := by
    have hsum_swap : (1 / (m : ℝ)) * ∑ j ∈ Finset.range m,
        ∑ r ∈ Finset.Icc 1 K, ((j : ℝ) / (n : ℝ)) ^ r / (r : ℝ) =
        ∑ r ∈ Finset.Icc 1 K, cR r * ytrue ^ r := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [cR, ytrue]
      simp_rw [div_pow, one_pow]
      rw [← Finset.sum_div, ← Finset.sum_div]
      ring
    have hexp_split : (1 / (m : ℝ)) * ∑ j ∈ Finset.range m, (-Real.log (1 - (j : ℝ) / (n : ℝ))) =
        (∑ r ∈ Finset.Icc 1 K, cR r * ytrue ^ r) + τ := by
      dsimp only [τ]
      rw [← hsum_swap, ← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    dsimp only [T, picardStepR, cR]
    rw [hy0_eq, hexp_split, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hτ_bounds : 0 ≤ τ ∧ τ ≤ 2 * ((m : ℝ) / (n : ℝ)) ^ (K + 1) := by
    have hterm : ∀ j ∈ Finset.range m,
        0 ≤ -Real.log (1 - (j : ℝ) / (n : ℝ)) -
          ∑ r ∈ Finset.Icc 1 K, ((j : ℝ) / (n : ℝ)) ^ r / (r : ℝ) ∧
        -Real.log (1 - (j : ℝ) / (n : ℝ)) -
          ∑ r ∈ Finset.Icc 1 K, ((j : ℝ) / (n : ℝ)) ^ r / (r : ℝ) ≤
          2 * ((m : ℝ) / (n : ℝ)) ^ (K + 1) := by
      intro j hj
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) / (n : ℝ) := by positivity
      have hj_le_mn : (j : ℝ) / (n : ℝ) ≤ (m : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hj_lt.le) hn_pos.le
      have hmn_le : (m : ℝ) / (n : ℝ) ≤ 1 / 16 := by rw [div_le_iff₀ hn_pos]; linarith
      obtain ⟨h0, h1⟩ := neg_log_one_sub_taylor_bounds hj_nn (by linarith) K
      refine ⟨h0, h1.trans ?_⟩
      have hden_ge : (1 / 2 : ℝ) ≤ ((K : ℝ) + 1) * (1 - (j : ℝ) / (n : ℝ)) := by
        have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
        have h1j : (1 / 2 : ℝ) ≤ 1 - (j : ℝ) / (n : ℝ) := by linarith
        nlinarith
      calc ((j : ℝ) / (n : ℝ)) ^ (K + 1) / (((K : ℝ) + 1) * (1 - (j : ℝ) / (n : ℝ)))
          ≤ ((m : ℝ) / (n : ℝ)) ^ (K + 1) / (1 / 2) :=
            div_le_div₀ (pow_nonneg (by positivity) _)
              (pow_le_pow_left₀ hj_nn hj_le_mn (K + 1)) (by norm_num) hden_ge
        _ = 2 * ((m : ℝ) / (n : ℝ)) ^ (K + 1) := by ring
    constructor
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j hj => (hterm j hj).1)
    · have hsum_le : ∑ j ∈ Finset.range m,
          (-Real.log (1 - (j : ℝ) / (n : ℝ)) -
            ∑ r ∈ Finset.Icc 1 K, ((j : ℝ) / (n : ℝ)) ^ r / (r : ℝ)) ≤
          (m : ℝ) * (2 * ((m : ℝ) / (n : ℝ)) ^ (K + 1)) := by
        calc _ ≤ ∑ _j ∈ Finset.range m, (2 * ((m : ℝ) / (n : ℝ)) ^ (K + 1)) :=
              Finset.sum_le_sum fun j hj => (hterm j hj).2
          _ = (m : ℝ) * (2 * ((m : ℝ) / (n : ℝ)) ^ (K + 1)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc τ ≤ (1 / (m : ℝ)) * ((m : ℝ) * (2 * ((m : ℝ) / (n : ℝ)) ^ (K + 1))) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 2 * ((m : ℝ) / (n : ℝ)) ^ (K + 1) := by field_simp [hm_pos.ne']
  have hτ_le_half : τ ≤ 1 / 2 := by
    have hmn_le : (m : ℝ) / (n : ℝ) ≤ 1 / 16 := by rw [div_le_iff₀ hn_pos]; linarith
    have hpow_le : ((m : ℝ) / (n : ℝ)) ^ (K + 1) ≤ (1 / 16 : ℝ) ^ 1 := by
      calc ((m : ℝ) / (n : ℝ)) ^ (K + 1) ≤ (1 / 16 : ℝ) ^ (K + 1) :=
            pow_le_pow_left₀ (by positivity) hmn_le (K + 1)
        _ ≤ (1 / 16 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [hτ_bounds.2, show (1 / 16 : ℝ) ^ 1 = 1 / 16 by norm_num]
  have hfix : |T ytrue - ytrue| ≤ 4 * ytrue * ((m : ℝ) / (n : ℝ)) ^ (K + 1) := by
    rw [hT_ytrue, show ytrue * Real.exp τ - ytrue = ytrue * (Real.exp τ - 1) by ring,
      abs_mul, abs_of_pos hytrue_pos, abs_of_nonneg (by linarith [Real.one_le_exp hτ_bounds.1])]
    have hexp_sub : Real.exp τ - 1 ≤ 2 * τ := by
      have h1 := real_exp_le_inv_one_sub (by linarith : τ < 1)
      have h2 : (1 - τ)⁻¹ - 1 ≤ 2 * τ := by
        rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ (by linarith)]
        nlinarith [hτ_bounds.1]
      linarith
    have hmul : ytrue * (Real.exp τ - 1) ≤ ytrue * (2 * (2 * ((m : ℝ) / (n : ℝ)) ^ (K + 1))) :=
      mul_le_mul_of_nonneg_left (hexp_sub.trans (by linarith [hτ_bounds.2])) hytrue_pos.le
    linarith
  -- Apply contraction bound for `K + 1` steps
  have hdist : |T^[K + 1] y0 - ytrue| ≤
      q ^ (K + 1) * |y0 - ytrue| + 4 * ytrue * ((m : ℝ) / (n : ℝ)) ^ (K + 1) / (1 - q) :=
    contractive_iter_dist_le (I := Set.Icc (0 : ℝ) y0) hq0 (by linarith only [hq_le])
      (by positivity : 0 ≤ 4 * ytrue * ((m : ℝ) / (n : ℝ)) ^ (K + 1))
      ⟨(Real.exp_pos _).le, le_rfl⟩ ⟨hytrue_pos.le, hytrue_le_y0⟩ hT_map hT_lip hfix (K + 1)
  set yKR : ℝ := T^[K + 1] y0
  change |yKR - ytrue| ≤
    q ^ (K + 1) * |y0 - ytrue| + 4 * ytrue * ((m : ℝ) / (n : ℝ)) ^ (K + 1) / (1 - q) at hdist
  have hyKR_ge : ytrue / 2 ≤ yKR := by
    have hmemK : T^[K] y0 ∈ Set.Icc (0 : ℝ) y0 := by
      have hmem : ∀ j : ℕ, T^[j] y0 ∈ Set.Icc (0 : ℝ) y0 := by
        intro j; induction j with
        | zero => exact ⟨(Real.exp_pos _).le, le_rfl⟩
        | succ j ih => rw [Function.iterate_succ_apply']; exact hT_map _ ih
      exact hmem K
    have hSK_le : ∑ r ∈ Finset.Icc 1 K, cR r * (T^[K] y0) ^ r ≤ 1 / 4 := (hS_bounds _ hmemK).2
    have hyKR_eq : yKR = y0 * Real.exp (-∑ r ∈ Finset.Icc 1 K, cR r * (T^[K] y0) ^ r) :=
      Function.iterate_succ_apply' T K y0
    rw [hyKR_eq]
    have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-∑ r ∈ Finset.Icc 1 K, cR r * (T^[K] y0) ^ r) := by
      have h1 := Real.add_one_le_exp (-∑ r ∈ Finset.Icc 1 K, cR r * (T^[K] y0) ^ r)
      linarith only [h1, hSK_le]
    nlinarith only [hytrue_le_y0, hytrue_pos, hexp_ge]
  have hyKR_pos : 0 < yKR := by linarith only [hyKR_ge, hytrue_pos]
  have hnKC_re_eq : (nKC L K (m : ℂ)).re = 1 / yKR := by
    have hyKC_eq : yKC L K (m : ℂ) = (yKR : ℂ) := picardIter_nat_eq_ofReal L K m hm1 (K + 1)
    unfold nKC
    rw [hyKC_eq, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  rw [hnKC_re_eq]
  have hy0_dist : |y0 - ytrue| ≤ ytrue := by
    rw [abs_of_nonneg (by linarith only [hytrue_le_y0])]; linarith only [hy0_le_2ytrue]
  have hpow_mono : ((m : ℝ) / (n : ℝ)) ^ (K + 1) ≤ q ^ (K + 1) := by
    refine pow_le_pow_left₀ (by positivity) ?_ (K + 1)
    exact div_le_div_of_nonneg_right (by linarith only [hm_pos]) hn_pos.le
  have hy_err : |yKR - ytrue| ≤ 7 * ytrue * q ^ (K + 1) := by
    have h1q : (3 / 4 : ℝ) ≤ 1 - q := by linarith only [hq_le]
    have hqpow_nn : 0 ≤ q ^ (K + 1) := pow_nonneg hq0 (K + 1)
    have hdiv_le : 4 * ytrue * ((m : ℝ) / (n : ℝ)) ^ (K + 1) / (1 - q) ≤
        6 * ytrue * q ^ (K + 1) := by
      have hnum : 4 * ytrue * ((m : ℝ) / (n : ℝ)) ^ (K + 1) ≤ 4 * ytrue * q ^ (K + 1) :=
        mul_le_mul_of_nonneg_left hpow_mono (by positivity)
      calc 4 * ytrue * ((m : ℝ) / (n : ℝ)) ^ (K + 1) / (1 - q)
          ≤ 4 * ytrue * q ^ (K + 1) / (3 / 4) :=
            div_le_div₀ (by positivity) hnum (by norm_num) h1q
        _ = (16 / 3 : ℝ) * ytrue * q ^ (K + 1) := by ring
        _ ≤ 6 * ytrue * q ^ (K + 1) := by nlinarith only [hytrue_pos, hqpow_nn]
    have hq_mul : q ^ (K + 1) * |y0 - ytrue| ≤ q ^ (K + 1) * ytrue :=
      mul_le_mul_of_nonneg_left hy0_dist hqpow_nn
    linarith only [hdist, hdiv_le, hq_mul]
  have hsub_eq : (n : ℝ) - 1 / yKR = (yKR - ytrue) / (ytrue * yKR) := by
    dsimp only [ytrue]
    field_simp [hn_pos.ne', hyKR_pos.ne']
  rw [hsub_eq, abs_div, abs_of_pos (mul_pos hytrue_pos hyKR_pos)]
  have hq8 : q ^ (K + 1) ≤ (8 * (m : ℝ) / (n : ℝ)) ^ (K + 1) := by
    refine pow_le_pow_left₀ hq0 ?_ (K + 1)
    exact div_le_div_of_nonneg_right (by linarith only [hm_pos]) hn_pos.le
  have h8pow_nn : 0 ≤ (8 * (m : ℝ) / (n : ℝ)) ^ (K + 1) := by positivity
  calc |yKR - ytrue| / (ytrue * yKR)
      ≤ (7 * ytrue * q ^ (K + 1)) / (ytrue * (ytrue / 2)) :=
        div_le_div₀ (by positivity) hy_err (by positivity)
          (mul_le_mul_of_nonneg_left hyKR_ge hytrue_pos.le)
    _ = 14 * (n : ℝ) * q ^ (K + 1) := by dsimp only [ytrue]; field_simp [hn_pos.ne']; ring
    _ ≤ 14 * (n : ℝ) * (8 * (m : ℝ) / (n : ℝ)) ^ (K + 1) :=
        mul_le_mul_of_nonneg_left hq8 (by positivity)
    _ ≤ 256 * (n : ℝ) * (8 * (m : ℝ) / (n : ℝ)) ^ (K + 1) := by
        nlinarith only [hn_pos, h8pow_nn]

/-! ## Section 5: Local Step C Recentered Perturbation Bounds -/

/-- Real smooth phase function `gReal L u = log u + u * (L + Analytic.logFact (1 / u))`. -/
noncomputable def gReal (L : ℝ) (u : ℝ) : ℝ :=
  Real.log u + u * (L + Analytic.logFact (1 / u))

/-- Complex holomorphic phase function `gComplex L u = log u + u * (L + logFactC (1 / u))`. -/
noncomputable def gComplex (L : ℝ) (u : ℂ) : ℂ :=
  Complex.log u + u * ((L : ℂ) + logFactC (1 / u))

/-- Exact first derivative of `gReal L` at `u > 0`. -/
lemma hasDerivAt_gReal (L : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (gReal L)
      (1 / u + L + Analytic.logFact (1 / u) - (1 / u) * Analytic.logFactDeriv (1 / u)) u := by
  have hu0 : u ≠ 0 := hu.ne'
  have h1u : -1 < 1 / u := by
    have hpos : 0 < 1 / u := by positivity
    linarith
  have hinv : HasDerivAt (fun s : ℝ => 1 / s) (-(1 / u ^ 2)) u := by
    have h := (hasDerivAt_id u).fun_inv hu0
    refine (h.congr_of_eventuallyEq
      (Eventually.of_forall fun s => by simp [one_div])).congr_deriv ?_
    simp only [id_eq]
    field_simp [hu0]
  have hlog : HasDerivAt Real.log (1 / u) u := by
    simpa [one_div] using Real.hasDerivAt_log hu0
  have hlf : HasDerivAt (fun s : ℝ => Analytic.logFact (1 / s))
      (Analytic.logFactDeriv (1 / u) * (-(1 / u ^ 2))) u := by
    have h := (Analytic.hasDerivAt_logFact h1u).comp u hinv
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hmul := (hasDerivAt_id u).mul (hlf.const_add L)
  refine (hlog.add hmul).congr_deriv ?_
  simp only [id_eq]
  field_simp [hu0]
  ring

/-- Strictly positive lower bound `L < deriv (gReal L) u` for all `0 < u ≤ 1`. -/
lemma lt_deriv_gReal (L : ℝ) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    L < deriv (gReal L) u := by
  rw [(hasDerivAt_gReal L hu0).deriv]
  set x : ℝ := 1 / u
  have hx1 : 1 ≤ x := by rw [one_le_div hu0]; exact hu1
  have hx_pos : 0 < x := by linarith
  have hlf_lo := (Analytic.logFact_bounds (by linarith : -1 < x)).1
  have hdig_hi : Analytic.logFactDeriv x < Real.log (x + 1) - 1 / (2 * (x + 1)) :=
    Analytic.digamma_lt (by linarith)
  have hmul_hi : x * Analytic.logFactDeriv x < x * (Real.log (x + 1) - 1 / (2 * (x + 1))) :=
    mul_lt_mul_of_pos_left hdig_hi hx_pos
  have hlog_pos : 0 < Real.log (x + 1) := Real.log_pos (by linarith)
  have hfrac : 1 / 4 ≤ x / (2 * (x + 1)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have heq : x * (Real.log (x + 1) - 1 / (2 * (x + 1))) =
      x * Real.log (x + 1) - x / (2 * (x + 1)) := by ring
  linarith

/-- Clean upper bound `deriv (gReal L) u < L + log (1 / u + 1) / 2 + 1` for all `0 < u ≤ 1`. -/
lemma deriv_gReal_lt (L : ℝ) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    deriv (gReal L) u < L + Real.log (1 / u + 1) / 2 + 1 := by
  rw [(hasDerivAt_gReal L hu0).deriv]
  set x : ℝ := 1 / u
  have hx1 : 1 ≤ x := by rw [one_le_div hu0]; exact hu1
  have hx_pos : 0 < x := by linarith
  have hlf_hi := (Analytic.logFact_bounds (by linarith : -1 < x)).2
  have hdig_lo : Real.log (x + 1) - 1 / (2 * (x + 1)) - 1 / (12 * (x + 1) ^ 2) <
      Analytic.logFactDeriv x := Analytic.lt_digamma (by linarith)
  have hmul_lo : x * (Real.log (x + 1) - 1 / (2 * (x + 1)) - 1 / (12 * (x + 1) ^ 2)) <
      x * Analytic.logFactDeriv x := mul_lt_mul_of_pos_left hdig_lo hx_pos
  have h1 : 1 / (12 * (x + 1)) ≤ 1 / 12 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h2 : x / (2 * (x + 1)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h3 : x / (12 * (x + 1) ^ 2) ≤ 1 / 12 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have heq : x * (Real.log (x + 1) - 1 / (2 * (x + 1)) - 1 / (12 * (x + 1) ^ 2)) =
      x * Real.log (x + 1) - x / (2 * (x + 1)) - x / (12 * (x + 1) ^ 2) := by ring
  linarith

/-- Convenient upper bound `deriv (gReal L) u < 2 * L` when `2 / u ≤ L` and `0 < u ≤ 1`. -/
lemma deriv_gReal_lt_two_mul {L u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hLu : 2 / u ≤ L) :
    deriv (gReal L) u < 2 * L := by
  have hlt := deriv_gReal_lt L hu0 hu1
  have hlog : Real.log (1 / u + 1) ≤ 1 / u := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / u + 1)]
  have h1u : 1 ≤ 1 / u := by rw [one_le_div hu0]; exact hu1
  have h2u : 2 / u = 2 * (1 / u) := by ring
  linarith

/-- Agreement of `gComplex L` and `gReal L` on positive reals `u > 0`. -/
lemma gComplex_ofReal (L : ℝ) {u : ℝ} (hu : 0 < u) :
    gComplex L (u : ℂ) = (gReal L u : ℂ) := by
  unfold gComplex gReal
  have h1u : 0 < 1 / u := by positivity
  have hcast : (1 : ℂ) / (u : ℂ) = ((1 / u : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, logFactC_ofReal (by linarith : -1 < 1 / u), ← Complex.ofReal_log hu.le]
  push_cast
  ring

/-- Exponential identity `Complex.exp (gComplex L u) = u * F0C L (1 / u)` for `0 < u.re`. -/
lemma exp_gComplex_eq (L : ℝ) {u : ℂ} (hu : 0 < u.re) :
    Complex.exp (gComplex L u) = u * F0C L (1 / u) := by
  have hu0 : u ≠ 0 := ne_zero_of_re_pos hu
  unfold gComplex F0C
  rw [Complex.exp_add, Complex.exp_log hu0]
  congr 2
  rw [one_div, div_inv_eq_mul, mul_comm]

private lemma inv_re_pos_of_re_pos {u : ℂ} (hu : 0 < u.re) : 0 < (1 / u).re := by
  rw [one_div, Complex.inv_re]
  exact div_pos hu (Complex.normSq_pos.mpr (ne_zero_of_re_pos hu))

private lemma hasDerivAt_gComplex (L : ℝ) {u : ℂ} (hu : 0 < u.re) :
    HasDerivAt (gComplex L)
      (1 / u + (L : ℂ) + logFactC (1 / u) - (1 / u) * deriv logFactC (1 / u)) u := by
  have hu0 : u ≠ 0 := ne_zero_of_re_pos hu
  have h1u_re : 0 < (1 / u).re := inv_re_pos_of_re_pos hu
  have hinv : HasDerivAt (fun w : ℂ => 1 / w) (-(1 / u ^ 2)) u := by
    have h := (hasDerivAt_id u).fun_inv hu0
    refine (h.congr_of_eventuallyEq
      (Eventually.of_forall fun w => by simp [one_div])).congr_deriv ?_
    simp only [id_eq]; field_simp [hu0]
  have hlog : HasDerivAt Complex.log (1 / u) u := by
    simpa [one_div] using Complex.hasDerivAt_log (mem_slitPlane_of_re_pos hu)
  have hlf_at : HasDerivAt logFactC (deriv logFactC (1 / u)) (1 / u) := by
    have h := hasDerivAt_logFactC (z := 1 / u) (by linarith)
    rwa [← h.deriv] at h
  have hlf : HasDerivAt (fun w : ℂ => logFactC (1 / w))
      (deriv logFactC (1 / u) * (-(1 / u ^ 2))) u :=
    (hlf_at.comp u hinv).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hmul := (hasDerivAt_id u).mul (hlf.const_add (L : ℂ))
  refine (hlog.add hmul).congr_deriv ?_
  simp only [id_eq]
  field_simp [hu0]
  ring

private lemma deriv_gComplex_ofReal (L : ℝ) {u : ℝ} (hu : 0 < u) :
    deriv (gComplex L) (u : ℂ) = ((deriv (gReal L) u : ℝ) : ℂ) := by
  have huC : 0 < ((u : ℂ)).re := by simpa using hu
  have hdC : HasDerivAt (fun t : ℝ => gComplex L (t : ℂ)) (deriv (gComplex L) (u : ℂ)) u := by
    have h := (hasDerivAt_gComplex L huC).comp_ofReal
    rwa [(hasDerivAt_gComplex L huC).deriv]
  have hdR : HasDerivAt (fun t : ℝ => (gReal L t : ℂ)) ((deriv (gReal L) u : ℝ) : ℂ) u := by
    have h := (hasDerivAt_gReal L hu).ofReal_comp
    rwa [(hasDerivAt_gReal L hu).deriv]
  have hev : (fun t : ℝ => gComplex L (t : ℂ)) =ᶠ[𝓝 u] fun t : ℝ => (gReal L t : ℂ) := by
    filter_upwards [eventually_gt_nhds hu] with t ht
    exact gComplex_ofReal L ht
  exact (hdC.congr_of_eventuallyEq hev.symm).unique hdR

private lemma hasDerivAt_deriv_gComplex (L : ℝ) {u : ℂ} (hu : 0 < u.re) :
    HasDerivAt (deriv (gComplex L))
      (-((1 / u) ^ 2 * (1 / u + 2) / (2 * (1 / u + 1) ^ 2)) +
        (1 / u) ^ 3 * deriv (deriv binetJC) (1 / u + 1)) u := by
  have hu0 : u ≠ 0 := ne_zero_of_re_pos hu
  have h1u_re : 0 < (1 / u).re := inv_re_pos_of_re_pos hu
  have h1u1_ne : 1 / u + 1 ≠ 0 := ne_zero_of_re_pos (by
    simp only [Complex.add_re, Complex.one_re]; linarith)
  have hinv : HasDerivAt (fun w : ℂ => 1 / w) (-(1 / u ^ 2)) u := by
    have h := (hasDerivAt_id u).fun_inv hu0
    refine (h.congr_of_eventuallyEq
      (Eventually.of_forall fun w => by simp [one_div])).congr_deriv ?_
    simp only [id_eq]; field_simp [hu0]
  have hlf_at : HasDerivAt logFactC (deriv logFactC (1 / u)) (1 / u) := by
    have h := hasDerivAt_logFactC (z := 1 / u) (by linarith)
    rwa [← h.deriv] at h
  have hlf : HasDerivAt (fun w : ℂ => logFactC (1 / w))
      (deriv logFactC (1 / u) * (-(1 / u ^ 2))) u :=
    (hlf_at.comp u hinv).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hlf2_at := hasDerivAt_deriv_logFactC (z := 1 / u) (by linarith)
  have hlf2 : HasDerivAt (fun w : ℂ => deriv logFactC (1 / w))
      ((1 / (1 / u + 1) + 1 / (2 * (1 / u + 1) ^ 2) +
        deriv (deriv binetJC) (1 / u + 1)) * (-(1 / u ^ 2))) u :=
    (hlf2_at.comp u hinv).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hprod := hinv.mul hlf2
  have hsum := ((hinv.add_const (L : ℂ)).add hlf).sub hprod
  have hd : HasDerivAt
      (fun w : ℂ => 1 / w + (L : ℂ) + logFactC (1 / w) - (1 / w) * deriv logFactC (1 / w))
      (-((1 / u) ^ 2 * (1 / u + 2) / (2 * (1 / u + 1) ^ 2)) +
        (1 / u) ^ 3 * deriv (deriv binetJC) (1 / u + 1)) u := by
    refine hsum.congr_deriv ?_
    set z : ℂ := 1 / u
    have hz1 : z + 1 ≠ 0 := h1u1_ne
    have hsq : 1 / u ^ 2 = z ^ 2 := by simp only [z, one_div, inv_pow]
    have hcb : 1 / u ^ 3 = z ^ 3 := by simp only [z, one_div, inv_pow]
    rw [hsq]
    field_simp [hz1]
    ring
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hu] with w hw
  exact (hasDerivAt_gComplex L hw).deriv

/-- Uniform bound on `‖deriv (deriv (gComplex L)) u‖` on the disk
`‖u - u_star‖ ≤ (19 / 20) * u_star` for `0 < u_star ≤ 1 / 100`. -/
lemma norm_deriv2_gComplex_le (L : ℝ) {u_star : ℝ} (hu0 : 0 < u_star) (hu100 : u_star ≤ 1 / 100)
    {u : ℂ} (hu : u ∈ closedBall (u_star : ℂ) ((19 / 20 : ℝ) * u_star)) :
    ‖deriv (deriv (gComplex L)) u‖ ≤ 11 * (1 / u_star) := by
  set x_star : ℝ := 1 / u_star
  have hx100 : 100 ≤ x_star := by
    rw [show x_star = 1 / u_star from rfl, le_div_iff₀ hu0]; linarith
  obtain ⟨hre_lo, hnorm_lo, _, hinv_lo, _, hsqrt_le⟩ :=
    disk_inv_bounds hu0 (by norm_num : (0 : ℝ) ≤ 19 / 20) (by norm_num : (19 / 20 : ℝ) < 1) hu
  have hu_re : 0 < u.re := by linarith
  rw [(hasDerivAt_deriv_gComplex L hu_re).deriv]
  set z : ℂ := 1 / u
  have hz_re_ge : x_star / 2 ≤ z.re := by
    have h1 : x_star / 2 ≤ 1 / ((1 + (19 / 20 : ℝ)) * u_star) := by
      simp only [x_star]
      rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
      linarith
    exact h1.trans hinv_lo
  have hz_re_pos : 0 < z.re := by linarith
  have hz_norm_le : ‖z‖ ≤ 20 * x_star := by
    simp only [z, x_star, norm_div, norm_one]
    calc 1 / ‖u‖ ≤ 1 / ((1 - (19 / 20 : ℝ)) * u_star) :=
          one_div_le_one_div_of_le (by positivity) hnorm_lo
      _ = 20 * (1 / u_star) := by field_simp [hu0.ne']; ring
  have hz1_norm_ge : ‖z‖ ≤ ‖z + 1‖ := by
    have hsq : Complex.normSq z ≤ Complex.normSq (z + 1) := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
        Complex.one_im, add_zero]
      nlinarith
    simpa only [Complex.norm_def] using Real.sqrt_le_sqrt hsq
  have hz1_norm_pos : 0 < ‖z + 1‖ :=
    lt_of_lt_of_le (lt_of_lt_of_le hz_re_pos (Complex.re_le_norm z)) hz1_norm_ge
  -- First term: `‖-(z^2 * (z + 2) / (2 * (z + 1)^2))‖ ≤ 10 * x_star + 1`
  have ht1 : ‖-(z ^ 2 * (z + 2) / (2 * (z + 1) ^ 2))‖ ≤ 10 * x_star + 1 := by
    rw [norm_neg, norm_div, norm_mul, norm_pow, norm_mul, Complex.norm_ofNat, norm_pow]
    have hratio : ‖z‖ ^ 2 / ‖z + 1‖ ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hz1_norm_pos)]
      exact pow_le_pow_left₀ (norm_nonneg z) hz1_norm_ge 2
    have hz2 : ‖z + 2‖ ≤ ‖z‖ + 2 := by
      calc ‖z + 2‖ ≤ ‖z‖ + ‖(2 : ℂ)‖ := norm_add_le z 2
        _ = ‖z‖ + 2 := by simp
    calc ‖z‖ ^ 2 * ‖z + 2‖ / (2 * ‖z + 1‖ ^ 2)
        = (‖z‖ ^ 2 / ‖z + 1‖ ^ 2) * (‖z + 2‖ / 2) := by ring
      _ ≤ 1 * ((‖z‖ + 2) / 2) :=
          mul_le_mul hratio (by linarith) (by positivity) zero_le_one
      _ ≤ 10 * x_star + 1 := by linarith
  -- Second term: `‖z^3 * deriv (deriv binetJC) (z + 1)‖ ≤ 7`
  have ht2 : ‖z ^ 3 * deriv (deriv binetJC) (z + 1)‖ ≤ 7 := by
    rw [norm_mul, norm_pow]
    have hJ2 := norm_deriv2_binetJC_le (u := z + 1) (by simp; linarith)
    have hz1_re_ge : z.re ≤ (z + 1).re := by simp
    have hJ2' : ‖deriv (deriv binetJC) (z + 1)‖ ≤ 1 / (6 * z.re ^ 3) :=
      hJ2.trans (one_div_le_one_div_of_le (by positivity)
        (by gcongr))
    have hratio_z : ‖z‖ / z.re ≤ 10 / 3 := by
      have hsqrt_ge : (3 / 10 : ℝ) ≤ Real.sqrt (1 - (19 / 20 : ℝ) ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num
      have hu_norm_pos : 0 < ‖u‖ := lt_of_lt_of_le hu_re (Complex.re_le_norm u)
      have hratio_eq : ‖z‖ / z.re = ‖u‖ / u.re := by
        simp only [z, one_div, norm_inv, Complex.inv_re, Complex.normSq_eq_norm_sq]
        field_simp [hu_norm_pos.ne', hu_re.ne']
      rw [hratio_eq, div_le_iff₀ hu_re]
      have : (3 / 10 : ℝ) * ‖u‖ ≤ u.re := by
        calc (3 / 10 : ℝ) * ‖u‖ ≤ Real.sqrt (1 - (19 / 20 : ℝ) ^ 2) * ‖u‖ :=
              mul_le_mul_of_nonneg_right hsqrt_ge hu_norm_pos.le
          _ ≤ u.re := hsqrt_le
      linarith
    calc ‖z‖ ^ 3 * ‖deriv (deriv binetJC) (z + 1)‖
        ≤ ‖z‖ ^ 3 * (1 / (6 * z.re ^ 3)) := mul_le_mul_of_nonneg_left hJ2' (by positivity)
      _ = (‖z‖ / z.re) ^ 3 / 6 := by rw [div_pow]; ring
      _ ≤ (10 / 3 : ℝ) ^ 3 / 6 := by gcongr
      _ ≤ 7 := by norm_num
  calc ‖-(z ^ 2 * (z + 2) / (2 * (z + 1) ^ 2)) + z ^ 3 * deriv (deriv binetJC) (z + 1)‖
      ≤ ‖-(z ^ 2 * (z + 2) / (2 * (z + 1) ^ 2))‖ + ‖z ^ 3 * deriv (deriv binetJC) (z + 1)‖ :=
        norm_add_le _ _
    _ ≤ (10 * x_star + 1) + 7 := add_le_add ht1 ht2
    _ ≤ 11 * x_star := by linarith

/-- Pole-removed macroscopic curve `GtildeC L K u = u * nKC L K (1 / u) - (1 - u) / 2`. -/
noncomputable def GtildeC (L : ℝ) (K : ℕ) (u : ℂ) : ℂ :=
  u * nKC L K (1 / u) - (1 - u) / 2

/-- Recentered normalized curve at `u_star` with local slope `lam_star = deriv (gReal L) u_star`. -/
noncomputable def GhatC (L : ℝ) (K : ℕ) (u_star : ℝ) (ζ : ℂ) : ℂ :=
  GtildeC L K ((u_star : ℂ) + ζ / ((deriv (gReal L) u_star : ℝ) : ℂ)) /
    ((u_star : ℂ) * F0C L ((1 / u_star : ℝ) : ℂ))

/-- First Step C perturbation `Φ1(ζ) = GhatC L K u_star ζ * exp (-ζ) - 1`. -/
noncomputable def localPerturb1 (L : ℝ) (K : ℕ) (u_star : ℝ) (ζ : ℂ) : ℂ :=
  GhatC L K u_star ζ * Complex.exp (-ζ) - 1

/-- Second Step C perturbation `Φ2(ζ) = (GhatC L K u_star ζ) ^ 2 * exp (-2 * ζ) - 1`. -/
noncomputable def localPerturb2 (L : ℝ) (K : ℕ) (u_star : ℝ) (ζ : ℂ) : ℂ :=
  (GhatC L K u_star ζ) ^ 2 * Complex.exp (-2 * ζ) - 1

/-- Reality of `GtildeC L K` on positive reals `u > 0`. -/
lemma im_GtildeC_ofReal (L : ℝ) (K : ℕ) {u : ℝ} (hu : 0 < u) :
    (GtildeC L K (u : ℂ)).im = 0 := by
  unfold GtildeC
  have h1u : 0 < 1 / u := by positivity
  have hcast : (1 : ℂ) / (u : ℂ) = ((1 / u : ℝ) : ℂ) := by push_cast; rfl
  have him : (nKC L K ((1 / u : ℝ) : ℂ)).im = 0 := im_nKC_ofReal L K h1u
  rw [hcast]
  have h2im : ((1 - (u : ℂ)) / 2).im = 0 := by
    have : (1 - (u : ℂ)) / 2 = (((1 - u) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_im]
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, him, h2im,
    mul_zero, zero_mul, add_zero, sub_zero]

/-- Reality of `GhatC L K u_star` on real `w` with `0 < u_star + w / deriv (gReal L) u_star`. -/
lemma im_GhatC_ofReal (L : ℝ) (K : ℕ) {u_star w : ℝ} (hu : 0 < u_star)
    (hw : 0 < u_star + w / deriv (gReal L) u_star) :
    (GhatC L K u_star (w : ℂ)).im = 0 := by
  unfold GhatC
  have h1u : 0 < 1 / u_star := by positivity
  have harg : (u_star : ℂ) + (w : ℂ) / ((deriv (gReal L) u_star : ℝ) : ℂ) =
      ((u_star + w / deriv (gReal L) u_star : ℝ) : ℂ) := by push_cast; rfl
  rw [harg, F0C_ofReal L h1u]
  set a : ℂ := GtildeC L K ((u_star + w / deriv (gReal L) u_star : ℝ) : ℂ)
  have ha : a.im = 0 := im_GtildeC_ofReal L K hw
  have ha_eq : a = (a.re : ℂ) := Complex.ext rfl (by simpa using ha)
  rw [ha_eq, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_im]

/-- Holomorphy of `GtildeC L K` on `{u : ℂ | 0 < u.re}`. -/
lemma differentiableOn_GtildeC (L : ℝ) (K : ℕ) :
    DifferentiableOn ℂ (GtildeC L K) {u : ℂ | 0 < u.re} := by
  intro u hu
  have hu0 : u ≠ 0 := ne_zero_of_re_pos hu
  have h1u : 0 < (1 / u).re := inv_re_pos_of_re_pos hu
  have hinv : DifferentiableAt ℂ (fun w : ℂ => 1 / w) u :=
    (differentiableAt_const _).div differentiableAt_id hu0
  have hn : DifferentiableAt ℂ (nKC L K) (1 / u) :=
    (differentiableOn_nKC L K (fun _ hw => hw)).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds h1u)
  have hcomp : DifferentiableAt ℂ (fun w : ℂ => nKC L K (1 / w)) u :=
    DifferentiableAt.comp (g := nKC L K) u hn hinv
  have hlin : DifferentiableAt ℂ (fun w : ℂ => (1 - w) / 2) u :=
    ((differentiableAt_const _).sub differentiableAt_id).div_const 2
  exact ((differentiableAt_id.mul hcomp).sub hlin).differentiableWithinAt

/-- Holomorphy of `GhatC L K u_star` on the open half-plane
`{ζ : ℂ | 0 < ((u_star : ℂ) + ζ / ((deriv (gReal L) u_star : ℝ) : ℂ)).re}`. -/
lemma differentiableOn_GhatC (L : ℝ) (K : ℕ) (u_star : ℝ) :
    DifferentiableOn ℂ (GhatC L K u_star)
      {ζ : ℂ | 0 < ((u_star : ℂ) + ζ / ((deriv (gReal L) u_star : ℝ) : ℂ)).re} := by
  intro ζ hζ
  have haff : DifferentiableAt ℂ
      (fun w : ℂ => (u_star : ℂ) + w / ((deriv (gReal L) u_star : ℝ) : ℂ)) ζ :=
    (differentiableAt_const _).add (differentiableAt_id.div_const _)
  have hGt : DifferentiableAt ℂ (GtildeC L K)
      ((u_star : ℂ) + ζ / ((deriv (gReal L) u_star : ℝ) : ℂ)) :=
    (differentiableOn_GtildeC L K).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hζ)
  have hcomp : DifferentiableAt ℂ
      (fun w : ℂ => GtildeC L K ((u_star : ℂ) + w / ((deriv (gReal L) u_star : ℝ) : ℂ))) ζ :=
    DifferentiableAt.comp (g := GtildeC L K) ζ hGt haff
  exact (hcomp.div_const _).differentiableWithinAt

/-- Holomorphy of `localPerturb1 L K u_star` on the open half-plane
`{ζ : ℂ | 0 < ((u_star : ℂ) + ζ / ((deriv (gReal L) u_star : ℝ) : ℂ)).re}`. -/
lemma differentiableOn_localPerturb1 (L : ℝ) (K : ℕ) (u_star : ℝ) :
    DifferentiableOn ℂ (localPerturb1 L K u_star)
      {ζ : ℂ | 0 < ((u_star : ℂ) + ζ / ((deriv (gReal L) u_star : ℝ) : ℂ)).re} := by
  intro ζ hζ
  have hG := (differentiableOn_GhatC L K u_star ζ hζ)
  have hexp : DifferentiableWithinAt ℂ (fun w : ℂ => Complex.exp (-w))
      {ζ : ℂ | 0 < ((u_star : ℂ) + ζ / ((deriv (gReal L) u_star : ℝ) : ℂ)).re} ζ :=
    (differentiableAt_id.neg.cexp).differentiableWithinAt
  exact (hG.mul hexp).sub (differentiableWithinAt_const _)

/-- Holomorphy of `localPerturb2 L K u_star` on the open half-plane
`{ζ : ℂ | 0 < ((u_star : ℂ) + ζ / ((deriv (gReal L) u_star : ℝ) : ℂ)).re}`. -/
lemma differentiableOn_localPerturb2 (L : ℝ) (K : ℕ) (u_star : ℝ) :
    DifferentiableOn ℂ (localPerturb2 L K u_star)
      {ζ : ℂ | 0 < ((u_star : ℂ) + ζ / ((deriv (gReal L) u_star : ℝ) : ℂ)).re} := by
  intro ζ hζ
  have hG := (differentiableOn_GhatC L K u_star ζ hζ)
  have hexp : DifferentiableWithinAt ℂ (fun w : ℂ => Complex.exp (-2 * w))
      {ζ : ℂ | 0 < ((u_star : ℂ) + ζ / ((deriv (gReal L) u_star : ℝ) : ℂ)).re} ζ :=
    (((differentiableAt_const (-2 : ℂ)).mul differentiableAt_id).cexp).differentiableWithinAt
  exact ((hG.pow 2).mul hexp).sub (differentiableWithinAt_const _)

private lemma norm_sub_zero_le_of_deriv2_le {f : ℂ → ℂ} {ρ M : ℝ} (hM : 0 ≤ M)
    (hf0 : f 0 = 0) (hd0 : deriv f 0 = 0)
    (hf : ∀ w ∈ closedBall (0 : ℂ) ρ, DifferentiableAt ℂ f w)
    (hd : ∀ w ∈ closedBall (0 : ℂ) ρ, DifferentiableAt ℂ (deriv f) w)
    (hbd : ∀ w ∈ closedBall (0 : ℂ) ρ, ‖deriv (deriv f) w‖ ≤ M)
    {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) ρ) :
    ‖f ζ‖ ≤ M * ‖ζ‖ ^ 2 := by
  have hζ_le : ‖ζ‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hζ
  have hconv : Convex ℝ (closedBall (0 : ℂ) ‖ζ‖) := convex_closedBall 0 ‖ζ‖
  have hsub : closedBall (0 : ℂ) ‖ζ‖ ⊆ closedBall (0 : ℂ) ρ :=
    closedBall_subset_closedBall hζ_le
  have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) ‖ζ‖ := mem_closedBall_self (norm_nonneg ζ)
  have hζ_mem : ζ ∈ closedBall (0 : ℂ) ‖ζ‖ := by simp [mem_closedBall, dist_eq_norm]
  have hd_bound : ∀ w ∈ closedBall (0 : ℂ) ‖ζ‖, ‖deriv f w‖ ≤ M * ‖ζ‖ := by
    intro w hw
    have h1 := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := deriv f) (f' := deriv (deriv f)) (C := M)
      (fun x hx => (hd x (hsub hx)).hasDerivAt.hasDerivWithinAt)
      (fun x hx => hbd x (hsub hx)) h0_mem hw
    rw [hd0, sub_zero, sub_zero] at h1
    have hw_le : ‖w‖ ≤ ‖ζ‖ := by simpa [mem_closedBall, dist_eq_norm] using hw
    exact h1.trans (mul_le_mul_of_nonneg_left hw_le hM)
  have h2 := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := deriv f) (C := M * ‖ζ‖)
    (fun x hx => (hf x (hsub hx)).hasDerivAt.hasDerivWithinAt)
    hd_bound h0_mem hζ_mem
  rw [hf0, sub_zero, sub_zero] at h2
  calc ‖f ζ‖ ≤ M * ‖ζ‖ * ‖ζ‖ := h2
    _ = M * ‖ζ‖ ^ 2 := by ring

/-- Complete Step C holomorphy and uniform perturbation bounds on `Metric.closedBall 0 ρ0`:
for `η = 19 / 20`, `0 < u_star ≤ 1 / 100` (`x_star = 1 / u_star ≥ 100`), `L / x_star ≥ 200`,
`1 ≤ K`, `0 < ρ0 ≤ η * u_star * deriv (gReal L) u_star`, and
`16 * max (40 * x_star) (2 * K) * exp (-(1 - η) * (L / x_star)) ≤ 1 / 100`,
both `localPerturb1` and `localPerturb2` are holomorphic on an open superset of
`Metric.closedBall 0 ρ0` (hence `DifferentiableOn ℂ` on `closedBall 0 ρ0` and `DiffContOnCl ℂ` on
`ball 0 ρ0`) and satisfy `‖Φ1 ζ‖ ≤ 50 / x_star` and `‖Φ2 ζ‖ ≤ 120 / x_star`. -/
theorem localPerturb_bounds {L u_star ρ0 : ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hu0 : 0 < u_star) (hu100 : u_star ≤ 1 / 100)
    (hL_ratio : 200 ≤ L / (1 / u_star))
    (hρ0_pos : 0 < ρ0)
    (hρ0_le : ρ0 ≤ (19 / 20 : ℝ) * u_star * deriv (gReal L) u_star)
    (hsmall : 16 * max (40 * (1 / u_star)) (2 * (K : ℝ)) *
      Real.exp (-(1 - (19 / 20 : ℝ)) * (L / (1 / u_star))) ≤ 1 / 100) :
    DifferentiableOn ℂ (localPerturb1 L K u_star) (closedBall (0 : ℂ) ρ0) ∧
    DifferentiableOn ℂ (localPerturb2 L K u_star) (closedBall (0 : ℂ) ρ0) ∧
    DiffContOnCl ℂ (localPerturb1 L K u_star) (ball (0 : ℂ) ρ0) ∧
    DiffContOnCl ℂ (localPerturb2 L K u_star) (ball (0 : ℂ) ρ0) ∧
    ∀ ζ ∈ closedBall (0 : ℂ) ρ0,
      ‖localPerturb1 L K u_star ζ‖ ≤ 50 / (1 / u_star) ∧
      ‖localPerturb2 L K u_star ζ‖ ≤ 120 / (1 / u_star) := by
  set x_star : ℝ := 1 / u_star
  set lam_star : ℝ := deriv (gReal L) u_star
  have hx100 : 100 ≤ x_star := by
    rw [show x_star = 1 / u_star from rfl, le_div_iff₀ hu0]; linarith
  have hx_pos : 0 < x_star := by linarith
  have hL_ge : 200 * x_star ≤ L := by rwa [le_div_iff₀ hx_pos] at hL_ratio
  have hL_pos : 0 < L := by linarith
  have hlam_gt : L < lam_star := lt_deriv_gReal L hu0 (by linarith)
  have hlam_pos : 0 < lam_star := lt_trans hL_pos hlam_gt
  have hU_sub : closedBall (0 : ℂ) ρ0 ⊆
      {ζ : ℂ | 0 < ((u_star : ℂ) + ζ / (lam_star : ℂ)).re} := by
    intro ζ hζ
    rw [mem_closedBall, dist_eq_norm, sub_zero] at hζ
    have hnorm : ‖ζ / (lam_star : ℂ)‖ ≤ (19 / 20 : ℝ) * u_star := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos, div_le_iff₀ hlam_pos]
      exact hζ.trans hρ0_le
    have hre_diff : |(ζ / (lam_star : ℂ)).re| ≤ (19 / 20 : ℝ) * u_star :=
      (Complex.abs_re_le_norm _).trans hnorm
    change 0 < ((u_star : ℂ) + ζ / (lam_star : ℂ)).re
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith [(abs_le.mp hre_diff).1]
  have hd1 : DifferentiableOn ℂ (localPerturb1 L K u_star) (closedBall (0 : ℂ) ρ0) :=
    (differentiableOn_localPerturb1 L K u_star).mono hU_sub
  have hd2 : DifferentiableOn ℂ (localPerturb2 L K u_star) (closedBall (0 : ℂ) ρ0) :=
    (differentiableOn_localPerturb2 L K u_star).mono hU_sub
  have hdc1 : DiffContOnCl ℂ (localPerturb1 L K u_star) (ball (0 : ℂ) ρ0) :=
    ⟨hd1.mono ball_subset_closedBall, by rw [closure_ball _ hρ0_pos.ne']; exact hd1.continuousOn⟩
  have hdc2 : DiffContOnCl ℂ (localPerturb2 L K u_star) (ball (0 : ℂ) ρ0) :=
    ⟨hd2.mono ball_subset_closedBall, by rw [closure_ball _ hρ0_pos.ne']; exact hd2.continuousOn⟩
  refine ⟨hd1, hd2, hdc1, hdc2, ?_⟩
  -- Define phase remainder `Rg ζ = gComplex L (u_star + ζ / lam_star) - gComplex L u_star - ζ`
  let Rg : ℂ → ℂ := fun ζ =>
    gComplex L ((u_star : ℂ) + ζ / (lam_star : ℂ)) - gComplex L (u_star : ℂ) - ζ
  have hRg_deriv : ∀ ζ ∈ closedBall (0 : ℂ) ρ0,
      HasDerivAt Rg (deriv (gComplex L) ((u_star : ℂ) + ζ / (lam_star : ℂ)) / (lam_star : ℂ) - 1)
        ζ := by
    intro ζ hζ
    have hu_re : 0 < ((u_star : ℂ) + ζ / (lam_star : ℂ)).re := hU_sub hζ
    have haff : HasDerivAt (fun w : ℂ => (u_star : ℂ) + w / (lam_star : ℂ))
        (1 / (lam_star : ℂ)) ζ := by
      have h := ((hasDerivAt_id ζ).div_const (lam_star : ℂ)).const_add (u_star : ℂ)
      exact h.congr_deriv (by ring)
    have hg : HasDerivAt (gComplex L) (deriv (gComplex L) ((u_star : ℂ) + ζ / (lam_star : ℂ)))
        ((u_star : ℂ) + ζ / (lam_star : ℂ)) := by
      have h := hasDerivAt_gComplex L hu_re
      rwa [← h.deriv] at h
    have hcomp := (hg.comp ζ haff).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    refine ((hcomp.sub_const _).sub (hasDerivAt_id ζ)).congr_deriv ?_
    ring
  have hRg_deriv2 : ∀ ζ ∈ closedBall (0 : ℂ) ρ0,
      HasDerivAt (deriv Rg)
        (deriv (deriv (gComplex L)) ((u_star : ℂ) + ζ / (lam_star : ℂ)) /
          (lam_star : ℂ) ^ 2) ζ := by
    intro ζ hζ
    have hopen : IsOpen {w : ℂ | 0 < ((u_star : ℂ) + w / (lam_star : ℂ)).re} :=
      isOpen_lt continuous_const (Complex.continuous_re.comp
        (continuous_const.add (continuous_id.div_const _)))
    have hu_re : 0 < ((u_star : ℂ) + ζ / (lam_star : ℂ)).re := hU_sub hζ
    have haff : HasDerivAt (fun w : ℂ => (u_star : ℂ) + w / (lam_star : ℂ))
        (1 / (lam_star : ℂ)) ζ := by
      have h := ((hasDerivAt_id ζ).div_const (lam_star : ℂ)).const_add (u_star : ℂ)
      exact h.congr_deriv (by ring)
    have hg2 : HasDerivAt (deriv (gComplex L))
        (deriv (deriv (gComplex L)) ((u_star : ℂ) + ζ / (lam_star : ℂ)))
        ((u_star : ℂ) + ζ / (lam_star : ℂ)) := by
      have h := hasDerivAt_deriv_gComplex L hu_re
      rwa [← h.deriv] at h
    have hcomp := ((hg2.comp ζ haff).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl)).div_const (lam_star : ℂ)
    have hd : HasDerivAt
        (fun w : ℂ => deriv (gComplex L) ((u_star : ℂ) + w / (lam_star : ℂ)) / (lam_star : ℂ) - 1)
        (deriv (deriv (gComplex L)) ((u_star : ℂ) + ζ / (lam_star : ℂ)) /
          (lam_star : ℂ) ^ 2) ζ := by
      refine (hcomp.sub_const (1 : ℂ)).congr_deriv ?_
      field_simp [Complex.ofReal_ne_zero.mpr hlam_pos.ne']
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hu_re] with w hw
    have haff_w : HasDerivAt (fun z : ℂ => (u_star : ℂ) + z / (lam_star : ℂ))
        (1 / (lam_star : ℂ)) w := by
      have h := ((hasDerivAt_id w).div_const (lam_star : ℂ)).const_add (u_star : ℂ)
      exact h.congr_deriv (by ring)
    have hg_w : HasDerivAt (gComplex L) (deriv (gComplex L) ((u_star : ℂ) + w / (lam_star : ℂ)))
        ((u_star : ℂ) + w / (lam_star : ℂ)) := by
      have h := hasDerivAt_gComplex L hw
      rwa [← h.deriv] at h
    have hcw := ((hg_w.comp w haff_w).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl))
    have hdw := ((hcw.sub_const (gComplex L (u_star : ℂ))).sub (hasDerivAt_id w)).congr_deriv
      (by ring : deriv (gComplex L) ((u_star : ℂ) + w / (lam_star : ℂ)) * (1 / (lam_star : ℂ)) - 1 =
        deriv (gComplex L) ((u_star : ℂ) + w / (lam_star : ℂ)) / (lam_star : ℂ) - 1)
    exact hdw.deriv
  have hRg0 : Rg 0 = 0 := by simp [Rg]
  have hdRg0 : deriv Rg 0 = 0 := by
    rw [(hRg_deriv 0 (mem_closedBall_self hρ0_pos.le)).deriv]
    simp only [zero_div, add_zero, deriv_gComplex_ofReal L hu0]
    rw [div_self (Complex.ofReal_ne_zero.mpr hlam_pos.ne'), sub_self]
  intro ζ hζ
  -- Step 1: Bound `‖Rg ζ‖ ≤ 10 / x_star`
  have hRg_bd : ‖Rg ζ‖ ≤ 10 / x_star := by
    have h2bd : ∀ w ∈ closedBall (0 : ℂ) ρ0,
        ‖deriv (deriv Rg) w‖ ≤ 11 * x_star / lam_star ^ 2 := by
      intro w hw
      rw [(hRg_deriv2 w hw).deriv, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hlam_pos]
      have hu_mem : (u_star : ℂ) + w / (lam_star : ℂ) ∈
          closedBall (u_star : ℂ) ((19 / 20 : ℝ) * u_star) := by
        rw [mem_closedBall, dist_eq_norm] at hw ⊢
        simp only [sub_zero, add_sub_cancel_left] at hw ⊢
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos,
          div_le_iff₀ hlam_pos]
        exact hw.trans hρ0_le
      exact div_le_div_of_nonneg_right (norm_deriv2_gComplex_le L hu0 hu100 hu_mem)
        (sq_nonneg lam_star)
    have hnorm := norm_sub_zero_le_of_deriv2_le (by positivity) hRg0 hdRg0
      (fun w hw => (hRg_deriv w hw).differentiableAt)
      (fun w hw => (hRg_deriv2 w hw).differentiableAt) h2bd hζ
    have hζ_le : ‖ζ‖ ≤ (19 / 20 : ℝ) * u_star * lam_star := by
      have : ‖ζ‖ ≤ ρ0 := by simpa [mem_closedBall, dist_eq_norm] using hζ
      exact this.trans hρ0_le
    calc ‖Rg ζ‖ ≤ (11 * x_star / lam_star ^ 2) * ‖ζ‖ ^ 2 := hnorm
      _ ≤ (11 * x_star / lam_star ^ 2) * ((19 / 20 : ℝ) * u_star * lam_star) ^ 2 := by
          gcongr
      _ = 11 * (19 / 20 : ℝ) ^ 2 / x_star := by
          simp only [x_star]
          field_simp [hu0.ne', hlam_pos.ne']
      _ ≤ 10 / x_star := by
          refine div_le_div_of_nonneg_right ?_ hx_pos.le
          norm_num
  -- Step 2: Algebraic factorization `GhatC ζ * exp (-ζ) = exp (Rg ζ) * (1 + E)`
  set u : ℂ := (u_star : ℂ) + ζ / (lam_star : ℂ)
  have hu_mem : u ∈ closedBall (u_star : ℂ) ((19 / 20 : ℝ) * u_star) := by
    rw [mem_closedBall, dist_eq_norm] at hζ ⊢
    simp only [u, sub_zero, add_sub_cancel_left] at hζ ⊢
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos, div_le_iff₀ hlam_pos]
    exact hζ.trans hρ0_le
  have hu_re : 0 < u.re := hU_sub hζ
  have hu_ne : u ≠ 0 := ne_zero_of_re_pos hu_re
  set z : ℂ := 1 / u
  have hx_cond : 1 < (1 / u_star) / (1 + (19 / 20 : ℝ)) := by
    rw [lt_div_iff₀ (by norm_num)]; linarith
  obtain ⟨hz_re, hz_norm_le, _, hy0_le⟩ :=
    norm_F0C_y0C_inv_disk_bounds hL_pos.le hu0 (by norm_num) (by norm_num) hx_cond hu_mem
  have hmax_le : max ‖z‖ (2 * (K : ℝ)) ≤ max (40 * x_star) (2 * (K : ℝ)) := by
    refine max_le (le_trans ?_ (le_max_left _ _)) (le_max_right _ _)
    have h20 : (1 / u_star) / (1 - (19 / 20 : ℝ)) = 20 * x_star := by
      simp only [x_star]; ring
    linarith [hz_norm_le]
  have hy0_scaled : ‖y0C L z‖ ≤ (42 / x_star) *
      Real.exp (-(1 - (19 / 20 : ℝ)) * (L / x_star)) := by
    have heq_exp : L * u_star = L / x_star := by simp only [x_star]; field_simp [hu0.ne']
    have hcoeff : 21 * (1 + (19 / 20 : ℝ)) * u_star ≤ 42 / x_star := by
      have hx_inv : 42 / x_star = 42 * u_star := by
        dsimp only [x_star]; rw [one_div, div_inv_eq_mul]
      linarith
    rw [heq_exp] at hy0_le
    exact hy0_le.trans (mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le)
  have hsmall_z : 16 * max ‖z‖ (2 * (K : ℝ)) * ‖y0C L z‖ ≤ 1 / 4 := by
    have h1 : max ‖z‖ (2 * (K : ℝ)) * ‖y0C L z‖ ≤
        (42 / x_star) * (max (40 * x_star) (2 * (K : ℝ)) *
          Real.exp (-(1 - (19 / 20 : ℝ)) * (L / x_star))) := by
      calc max ‖z‖ (2 * (K : ℝ)) * ‖y0C L z‖
          ≤ max (40 * x_star) (2 * (K : ℝ)) *
              ((42 / x_star) * Real.exp (-(1 - (19 / 20 : ℝ)) * (L / x_star))) :=
            mul_le_mul hmax_le hy0_scaled (norm_nonneg _)
              (le_trans (by positivity) (le_max_left _ _))
        _ = (42 / x_star) * (max (40 * x_star) (2 * (K : ℝ)) *
              Real.exp (-(1 - (19 / 20 : ℝ)) * (L / x_star))) := by ring
    have h2 : 16 * (max ‖z‖ (2 * (K : ℝ)) * ‖y0C L z‖) ≤ (42 / x_star) * (1 / 100) := by
      calc 16 * (max ‖z‖ (2 * (K : ℝ)) * ‖y0C L z‖)
          ≤ (42 / x_star) * (16 * max (40 * x_star) (2 * (K : ℝ)) *
              Real.exp (-(1 - (19 / 20 : ℝ)) * (L / x_star))) := by linarith
        _ ≤ (42 / x_star) * (1 / 100) := mul_le_mul_of_nonneg_left hsmall (by positivity)
    have h3 : 42 / x_star ≤ 1 := by rw [div_le_one hx_pos]; linarith
    linarith
  set E : ℂ := y0C L z * (nKC L K z - F0C L z - (z - 1) / 2)
  have hE_bd : ‖E‖ ≤ 1 / x_star := by
    have hrem := norm_nKC_sub_F0C_le L K hK hsmall_z
    have hprod_le : max ‖z‖ (2 * (K : ℝ)) * ‖y0C L z‖ ≤ 1 / (38 * x_star) := by
      have h1 : max ‖z‖ (2 * (K : ℝ)) * ‖y0C L z‖ ≤
          (42 / x_star) * (max (40 * x_star) (2 * (K : ℝ)) *
            Real.exp (-(1 - (19 / 20 : ℝ)) * (L / x_star))) := by
        calc max ‖z‖ (2 * (K : ℝ)) * ‖y0C L z‖
            ≤ max (40 * x_star) (2 * (K : ℝ)) *
                ((42 / x_star) * Real.exp (-(1 - (19 / 20 : ℝ)) * (L / x_star))) :=
              mul_le_mul hmax_le hy0_scaled (norm_nonneg _)
                (le_trans (by positivity) (le_max_left _ _))
          _ = (42 / x_star) * (max (40 * x_star) (2 * (K : ℝ)) *
                Real.exp (-(1 - (19 / 20 : ℝ)) * (L / x_star))) := by ring
      have h2 : max (40 * x_star) (2 * (K : ℝ)) *
          Real.exp (-(1 - (19 / 20 : ℝ)) * (L / x_star)) ≤ 1 / 1600 := by linarith
      calc max ‖z‖ (2 * (K : ℝ)) * ‖y0C L z‖
          ≤ (42 / x_star) * (1 / 1600) := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ ≤ 1 / (38 * x_star) := by
            rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
    rw [show ‖E‖ = ‖y0C L z‖ * ‖nKC L K z - F0C L z - (z - 1) / 2‖ from norm_mul _ _]
    calc ‖y0C L z‖ * ‖nKC L K z - F0C L z - (z - 1) / 2‖
        ≤ ‖y0C L z‖ * (80 * (max ‖z‖ (2 * (K : ℝ))) ^ 2 * ‖y0C L z‖) :=
          mul_le_mul_of_nonneg_left hrem (norm_nonneg _)
      _ = 80 * (max ‖z‖ (2 * (K : ℝ)) * ‖y0C L z‖) ^ 2 := by ring
      _ ≤ 80 * (1 / (38 * x_star)) ^ 2 := by
          gcongr
      _ ≤ 1 / x_star := by
          rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) hx_pos]
          nlinarith
  have hGhat_eq : GhatC L K u_star ζ * Complex.exp (-ζ) = Complex.exp (Rg ζ) * (1 + E) := by
    have hGt_eq : GtildeC L K u = u * F0C L z * (1 + E) := by
      unfold GtildeC
      have hF0_ne : F0C L z ≠ 0 := F0C_ne_zero L z
      have h1E : F0C L z * (1 + E) = nKC L K z - (z - 1) / 2 := by
        simp only [E, y0C, mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hF0_ne, one_mul]
        ring
      have huz : u * ((z - 1) / 2) = (1 - u) / 2 := by
        simp only [z]; field_simp [hu_ne]
      calc u * nKC L K z - (1 - u) / 2
          = u * (nKC L K z - (z - 1) / 2) := by rw [mul_sub, huz]
        _ = u * (F0C L z * (1 + E)) := by rw [h1E]
        _ = u * F0C L z * (1 + E) := by ring
    have huF0 : u * F0C L z = Complex.exp (gComplex L u) := (exp_gComplex_eq L hu_re).symm
    have hustarF0 : (u_star : ℂ) * F0C L ((1 / u_star : ℝ) : ℂ) =
        Complex.exp (gComplex L (u_star : ℂ)) := by
      have h1 : (1 / (u_star : ℂ)) = ((1 / u_star : ℝ) : ℂ) := by push_cast; rfl
      rw [← h1]
      exact (exp_gComplex_eq L (by simpa using hu0)).symm
    have hRg_exp : Complex.exp (Rg ζ) =
        Complex.exp (gComplex L u) / Complex.exp (gComplex L (u_star : ℂ)) * Complex.exp (-ζ) := by
      simp only [Rg, u, Complex.exp_sub, Complex.exp_neg]
      ring
    unfold GhatC
    change GtildeC L K u / ((u_star : ℂ) * F0C L ((1 / u_star : ℝ) : ℂ)) * Complex.exp (-ζ) = _
    rw [hGt_eq, huF0, hustarF0, hRg_exp]
    ring
  -- Step 3: Conclude `‖Φ1 ζ‖ ≤ 50 / x_star` and `‖Φ2 ζ‖ ≤ 120 / x_star`
  have hRg_le1 : ‖Rg ζ‖ ≤ 1 := by
    have : 10 / x_star ≤ 1 := by rw [div_le_one hx_pos]; linarith
    exact hRg_bd.trans this
  have hexp_sub : ‖Complex.exp (Rg ζ) - 1‖ ≤ 20 / x_star := by
    calc ‖Complex.exp (Rg ζ) - 1‖ ≤ 2 * ‖Rg ζ‖ := Complex.norm_exp_sub_one_le hRg_le1
      _ ≤ 2 * (10 / x_star) := by linarith
      _ = 20 / x_star := by ring
  have hexp_le : ‖Complex.exp (Rg ζ)‖ ≤ 2 := by
    have hRg_half : ‖Rg ζ‖ ≤ 1 / 2 := by
      have : 10 / x_star ≤ 1 / 2 := by rw [div_le_iff₀ hx_pos]; linarith
      exact hRg_bd.trans this
    calc ‖Complex.exp (Rg ζ)‖ ≤ Real.exp ‖Rg ζ‖ := Complex.norm_exp_le_exp_norm _
      _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hRg_half
      _ ≤ (1 - (1 / 2 : ℝ))⁻¹ := real_exp_le_inv_one_sub (by norm_num)
      _ = 2 := by norm_num
  have hΦ1_le : ‖localPerturb1 L K u_star ζ‖ ≤ 22 / x_star := by
    unfold localPerturb1
    rw [hGhat_eq, show Complex.exp (Rg ζ) * (1 + E) - 1 =
      (Complex.exp (Rg ζ) - 1) + Complex.exp (Rg ζ) * E by ring]
    calc ‖(Complex.exp (Rg ζ) - 1) + Complex.exp (Rg ζ) * E‖
        ≤ ‖Complex.exp (Rg ζ) - 1‖ + ‖Complex.exp (Rg ζ)‖ * ‖E‖ := by
          simpa [norm_mul] using norm_add_le (Complex.exp (Rg ζ) - 1) (Complex.exp (Rg ζ) * E)
      _ ≤ 20 / x_star + 2 * (1 / x_star) :=
          add_le_add hexp_sub (mul_le_mul hexp_le hE_bd (norm_nonneg _) (by norm_num))
      _ = 22 / x_star := by ring
  have hΦ2_eq : localPerturb2 L K u_star ζ =
      localPerturb1 L K u_star ζ * (2 + localPerturb1 L K u_star ζ) := by
    unfold localPerturb2 localPerturb1
    have hexp2 : Complex.exp (-2 * ζ) = (Complex.exp (-ζ)) ^ 2 := by
      rw [sq, ← Complex.exp_add]
      congr 1; ring
    rw [hexp2]
    ring
  have hΦ1_le1 : ‖localPerturb1 L K u_star ζ‖ ≤ 1 := by
    have : 22 / x_star ≤ 1 := by rw [div_le_one hx_pos]; linarith
    exact hΦ1_le.trans this
  have hΦ2_le : ‖localPerturb2 L K u_star ζ‖ ≤ 66 / x_star := by
    rw [hΦ2_eq, norm_mul]
    have h2 : ‖(2 : ℂ) + localPerturb1 L K u_star ζ‖ ≤ 3 := by
      calc ‖(2 : ℂ) + localPerturb1 L K u_star ζ‖
          ≤ ‖(2 : ℂ)‖ + ‖localPerturb1 L K u_star ζ‖ := norm_add_le _ _
        _ = 2 + ‖localPerturb1 L K u_star ζ‖ := by simp
        _ ≤ 3 := by linarith
    calc ‖localPerturb1 L K u_star ζ‖ * ‖(2 : ℂ) + localPerturb1 L K u_star ζ‖
        ≤ (22 / x_star) * 3 := mul_le_mul hΦ1_le h2 (norm_nonneg _) (by positivity)
      _ = 66 / x_star := by ring
  refine ⟨hΦ1_le.trans (div_le_div_of_nonneg_right (by norm_num) hx_pos.le),
    hΦ2_le.trans (div_le_div_of_nonneg_right (by norm_num) hx_pos.le)⟩

/-! ## Section 11: Sharp Generalized Step C Perturbation Bounds -/

/-- Exact factor-`1/2` second-derivative remainder bound `‖f ζ‖ ≤ (1 / 2) * M * ‖ζ‖ ^ 2` via
the Fundamental Theorem of Calculus along `t ↦ (t : ℂ) * ζ` on `[0, 1]`. -/
private lemma norm_sub_zero_le_half_of_deriv2_le {f : ℂ → ℂ} {ρ M : ℝ}
    (hf0 : f 0 = 0) (hd0 : deriv f 0 = 0)
    (hf : ∀ w ∈ closedBall (0 : ℂ) ρ, DifferentiableAt ℂ f w)
    (hd : ∀ w ∈ closedBall (0 : ℂ) ρ, DifferentiableAt ℂ (deriv f) w)
    (hbd : ∀ w ∈ closedBall (0 : ℂ) ρ, ‖deriv (deriv f) w‖ ≤ M)
    {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) ρ) :
    ‖f ζ‖ ≤ (1 / 2 : ℝ) * M * ‖ζ‖ ^ 2 := by
  have hζ_le : ‖ζ‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hζ
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * ζ ∈ closedBall (0 : ℂ) ρ := by
    intro s hs
    rw [mem_closedBall, dist_eq_norm, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg ζ) hs.2).trans hζ_le
  have hd_on : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖deriv f ((s : ℂ) * ζ)‖ ≤ M * ‖ζ‖ * s := by
    intro s hs
    have hconv : Convex ℝ (closedBall (0 : ℂ) (s * ‖ζ‖)) := convex_closedBall 0 (s * ‖ζ‖)
    have hsub : closedBall (0 : ℂ) (s * ‖ζ‖) ⊆ closedBall (0 : ℂ) ρ :=
      closedBall_subset_closedBall ((mul_le_of_le_one_left (norm_nonneg ζ) hs.2).trans hζ_le)
    have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) (s * ‖ζ‖) :=
      mem_closedBall_self (mul_nonneg hs.1 (norm_nonneg ζ))
    have hs_mem : (s : ℂ) * ζ ∈ closedBall (0 : ℂ) (s * ‖ζ‖) := by
      rw [mem_closedBall, dist_eq_norm, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hs.1]
    have h1 := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := deriv f) (f' := deriv (deriv f)) (C := M)
      (fun x hx => (hd x (hsub hx)).hasDerivAt.hasDerivWithinAt)
      (fun x hx => hbd x (hsub hx)) h0_mem hs_mem
    rw [hd0, sub_zero, sub_zero] at h1
    calc
      ‖deriv f ((s : ℂ) * ζ)‖ ≤ M * ‖(s : ℂ) * ζ‖ := h1
      _ = M * (s * ‖ζ‖) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      _ = M * ‖ζ‖ * s := by ring
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => f ((t : ℂ) * ζ)) (deriv f ((s : ℂ) * ζ) * ζ) s := by
    intro s hs
    rw [Set.uIcc_of_le (zero_le_one' ℝ)] at hs
    have hcomp : HasDerivAt (fun z : ℂ => f (z * ζ)) (deriv f ((s : ℂ) * ζ) * ζ) (s : ℂ) :=
      (hf ((s : ℂ) * ζ) (hmem s hs)).hasDerivAt.comp (s : ℂ)
        (((hasDerivAt_id (s : ℂ)).mul_const ζ).congr_deriv (one_mul ζ))
    exact hcomp.comp_ofReal
  have hcont_df : ContinuousOn (fun s : ℝ => deriv f ((s : ℂ) * ζ) * ζ) (Set.Icc 0 1) := by
    have h1 : ContinuousOn (deriv f) (closedBall (0 : ℂ) ρ) :=
      fun w hw => (hd w hw).continuousAt.continuousWithinAt
    have h2 : ContinuousOn (fun s : ℝ => (s : ℂ) * ζ) (Set.Icc 0 1) :=
      (Complex.continuous_ofReal.mul continuous_const).continuousOn
    exact (h1.comp h2 fun s hs => hmem s hs).mul continuousOn_const
  have hint_df : IntervalIntegrable (fun s : ℝ => deriv f ((s : ℂ) * ζ) * ζ)
      MeasureTheory.volume 0 1 :=
    hcont_df.intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_df
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, hf0, sub_zero] at hftc
  have hcont_norm : ContinuousOn (fun s : ℝ => ‖deriv f ((s : ℂ) * ζ) * ζ‖) (Set.Icc 0 1) :=
    hcont_df.norm
  have hcont_rhs : ContinuousOn (fun s : ℝ => M * ‖ζ‖ ^ 2 * s) (Set.Icc 0 1) :=
    continuous_const.mul continuous_id |>.continuousOn
  have hid_int : ∫ s in (0 : ℝ)..1, s = 1 / 2 := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => ((hasDerivAt_pow 2 s).mul_const (1 / 2 : ℝ)).congr_deriv (by simp; ring))
      (continuousOn_id.intervalIntegrable_of_Icc zero_le_one)
    simp only [one_pow, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, sub_zero] at h1
    exact h1
  calc
    ‖f ζ‖ = ‖∫ s in (0 : ℝ)..1, deriv f ((s : ℂ) * ζ) * ζ‖ := by rw [hftc]
    _ ≤ ∫ s in (0 : ℝ)..1, ‖deriv f ((s : ℂ) * ζ) * ζ‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ s in (0 : ℝ)..1, M * ‖ζ‖ ^ 2 * s := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (hcont_norm.intervalIntegrable_of_Icc zero_le_one)
          (hcont_rhs.intervalIntegrable_of_Icc zero_le_one) fun s hs => ?_
        rw [norm_mul]
        calc
          ‖deriv f ((s : ℂ) * ζ)‖ * ‖ζ‖ ≤ (M * ‖ζ‖ * s) * ‖ζ‖ :=
              mul_le_mul_of_nonneg_right (hd_on s hs) (norm_nonneg ζ)
          _ = M * ‖ζ‖ ^ 2 * s := by ring
    _ = (1 / 2 : ℝ) * M * ‖ζ‖ ^ 2 := by
        rw [intervalIntegral.integral_const_mul, hid_int]
        ring

/-- Parameterized upper bound for `‖(gComplex L)'' u‖` on `closedBall u_star (η * u_star)`. -/
lemma norm_deriv2_gComplex_le_gen (L : ℝ) {u_star η s_eta C2 : ℝ}
    (hu0 : 0 < u_star) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hs0 : 0 < s_eta) (hs_sq : s_eta ^ 2 ≤ 1 - η ^ 2)
    (hC2 : 1 / (2 * (1 - η)) + (1 + 1 / (6 * s_eta ^ 3)) * u_star ≤ C2)
    {u : ℂ} (hu : u ∈ closedBall (u_star : ℂ) (η * u_star)) :
    ‖deriv (deriv (gComplex L)) u‖ ≤ C2 * (1 / u_star) := by
  set x_star : ℝ := 1 / u_star
  have hx_pos : 0 < x_star := by positivity
  obtain ⟨hre_lo, hnorm_lo, _, _, _, hsqrt_le⟩ :=
    disk_inv_bounds hu0 hη0 hη1 hu
  have hu_re : 0 < u.re := lt_of_lt_of_le (mul_pos (sub_pos.mpr hη1) hu0) hre_lo
  rw [(hasDerivAt_deriv_gComplex L hu_re).deriv]
  set z : ℂ := 1 / u
  have hz_re_pos : 0 < z.re := inv_re_pos_of_re_pos hu_re
  have hz_norm_le : ‖z‖ ≤ (1 / (1 - η)) * x_star := by
    simp only [z, x_star, norm_div, norm_one]
    have h1η : 0 < 1 - η := sub_pos.mpr hη1
    calc
      1 / ‖u‖ ≤ 1 / ((1 - η) * u_star) := one_div_le_one_div_of_le (by positivity) hnorm_lo
      _ = (1 / (1 - η)) * (1 / u_star) := by field_simp [hu0.ne', h1η.ne']
  have hz1_norm_ge : ‖z‖ ≤ ‖z + 1‖ := by
    have hsq : Complex.normSq z ≤ Complex.normSq (z + 1) := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
        Complex.one_im, add_zero]
      nlinarith
    simpa only [Complex.norm_def] using Real.sqrt_le_sqrt hsq
  have hz1_norm_pos : 0 < ‖z + 1‖ :=
    lt_of_lt_of_le (lt_of_lt_of_le hz_re_pos (Complex.re_le_norm z)) hz1_norm_ge
  have ht1 : ‖-(z ^ 2 * (z + 2) / (2 * (z + 1) ^ 2))‖ ≤ (1 / (2 * (1 - η))) * x_star + 1 := by
    rw [norm_neg, norm_div, norm_mul, norm_pow, norm_mul, Complex.norm_ofNat, norm_pow]
    have hratio : ‖z‖ ^ 2 / ‖z + 1‖ ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hz1_norm_pos)]
      exact pow_le_pow_left₀ (norm_nonneg z) hz1_norm_ge 2
    have hz2 : ‖z + 2‖ ≤ ‖z‖ + 2 := by
      calc ‖z + 2‖ ≤ ‖z‖ + ‖(2 : ℂ)‖ := norm_add_le z 2
        _ = ‖z‖ + 2 := by simp
    have hz_half : ‖z‖ / 2 ≤ (1 / (2 * (1 - η))) * x_star := by
      have h1η : 0 < 1 - η := sub_pos.mpr hη1
      calc
        ‖z‖ / 2 ≤ ((1 / (1 - η)) * x_star) / 2 :=
            div_le_div_of_nonneg_right hz_norm_le (by norm_num)
        _ = (1 / (2 * (1 - η))) * x_star := by field_simp [h1η.ne']
    calc
      ‖z‖ ^ 2 * ‖z + 2‖ / (2 * ‖z + 1‖ ^ 2)
        = (‖z‖ ^ 2 / ‖z + 1‖ ^ 2) * (‖z + 2‖ / 2) := by ring
      _ ≤ 1 * ((‖z‖ + 2) / 2) := mul_le_mul hratio (by linarith) (by positivity) zero_le_one
      _ = ‖z‖ / 2 + 1 := by ring
      _ ≤ (1 / (2 * (1 - η))) * x_star + 1 := by linarith only [hz_half]
  have ht2 : ‖z ^ 3 * deriv (deriv binetJC) (z + 1)‖ ≤ 1 / (6 * s_eta ^ 3) := by
    rw [norm_mul, norm_pow]
    have hJ2 := norm_deriv2_binetJC_le (u := z + 1) (by simp; linarith)
    have hz1_re_ge : z.re ≤ (z + 1).re := by simp
    have hJ2' : ‖deriv (deriv binetJC) (z + 1)‖ ≤ 1 / (6 * z.re ^ 3) :=
      hJ2.trans (one_div_le_one_div_of_le (by positivity) (by gcongr))
    have hratio_z : ‖z‖ / z.re ≤ 1 / s_eta := by
      have hsqrt_ge : s_eta ≤ Real.sqrt (1 - η ^ 2) := by
        rw [Real.le_sqrt hs0.le (by nlinarith)]
        exact hs_sq
      have hu_norm_pos : 0 < ‖u‖ := lt_of_lt_of_le hu_re (Complex.re_le_norm u)
      have hratio_eq : ‖z‖ / z.re = ‖u‖ / u.re := by
        simp only [z, one_div, norm_inv, Complex.inv_re, Complex.normSq_eq_norm_sq]
        field_simp [hu_norm_pos.ne', hu_re.ne']
      rw [hratio_eq, div_le_iff₀ hu_re]
      have hsr : s_eta * ‖u‖ ≤ u.re := by
        calc
          s_eta * ‖u‖ ≤ Real.sqrt (1 - η ^ 2) * ‖u‖ :=
              mul_le_mul_of_nonneg_right hsqrt_ge hu_norm_pos.le
          _ ≤ u.re := hsqrt_le
      calc
        ‖u‖ = (s_eta * ‖u‖) * (1 / s_eta) := by field_simp [hs0.ne']
        _ ≤ u.re * (1 / s_eta) := mul_le_mul_of_nonneg_right hsr (by positivity)
        _ = 1 / s_eta * u.re := by ring
    calc
      ‖z‖ ^ 3 * ‖deriv (deriv binetJC) (z + 1)‖
        ≤ ‖z‖ ^ 3 * (1 / (6 * z.re ^ 3)) := mul_le_mul_of_nonneg_left hJ2' (by positivity)
      _ = (‖z‖ / z.re) ^ 3 / 6 := by rw [div_pow]; ring
      _ ≤ (1 / s_eta) ^ 3 / 6 := by gcongr
      _ = 1 / (6 * s_eta ^ 3) := by ring
  calc
    ‖-(z ^ 2 * (z + 2) / (2 * (z + 1) ^ 2)) + z ^ 3 * deriv (deriv binetJC) (z + 1)‖
      ≤ ‖-(z ^ 2 * (z + 2) / (2 * (z + 1) ^ 2))‖ + ‖z ^ 3 * deriv (deriv binetJC) (z + 1)‖ :=
        norm_add_le _ _
    _ ≤ ((1 / (2 * (1 - η))) * x_star + 1) + 1 / (6 * s_eta ^ 3) := add_le_add ht1 ht2
    _ = (1 / (2 * (1 - η)) + (1 + 1 / (6 * s_eta ^ 3)) * u_star) * x_star := by
        simp only [x_star]
        rw [add_mul, mul_assoc, mul_one_div_cancel hu0.ne', mul_one]
        ring
    _ ≤ C2 * x_star := mul_le_mul_of_nonneg_right hC2 hx_pos.le

/-- Parameterized sharp Step C holomorphy and uniform perturbation bounds on `closedBall 0 ρ0`.
Uses the exact `1/2` FTC factor for `Rg` and `‖exp w - 1‖ ≤ ‖w‖ + ‖w‖^2`. -/
theorem localPerturb_bounds_gen {L u_star ρ0 η s_eta x_min C2 Rg_bd p1_bd p2_bd : ℝ}
    {K : ℕ} (hK : 1 ≤ K) (hu0 : 0 < u_star)
    (hx_min : 10 ≤ x_min) (hu_le : u_star ≤ 1 / x_min)
    (hη0 : 0 ≤ η) (hη1 : η < 1) (hs0 : 0 < s_eta) (hs_sq : s_eta ^ 2 ≤ 1 - η ^ 2)
    (hC2 : 1 / (2 * (1 - η)) + (1 + 1 / (6 * s_eta ^ 3)) / x_min ≤ C2)
    (hRg_bd : (1 / 2 : ℝ) * C2 * η ^ 2 ≤ Rg_bd)
    (hRg_small : Rg_bd ≤ x_min)
    (hp1_bd : Rg_bd * (1 + Rg_bd / x_min) +
      (1 + Rg_bd / x_min + (Rg_bd / x_min) ^ 2) / 100 ≤ p1_bd)
    (hp2_bd : p1_bd * (2 + p1_bd / x_min) ≤ p2_bd)
    (hL_ratio : 200 ≤ L / (1 / u_star))
    (hρ0_pos : 0 < ρ0)
    (hρ0_le : ρ0 ≤ η * u_star * deriv (gReal L) u_star)
    (hsmall : 16 * max ((1 / (1 - η)) * (1 / u_star)) (2 * (K : ℝ)) *
      Real.exp (-(1 - η) * (L / (1 / u_star))) ≤ 1 / 100) :
    DifferentiableOn ℂ (localPerturb1 L K u_star) (closedBall (0 : ℂ) ρ0) ∧
    DifferentiableOn ℂ (localPerturb2 L K u_star) (closedBall (0 : ℂ) ρ0) ∧
    DiffContOnCl ℂ (localPerturb1 L K u_star) (ball (0 : ℂ) ρ0) ∧
    DiffContOnCl ℂ (localPerturb2 L K u_star) (ball (0 : ℂ) ρ0) ∧
    ∀ ζ ∈ closedBall (0 : ℂ) ρ0,
      ‖localPerturb1 L K u_star ζ‖ ≤ p1_bd / (1 / u_star) ∧
      ‖localPerturb2 L K u_star ζ‖ ≤ p2_bd / (1 / u_star) := by
  set x_star : ℝ := 1 / u_star
  set lam_star : ℝ := deriv (gReal L) u_star
  have hx_min_pos : 0 < x_min := by linarith
  have hx_ge : x_min ≤ x_star := by
    rw [show x_star = 1 / u_star from rfl, le_div_iff₀ hu0, mul_comm]
    exact (le_div_iff₀ hx_min_pos).mp hu_le
  have hx10 : 10 ≤ x_star := hx_min.trans hx_ge
  have hx_pos : 0 < x_star := by linarith
  have hu_le1 : u_star ≤ 1 := by
    calc
      u_star ≤ 1 / x_min := hu_le
      _ ≤ 1 := by rw [div_le_one hx_min_pos]; linarith
  have hC2_u : 1 / (2 * (1 - η)) + (1 + 1 / (6 * s_eta ^ 3)) * u_star ≤ C2 := by
    have hcoeff_nn : 0 ≤ 1 + 1 / (6 * s_eta ^ 3) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hu_le hcoeff_nn
    rw [mul_one_div] at hmul
    linarith
  have hC2_nn : 0 ≤ C2 := by
    have h1η : 0 < 1 - η := sub_pos.mpr hη1
    have hpos : 0 ≤ 1 / (2 * (1 - η)) + (1 + 1 / (6 * s_eta ^ 3)) / x_min := by positivity
    exact hpos.trans hC2
  have hRg_nn : 0 ≤ Rg_bd := by
    have : 0 ≤ (1 / 2 : ℝ) * C2 * η ^ 2 := by positivity
    exact this.trans hRg_bd
  have hL_ge : 200 * x_star ≤ L := by rwa [le_div_iff₀ hx_pos] at hL_ratio
  have hL_pos : 0 < L := by linarith
  have hlam_gt : L < lam_star := lt_deriv_gReal L hu0 hu_le1
  have hlam_pos : 0 < lam_star := lt_trans hL_pos hlam_gt
  have hU_sub : closedBall (0 : ℂ) ρ0 ⊆
      {ζ : ℂ | 0 < ((u_star : ℂ) + ζ / (lam_star : ℂ)).re} := by
    intro ζ hζ
    rw [mem_closedBall, dist_eq_norm, sub_zero] at hζ
    have hnorm : ‖ζ / (lam_star : ℂ)‖ ≤ η * u_star := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos, div_le_iff₀ hlam_pos]
      exact hζ.trans hρ0_le
    have hre_diff : |(ζ / (lam_star : ℂ)).re| ≤ η * u_star :=
      (Complex.abs_re_le_norm _).trans hnorm
    change 0 < ((u_star : ℂ) + ζ / (lam_star : ℂ)).re
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith [(abs_le.mp hre_diff).1, mul_pos (sub_pos.mpr hη1) hu0]
  have hd1 : DifferentiableOn ℂ (localPerturb1 L K u_star) (closedBall (0 : ℂ) ρ0) :=
    (differentiableOn_localPerturb1 L K u_star).mono hU_sub
  have hd2 : DifferentiableOn ℂ (localPerturb2 L K u_star) (closedBall (0 : ℂ) ρ0) :=
    (differentiableOn_localPerturb2 L K u_star).mono hU_sub
  have hdc1 : DiffContOnCl ℂ (localPerturb1 L K u_star) (ball (0 : ℂ) ρ0) :=
    ⟨hd1.mono ball_subset_closedBall, by rw [closure_ball _ hρ0_pos.ne']; exact hd1.continuousOn⟩
  have hdc2 : DiffContOnCl ℂ (localPerturb2 L K u_star) (ball (0 : ℂ) ρ0) :=
    ⟨hd2.mono ball_subset_closedBall, by rw [closure_ball _ hρ0_pos.ne']; exact hd2.continuousOn⟩
  refine ⟨hd1, hd2, hdc1, hdc2, ?_⟩
  let Rg : ℂ → ℂ := fun ζ =>
    gComplex L ((u_star : ℂ) + ζ / (lam_star : ℂ)) - gComplex L (u_star : ℂ) - ζ
  have hRg_deriv : ∀ ζ ∈ closedBall (0 : ℂ) ρ0,
      HasDerivAt Rg (deriv (gComplex L) ((u_star : ℂ) + ζ / (lam_star : ℂ)) / (lam_star : ℂ) - 1)
        ζ := by
    intro ζ hζ
    have hu_re : 0 < ((u_star : ℂ) + ζ / (lam_star : ℂ)).re := hU_sub hζ
    have haff : HasDerivAt (fun w : ℂ => (u_star : ℂ) + w / (lam_star : ℂ))
        (1 / (lam_star : ℂ)) ζ := by
      have h := ((hasDerivAt_id ζ).div_const (lam_star : ℂ)).const_add (u_star : ℂ)
      exact h.congr_deriv (by ring)
    have hg : HasDerivAt (gComplex L) (deriv (gComplex L) ((u_star : ℂ) + ζ / (lam_star : ℂ)))
        ((u_star : ℂ) + ζ / (lam_star : ℂ)) := by
      have h := hasDerivAt_gComplex L hu_re
      rwa [← h.deriv] at h
    have hcomp := (hg.comp ζ haff).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    refine ((hcomp.sub_const _).sub (hasDerivAt_id ζ)).congr_deriv ?_
    ring
  have hRg_deriv2 : ∀ ζ ∈ closedBall (0 : ℂ) ρ0,
      HasDerivAt (deriv Rg)
        (deriv (deriv (gComplex L)) ((u_star : ℂ) + ζ / (lam_star : ℂ)) /
          (lam_star : ℂ) ^ 2) ζ := by
    intro ζ hζ
    have hopen : IsOpen {w : ℂ | 0 < ((u_star : ℂ) + w / (lam_star : ℂ)).re} :=
      isOpen_lt continuous_const (Complex.continuous_re.comp
        (continuous_const.add (continuous_id.div_const _)))
    have hu_re : 0 < ((u_star : ℂ) + ζ / (lam_star : ℂ)).re := hU_sub hζ
    have haff : HasDerivAt (fun w : ℂ => (u_star : ℂ) + w / (lam_star : ℂ))
        (1 / (lam_star : ℂ)) ζ := by
      have h := ((hasDerivAt_id ζ).div_const (lam_star : ℂ)).const_add (u_star : ℂ)
      exact h.congr_deriv (by ring)
    have hg2 : HasDerivAt (deriv (gComplex L))
        (deriv (deriv (gComplex L)) ((u_star : ℂ) + ζ / (lam_star : ℂ)))
        ((u_star : ℂ) + ζ / (lam_star : ℂ)) := by
      have h := hasDerivAt_deriv_gComplex L hu_re
      rwa [← h.deriv] at h
    have hcomp := ((hg2.comp ζ haff).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl)).div_const (lam_star : ℂ)
    have hd : HasDerivAt
        (fun w : ℂ => deriv (gComplex L) ((u_star : ℂ) + w / (lam_star : ℂ)) / (lam_star : ℂ) - 1)
        (deriv (deriv (gComplex L)) ((u_star : ℂ) + ζ / (lam_star : ℂ)) /
          (lam_star : ℂ) ^ 2) ζ := by
      refine (hcomp.sub_const (1 : ℂ)).congr_deriv ?_
      field_simp [Complex.ofReal_ne_zero.mpr hlam_pos.ne']
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hu_re] with w hw
    have haff_w : HasDerivAt (fun z : ℂ => (u_star : ℂ) + z / (lam_star : ℂ))
        (1 / (lam_star : ℂ)) w := by
      have h := ((hasDerivAt_id w).div_const (lam_star : ℂ)).const_add (u_star : ℂ)
      exact h.congr_deriv (by ring)
    have hg_w : HasDerivAt (gComplex L) (deriv (gComplex L) ((u_star : ℂ) + w / (lam_star : ℂ)))
        ((u_star : ℂ) + w / (lam_star : ℂ)) := by
      have h := hasDerivAt_gComplex L hw
      rwa [← h.deriv] at h
    have hcw := ((hg_w.comp w haff_w).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl))
    have hdw := ((hcw.sub_const (gComplex L (u_star : ℂ))).sub (hasDerivAt_id w)).congr_deriv
      (by ring : deriv (gComplex L) ((u_star : ℂ) + w / (lam_star : ℂ)) * (1 / (lam_star : ℂ)) - 1 =
        deriv (gComplex L) ((u_star : ℂ) + w / (lam_star : ℂ)) / (lam_star : ℂ) - 1)
    exact hdw.deriv
  have hRg0 : Rg 0 = 0 := by simp [Rg]
  have hdRg0 : deriv Rg 0 = 0 := by
    rw [(hRg_deriv 0 (mem_closedBall_self hρ0_pos.le)).deriv]
    simp only [zero_div, add_zero, deriv_gComplex_ofReal L hu0]
    rw [div_self (Complex.ofReal_ne_zero.mpr hlam_pos.ne'), sub_self]
  intro ζ hζ
  have hRg_bd_ζ : ‖Rg ζ‖ ≤ Rg_bd / x_star := by
    have h2bd : ∀ w ∈ closedBall (0 : ℂ) ρ0,
        ‖deriv (deriv Rg) w‖ ≤ C2 * x_star / lam_star ^ 2 := by
      intro w hw
      rw [(hRg_deriv2 w hw).deriv, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hlam_pos]
      have hu_mem : (u_star : ℂ) + w / (lam_star : ℂ) ∈
          closedBall (u_star : ℂ) (η * u_star) := by
        rw [mem_closedBall, dist_eq_norm] at hw ⊢
        simp only [sub_zero, add_sub_cancel_left] at hw ⊢
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos,
          div_le_iff₀ hlam_pos]
        exact hw.trans hρ0_le
      exact div_le_div_of_nonneg_right
        (norm_deriv2_gComplex_le_gen L hu0 hη0 hη1 hs0 hs_sq hC2_u hu_mem) (sq_nonneg lam_star)
    have hnorm := norm_sub_zero_le_half_of_deriv2_le hRg0 hdRg0
      (fun w hw => (hRg_deriv w hw).differentiableAt)
      (fun w hw => (hRg_deriv2 w hw).differentiableAt) h2bd hζ
    have hζ_le : ‖ζ‖ ≤ η * u_star * lam_star := by
      have : ‖ζ‖ ≤ ρ0 := by simpa [mem_closedBall, dist_eq_norm] using hζ
      exact this.trans hρ0_le
    calc
      ‖Rg ζ‖ ≤ (1 / 2 : ℝ) * (C2 * x_star / lam_star ^ 2) * ‖ζ‖ ^ 2 := hnorm
      _ ≤ (1 / 2 : ℝ) * (C2 * x_star / lam_star ^ 2) * (η * u_star * lam_star) ^ 2 := by
          gcongr
      _ = ((1 / 2 : ℝ) * C2 * η ^ 2) / x_star := by
          simp only [x_star]
          field_simp [hu0.ne', hlam_pos.ne']
      _ ≤ Rg_bd / x_star := div_le_div_of_nonneg_right hRg_bd hx_pos.le
  set u : ℂ := (u_star : ℂ) + ζ / (lam_star : ℂ)
  have hu_mem : u ∈ closedBall (u_star : ℂ) (η * u_star) := by
    rw [mem_closedBall, dist_eq_norm] at hζ ⊢
    simp only [u, sub_zero, add_sub_cancel_left] at hζ ⊢
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos, div_le_iff₀ hlam_pos]
    exact hζ.trans hρ0_le
  have hu_re : 0 < u.re := hU_sub hζ
  have hu_ne : u ≠ 0 := ne_zero_of_re_pos hu_re
  set z : ℂ := 1 / u
  have hx_cond : 1 < (1 / u_star) / (1 + η) := by
    rw [lt_div_iff₀ (by linarith only [hη0]), one_mul]
    change 1 + η < x_star
    linarith only [hη1, hx10]
  obtain ⟨_, hz_norm_le, _, hy0_le⟩ :=
    norm_F0C_y0C_inv_disk_bounds hL_pos.le hu0 hη0 hη1 hx_cond hu_mem
  have hmax_le : max ‖z‖ (2 * (K : ℝ)) ≤ max ((1 / (1 - η)) * x_star) (2 * (K : ℝ)) := by
    refine max_le (le_trans ?_ (le_max_left _ _)) (le_max_right _ _)
    have h1η : 0 < 1 - η := sub_pos.mpr hη1
    calc
      ‖z‖ ≤ (1 / u_star) / (1 - η) := hz_norm_le
      _ = (1 / (1 - η)) * x_star := by simp only [x_star]; ring
  have hy0_scaled : ‖y0C L z‖ ≤ (42 / x_star) *
      Real.exp (-(1 - η) * (L / x_star)) := by
    have heq_exp : L * u_star = L / x_star := by simp only [x_star]; field_simp [hu0.ne']
    have hcoeff : 21 * (1 + η) * u_star ≤ 42 / x_star := by
      have hx_inv : 42 / x_star = 42 * u_star := by
        dsimp only [x_star]; rw [one_div, div_inv_eq_mul]
      nlinarith
    rw [heq_exp] at hy0_le
    exact hy0_le.trans (mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le)
  have hsmall_z : 16 * max ‖z‖ (2 * (K : ℝ)) * ‖y0C L z‖ ≤ 1 / 4 := by
    have h1 : max ‖z‖ (2 * (K : ℝ)) * ‖y0C L z‖ ≤
        (42 / x_star) * (max ((1 / (1 - η)) * x_star) (2 * (K : ℝ)) *
          Real.exp (-(1 - η) * (L / x_star))) := by
      calc
        max ‖z‖ (2 * (K : ℝ)) * ‖y0C L z‖
          ≤ max ((1 / (1 - η)) * x_star) (2 * (K : ℝ)) *
              ((42 / x_star) * Real.exp (-(1 - η) * (L / x_star))) :=
            mul_le_mul hmax_le hy0_scaled (norm_nonneg _)
              (le_trans (by positivity) (le_max_right _ _))
        _ = (42 / x_star) * (max ((1 / (1 - η)) * x_star) (2 * (K : ℝ)) *
              Real.exp (-(1 - η) * (L / x_star))) := by ring
    have h2 : 16 * (max ‖z‖ (2 * (K : ℝ)) * ‖y0C L z‖) ≤ (42 / x_star) * (1 / 100) := by
      calc
        16 * (max ‖z‖ (2 * (K : ℝ)) * ‖y0C L z‖)
          ≤ (42 / x_star) * (16 * max ((1 / (1 - η)) * x_star) (2 * (K : ℝ)) *
              Real.exp (-(1 - η) * (L / x_star))) := by linarith
        _ ≤ (42 / x_star) * (1 / 100) := mul_le_mul_of_nonneg_left hsmall (by positivity)
    have h3 : 42 / x_star ≤ 5 := by rw [div_le_iff₀ hx_pos]; linarith
    linarith
  set E : ℂ := y0C L z * (nKC L K z - F0C L z - (z - 1) / 2)
  have hE_bd : ‖E‖ ≤ (1 / 100 : ℝ) / x_star := by
    have hrem := norm_nKC_sub_F0C_le L K hK hsmall_z
    have hprod_le : max ‖z‖ (2 * (K : ℝ)) * ‖y0C L z‖ ≤ 1 / (38 * x_star) := by
      have h1 : max ‖z‖ (2 * (K : ℝ)) * ‖y0C L z‖ ≤
          (42 / x_star) * (max ((1 / (1 - η)) * x_star) (2 * (K : ℝ)) *
            Real.exp (-(1 - η) * (L / x_star))) := by
        calc
          max ‖z‖ (2 * (K : ℝ)) * ‖y0C L z‖
            ≤ max ((1 / (1 - η)) * x_star) (2 * (K : ℝ)) *
                ((42 / x_star) * Real.exp (-(1 - η) * (L / x_star))) :=
              mul_le_mul hmax_le hy0_scaled (norm_nonneg _)
                (le_trans (by positivity) (le_max_right _ _))
          _ = (42 / x_star) * (max ((1 / (1 - η)) * x_star) (2 * (K : ℝ)) *
                Real.exp (-(1 - η) * (L / x_star))) := by ring
      have h2 : max ((1 / (1 - η)) * x_star) (2 * (K : ℝ)) *
          Real.exp (-(1 - η) * (L / x_star)) ≤ 1 / 1600 := by linarith
      calc
        max ‖z‖ (2 * (K : ℝ)) * ‖y0C L z‖
          ≤ (42 / x_star) * (1 / 1600) := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ ≤ 1 / (38 * x_star) := by
            rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
    rw [show ‖E‖ = ‖y0C L z‖ * ‖nKC L K z - F0C L z - (z - 1) / 2‖ from norm_mul _ _]
    calc
      ‖y0C L z‖ * ‖nKC L K z - F0C L z - (z - 1) / 2‖
        ≤ ‖y0C L z‖ * (80 * (max ‖z‖ (2 * (K : ℝ))) ^ 2 * ‖y0C L z‖) :=
          mul_le_mul_of_nonneg_left hrem (norm_nonneg _)
      _ = 80 * (max ‖z‖ (2 * (K : ℝ)) * ‖y0C L z‖) ^ 2 := by ring
      _ ≤ 80 * (1 / (38 * x_star)) ^ 2 := by gcongr
      _ ≤ (1 / 100 : ℝ) / x_star := by
          have h100 : (80 : ℝ) / (1444 * x_star) ≤ 1 / 100 := by
            rw [div_le_iff₀ (by positivity)]
            linarith only [hx10]
          calc
            80 * (1 / (38 * x_star)) ^ 2 = (80 / (1444 * x_star)) / x_star := by ring
            _ ≤ (1 / 100 : ℝ) / x_star := div_le_div_of_nonneg_right h100 hx_pos.le
  have hGhat_eq : GhatC L K u_star ζ * Complex.exp (-ζ) = Complex.exp (Rg ζ) * (1 + E) := by
    have hGt_eq : GtildeC L K u = u * F0C L z * (1 + E) := by
      unfold GtildeC
      have hF0_ne : F0C L z ≠ 0 := F0C_ne_zero L z
      have h1E : F0C L z * (1 + E) = nKC L K z - (z - 1) / 2 := by
        simp only [E, y0C, mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hF0_ne, one_mul]
        ring
      have huz : u * ((z - 1) / 2) = (1 - u) / 2 := by
        simp only [z]; field_simp [hu_ne]
      calc
        u * nKC L K z - (1 - u) / 2
          = u * (nKC L K z - (z - 1) / 2) := by rw [mul_sub, huz]
        _ = u * (F0C L z * (1 + E)) := by rw [h1E]
        _ = u * F0C L z * (1 + E) := by ring
    have huF0 : u * F0C L z = Complex.exp (gComplex L u) := (exp_gComplex_eq L hu_re).symm
    have hustarF0 : (u_star : ℂ) * F0C L ((1 / u_star : ℝ) : ℂ) =
        Complex.exp (gComplex L (u_star : ℂ)) := by
      have h1 : (1 / (u_star : ℂ)) = ((1 / u_star : ℝ) : ℂ) := by push_cast; rfl
      rw [← h1]
      exact (exp_gComplex_eq L (by simpa using hu0)).symm
    have hRg_exp : Complex.exp (Rg ζ) =
        Complex.exp (gComplex L u) / Complex.exp (gComplex L (u_star : ℂ)) * Complex.exp (-ζ) := by
      simp only [Rg, u, Complex.exp_sub, Complex.exp_neg]
      ring
    unfold GhatC
    change GtildeC L K u / ((u_star : ℂ) * F0C L ((1 / u_star : ℝ) : ℂ)) * Complex.exp (-ζ) = _
    rw [hGt_eq, huF0, hustarF0, hRg_exp]
    ring
  have hRg_ratio : Rg_bd / x_star ≤ Rg_bd / x_min :=
    div_le_div_of_nonneg_left hRg_nn hx_min_pos hx_ge
  have hRg_le1 : ‖Rg ζ‖ ≤ 1 := by
    have : Rg_bd / x_min ≤ 1 := (div_le_one hx_min_pos).mpr hRg_small
    exact hRg_bd_ζ.trans (hRg_ratio.trans this)
  have hexp_sub : ‖Complex.exp (Rg ζ) - 1‖ ≤ (Rg_bd * (1 + Rg_bd / x_min)) / x_star := by
    have h1 := Complex.norm_exp_sub_one_sub_id_le hRg_le1
    have htri : ‖Complex.exp (Rg ζ) - 1‖ ≤ ‖Complex.exp (Rg ζ) - 1 - Rg ζ‖ + ‖Rg ζ‖ := by
      have h := norm_add_le (Complex.exp (Rg ζ) - 1 - Rg ζ) (Rg ζ)
      simpa [sub_add_cancel] using h
    have h1p : 1 + ‖Rg ζ‖ ≤ 1 + Rg_bd / x_min := by linarith only [hRg_bd_ζ, hRg_ratio]
    calc
      ‖Complex.exp (Rg ζ) - 1‖ ≤ ‖Rg ζ‖ ^ 2 + ‖Rg ζ‖ := by linarith only [h1, htri]
      _ = ‖Rg ζ‖ * (1 + ‖Rg ζ‖) := by ring
      _ ≤ (Rg_bd / x_star) * (1 + Rg_bd / x_min) :=
          mul_le_mul hRg_bd_ζ h1p (by positivity) (by positivity)
      _ = (Rg_bd * (1 + Rg_bd / x_min)) / x_star := by ring
  have hexp_le : ‖Complex.exp (Rg ζ)‖ ≤ 1 + Rg_bd / x_min + (Rg_bd / x_min) ^ 2 := by
    have htri : ‖Complex.exp (Rg ζ)‖ ≤ 1 + ‖Complex.exp (Rg ζ) - 1‖ := by
      have h := norm_add_le (1 : ℂ) (Complex.exp (Rg ζ) - 1)
      simpa using h
    have hx_sub_min : (Rg_bd * (1 + Rg_bd / x_min)) / x_star ≤
        (Rg_bd * (1 + Rg_bd / x_min)) / x_min :=
      div_le_div_of_nonneg_left (by positivity) hx_min_pos hx_ge
    calc
      ‖Complex.exp (Rg ζ)‖ ≤ 1 + ‖Complex.exp (Rg ζ) - 1‖ := htri
      _ ≤ 1 + (Rg_bd * (1 + Rg_bd / x_min)) / x_star := add_le_add le_rfl hexp_sub
      _ ≤ 1 + (Rg_bd * (1 + Rg_bd / x_min)) / x_min := add_le_add le_rfl hx_sub_min
      _ = 1 + Rg_bd / x_min + (Rg_bd / x_min) ^ 2 := by ring
  have hΦ1_le : ‖localPerturb1 L K u_star ζ‖ ≤ p1_bd / x_star := by
    unfold localPerturb1
    rw [hGhat_eq, show Complex.exp (Rg ζ) * (1 + E) - 1 =
      (Complex.exp (Rg ζ) - 1) + Complex.exp (Rg ζ) * E by ring]
    calc
      ‖(Complex.exp (Rg ζ) - 1) + Complex.exp (Rg ζ) * E‖
        ≤ ‖Complex.exp (Rg ζ) - 1‖ + ‖Complex.exp (Rg ζ)‖ * ‖E‖ := by
          simpa [norm_mul] using norm_add_le (Complex.exp (Rg ζ) - 1) (Complex.exp (Rg ζ) * E)
      _ ≤ (Rg_bd * (1 + Rg_bd / x_min)) / x_star +
          (1 + Rg_bd / x_min + (Rg_bd / x_min) ^ 2) * ((1 / 100 : ℝ) / x_star) :=
          add_le_add hexp_sub (mul_le_mul hexp_le hE_bd (norm_nonneg _) (by positivity))
      _ = (Rg_bd * (1 + Rg_bd / x_min) +
          (1 + Rg_bd / x_min + (Rg_bd / x_min) ^ 2) / 100) / x_star := by ring
      _ ≤ p1_bd / x_star := div_le_div_of_nonneg_right hp1_bd hx_pos.le
  have hΦ2_eq : localPerturb2 L K u_star ζ =
      localPerturb1 L K u_star ζ * (2 + localPerturb1 L K u_star ζ) := by
    unfold localPerturb2 localPerturb1
    have hexp2 : Complex.exp (-2 * ζ) = (Complex.exp (-ζ)) ^ 2 := by
      rw [sq, ← Complex.exp_add]
      congr 1; ring
    rw [hexp2]
    ring
  have hΦ2_le : ‖localPerturb2 L K u_star ζ‖ ≤ p2_bd / x_star := by
    rw [hΦ2_eq, norm_mul]
    have hp1_nn : 0 ≤ p1_bd := le_trans (by positivity) hp1_bd
    have h2 : ‖(2 : ℂ) + localPerturb1 L K u_star ζ‖ ≤ 2 + p1_bd / x_min := by
      calc
        ‖(2 : ℂ) + localPerturb1 L K u_star ζ‖
          ≤ ‖(2 : ℂ)‖ + ‖localPerturb1 L K u_star ζ‖ := norm_add_le _ _
        _ = 2 + ‖localPerturb1 L K u_star ζ‖ := by simp
        _ ≤ 2 + p1_bd / x_star := by linarith
        _ ≤ 2 + p1_bd / x_min := by
            gcongr
    have hmul_le := mul_le_mul hΦ1_le h2 (norm_nonneg _) (by positivity)
    calc
      ‖localPerturb1 L K u_star ζ‖ * ‖(2 : ℂ) + localPerturb1 L K u_star ζ‖
        ≤ (p1_bd / x_star) * (2 + p1_bd / x_min) := hmul_le
      _ = (p1_bd * (2 + p1_bd / x_min)) / x_star := by ring
      _ ≤ p2_bd / x_star := div_le_div_of_nonneg_right hp2_bd hx_pos.le
  exact ⟨hΦ1_le, hΦ2_le⟩

end SingmastersConjecture.Outer.SqrtLogBound

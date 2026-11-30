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
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Smooth Log-Factorial via the Gudermann Series

This module constructs the smooth log-Gamma function `logGamma y = log Γ(y)` on `(0, ∞)` and the
shifted smooth log-factorial `logFact x = log Γ(x + 1)` on `(-1, ∞)` directly from the elementary
Gudermann series
$$g(u) = \left(u + \frac{1}{2}\right) \log\left(1 + \frac{1}{u}\right) - 1, \qquad
  J(y) = \sum_{k=0}^\infty g(y + k).$$

This avoids complex Gamma product machinery and gives immediate, explicit, global two-sided bounds
on `logFact` and its first three derivatives (`digamma`, `trigamma`, `tetragamma`) for all `y > 0`,
matching equations (2.1)–(2.4) of Matomäki–Radziwiłł–Shao–Tao–Teräväinen (arXiv:2106.03335).
-/

@[expose] public section

open Real Filter Topology

namespace SingmastersConjecture.Analytic

/-! ## Elementary Helpers for Monotonicity and Telescoping Sums -/

/-- If `f` is strictly increasing on `(0, ∞)` and tends to `0` at `∞`, then `f u < 0` for all
`u > 0`. -/
lemma neg_of_strictMonoOn_Ioi_tendsto_zero {f : ℝ → ℝ}
    (hmono : StrictMonoOn f (Set.Ioi 0)) (htend : Tendsto f atTop (𝓝 0))
    {u : ℝ} (hu : 0 < u) : f u < 0 := by
  have hu1 : u + 1 ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
  have hv : f u < f (u + 1) := hmono (Set.mem_Ioi.mpr hu) hu1 (by linarith)
  have hle : f (u + 1) ≤ 0 := by
    refine ge_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop (u + 1)] with w hw
    rcases eq_or_lt_of_le hw with rfl | hlt
    · exact le_rfl
    · exact (hmono hu1 (Set.mem_Ioi.mpr (by linarith)) hlt).le
  linarith

/-- If `f` is strictly decreasing on `(0, ∞)` and tends to `0` at `∞`, then `0 < f u` for all
`u > 0`. -/
lemma pos_of_strictAntiOn_Ioi_tendsto_zero {f : ℝ → ℝ}
    (hanti : StrictAntiOn f (Set.Ioi 0)) (htend : Tendsto f atTop (𝓝 0))
    {u : ℝ} (hu : 0 < u) : 0 < f u := by
  have hu1 : u + 1 ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
  have hv : f (u + 1) < f u := hanti (Set.mem_Ioi.mpr hu) hu1 (by linarith)
  have hge : 0 ≤ f (u + 1) := by
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop (u + 1)] with w hw
    rcases eq_or_lt_of_le hw with rfl | hlt
    · exact le_rfl
    · exact (hanti hu1 (Set.mem_Ioi.mpr (by linarith)) hlt).le
  linarith

/-- Telescoping series `∑' k, (1 / (y + k) - 1 / (y + k + 1)) = 1 / y` for `y > 0`. -/
lemma hasSum_telescope_inv {y : ℝ} (hy : 0 < y) :
    HasSum (fun k : ℕ => 1 / (y + (k : ℝ)) - 1 / (y + (k : ℝ) + 1)) (1 / y) := by
  have hnn : ∀ k : ℕ, 0 ≤ 1 / (y + (k : ℝ)) - 1 / (y + (k : ℝ) + 1) := fun k => by
    have h1 : 0 < y + (k : ℝ) := by positivity
    have h2 : y + (k : ℝ) ≤ y + (k : ℝ) + 1 := by linarith
    exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hsum : ∀ N : ℕ, (∑ k ∈ Finset.range N, (1 / (y + (k : ℝ)) - 1 / (y + (k : ℝ) + 1))) =
      1 / y - 1 / (y + (N : ℝ)) := fun N => by
    let a : ℕ → ℝ := fun k => 1 / (y + (k : ℝ))
    have hstep : ∀ k : ℕ, 1 / (y + (k : ℝ)) - 1 / (y + (k : ℝ) + 1) = a k - a (k + 1) :=
      fun k => by simp only [a, Nat.cast_add, Nat.cast_one, add_assoc]
    simp_rw [hstep, Finset.sum_range_sub']
    simp [a]
  simp_rw [hsum]
  have hzero : Tendsto (fun N : ℕ => 1 / (y + (N : ℝ))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact tendsto_atTop_add_const_left atTop y tendsto_natCast_atTop_atTop
  simpa using tendsto_const_nhds.sub hzero

/-- Telescoping series `∑' k, (1 / (y + k)^2 - 1 / (y + k + 1)^2) = 1 / y^2` for `y > 0`. -/
lemma hasSum_telescope_inv_sq {y : ℝ} (hy : 0 < y) :
    HasSum (fun k : ℕ => 1 / (y + (k : ℝ)) ^ 2 - 1 / (y + (k : ℝ) + 1) ^ 2) (1 / y ^ 2) := by
  have hnn : ∀ k : ℕ, 0 ≤ 1 / (y + (k : ℝ)) ^ 2 - 1 / (y + (k : ℝ) + 1) ^ 2 := fun k => by
    have h1 : 0 < (y + (k : ℝ)) ^ 2 := by positivity
    have h2 : (y + (k : ℝ)) ^ 2 ≤ (y + (k : ℝ) + 1) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hsum : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, (1 / (y + (k : ℝ)) ^ 2 - 1 / (y + (k : ℝ) + 1) ^ 2)) =
      1 / y ^ 2 - 1 / (y + (N : ℝ)) ^ 2 := fun N => by
    let a : ℕ → ℝ := fun k => 1 / (y + (k : ℝ)) ^ 2
    have hstep : ∀ k : ℕ,
        1 / (y + (k : ℝ)) ^ 2 - 1 / (y + (k : ℝ) + 1) ^ 2 = a k - a (k + 1) :=
      fun k => by simp only [a, Nat.cast_add, Nat.cast_one, add_assoc]
    simp_rw [hstep, Finset.sum_range_sub']
    simp [a]
  simp_rw [hsum]
  have hzero : Tendsto (fun N : ℕ => 1 / (y + (N : ℝ)) ^ 2) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    have hlin : Tendsto (fun N : ℕ => y + (N : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop y tendsto_natCast_atTop_atTop
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin
  simpa using tendsto_const_nhds.sub hzero

/-- Summability of `k ↦ 1 / (k + 1)^p` for `p ≥ 2`. -/
lemma summable_one_div_succ_pow {p : ℕ} (hp : 1 < p) :
    Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ p) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hp)
  exact h.congr (fun k => by simp)

/-! ## The Gudermann Term `g` and Its Comparison Function `r` -/

/-- The Gudermann term `g(u) = (u + 1/2) log(1 + 1/u) - 1`. -/
noncomputable def gudermannTerm (u : ℝ) : ℝ :=
  (u + 1 / 2) * Real.log (1 + 1 / u) - 1

/-- First derivative of `gudermannTerm`: `log(1 + 1/u) - 1/(2u) - 1/(2(u + 1))`. -/
noncomputable def gudermannTermDeriv (u : ℝ) : ℝ :=
  Real.log (1 + 1 / u) - 1 / (2 * u) - 1 / (2 * (u + 1))

/-- Second derivative of `gudermannTerm`: `1 / (2 u^2 (u + 1)^2)`. -/
noncomputable def gudermannTermDeriv2 (u : ℝ) : ℝ :=
  1 / (2 * u ^ 2 * (u + 1) ^ 2)

/-- Comparison upper bound `r(u) = (1/u - 1/(u + 1)) / 12 = 1 / (12 u (u + 1))`. -/
noncomputable def gudermannBound (u : ℝ) : ℝ :=
  1 / (12 * u) - 1 / (12 * (u + 1))

/-- First derivative of `gudermannBound`: `-1 / (12 u^2) + 1 / (12 (u + 1)^2)`. -/
noncomputable def gudermannBoundDeriv (u : ℝ) : ℝ :=
  -(1 / (12 * u ^ 2)) + 1 / (12 * (u + 1) ^ 2)

/-- Second derivative of `gudermannBound`: `1 / (6 u^3) - 1 / (6 (u + 1)^3)`. -/
noncomputable def gudermannBoundDeriv2 (u : ℝ) : ℝ :=
  1 / (6 * u ^ 3) - 1 / (6 * (u + 1) ^ 3)

lemma hasDerivAt_one_div_linear {c a u : ℝ} (hc : c ≠ 0) (hu : u + a ≠ 0) :
    HasDerivAt (fun x : ℝ => 1 / (c * (x + a))) (-(1 / (c * (u + a) ^ 2))) u := by
  have h1 : HasDerivAt (fun x : ℝ => c * (x + a)) (c * 1) u :=
    ((hasDerivAt_id u).add_const a).const_mul c
  have h2 := h1.fun_inv (mul_ne_zero hc hu)
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [one_div])).congr_deriv ?_
  field_simp

lemma hasDerivAt_one_div_sq_linear {c a u : ℝ} (hc : c ≠ 0) (hu : u + a ≠ 0) :
    HasDerivAt (fun x : ℝ => 1 / (c * (x + a) ^ 2)) (-(2 / (c * (u + a) ^ 3))) u := by
  have hsq : HasDerivAt (fun x : ℝ => (x + a) ^ 2) (2 * (u + a) ^ (2 - 1) * 1) u :=
    ((hasDerivAt_id u).add_const a).pow 2
  have h1 : HasDerivAt (fun x : ℝ => c * (x + a) ^ 2) (c * (2 * (u + a) ^ (2 - 1) * 1)) u :=
    hsq.const_mul c
  have h2 := h1.fun_inv (mul_ne_zero hc (pow_ne_zero 2 hu))
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [one_div])).congr_deriv ?_
  norm_num
  field_simp

lemma hasDerivAt_log_one_add_inv {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ => Real.log (1 + 1 / x)) (-(1 / (u * (u + 1)))) u := by
  have hu0 : u ≠ 0 := hu.ne'
  have h1u : 1 + 1 / u ≠ 0 := by positivity
  have hinv : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / u ^ 2)) u := by
    have h := (hasDerivAt_id u).fun_inv hu0
    refine (h.congr_of_eventuallyEq
      (Eventually.of_forall fun x => by simp [one_div])).congr_deriv ?_
    simp [one_div]
    ring
  have hinner : HasDerivAt (fun x : ℝ => 1 + 1 / x) (-(1 / u ^ 2)) u := hinv.const_add 1
  have hcomp := (Real.hasDerivAt_log h1u).comp u hinner
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  field_simp

lemma hasDerivAt_gudermannTerm {u : ℝ} (hu : 0 < u) :
    HasDerivAt gudermannTerm (gudermannTermDeriv u) u := by
  have h1 : HasDerivAt (fun x : ℝ => x + 1 / 2) 1 u := (hasDerivAt_id u).add_const (1 / 2)
  have h2 := hasDerivAt_log_one_add_inv hu
  have hprod := (h1.mul h2).sub_const 1
  refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  unfold gudermannTermDeriv
  field_simp
  ring

lemma hasDerivAt_gudermannTermDeriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt gudermannTermDeriv (gudermannTermDeriv2 u) u := by
  have hu0 : u ≠ 0 := hu.ne'
  have hu1 : u + 1 ≠ 0 := by linarith
  have h1 := hasDerivAt_log_one_add_inv hu
  have h2 : HasDerivAt (fun x : ℝ => 1 / (2 * x)) (-(1 / (2 * u ^ 2))) u := by
    have h := hasDerivAt_one_div_linear (c := 2) (a := 0) two_ne_zero (by simpa using hu0)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp)).congr_deriv ?_
    simp
  have h3 : HasDerivAt (fun x : ℝ => 1 / (2 * (x + 1))) (-(1 / (2 * (u + 1) ^ 2))) u :=
    hasDerivAt_one_div_linear (c := 2) (a := 1) two_ne_zero hu1
  have hcomb := (h1.sub h2).sub h3
  refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  unfold gudermannTermDeriv2
  field_simp
  ring

lemma hasDerivAt_gudermannBound {u : ℝ} (hu : 0 < u) :
    HasDerivAt gudermannBound (gudermannBoundDeriv u) u := by
  have hu0 : u ≠ 0 := hu.ne'
  have hu1 : u + 1 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ => 1 / (12 * x)) (-(1 / (12 * u ^ 2))) u := by
    have h := hasDerivAt_one_div_linear (c := 12) (a := 0) (by norm_num) (by simpa using hu0)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp)).congr_deriv ?_
    simp
  have h2 : HasDerivAt (fun x : ℝ => 1 / (12 * (x + 1))) (-(1 / (12 * (u + 1) ^ 2))) u :=
    hasDerivAt_one_div_linear (c := 12) (a := 1) (by norm_num) hu1
  refine ((h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  unfold gudermannBoundDeriv
  ring

lemma hasDerivAt_gudermannBoundDeriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt gudermannBoundDeriv (gudermannBoundDeriv2 u) u := by
  have hu0 : u ≠ 0 := hu.ne'
  have hu1 : u + 1 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ => -(1 / (12 * x ^ 2))) (1 / (6 * u ^ 3)) u := by
    have h := (hasDerivAt_one_div_sq_linear (c := 12) (a := 0) (by norm_num)
      (by simpa using hu0)).fun_neg
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp)).congr_deriv ?_
    field_simp
    ring
  have h2 : HasDerivAt (fun x : ℝ => 1 / (12 * (x + 1) ^ 2)) (-(1 / (6 * (u + 1) ^ 3))) u := by
    have h := hasDerivAt_one_div_sq_linear (c := 12) (a := 1) (by norm_num) hu1
    refine h.congr_deriv ?_
    field_simp
    ring
  refine ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  unfold gudermannBoundDeriv2
  ring

lemma gudermannTermDeriv2_lt_gudermannBoundDeriv2 {u : ℝ} (hu : 0 < u) :
    gudermannTermDeriv2 u < gudermannBoundDeriv2 u := by
  unfold gudermannTermDeriv2 gudermannBoundDeriv2
  have hdiff : 1 / (6 * u ^ 3) - 1 / (6 * (u + 1) ^ 3) - 1 / (2 * u ^ 2 * (u + 1) ^ 2) =
      1 / (6 * u ^ 3 * (u + 1) ^ 3) := by
    field_simp
    ring
  have hpos : 0 < 1 / (6 * u ^ 3 * (u + 1) ^ 3) := by positivity
  linarith

lemma log_one_add_inv_bounds {u : ℝ} (hu : 0 < u) :
    1 / (u + 1) ≤ Real.log (1 + 1 / u) ∧ Real.log (1 + 1 / u) ≤ 1 / u := by
  have hpos : 0 < 1 + 1 / u := by positivity
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos hpos
    have heq : 1 - (1 + 1 / u)⁻¹ = 1 / (u + 1) := by field_simp; ring
    linarith
  · have h := Real.log_le_sub_one_of_pos hpos
    linarith

lemma tendsto_gudermannTermDeriv_atTop : Tendsto gudermannTermDeriv atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun u : ℝ => 1 / (2 * u)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    obtain ⟨hlo, hhi⟩ := log_one_add_inv_bounds hu
    rw [Real.norm_eq_abs, abs_le]
    unfold gudermannTermDeriv
    have h1 : 1 / u = 2 * (1 / (2 * u)) := by field_simp
    have h2 : 1 / (u + 1) = 2 * (1 / (2 * (u + 1))) := by
      have : u + 1 ≠ 0 := by linarith
      field_simp
    have hpos1 : 0 < 1 / (2 * (u + 1)) := by positivity
    have hle1 : 1 / (2 * (u + 1)) ≤ 1 / (2 * u) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    constructor <;> linarith
  · exact tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id)

lemma tendsto_gudermannTerm_atTop : Tendsto gudermannTerm atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun u : ℝ => 1 / (2 * u)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    obtain ⟨hlo, hhi⟩ := log_one_add_inv_bounds hu
    rw [Real.norm_eq_abs, abs_le]
    unfold gudermannTerm
    have hu1 : (0 : ℝ) ≤ u + 1 / 2 := by linarith
    have hupper : (u + 1 / 2) * Real.log (1 + 1 / u) - 1 ≤ 1 / (2 * u) := by
      have h1 : (u + 1 / 2) * Real.log (1 + 1 / u) ≤ (u + 1 / 2) * (1 / u) :=
        mul_le_mul_of_nonneg_left hhi hu1
      have h2 : (u + 1 / 2) * (1 / u) - 1 = 1 / (2 * u) := by field_simp; ring
      linarith
    have hlower : -(1 / (2 * u)) ≤ (u + 1 / 2) * Real.log (1 + 1 / u) - 1 := by
      have h1 : (u + 1 / 2) * (1 / (u + 1)) ≤ (u + 1 / 2) * Real.log (1 + 1 / u) :=
        mul_le_mul_of_nonneg_left hlo hu1
      have h2 : (u + 1 / 2) * (1 / (u + 1)) - 1 = -(1 / (2 * (u + 1))) := by field_simp; ring
      have h3 : 1 / (2 * (u + 1)) ≤ 1 / (2 * u) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    exact ⟨hlower, hupper⟩
  · exact tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id)

lemma tendsto_gudermannBoundDeriv_atTop : Tendsto gudermannBoundDeriv atTop (𝓝 0) := by
  unfold gudermannBoundDeriv
  have h1 : Tendsto (fun u : ℝ => 1 / (12 * u ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 12)
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
  have h2 : Tendsto (fun u : ℝ => 1 / (12 * (u + 1) ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 12)
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_atTop_add_const_right atTop 1 tendsto_id)))
  simpa using h1.neg.add h2

lemma tendsto_gudermannBound_atTop : Tendsto gudermannBound atTop (𝓝 0) := by
  unfold gudermannBound
  have h1 : Tendsto (fun u : ℝ => 1 / (12 * u)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 12) tendsto_id)
  have h2 : Tendsto (fun u : ℝ => 1 / (12 * (u + 1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 12)
        (tendsto_atTop_add_const_right atTop 1 tendsto_id))
  simpa using h1.sub h2

lemma gudermannTermDeriv_neg {u : ℝ} (hu : 0 < u) : gudermannTermDeriv u < 0 := by
  have hmono : StrictMonoOn gudermannTermDeriv (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
    · exact fun x hx => (hasDerivAt_gudermannTermDeriv hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      have hx' : 0 < x := Set.mem_Ioi.mp hx
      rw [(hasDerivAt_gudermannTermDeriv hx').deriv]
      unfold gudermannTermDeriv2
      positivity
  exact neg_of_strictMonoOn_Ioi_tendsto_zero hmono tendsto_gudermannTermDeriv_atTop hu

lemma gudermannBoundDeriv_lt_gudermannTermDeriv {u : ℝ} (hu : 0 < u) :
    gudermannBoundDeriv u < gudermannTermDeriv u := by
  have hmono :
      StrictMonoOn (fun x => gudermannBoundDeriv x - gudermannTermDeriv x) (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
    · exact fun x hx =>
        ((hasDerivAt_gudermannBoundDeriv hx).fun_sub
          (hasDerivAt_gudermannTermDeriv hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      have hx' : 0 < x := Set.mem_Ioi.mp hx
      rw [((hasDerivAt_gudermannBoundDeriv hx').fun_sub (hasDerivAt_gudermannTermDeriv hx')).deriv]
      exact sub_pos.mpr (gudermannTermDeriv2_lt_gudermannBoundDeriv2 hx')
  have htend : Tendsto (fun x => gudermannBoundDeriv x - gudermannTermDeriv x) atTop (𝓝 0) := by
    simpa using tendsto_gudermannBoundDeriv_atTop.sub tendsto_gudermannTermDeriv_atTop
  have hlt := neg_of_strictMonoOn_Ioi_tendsto_zero hmono htend hu
  linarith

lemma gudermannTerm_pos {u : ℝ} (hu : 0 < u) : 0 < gudermannTerm u := by
  have hanti : StrictAntiOn gudermannTerm (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
    · exact fun x hx => (hasDerivAt_gudermannTerm hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      have hx' : 0 < x := Set.mem_Ioi.mp hx
      rw [(hasDerivAt_gudermannTerm hx').deriv]
      exact gudermannTermDeriv_neg hx'
  exact pos_of_strictAntiOn_Ioi_tendsto_zero hanti tendsto_gudermannTerm_atTop hu

lemma gudermannTerm_lt_gudermannBound {u : ℝ} (hu : 0 < u) :
    gudermannTerm u < gudermannBound u := by
  have hanti : StrictAntiOn (fun x => gudermannBound x - gudermannTerm x) (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
    · exact fun x hx =>
        ((hasDerivAt_gudermannBound hx).fun_sub
          (hasDerivAt_gudermannTerm hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      have hx' : 0 < x := Set.mem_Ioi.mp hx
      rw [((hasDerivAt_gudermannBound hx').fun_sub (hasDerivAt_gudermannTerm hx')).deriv]
      exact sub_neg.mpr (gudermannBoundDeriv_lt_gudermannTermDeriv hx')
  have htend : Tendsto (fun x => gudermannBound x - gudermannTerm x) atTop (𝓝 0) := by
    simpa using tendsto_gudermannBound_atTop.sub tendsto_gudermannTerm_atTop
  have hpos := pos_of_strictAntiOn_Ioi_tendsto_zero hanti htend hu
  linarith

/-! ## The Binet–Gudermann Remainder `J` and Smooth `logGamma` -/

/-- The Binet–Gudermann remainder `J(y) = ∑' k : ℕ, g(y + k)`. -/
noncomputable def binetJ (y : ℝ) : ℝ :=
  ∑' k : ℕ, gudermannTerm (y + k)

/-- First derivative of `binetJ`: `J'(y) = ∑' k : ℕ, g'(y + k)`. -/
noncomputable def binetJDeriv (y : ℝ) : ℝ :=
  ∑' k : ℕ, gudermannTermDeriv (y + k)

/-- Second derivative of `binetJ`: `J''(y) = ∑' k : ℕ, g''(y + k)`. -/
noncomputable def binetJDeriv2 (y : ℝ) : ℝ :=
  ∑' k : ℕ, gudermannTermDeriv2 (y + k)

lemma hasSum_gudermannBound_shift {y : ℝ} (hy : 0 < y) :
    HasSum (fun k : ℕ => gudermannBound (y + k)) (1 / (12 * y)) := by
  have h := (hasSum_telescope_inv hy).div_const 12
  have hfun : (fun k : ℕ => (1 / (y + (k : ℝ)) - 1 / (y + (k : ℝ) + 1)) / 12) =
      (fun k : ℕ => gudermannBound (y + k)) := by
    ext k
    unfold gudermannBound
    have h1 : y + (k : ℝ) ≠ 0 := by positivity
    have h2 : y + (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hval : 1 / y / 12 = 1 / (12 * y) := by field_simp
  rwa [hfun, hval] at h

lemma hasSum_neg_gudermannBoundDeriv_shift {y : ℝ} (hy : 0 < y) :
    HasSum (fun k : ℕ => -gudermannBoundDeriv (y + k)) (1 / (12 * y ^ 2)) := by
  have h := (hasSum_telescope_inv_sq hy).div_const 12
  have hfun : (fun k : ℕ => (1 / (y + (k : ℝ)) ^ 2 - 1 / (y + (k : ℝ) + 1) ^ 2) / 12) =
      (fun k : ℕ => -gudermannBoundDeriv (y + k)) := by
    ext k
    unfold gudermannBoundDeriv
    have h1 : y + (k : ℝ) ≠ 0 := by positivity
    have h2 : y + (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hval : 1 / y ^ 2 / 12 = 1 / (12 * y ^ 2) := by field_simp
  rwa [hfun, hval] at h

lemma summable_gudermannTerm_shift {y : ℝ} (hy : 0 < y) :
    Summable (fun k : ℕ => gudermannTerm (y + k)) :=
  Summable.of_nonneg_of_le
    (fun k => (gudermannTerm_pos (by positivity)).le)
    (fun k => (gudermannTerm_lt_gudermannBound (by positivity)).le)
    (hasSum_gudermannBound_shift hy).summable

lemma summable_gudermannTermDeriv_shift {y : ℝ} (hy : 0 < y) :
    Summable (fun k : ℕ => gudermannTermDeriv (y + k)) := by
  have hneg : Summable (fun k : ℕ => -gudermannTermDeriv (y + k)) :=
    Summable.of_nonneg_of_le
      (fun k => neg_nonneg.mpr (gudermannTermDeriv_neg (by positivity)).le)
      (fun k => neg_le_neg (gudermannBoundDeriv_lt_gudermannTermDeriv (by positivity)).le)
      (hasSum_neg_gudermannBoundDeriv_shift hy).summable
  simpa using hneg.neg

lemma summable_one_div_add_sq {y : ℝ} (hy : 0 < y) :
    Summable (fun k : ℕ => 1 / (y + (k : ℝ)) ^ 2) := by
  set c : ℝ := min y 1
  have hc_pos : 0 < c := lt_min hy zero_lt_one
  have hc_le1 : c ≤ 1 := min_le_right y 1
  have hc_ley : c ≤ y := min_le_left y 1
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((summable_one_div_succ_pow (p := 2) (by norm_num)).mul_left (1 / c ^ 2))
  have hlin : c * ((k : ℝ) + 1) ≤ y + (k : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hsq : (c * ((k : ℝ) + 1)) ^ 2 ≤ (y + (k : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlin 2
  calc 1 / (y + (k : ℝ)) ^ 2 ≤ 1 / (c * ((k : ℝ) + 1)) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) hsq
    _ = 1 / c ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) := by field_simp

lemma summable_one_div_add_cube {y : ℝ} (hy : 0 < y) :
    Summable (fun k : ℕ => 2 / (y + (k : ℝ)) ^ 3) := by
  set c : ℝ := min y 1
  have hc_pos : 0 < c := lt_min hy zero_lt_one
  have hc_le1 : c ≤ 1 := min_le_right y 1
  have hc_ley : c ≤ y := min_le_left y 1
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((summable_one_div_succ_pow (p := 3) (by norm_num)).mul_left (2 / c ^ 3))
  have hlin : c * ((k : ℝ) + 1) ≤ y + (k : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hcb : (c * ((k : ℝ) + 1)) ^ 3 ≤ (y + (k : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hlin 3
  calc 2 / (y + (k : ℝ)) ^ 3 = 2 * (1 / (y + (k : ℝ)) ^ 3) := by ring
    _ ≤ 2 * (1 / (c * ((k : ℝ) + 1)) ^ 3) := by gcongr
    _ = 2 / c ^ 3 * (1 / ((k : ℝ) + 1) ^ 3) := by field_simp

lemma binetJ_pos {y : ℝ} (hy : 0 < y) : 0 < binetJ y := by
  unfold binetJ
  have h0 : (0 : ℝ) = ∑' _ : ℕ, (0 : ℝ) := by simp
  rw [h0]
  exact Summable.tsum_lt_tsum (i := 0)
    (fun k => (gudermannTerm_pos (by positivity)).le)
    (gudermannTerm_pos (by simpa using hy))
    summable_zero (summable_gudermannTerm_shift hy)

lemma binetJ_lt {y : ℝ} (hy : 0 < y) : binetJ y < 1 / (12 * y) := by
  unfold binetJ
  rw [← (hasSum_gudermannBound_shift hy).tsum_eq]
  exact Summable.tsum_lt_tsum (i := 0)
    (fun k => (gudermannTerm_lt_gudermannBound (by positivity)).le)
    (gudermannTerm_lt_gudermannBound (by simpa using hy))
    (summable_gudermannTerm_shift hy) (hasSum_gudermannBound_shift hy).summable

lemma binetJDeriv_neg {y : ℝ} (hy : 0 < y) : binetJDeriv y < 0 := by
  unfold binetJDeriv
  have h0 : (0 : ℝ) = ∑' _ : ℕ, (0 : ℝ) := by simp
  rw [h0]
  exact Summable.tsum_lt_tsum (i := 0)
    (fun k => (gudermannTermDeriv_neg (by positivity)).le)
    (gudermannTermDeriv_neg (by simpa using hy))
    (summable_gudermannTermDeriv_shift hy) summable_zero

lemma neg_inv_lt_binetJDeriv {y : ℝ} (hy : 0 < y) : -(1 / (12 * y ^ 2)) < binetJDeriv y := by
  unfold binetJDeriv
  have hsum := (hasSum_neg_gudermannBoundDeriv_shift hy).neg
  have hfun : (fun k : ℕ => -(-gudermannBoundDeriv (y + k))) =
      (fun k : ℕ => gudermannBoundDeriv (y + k)) := by
    ext k; ring
  rw [hfun] at hsum
  rw [← hsum.tsum_eq]
  exact Summable.tsum_lt_tsum (i := 0)
    (fun k => (gudermannBoundDeriv_lt_gudermannTermDeriv (by positivity)).le)
    (gudermannBoundDeriv_lt_gudermannTermDeriv (by simpa using hy))
    hsum.summable
    (summable_gudermannTermDeriv_shift hy)

lemma binetJ_sub_binetJ_add_one {y : ℝ} (hy : 0 < y) :
    binetJ y - binetJ (y + 1) = gudermannTerm y := by
  unfold binetJ
  rw [(summable_gudermannTerm_shift hy).tsum_eq_zero_add]
  have hshift : (∑' k : ℕ, gudermannTerm (y + ((k + 1 : ℕ) : ℝ))) =
      ∑' k : ℕ, gudermannTerm (y + 1 + (k : ℝ)) := by
    congr 1; ext k; push_cast; ring_nf
  rw [hshift]
  simp

lemma hasDerivAt_binetJ {y : ℝ} (hy : 0 < y) : HasDerivAt binetJ (binetJDeriv y) y := by
  set y₀ : ℝ := y / 2 with hy₀_def
  have hy₀_pos : 0 < y₀ := by positivity
  set c : ℝ := min y₀ 1
  have hc_pos : 0 < c := lt_min hy₀_pos zero_lt_one
  have hc_le1 : c ≤ 1 := min_le_right y₀ 1
  have hc_ley₀ : c ≤ y₀ := min_le_left y₀ 1
  have hu : Summable (fun k : ℕ => (1 / (12 * c ^ 2)) * (1 / ((k : ℝ) + 1) ^ 2)) :=
    (summable_one_div_succ_pow (p := 2) (by norm_num)).mul_left (1 / (12 * c ^ 2))
  have hy_mem : y ∈ Set.Ioi y₀ := Set.mem_Ioi.mpr (by rw [hy₀_def]; linarith)
  change HasDerivAt (fun z : ℝ => ∑' k : ℕ, gudermannTerm (z + (k : ℝ)))
    (∑' k : ℕ, gudermannTermDeriv (y + (k : ℝ))) y
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (k : ℕ) (z : ℝ) => gudermannTerm (z + (k : ℝ)))
    (g' := fun (k : ℕ) (z : ℝ) => gudermannTermDeriv (z + (k : ℝ)))
    hu isOpen_Ioi isPreconnected_Ioi
    (fun k x hx => ?_) (fun k x hx => ?_) hy_mem (summable_gudermannTerm_shift hy) hy_mem
  · have hxgt : y₀ < x := Set.mem_Ioi.mp hx
    have hxpos : 0 < x + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hcomp := (hasDerivAt_gudermannTerm hxpos).comp x ((hasDerivAt_id x).add_const (k : ℝ))
    rw [mul_one] at hcomp
    exact hcomp
  · have hxgt : y₀ < x := Set.mem_Ioi.mp hx
    have hxpos : 0 < x + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hneg : gudermannTermDeriv (x + k) < 0 := gudermannTermDeriv_neg hxpos
    have hlo : gudermannBoundDeriv (x + k) < gudermannTermDeriv (x + k) :=
      gudermannBoundDeriv_lt_gudermannTermDeriv hxpos
    rw [Real.norm_eq_abs, abs_of_neg hneg]
    have hbd : -gudermannBoundDeriv (x + k) ≤ 1 / (12 * (x + (k : ℝ)) ^ 2) := by
      unfold gudermannBoundDeriv
      have : 0 ≤ 1 / (12 * (x + (k : ℝ) + 1) ^ 2) := by positivity
      linarith
    have hlin : c * ((k : ℝ) + 1) ≤ x + (k : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hsq : (c * ((k : ℝ) + 1)) ^ 2 ≤ (x + (k : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlin 2
    calc -gudermannTermDeriv (x + k) ≤ -gudermannBoundDeriv (x + k) := by linarith
      _ ≤ 1 / (12 * (x + (k : ℝ)) ^ 2) := hbd
      _ ≤ 1 / (12 * (c * ((k : ℝ) + 1)) ^ 2) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = 1 / (12 * c ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by field_simp

lemma hasDerivAt_binetJDeriv {y : ℝ} (hy : 0 < y) :
    HasDerivAt binetJDeriv (binetJDeriv2 y) y := by
  set y₀ : ℝ := y / 2 with hy₀_def
  have hy₀_pos : 0 < y₀ := by positivity
  set c : ℝ := min y₀ 1
  have hc_pos : 0 < c := lt_min hy₀_pos zero_lt_one
  have hc_le1 : c ≤ 1 := min_le_right y₀ 1
  have hc_ley₀ : c ≤ y₀ := min_le_left y₀ 1
  have hu : Summable (fun k : ℕ => (1 / c ^ 2) * (1 / ((k : ℝ) + 1) ^ 2)) :=
    (summable_one_div_succ_pow (p := 2) (by norm_num)).mul_left (1 / c ^ 2)
  have hy_mem : y ∈ Set.Ioi y₀ := Set.mem_Ioi.mpr (by rw [hy₀_def]; linarith)
  change HasDerivAt (fun z : ℝ => ∑' k : ℕ, gudermannTermDeriv (z + (k : ℝ)))
    (∑' k : ℕ, gudermannTermDeriv2 (y + (k : ℝ))) y
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (k : ℕ) (z : ℝ) => gudermannTermDeriv (z + (k : ℝ)))
    (g' := fun (k : ℕ) (z : ℝ) => gudermannTermDeriv2 (z + (k : ℝ)))
    hu isOpen_Ioi isPreconnected_Ioi
    (fun k x hx => ?_) (fun k x hx => ?_) hy_mem (summable_gudermannTermDeriv_shift hy) hy_mem
  · have hxgt : y₀ < x := Set.mem_Ioi.mp hx
    have hxpos : 0 < x + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hcomp :=
      (hasDerivAt_gudermannTermDeriv hxpos).comp x ((hasDerivAt_id x).add_const (k : ℝ))
    rw [mul_one] at hcomp
    exact hcomp
  · have hxgt : y₀ < x := Set.mem_Ioi.mp hx
    have hxpos : 0 < x + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    unfold gudermannTermDeriv2
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hlin : c * ((k : ℝ) + 1) ≤ x + (k : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hsq : (c * ((k : ℝ) + 1)) ^ 2 ≤ (x + (k : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlin 2
    have hge1 : 1 ≤ 2 * (x + (k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hden : (c * ((k : ℝ) + 1)) ^ 2 ≤ 2 * (x + (k : ℝ)) ^ 2 * (x + (k : ℝ) + 1) ^ 2 := by
      nlinarith [sq_nonneg (x + (k : ℝ))]
    calc 1 / (2 * (x + (k : ℝ)) ^ 2 * (x + (k : ℝ) + 1) ^ 2)
        ≤ 1 / (c * ((k : ℝ) + 1)) ^ 2 := one_div_le_one_div_of_le (by positivity) hden
      _ = 1 / c ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) := by field_simp

/-! ## Stirling Main Term `σ`, `logGamma`, and Polygamma Functions -/

/-- The Stirling main term `σ(y) = (y - 1/2) log y - y`. -/
noncomputable def stirlingMain (y : ℝ) : ℝ :=
  (y - 1 / 2) * Real.log y - y

/-- First derivative of `stirlingMain`: `log y - 1 / (2 y)`. -/
noncomputable def stirlingMainDeriv (y : ℝ) : ℝ :=
  Real.log y - 1 / (2 * y)

/-- Second derivative of `stirlingMain`: `1 / y + 1 / (2 y^2)`. -/
noncomputable def stirlingMainDeriv2 (y : ℝ) : ℝ :=
  1 / y + 1 / (2 * y ^ 2)

lemma hasDerivAt_stirlingMain {y : ℝ} (hy : 0 < y) :
    HasDerivAt stirlingMain (stirlingMainDeriv y) y := by
  have h1 : HasDerivAt (fun x : ℝ => x - 1 / 2) 1 y := (hasDerivAt_id y).sub_const (1 / 2)
  have h2 : HasDerivAt Real.log y⁻¹ y := Real.hasDerivAt_log hy.ne'
  have h3 := (h1.mul h2).sub (hasDerivAt_id y)
  refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  unfold stirlingMainDeriv
  field_simp
  ring

lemma hasDerivAt_stirlingMainDeriv {y : ℝ} (hy : 0 < y) :
    HasDerivAt stirlingMainDeriv (stirlingMainDeriv2 y) y := by
  have h1 : HasDerivAt Real.log y⁻¹ y := Real.hasDerivAt_log hy.ne'
  have h2 : HasDerivAt (fun x : ℝ => 1 / (2 * x)) (-(1 / (2 * y ^ 2))) y := by
    have h := hasDerivAt_one_div_linear (c := 2) (a := 0) two_ne_zero (by simpa using hy.ne')
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp)).congr_deriv ?_
    simp
  refine ((h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  unfold stirlingMainDeriv2
  field_simp
  ring

lemma stirlingMain_add_one_sub {y : ℝ} (hy : 0 < y) :
    stirlingMain (y + 1) - stirlingMain y = Real.log y + gudermannTerm y := by
  unfold stirlingMain gudermannTerm
  have hlog : Real.log (y + 1) = Real.log y + Real.log (1 + 1 / y) := by
    rw [← Real.log_mul hy.ne' (by positivity)]
    congr 1
    field_simp
  rw [hlog]
  ring

/-- Smooth real `log Γ(y)` defined via the Gudermann series on `(0, ∞)`. -/
noncomputable def logGamma (y : ℝ) : ℝ :=
  stirlingMain y + binetJ y - (stirlingMain 1 + binetJ 1)

/-- The digamma function `ψ(y) = (log Γ)'(y)`. -/
noncomputable def digamma (y : ℝ) : ℝ :=
  stirlingMainDeriv y + binetJDeriv y

/-- The trigamma function `ψ'(y) = ∑' k, 1 / (y + k)^2`. -/
noncomputable def trigamma (y : ℝ) : ℝ :=
  ∑' k : ℕ, 1 / (y + (k : ℝ)) ^ 2

/-- The tetragamma function `ψ''(y) = -∑' k, 2 / (y + k)^3`. -/
noncomputable def tetragamma (y : ℝ) : ℝ :=
  -∑' k : ℕ, 2 / (y + (k : ℝ)) ^ 3

lemma logGamma_one : logGamma 1 = 0 := by
  simp [logGamma]

lemma logGamma_add_one {y : ℝ} (hy : 0 < y) :
    logGamma (y + 1) - logGamma y = Real.log y := by
  unfold logGamma
  have h1 := stirlingMain_add_one_sub hy
  have h2 := binetJ_sub_binetJ_add_one hy
  linarith

lemma logGamma_nat_succ (n : ℕ) : logGamma ((n : ℝ) + 1) = Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp [logGamma_one]
  | succ n ih =>
    have hy : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hstep := logGamma_add_one hy
    have hcast : (((n + 1 : ℕ) : ℝ) + 1) = ((n : ℝ) + 1) + 1 := by push_cast; ring
    rw [hcast]
    have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hfac, Real.log_mul hy.ne' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
    linarith

lemma hasDerivAt_logGamma {y : ℝ} (hy : 0 < y) : HasDerivAt logGamma (digamma y) y := by
  unfold logGamma digamma
  exact ((hasDerivAt_stirlingMain hy).add (hasDerivAt_binetJ hy)).sub_const _

lemma stirlingMainDeriv2_add_binetJDeriv2 {y : ℝ} (hy : 0 < y) :
    stirlingMainDeriv2 y + binetJDeriv2 y = trigamma y := by
  have hterm : ∀ k : ℕ,
      gudermannTermDeriv2 (y + k) =
        1 / (y + (k : ℝ)) ^ 2 -
          (1 / (2 * (y + (k : ℝ)) ^ 2) - 1 / (2 * (y + (k : ℝ) + 1) ^ 2)) -
          (1 / (y + (k : ℝ)) - 1 / (y + (k : ℝ) + 1)) := fun k => by
    unfold gudermannTermDeriv2
    have h1 : y + (k : ℝ) ≠ 0 := by positivity
    have h2 : y + (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hs1 : Summable (fun k : ℕ => 1 / (y + (k : ℝ)) ^ 2) := summable_one_div_add_sq hy
  have hs2 : HasSum
      (fun k : ℕ => 1 / (2 * (y + (k : ℝ)) ^ 2) - 1 / (2 * (y + (k : ℝ) + 1) ^ 2))
      (1 / (2 * y ^ 2)) := by
    have h := (hasSum_telescope_inv_sq hy).div_const 2
    have hfun : (fun k : ℕ => (1 / (y + (k : ℝ)) ^ 2 - 1 / (y + (k : ℝ) + 1) ^ 2) / 2) =
        (fun k : ℕ => 1 / (2 * (y + (k : ℝ)) ^ 2) - 1 / (2 * (y + (k : ℝ) + 1) ^ 2)) := by
      ext k
      have h1 : y + (k : ℝ) ≠ 0 := by positivity
      have h2 : y + (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    have hval : 1 / y ^ 2 / 2 = 1 / (2 * y ^ 2) := by field_simp
    rwa [hfun, hval] at h
  have hs3 : HasSum (fun k : ℕ => 1 / (y + (k : ℝ)) - 1 / (y + (k : ℝ) + 1)) (1 / y) :=
    hasSum_telescope_inv hy
  have hsum_eq : binetJDeriv2 y = trigamma y - 1 / (2 * y ^ 2) - 1 / y := by
    unfold binetJDeriv2 trigamma
    simp_rw [hterm]
    rw [Summable.tsum_sub (hs1.sub hs2.summable) hs3.summable,
        Summable.tsum_sub hs1 hs2.summable, hs2.tsum_eq, hs3.tsum_eq]
  unfold stirlingMainDeriv2
  linarith

lemma hasDerivAt_digamma {y : ℝ} (hy : 0 < y) : HasDerivAt digamma (trigamma y) y := by
  unfold digamma
  rw [← stirlingMainDeriv2_add_binetJDeriv2 hy]
  exact (hasDerivAt_stirlingMainDeriv hy).add (hasDerivAt_binetJDeriv hy)

lemma hasDerivAt_trigamma {y : ℝ} (hy : 0 < y) : HasDerivAt trigamma (tetragamma y) y := by
  set y₀ : ℝ := y / 2 with hy₀_def
  have hy₀_pos : 0 < y₀ := by positivity
  set c : ℝ := min y₀ 1
  have hc_pos : 0 < c := lt_min hy₀_pos zero_lt_one
  have hc_le1 : c ≤ 1 := min_le_right y₀ 1
  have hc_ley₀ : c ≤ y₀ := min_le_left y₀ 1
  have hu : Summable (fun k : ℕ => (2 / c ^ 3) * (1 / ((k : ℝ) + 1) ^ 3)) :=
    (summable_one_div_succ_pow (p := 3) (by norm_num)).mul_left (2 / c ^ 3)
  have hy_mem : y ∈ Set.Ioi y₀ := Set.mem_Ioi.mpr (by rw [hy₀_def]; linarith)
  have hd : HasDerivAt (fun z : ℝ => ∑' k : ℕ, 1 / (z + (k : ℝ)) ^ 2)
      (∑' k : ℕ, -(2 / (y + (k : ℝ)) ^ 3)) y := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (k : ℕ) (z : ℝ) => 1 / (z + (k : ℝ)) ^ 2)
      (g' := fun (k : ℕ) (z : ℝ) => -(2 / (z + (k : ℝ)) ^ 3))
      hu isOpen_Ioi isPreconnected_Ioi
      (fun k x hx => ?_) (fun k x hx => ?_) hy_mem (summable_one_div_add_sq hy) hy_mem
    · have hxgt : y₀ < x := Set.mem_Ioi.mp hx
      have hxpos : 0 < x + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have h := hasDerivAt_one_div_sq_linear (c := 1) (a := (k : ℝ)) one_ne_zero hxpos.ne'
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp)).congr_deriv ?_
      simp
    · have hxgt : y₀ < x := Set.mem_Ioi.mp hx
      have hxpos : 0 < x + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
      have hlin : c * ((k : ℝ) + 1) ≤ x + (k : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hcb : (c * ((k : ℝ) + 1)) ^ 3 ≤ (x + (k : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hlin 3
      calc 2 / (x + (k : ℝ)) ^ 3 = 2 * (1 / (x + (k : ℝ)) ^ 3) := by ring
        _ ≤ 2 * (1 / (c * ((k : ℝ) + 1)) ^ 3) := by gcongr
        _ = 2 / c ^ 3 * (1 / ((k : ℝ) + 1) ^ 3) := by field_simp
  refine hd.congr_deriv ?_
  unfold tetragamma
  exact tsum_neg

/-! ## Global Two-Sided Bounds on `digamma`, `trigamma`, `tetragamma` -/

lemma digamma_lt {y : ℝ} (hy : 0 < y) : digamma y < Real.log y - 1 / (2 * y) := by
  unfold digamma stirlingMainDeriv
  linarith [binetJDeriv_neg hy]

lemma lt_digamma {y : ℝ} (hy : 0 < y) :
    Real.log y - 1 / (2 * y) - 1 / (12 * y ^ 2) < digamma y := by
  unfold digamma stirlingMainDeriv
  linarith [neg_inv_lt_binetJDeriv hy]

lemma inv_lt_trigamma {y : ℝ} (hy : 0 < y) : 1 / y < trigamma y := by
  unfold trigamma
  rw [← (hasSum_telescope_inv hy).tsum_eq]
  refine Summable.tsum_lt_tsum (i := 0) (fun k => ?_) ?_
    (hasSum_telescope_inv hy).summable (summable_one_div_add_sq hy)
  · have hpos : 0 < y + (k : ℝ) := by positivity
    have heq : 1 / (y + (k : ℝ)) - 1 / (y + (k : ℝ) + 1) =
        1 / ((y + (k : ℝ)) * (y + (k : ℝ) + 1)) := by field_simp; ring
    rw [heq]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  · simp only [Nat.cast_zero, add_zero]
    have heq : 1 / y - 1 / (y + 1) = 1 / (y * (y + 1)) := by field_simp; ring
    rw [heq]
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)

lemma trigamma_lt {y : ℝ} (hy : 0 < y) : trigamma y < 1 / y + 1 / y ^ 2 := by
  unfold trigamma
  rw [(summable_one_div_add_sq hy).tsum_eq_zero_add]
  simp only [Nat.cast_zero, add_zero]
  have hshift : (∑' k : ℕ, 1 / (y + ((k + 1 : ℕ) : ℝ)) ^ 2) < 1 / y := by
    rw [← (hasSum_telescope_inv hy).tsum_eq]
    have hsum_shift : Summable (fun k : ℕ => 1 / (y + ((k + 1 : ℕ) : ℝ)) ^ 2) :=
      (summable_nat_add_iff 1).mpr (summable_one_div_add_sq hy)
    refine Summable.tsum_lt_tsum (i := 0) (fun k => ?_) ?_ hsum_shift
      (hasSum_telescope_inv hy).summable
    · have hpos : 0 < y + (k : ℝ) := by positivity
      have heq : 1 / (y + (k : ℝ)) - 1 / (y + (k : ℝ) + 1) =
          1 / ((y + (k : ℝ)) * (y + (k : ℝ) + 1)) := by field_simp; ring
      rw [heq]
      push_cast
      have hle : (y + (k : ℝ)) * (y + (k : ℝ) + 1) ≤ (y + ((k : ℝ) + 1)) ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le (by positivity) hle
    · simp only [Nat.cast_zero, Nat.cast_one, add_zero, zero_add]
      have heq : 1 / y - 1 / (y + 1) = 1 / (y * (y + 1)) := by field_simp; ring
      rw [heq]
      exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  linarith

lemma trigamma_pos {y : ℝ} (hy : 0 < y) : 0 < trigamma y :=
  lt_trans (by positivity) (inv_lt_trigamma hy)

lemma inv_sq_lt_neg_tetragamma {y : ℝ} (hy : 0 < y) : 1 / y ^ 2 < -tetragamma y := by
  unfold tetragamma
  rw [neg_neg, ← (hasSum_telescope_inv_sq hy).tsum_eq]
  refine Summable.tsum_lt_tsum (i := 0) (fun k => ?_) ?_
    (hasSum_telescope_inv_sq hy).summable (summable_one_div_add_cube hy)
  · have hpos : 0 < y + (k : ℝ) := by positivity
    have hdiff : 2 / (y + (k : ℝ)) ^ 3 - (1 / (y + (k : ℝ)) ^ 2 - 1 / (y + (k : ℝ) + 1) ^ 2) =
        (3 * (y + (k : ℝ)) + 2) / ((y + (k : ℝ)) ^ 3 * (y + (k : ℝ) + 1) ^ 2) := by
      field_simp; ring
    have : 0 ≤ (3 * (y + (k : ℝ)) + 2) / ((y + (k : ℝ)) ^ 3 * (y + (k : ℝ) + 1) ^ 2) := by
      positivity
    linarith
  · simp only [Nat.cast_zero, add_zero]
    have hdiff : 2 / y ^ 3 - (1 / y ^ 2 - 1 / (y + 1) ^ 2) =
        (3 * y + 2) / (y ^ 3 * (y + 1) ^ 2) := by
      field_simp; ring
    have : 0 < (3 * y + 2) / (y ^ 3 * (y + 1) ^ 2) := by positivity
    linarith

lemma neg_tetragamma_lt {y : ℝ} (hy : 0 < y) : -tetragamma y < 1 / y ^ 2 + 2 / y ^ 3 := by
  unfold tetragamma
  rw [neg_neg, (summable_one_div_add_cube hy).tsum_eq_zero_add]
  simp only [Nat.cast_zero, add_zero]
  have hshift : (∑' k : ℕ, 2 / (y + ((k + 1 : ℕ) : ℝ)) ^ 3) < 1 / y ^ 2 := by
    rw [← (hasSum_telescope_inv_sq hy).tsum_eq]
    have hsum_shift : Summable (fun k : ℕ => 2 / (y + ((k + 1 : ℕ) : ℝ)) ^ 3) :=
      (summable_nat_add_iff 1).mpr (summable_one_div_add_cube hy)
    refine Summable.tsum_lt_tsum (i := 0) (fun k => ?_) ?_ hsum_shift
      (hasSum_telescope_inv_sq hy).summable
    · have hpos : 0 < y + (k : ℝ) := by positivity
      push_cast
      have hdiff : (1 / (y + (k : ℝ)) ^ 2 - 1 / (y + (k : ℝ) + 1) ^ 2) -
            2 / (y + ((k : ℝ) + 1)) ^ 3 =
          (3 * (y + (k : ℝ)) + 1) / ((y + (k : ℝ)) ^ 2 * (y + (k : ℝ) + 1) ^ 3) := by
        have h1 : y + (k : ℝ) ≠ 0 := by positivity
        have h2 : y + (k : ℝ) + 1 ≠ 0 := by positivity
        have h3 : y + ((k : ℝ) + 1) = y + (k : ℝ) + 1 := by ring
        rw [h3]; field_simp; ring
      have : 0 ≤ (3 * (y + (k : ℝ)) + 1) / ((y + (k : ℝ)) ^ 2 * (y + (k : ℝ) + 1) ^ 3) := by
        positivity
      linarith
    · simp only [Nat.cast_zero, Nat.cast_one, add_zero, zero_add]
      have hdiff : (1 / y ^ 2 - 1 / (y + 1) ^ 2) - 2 / (y + 1) ^ 3 =
          (3 * y + 1) / (y ^ 2 * (y + 1) ^ 3) := by
        field_simp; ring
      have : 0 < (3 * y + 1) / (y ^ 2 * (y + 1) ^ 3) := by positivity
      linarith
  linarith

lemma tetragamma_neg {y : ℝ} (hy : 0 < y) : tetragamma y < 0 := by
  have h := inv_sq_lt_neg_tetragamma hy
  have hpos : (0 : ℝ) < 1 / y ^ 2 := by positivity
  linarith

lemma digamma_strictMonoOn : StrictMonoOn digamma (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · exact fun x hx => (hasDerivAt_digamma hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_digamma hx).deriv]
    exact trigamma_pos hx

lemma trigamma_strictAntiOn : StrictAntiOn trigamma (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · exact fun x hx => (hasDerivAt_trigamma hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_trigamma hx).deriv]
    exact tetragamma_neg hx

/-! ## Shifted Smooth Log-Factorial `logFact x = log Γ(x + 1)` on `(-1, ∞)` -/

/-- Smooth real log-factorial `logFact x = log Γ(x + 1)`, agreeing with `log (n!)` on `ℕ`. -/
noncomputable def logFact (x : ℝ) : ℝ := logGamma (x + 1)

/-- First derivative of `logFact`: `logFact'(x) = ψ(x + 1)`. -/
noncomputable def logFactDeriv (x : ℝ) : ℝ := digamma (x + 1)

/-- Second derivative of `logFact`: `logFact''(x) = ψ'(x + 1)`. -/
noncomputable def logFactDeriv2 (x : ℝ) : ℝ := trigamma (x + 1)

/-- Third derivative of `logFact`: `logFact'''(x) = ψ''(x + 1)`. -/
noncomputable def logFactDeriv3 (x : ℝ) : ℝ := tetragamma (x + 1)

lemma logFact_zero : logFact 0 = 0 := by
  simp [logFact, logGamma_one]

lemma logFact_nat (n : ℕ) : logFact (n : ℝ) = Real.log (n.factorial : ℝ) :=
  logGamma_nat_succ n

lemma hasDerivAt_logFact {x : ℝ} (hx : -1 < x) :
    HasDerivAt logFact (logFactDeriv x) x := by
  have hx1 : 0 < x + 1 := by linarith
  have h := (hasDerivAt_logGamma hx1).comp x ((hasDerivAt_id x).add_const 1)
  rw [mul_one] at h
  exact h

lemma hasDerivAt_logFactDeriv {x : ℝ} (hx : -1 < x) :
    HasDerivAt logFactDeriv (logFactDeriv2 x) x := by
  have hx1 : 0 < x + 1 := by linarith
  have h := (hasDerivAt_digamma hx1).comp x ((hasDerivAt_id x).add_const 1)
  rw [mul_one] at h
  exact h

lemma hasDerivAt_logFactDeriv2 {x : ℝ} (hx : -1 < x) :
    HasDerivAt logFactDeriv2 (logFactDeriv3 x) x := by
  have hx1 : 0 < x + 1 := by linarith
  have h := (hasDerivAt_trigamma hx1).comp x ((hasDerivAt_id x).add_const 1)
  rw [mul_one] at h
  exact h

lemma logFactDeriv_strictMonoOn : StrictMonoOn logFactDeriv (Set.Ioi (-1)) := by
  intro x hx y hy hxy
  rw [Set.mem_Ioi] at hx hy
  exact digamma_strictMonoOn (Set.mem_Ioi.mpr (by linarith))
    (Set.mem_Ioi.mpr (by linarith)) (by linarith)

lemma logFactDeriv2_strictAntiOn : StrictAntiOn logFactDeriv2 (Set.Ioi (-1)) := by
  intro x hx y hy hxy
  rw [Set.mem_Ioi] at hx hy
  exact trigamma_strictAntiOn (Set.mem_Ioi.mpr (by linarith))
    (Set.mem_Ioi.mpr (by linarith)) (by linarith)

lemma logFactDeriv2_pos {x : ℝ} (hx : -1 < x) : 0 < logFactDeriv2 x :=
  trigamma_pos (by linarith)

lemma logFactDeriv3_neg {x : ℝ} (hx : -1 < x) : logFactDeriv3 x < 0 :=
  tetragamma_neg (by linarith)

/-- Global explicit Stirling bounds on `logFact x` for `x > -1`. -/
lemma logFact_bounds {x : ℝ} (hx : -1 < x) :
    (x + 1 / 2) * Real.log (x + 1) - x - 1 / 12 < logFact x ∧
    logFact x < (x + 1 / 2) * Real.log (x + 1) - x + 1 / (12 * (x + 1)) := by
  have hx1 : 0 < x + 1 := by linarith
  have hJ1_pos : 0 < binetJ 1 := binetJ_pos zero_lt_one
  have hJ1_lt : binetJ 1 < 1 / 12 := by simpa using binetJ_lt zero_lt_one
  have hJx_pos : 0 < binetJ (x + 1) := binetJ_pos hx1
  have hJx_lt : binetJ (x + 1) < 1 / (12 * (x + 1)) := binetJ_lt hx1
  have hσ1 : stirlingMain 1 = -1 := by simp [stirlingMain]
  have hσx : stirlingMain (x + 1) = (x + 1 / 2) * Real.log (x + 1) - (x + 1) := by
    unfold stirlingMain; ring
  unfold logFact logGamma
  rw [hσ1, hσx]
  constructor <;> linarith

/-- Explicit Stirling bounds on `logFact x / x` for `x ≥ 1`. -/
lemma logFact_div_bounds {x : ℝ} (hx : 1 ≤ x) :
    Real.log x - 2 < logFact x / x ∧
    logFact x / x < Real.log x - 1 / 2 + 13 / (12 * x) := by
  have hxpos : 0 < x := by linarith
  obtain ⟨hlo, hhi⟩ := logFact_bounds (by linarith : -1 < x)
  constructor
  · rw [lt_div_iff₀ hxpos]
    have hlog_le : Real.log x ≤ Real.log (x + 1) := Real.log_le_log hxpos (by linarith)
    have hlog_nn : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
    nlinarith
  · rw [div_lt_iff₀ hxpos]
    have hlog_add : Real.log (x + 1) ≤ Real.log x + 1 / x := by
      have heq : Real.log (x + 1) - Real.log x = Real.log (1 + 1 / x) := by
        rw [← Real.log_div (by linarith) hxpos.ne']
        congr 1; field_simp
      linarith [(log_one_add_inv_bounds hxpos).2]
    have hlog_le_x : Real.log (x + 1) ≤ x := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < x + 1)]
    have hinv_le : 1 / (12 * (x + 1)) ≤ 1 / 12 := by
      have : (12 : ℝ) ≤ 12 * (x + 1) := by linarith
      exact one_div_le_one_div_of_le (by norm_num) this
    have hmul : x * Real.log (x + 1) ≤ x * Real.log x + 1 := by
      have h1 := mul_le_mul_of_nonneg_left hlog_add hxpos.le
      have h2 : x * (Real.log x + 1 / x) = x * Real.log x + 1 := by field_simp
      linarith
    have h3 : (Real.log x - 1 / 2 + 13 / (12 * x)) * x = x * Real.log x - x / 2 + 13 / 12 := by
      field_simp
    linarith

end SingmastersConjecture.Analytic

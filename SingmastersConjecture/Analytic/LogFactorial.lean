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
@[expose] public section
open Real Filter Topology
namespace SingmastersConjecture.Analytic
lemma neg_of_strictMonoOn_Ioi_tendsto_zero {f : ℝ → ℝ}
    (hmono : StrictMonoOn f (Set.Ioi 0)) (htend : Tendsto f atTop (𝓝 0))
    {u : ℝ} (hu : 0 < u) : f u < 0 := by
  have hu1 : (0 : ℝ) < u + 1 := by linarith
  refine (hmono hu hu1 (by linarith)).trans_le (ge_of_tendsto htend ?_)
  filter_upwards [eventually_ge_atTop (u + 1)] with w hw
  exact hmono.monotoneOn hu1 (by linarith : (0 : ℝ) < w) hw
lemma pos_of_strictAntiOn_Ioi_tendsto_zero {f : ℝ → ℝ}
    (hanti : StrictAntiOn f (Set.Ioi 0)) (htend : Tendsto f atTop (𝓝 0))
    {u : ℝ} (hu : 0 < u) : 0 < f u :=
  neg_lt_zero.mp <| neg_of_strictMonoOn_Ioi_tendsto_zero
    (fun _ hx _ hy h => neg_lt_neg (hanti hx hy h)) (by simpa using htend.neg) hu
private lemma hasSum_sub_succ {a : ℕ → ℝ} (hanti : ∀ k, a (k + 1) ≤ a k)
    (h0 : Tendsto a atTop (𝓝 0)) : HasSum (fun k => a k - a (k + 1)) (a 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k => sub_nonneg.mpr (hanti k)]
  simp_rw [Finset.sum_range_sub']; simpa using tendsto_const_nhds.sub h0
lemma hasSum_telescope_inv {y : ℝ} (hy : 0 < y) :
    HasSum (fun k : ℕ => 1 / (y + (k : ℝ)) - 1 / (y + (k : ℝ) + 1)) (1 / y) := by
  simpa [Nat.cast_add, add_assoc] using hasSum_sub_succ (a := fun k : ℕ => 1 / (y + k))
    (fun k => by simpa [add_assoc] using
      one_div_le_one_div_of_le (by positivity) (by linarith : y + (k : ℝ) ≤ y + (k : ℝ) + 1))
    (tendsto_const_nhds.div_atTop <| tendsto_atTop_add_const_left _ y tendsto_natCast_atTop_atTop)
lemma hasSum_telescope_inv_sq {y : ℝ} (hy : 0 < y) :
    HasSum (fun k : ℕ => 1 / (y + (k : ℝ)) ^ 2 - 1 / (y + (k : ℝ) + 1) ^ 2) (1 / y ^ 2) := by
  simpa [Nat.cast_add, add_assoc] using hasSum_sub_succ (a := fun k : ℕ => 1 / (y + k) ^ 2)
    (fun (k : ℕ) => by
      have hle : (y + (k : ℝ)) ^ 2 ≤ (y + (k : ℝ) + 1) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      simpa [add_assoc] using one_div_le_one_div_of_le (by positivity) hle)
    (tendsto_const_nhds.div_atTop <| (tendsto_pow_atTop (by norm_num)).comp <|
      tendsto_atTop_add_const_left _ y tendsto_natCast_atTop_atTop)
lemma summable_one_div_succ_pow {p : ℕ} (hp : 1 < p) :
    Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ p) := by
  simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hp)
noncomputable def gudermannTerm (u : ℝ) : ℝ := (u + 1 / 2) * Real.log (1 + 1 / u) - 1
noncomputable def gudermannTermDeriv (u : ℝ) : ℝ :=
  Real.log (1 + 1 / u) - 1 / (2 * u) - 1 / (2 * (u + 1))
noncomputable def gudermannTermDeriv2 (u : ℝ) : ℝ := 1 / (2 * u ^ 2 * (u + 1) ^ 2)
noncomputable def gudermannBound (u : ℝ) : ℝ := 1 / (12 * u) - 1 / (12 * (u + 1))
noncomputable def gudermannBoundDeriv (u : ℝ) : ℝ := -(1 / (12 * u ^ 2)) + 1 / (12 * (u + 1) ^ 2)
noncomputable def gudermannBoundDeriv2 (u : ℝ) : ℝ := 1 / (6 * u ^ 3) - 1 / (6 * (u + 1) ^ 3)
lemma hasDerivAt_one_div_linear {c a u : ℝ} (hc : c ≠ 0) (hu : u + a ≠ 0) :
    HasDerivAt (fun x : ℝ => 1 / (c * (x + a))) (-(1 / (c * (u + a) ^ 2))) u :=
  ((hasDerivAt_const u (1 : ℝ)).fun_div (((hasDerivAt_id' u).add_const a).const_mul c)
    (mul_ne_zero hc hu)).congr_deriv (by field_simp; ring)
lemma hasDerivAt_one_div_sq_linear {c a u : ℝ} (hc : c ≠ 0) (hu : u + a ≠ 0) :
    HasDerivAt (fun x : ℝ => 1 / (c * (x + a) ^ 2)) (-(2 / (c * (u + a) ^ 3))) u :=
  ((hasDerivAt_const u (1 : ℝ)).fun_div ((((hasDerivAt_id' u).add_const a).pow 2).const_mul c)
    (mul_ne_zero hc (pow_ne_zero 2 hu))).congr_deriv (by norm_num; field_simp)
private lemma hasDerivAt_one_div_mul {c u : ℝ} (hc : c ≠ 0) (hu : u ≠ 0) :
    HasDerivAt (fun x : ℝ => 1 / (c * x)) (-(1 / (c * u ^ 2))) u :=
  ((hasDerivAt_const u (1 : ℝ)).fun_div ((hasDerivAt_id' u).const_mul c)
    (mul_ne_zero hc hu)).congr_deriv (by field_simp; ring)
lemma hasDerivAt_log_one_add_inv {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ => Real.log (1 + 1 / x)) (-(1 / (u * (u + 1)))) u := by
  have h1 := ((hasDerivAt_const u (1 : ℝ)).fun_div (hasDerivAt_id' u) hu.ne').const_add 1
  exact ((Real.hasDerivAt_log (by positivity)).comp u h1).congr_deriv (by field_simp; ring)
lemma hasDerivAt_gudermannTerm {u : ℝ} (hu : 0 < u) :
    HasDerivAt gudermannTerm (gudermannTermDeriv u) u :=
  ((((hasDerivAt_id' u).add_const (1 / 2)).mul (hasDerivAt_log_one_add_inv hu)).sub_const 1)
    |>.congr_deriv (by unfold gudermannTermDeriv; field_simp; ring)
lemma hasDerivAt_gudermannTermDeriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt gudermannTermDeriv (gudermannTermDeriv2 u) u :=
  (((hasDerivAt_log_one_add_inv hu).sub (hasDerivAt_one_div_mul two_ne_zero hu.ne')).sub
    (hasDerivAt_one_div_linear two_ne_zero (by linarith))).congr_deriv
    (by unfold gudermannTermDeriv2; field_simp; ring)
lemma hasDerivAt_gudermannBound {u : ℝ} (hu : 0 < u) :
    HasDerivAt gudermannBound (gudermannBoundDeriv u) u :=
  ((hasDerivAt_one_div_mul (by norm_num) hu.ne').sub
    (hasDerivAt_one_div_linear (by norm_num) (by linarith))).congr_deriv
    (by unfold gudermannBoundDeriv; ring)
lemma hasDerivAt_gudermannBoundDeriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt gudermannBoundDeriv (gudermannBoundDeriv2 u) u := by
  have h1 := ((hasDerivAt_const u (1 : ℝ)).fun_div (((hasDerivAt_id' u).pow 2).const_mul 12)
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu.ne'))).fun_neg
  have h2 := hasDerivAt_one_div_sq_linear (c := 12) (a := 1) (by norm_num) (by linarith)
  exact (h1.add h2).congr_deriv (by unfold gudermannBoundDeriv2; norm_num; field_simp; ring)
lemma gudermannTermDeriv2_lt_gudermannBoundDeriv2 {u : ℝ} (hu : 0 < u) :
    gudermannTermDeriv2 u < gudermannBoundDeriv2 u := by
  unfold gudermannTermDeriv2 gudermannBoundDeriv2
  have : 1 / (6 * u ^ 3) - 1 / (6 * (u + 1) ^ 3) - 1 / (2 * u ^ 2 * (u + 1) ^ 2) =
      1 / (6 * u ^ 3 * (u + 1) ^ 3) := by field_simp; ring
  linarith [show 0 < 1 / (6 * u ^ 3 * (u + 1) ^ 3) by positivity]
lemma log_one_add_inv_bounds {u : ℝ} (hu : 0 < u) :
    1 / (u + 1) ≤ Real.log (1 + 1 / u) ∧ Real.log (1 + 1 / u) ≤ 1 / u := by
  have hpos : 0 < 1 + 1 / u := by positivity
  exact ⟨by linarith [Real.one_sub_inv_le_log_of_pos hpos,
      show 1 - (1 + 1 / u)⁻¹ = 1 / (u + 1) by field_simp; ring],
    by linarith [Real.log_le_sub_one_of_pos hpos]⟩
lemma tendsto_gudermannTermDeriv_atTop : Tendsto gudermannTermDeriv atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun u => 1 / (2 * u)) ?_
    (tendsto_const_nhds.div_atTop <| Tendsto.const_mul_atTop zero_lt_two tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  obtain ⟨hlo, hhi⟩ := log_one_add_inv_bounds hu
  rw [Real.norm_eq_abs, abs_le]; unfold gudermannTermDeriv
  have hle : 1 / (2 * (u + 1)) ≤ 1 / (2 * u) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hu2 : 1 / (u + 1) = 2 * (1 / (2 * (u + 1))) := by
    have : u + 1 ≠ 0 := by linarith
    field_simp
  have hpos : 0 < 1 / (2 * (u + 1)) := by positivity
  exact ⟨by linarith, by linarith [show 1 / u = 2 * (1 / (2 * u)) by field_simp]⟩
lemma tendsto_gudermannTerm_atTop : Tendsto gudermannTerm atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun u => 1 / (2 * u)) ?_
    (tendsto_const_nhds.div_atTop <| Tendsto.const_mul_atTop zero_lt_two tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  obtain ⟨hlo, hhi⟩ := log_one_add_inv_bounds hu
  rw [Real.norm_eq_abs, abs_le]; unfold gudermannTerm
  have h1 := mul_le_mul_of_nonneg_left hlo (by linarith : (0 : ℝ) ≤ u + 1 / 2)
  have h2 := mul_le_mul_of_nonneg_left hhi (by linarith : (0 : ℝ) ≤ u + 1 / 2)
  have hle : 1 / (2 * (u + 1)) ≤ 1 / (2 * u) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have eq1 : (u + 1 / 2) * (1 / (u + 1)) - 1 = -(1 / (2 * (u + 1))) := by field_simp; ring
  have eq2 : (u + 1 / 2) * (1 / u) - 1 = 1 / (2 * u) := by field_simp; ring
  exact ⟨by linarith, by linarith⟩
private lemma tendsto_one_div_mul_pow {c a : ℝ} (hc : 0 < c) {p : ℕ} (hp : p ≠ 0) :
    Tendsto (fun u : ℝ => 1 / (c * (u + a) ^ p)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop <| Tendsto.const_mul_atTop hc <|
    (tendsto_pow_atTop hp).comp (tendsto_atTop_add_const_right atTop a tendsto_id)
lemma tendsto_gudermannBoundDeriv_atTop : Tendsto gudermannBoundDeriv atTop (𝓝 0) := by
  unfold gudermannBoundDeriv; simpa using
    (tendsto_one_div_mul_pow (c := 12) (a := 0) (p := 2) (by norm_num) (by norm_num)).neg.add
    (tendsto_one_div_mul_pow (c := 12) (a := 1) (p := 2) (by norm_num) (by norm_num))
lemma tendsto_gudermannBound_atTop : Tendsto gudermannBound atTop (𝓝 0) := by
  unfold gudermannBound; simpa using
    (tendsto_one_div_mul_pow (c := 12) (a := 0) (p := 1) (by norm_num) (by norm_num)).sub
    (tendsto_one_div_mul_pow (c := 12) (a := 1) (p := 1) (by norm_num) (by norm_num))
private lemma strictMonoOn_Ioi_of_deriv_pos {f f' : ℝ → ℝ}
    (hd : ∀ x : ℝ, 0 < x → HasDerivAt f (f' x) x) (hpos : ∀ x : ℝ, 0 < x → 0 < f' x) :
    StrictMonoOn f (Set.Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    fun x hx => by rw [interior_Ioi] at hx; rw [(hd x hx).deriv]; exact hpos x hx
private lemma strictAntiOn_Ioi_of_deriv_neg {f f' : ℝ → ℝ}
    (hd : ∀ x : ℝ, 0 < x → HasDerivAt f (f' x) x) (hneg : ∀ x : ℝ, 0 < x → f' x < 0) :
    StrictAntiOn f (Set.Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    fun x hx => by rw [interior_Ioi] at hx; rw [(hd x hx).deriv]; exact hneg x hx
lemma gudermannTermDeriv_neg {u : ℝ} (hu : 0 < u) : gudermannTermDeriv u < 0 :=
  neg_of_strictMonoOn_Ioi_tendsto_zero
    (strictMonoOn_Ioi_of_deriv_pos (fun _ => hasDerivAt_gudermannTermDeriv)
      fun x hx => by unfold gudermannTermDeriv2; positivity)
    tendsto_gudermannTermDeriv_atTop hu
lemma gudermannBoundDeriv_lt_gudermannTermDeriv {u : ℝ} (hu : 0 < u) :
    gudermannBoundDeriv u < gudermannTermDeriv u :=
  sub_neg.mp <| neg_of_strictMonoOn_Ioi_tendsto_zero
    (strictMonoOn_Ioi_of_deriv_pos
      (fun _ hx => (hasDerivAt_gudermannBoundDeriv hx).fun_sub (hasDerivAt_gudermannTermDeriv hx))
      fun _ hx => sub_pos.mpr (gudermannTermDeriv2_lt_gudermannBoundDeriv2 hx))
    (by simpa using tendsto_gudermannBoundDeriv_atTop.sub tendsto_gudermannTermDeriv_atTop) hu
lemma gudermannTerm_pos {u : ℝ} (hu : 0 < u) : 0 < gudermannTerm u :=
  pos_of_strictAntiOn_Ioi_tendsto_zero
    (strictAntiOn_Ioi_of_deriv_neg (fun _ => hasDerivAt_gudermannTerm)
      fun _ => gudermannTermDeriv_neg) tendsto_gudermannTerm_atTop hu
lemma gudermannTerm_lt_gudermannBound {u : ℝ} (hu : 0 < u) :
    gudermannTerm u < gudermannBound u :=
  sub_pos.mp <| pos_of_strictAntiOn_Ioi_tendsto_zero
    (strictAntiOn_Ioi_of_deriv_neg
      (fun _ hx => (hasDerivAt_gudermannBound hx).fun_sub (hasDerivAt_gudermannTerm hx))
      fun _ hx => sub_neg.mpr (gudermannBoundDeriv_lt_gudermannTermDeriv hx))
    (by simpa using tendsto_gudermannBound_atTop.sub tendsto_gudermannTerm_atTop) hu
noncomputable def binetJ (y : ℝ) : ℝ := ∑' k : ℕ, gudermannTerm (y + k)
noncomputable def binetJDeriv (y : ℝ) : ℝ := ∑' k : ℕ, gudermannTermDeriv (y + k)
noncomputable def binetJDeriv2 (y : ℝ) : ℝ := ∑' k : ℕ, gudermannTermDeriv2 (y + k)
lemma hasSum_gudermannBound_shift {y : ℝ} (hy : 0 < y) :
    HasSum (fun k : ℕ => gudermannBound (y + k)) (1 / (12 * y)) := by
  have h := (hasSum_telescope_inv hy).div_const 12
  have hf : (fun k : ℕ => (1 / (y + (k : ℝ)) - 1 / (y + (k : ℝ) + 1)) / 12) =
      fun k : ℕ => gudermannBound (y + k) := funext fun k => by
    have : y + (k : ℝ) ≠ 0 := by positivity
    unfold gudermannBound; have : y + (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rwa [hf, show 1 / y / 12 = 1 / (12 * y) by field_simp] at h
lemma hasSum_neg_gudermannBoundDeriv_shift {y : ℝ} (hy : 0 < y) :
    HasSum (fun k : ℕ => -gudermannBoundDeriv (y + k)) (1 / (12 * y ^ 2)) := by
  have h := (hasSum_telescope_inv_sq hy).div_const 12
  have hf : (fun k : ℕ => (1 / (y + (k : ℝ)) ^ 2 - 1 / (y + (k : ℝ) + 1) ^ 2) / 12) =
      fun k : ℕ => -gudermannBoundDeriv (y + k) := funext fun k => by
    have : y + (k : ℝ) ≠ 0 := by positivity
    unfold gudermannBoundDeriv; have : y + (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  rwa [hf, show 1 / y ^ 2 / 12 = 1 / (12 * y ^ 2) by field_simp] at h
lemma summable_gudermannTerm_shift {y : ℝ} (hy : 0 < y) :
    Summable (fun k : ℕ => gudermannTerm (y + k)) :=
  Summable.of_nonneg_of_le (fun _ => (gudermannTerm_pos (by positivity)).le)
    (fun _ => (gudermannTerm_lt_gudermannBound (by positivity)).le)
    (hasSum_gudermannBound_shift hy).summable
lemma summable_gudermannTermDeriv_shift {y : ℝ} (hy : 0 < y) :
    Summable (fun k : ℕ => gudermannTermDeriv (y + k)) := by
  simpa using (Summable.of_nonneg_of_le
    (fun _ => neg_nonneg.mpr (gudermannTermDeriv_neg (by positivity)).le)
    (fun _ => neg_le_neg (gudermannBoundDeriv_lt_gudermannTermDeriv (by positivity)).le)
    (hasSum_neg_gudermannBoundDeriv_shift hy).summable).neg
private lemma inv_add_pow_le {y₀ x : ℝ} (hy₀ : 0 < y₀) (hx : y₀ ≤ x) (k p : ℕ) :
    1 / (x + (k : ℝ)) ^ p ≤ (1 / (min y₀ 1) ^ p) * (1 / ((k : ℝ) + 1) ^ p) := by
  set c := min y₀ 1; have hc : 0 < c := lt_min hy₀ zero_lt_one
  have hlin : c * ((k : ℝ) + 1) ≤ x + k := by
    nlinarith [min_le_left y₀ 1, min_le_right y₀ 1, Nat.cast_nonneg (α := ℝ) k]
  calc 1 / (x + (k : ℝ)) ^ p ≤ 1 / (c * ((k : ℝ) + 1)) ^ p :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hlin p)
    _ = (1 / c ^ p) * (1 / ((k : ℝ) + 1) ^ p) := by rw [mul_pow]; field_simp
lemma summable_one_div_add_sq {y : ℝ} (hy : 0 < y) :
    Summable (fun k : ℕ => 1 / (y + (k : ℝ)) ^ 2) :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => inv_add_pow_le hy le_rfl k 2)
    ((summable_one_div_succ_pow (by norm_num)).mul_left _)
lemma summable_one_div_add_cube {y : ℝ} (hy : 0 < y) :
    Summable (fun k : ℕ => 2 / (y + (k : ℝ)) ^ 3) :=
  Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun k => by simpa [div_eq_mul_inv, mul_assoc] using
      mul_le_mul_of_nonneg_left (inv_add_pow_le hy le_rfl k 3) zero_le_two)
    (((summable_one_div_succ_pow (p := 3) (by norm_num)).mul_left _).mul_left 2)
lemma binetJ_pos {y : ℝ} (hy : 0 < y) : 0 < binetJ y := by
  simpa [binetJ] using Summable.tsum_lt_tsum (i := 0)
    (fun _ => (gudermannTerm_pos (by positivity)).le) (gudermannTerm_pos (by simpa using hy))
    summable_zero (summable_gudermannTerm_shift hy)
lemma binetJ_lt {y : ℝ} (hy : 0 < y) : binetJ y < 1 / (12 * y) := by
  rw [binetJ, ← (hasSum_gudermannBound_shift hy).tsum_eq]
  exact Summable.tsum_lt_tsum (i := 0)
    (fun _ => (gudermannTerm_lt_gudermannBound (by positivity)).le)
    (gudermannTerm_lt_gudermannBound (by simpa using hy))
    (summable_gudermannTerm_shift hy) (hasSum_gudermannBound_shift hy).summable
lemma binetJDeriv_neg {y : ℝ} (hy : 0 < y) : binetJDeriv y < 0 := by
  simpa [binetJDeriv] using Summable.tsum_lt_tsum (i := 0)
    (fun _ => (gudermannTermDeriv_neg (by positivity)).le)
    (gudermannTermDeriv_neg (by simpa using hy))
    (summable_gudermannTermDeriv_shift hy) summable_zero
lemma neg_inv_lt_binetJDeriv {y : ℝ} (hy : 0 < y) : -(1 / (12 * y ^ 2)) < binetJDeriv y := by
  have hsum : HasSum (fun k : ℕ => gudermannBoundDeriv (y + k)) (-(1 / (12 * y ^ 2))) := by
    simpa using (hasSum_neg_gudermannBoundDeriv_shift hy).neg
  rw [binetJDeriv, ← hsum.tsum_eq]
  exact Summable.tsum_lt_tsum (i := 0)
    (fun _ => (gudermannBoundDeriv_lt_gudermannTermDeriv (by positivity)).le)
    (gudermannBoundDeriv_lt_gudermannTermDeriv (by simpa using hy))
    hsum.summable (summable_gudermannTermDeriv_shift hy)
lemma binetJ_sub_binetJ_add_one {y : ℝ} (hy : 0 < y) :
    binetJ y - binetJ (y + 1) = gudermannTerm y := by
  unfold binetJ; rw [(summable_gudermannTerm_shift hy).tsum_eq_zero_add]
  have : (∑' k : ℕ, gudermannTerm (y + ((k + 1 : ℕ) : ℝ))) =
      ∑' k : ℕ, gudermannTerm (y + 1 + (k : ℝ)) := by congr 1; ext k; push_cast; ring_nf
  rw [this]; simp
private lemma hasDerivAt_shift_tsum {F F' : ℝ → ℝ} {y A : ℝ} {p : ℕ}
    (hy : 0 < y) (hp : 1 < p) (hA : 0 ≤ A)
    (hd : ∀ u : ℝ, 0 < u → HasDerivAt F (F' u) u)
    (hbd : ∀ u : ℝ, 0 < u → ‖F' u‖ ≤ A / u ^ p)
    (hsum : Summable (fun k : ℕ => F (y + k))) :
    HasDerivAt (fun z => ∑' k : ℕ, F (z + k)) (∑' k : ℕ, F' (y + k)) y := by
  have hy₀ : 0 < y / 2 := by positivity
  have hu : Summable (fun k : ℕ => A * (1 / (min (y / 2) 1) ^ p * (1 / ((k : ℝ) + 1) ^ p))) :=
    ((summable_one_div_succ_pow hp).mul_left _).mul_left A
  have hym : y ∈ Set.Ioi (y / 2) := Set.mem_Ioi.mpr (by linarith)
  refine hasDerivAt_tsum_of_isPreconnected (g := fun (k : ℕ) z => F (z + k))
    (g' := fun (k : ℕ) z => F' (z + k)) hu isOpen_Ioi isPreconnected_Ioi
    (fun k x hx => ?_) (fun k x hx => ?_) hym hsum hym
  · have hpos : 0 < x + (k : ℝ) := by linarith [Set.mem_Ioi.mp hx, Nat.cast_nonneg (α := ℝ) k]
    have hc := (hd _ hpos).comp x ((hasDerivAt_id' x).add_const (k : ℝ))
    rwa [mul_one] at hc
  · have hx' : y / 2 < x := Set.mem_Ioi.mp hx
    have hpos : 0 < x + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    calc ‖F' (x + k)‖ ≤ A / (x + k) ^ p := hbd _ hpos
      _ = A * (1 / (x + k) ^ p) := by ring
      _ ≤ A * (1 / (min (y / 2) 1) ^ p * (1 / ((k : ℝ) + 1) ^ p)) :=
          mul_le_mul_of_nonneg_left (inv_add_pow_le hy₀ hx'.le k p) hA
lemma hasDerivAt_binetJ {y : ℝ} (hy : 0 < y) : HasDerivAt binetJ (binetJDeriv y) y :=
  hasDerivAt_shift_tsum hy (p := 2) (A := 1 / 12) (by norm_num) (by norm_num)
    (fun _ => hasDerivAt_gudermannTerm)
    (fun u hu => by
      rw [Real.norm_eq_abs, abs_of_neg (gudermannTermDeriv_neg hu)]
      have hlo := gudermannBoundDeriv_lt_gudermannTermDeriv hu; unfold gudermannBoundDeriv at hlo
      linarith [show 0 ≤ 1 / (12 * (u + 1) ^ 2) by positivity,
        show (1 : ℝ) / 12 / u ^ 2 = 1 / (12 * u ^ 2) by ring])
    (summable_gudermannTerm_shift hy)
lemma hasDerivAt_binetJDeriv {y : ℝ} (hy : 0 < y) :
    HasDerivAt binetJDeriv (binetJDeriv2 y) y :=
  hasDerivAt_shift_tsum hy (p := 2) (A := 1) (by norm_num) zero_le_one
    (fun _ => hasDerivAt_gudermannTermDeriv)
    (fun u hu => by
      unfold gudermannTermDeriv2; rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg u]))
    (summable_gudermannTermDeriv_shift hy)
noncomputable def stirlingMain (y : ℝ) : ℝ := (y - 1 / 2) * Real.log y - y
noncomputable def stirlingMainDeriv (y : ℝ) : ℝ := Real.log y - 1 / (2 * y)
noncomputable def stirlingMainDeriv2 (y : ℝ) : ℝ := 1 / y + 1 / (2 * y ^ 2)
lemma hasDerivAt_stirlingMain {y : ℝ} (hy : 0 < y) :
    HasDerivAt stirlingMain (stirlingMainDeriv y) y :=
  ((((hasDerivAt_id' y).sub_const (1 / 2)).mul (Real.hasDerivAt_log hy.ne')).sub (hasDerivAt_id' y))
    |>.congr_deriv (by unfold stirlingMainDeriv; field_simp; ring)
lemma hasDerivAt_stirlingMainDeriv {y : ℝ} (hy : 0 < y) :
    HasDerivAt stirlingMainDeriv (stirlingMainDeriv2 y) y :=
  ((Real.hasDerivAt_log hy.ne').sub (hasDerivAt_one_div_mul two_ne_zero hy.ne')).congr_deriv
    (by unfold stirlingMainDeriv2; field_simp; ring)
lemma stirlingMain_add_one_sub {y : ℝ} (hy : 0 < y) :
    stirlingMain (y + 1) - stirlingMain y = Real.log y + gudermannTerm y := by
  unfold stirlingMain gudermannTerm
  have : Real.log (y + 1) = Real.log y + Real.log (1 + 1 / y) := by
    rw [← Real.log_mul hy.ne' (by positivity)]; congr 1; field_simp
  rw [this]; ring
noncomputable def logGamma (y : ℝ) : ℝ :=
  stirlingMain y + binetJ y - (stirlingMain 1 + binetJ 1)
noncomputable def digamma (y : ℝ) : ℝ := stirlingMainDeriv y + binetJDeriv y
noncomputable def trigamma (y : ℝ) : ℝ := ∑' k : ℕ, 1 / (y + (k : ℝ)) ^ 2
noncomputable def tetragamma (y : ℝ) : ℝ := -∑' k : ℕ, 2 / (y + (k : ℝ)) ^ 3
lemma logGamma_one : logGamma 1 = 0 := by simp [logGamma]
lemma logGamma_add_one {y : ℝ} (hy : 0 < y) :
    logGamma (y + 1) - logGamma y = Real.log y := by
  unfold logGamma; linarith [stirlingMain_add_one_sub hy, binetJ_sub_binetJ_add_one hy]
lemma logGamma_nat_succ (n : ℕ) : logGamma ((n : ℝ) + 1) = Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp [logGamma_one]
  | succ n ih =>
    have hy : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [show (((n + 1 : ℕ) : ℝ) + 1) = ((n : ℝ) + 1) + 1 by push_cast; ring,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Real.log_mul hy.ne' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
    linarith [logGamma_add_one hy]
lemma hasDerivAt_logGamma {y : ℝ} (hy : 0 < y) : HasDerivAt logGamma (digamma y) y :=
  ((hasDerivAt_stirlingMain hy).add (hasDerivAt_binetJ hy)).sub_const _
lemma stirlingMainDeriv2_add_binetJDeriv2 {y : ℝ} (hy : 0 < y) :
    stirlingMainDeriv2 y + binetJDeriv2 y = trigamma y := by
  have hterm : ∀ k : ℕ, gudermannTermDeriv2 (y + k) =
      1 / (y + (k : ℝ)) ^ 2 - (1 / (2 * (y + (k : ℝ)) ^ 2) - 1 / (2 * (y + (k : ℝ) + 1) ^ 2)) -
        (1 / (y + (k : ℝ)) - 1 / (y + (k : ℝ) + 1)) := fun k => by
    have : y + (k : ℝ) ≠ 0 := by positivity
    unfold gudermannTermDeriv2; have : y + (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  have hs1 := summable_one_div_add_sq hy
  have hs2 : HasSum
      (fun k : ℕ => 1 / (2 * (y + (k : ℝ)) ^ 2) - 1 / (2 * (y + (k : ℝ) + 1) ^ 2))
      (1 / (2 * y ^ 2)) := by
    have h := (hasSum_telescope_inv_sq hy).div_const 2
    have hf : (fun k : ℕ => (1 / (y + (k : ℝ)) ^ 2 - 1 / (y + (k : ℝ) + 1) ^ 2) / 2) =
        fun k : ℕ => 1 / (2 * (y + (k : ℝ)) ^ 2) - 1 / (2 * (y + (k : ℝ) + 1) ^ 2) :=
      funext fun k => by
        have : y + (k : ℝ) ≠ 0 := by positivity
        have : y + (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp
    rwa [hf, show 1 / y ^ 2 / 2 = 1 / (2 * y ^ 2) by field_simp] at h
  have hs3 := hasSum_telescope_inv hy
  have hsum : binetJDeriv2 y = trigamma y - 1 / (2 * y ^ 2) - 1 / y := by
    unfold binetJDeriv2 trigamma; simp_rw [hterm]
    rw [Summable.tsum_sub (hs1.sub hs2.summable) hs3.summable,
      Summable.tsum_sub hs1 hs2.summable, hs2.tsum_eq, hs3.tsum_eq]
  unfold stirlingMainDeriv2; linarith
lemma hasDerivAt_digamma {y : ℝ} (hy : 0 < y) : HasDerivAt digamma (trigamma y) y := by
  rw [← stirlingMainDeriv2_add_binetJDeriv2 hy]
  exact (hasDerivAt_stirlingMainDeriv hy).add (hasDerivAt_binetJDeriv hy)
lemma hasDerivAt_trigamma {y : ℝ} (hy : 0 < y) : HasDerivAt trigamma (tetragamma y) y := by
  refine (hasDerivAt_shift_tsum hy (F := fun u => 1 / u ^ 2) (F' := fun u => -(2 / u ^ 3))
    (p := 3) (A := 2) (by norm_num) zero_le_two
    (fun u hu => ?_) (fun u hu => ?_) (summable_one_div_add_sq hy)).congr_deriv tsum_neg
  · simpa using hasDerivAt_one_div_sq_linear (c := 1) (a := 0) one_ne_zero (by simpa using hu.ne')
  · rw [Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
lemma digamma_lt {y : ℝ} (hy : 0 < y) : digamma y < Real.log y - 1 / (2 * y) := by
  unfold digamma stirlingMainDeriv; linarith [binetJDeriv_neg hy]
lemma lt_digamma {y : ℝ} (hy : 0 < y) :
    Real.log y - 1 / (2 * y) - 1 / (12 * y ^ 2) < digamma y := by
  unfold digamma stirlingMainDeriv; linarith [neg_inv_lt_binetJDeriv hy]
private lemma inv_sub_succ_bounds {u : ℝ} (hu : 0 < u) :
    1 / (u + 1) ^ 2 < 1 / u - 1 / (u + 1) ∧ 1 / u - 1 / (u + 1) < 1 / u ^ 2 := by
  rw [show 1 / u - 1 / (u + 1) = 1 / (u * (u + 1)) by field_simp; ring]
  exact ⟨one_div_lt_one_div_of_lt (by positivity) (by nlinarith),
    one_div_lt_one_div_of_lt (by positivity) (by nlinarith)⟩
lemma inv_lt_trigamma {y : ℝ} (hy : 0 < y) : 1 / y < trigamma y := by
  rw [trigamma, ← (hasSum_telescope_inv hy).tsum_eq]
  exact Summable.tsum_lt_tsum (i := 0) (fun _ => (inv_sub_succ_bounds (by positivity)).2.le)
    (by simpa using (inv_sub_succ_bounds hy).2)
    (hasSum_telescope_inv hy).summable (summable_one_div_add_sq hy)
lemma trigamma_lt {y : ℝ} (hy : 0 < y) : trigamma y < 1 / y + 1 / y ^ 2 := by
  rw [trigamma, (summable_one_div_add_sq hy).tsum_eq_zero_add]
  have hlt : (∑' k : ℕ, 1 / (y + ((k + 1 : ℕ) : ℝ)) ^ 2) < 1 / y := by
    rw [← (hasSum_telescope_inv hy).tsum_eq]
    exact Summable.tsum_lt_tsum (i := 0)
      (fun k => by simpa [add_assoc] using (inv_sub_succ_bounds (by positivity : 0 < y + k)).1.le)
      (by simpa using (inv_sub_succ_bounds hy).1)
      ((summable_nat_add_iff 1).mpr (summable_one_div_add_sq hy))
      (hasSum_telescope_inv hy).summable
  linarith [show 1 / (y + ((0 : ℕ) : ℝ)) ^ 2 = 1 / y ^ 2 by simp]
lemma trigamma_pos {y : ℝ} (hy : 0 < y) : 0 < trigamma y :=
  lt_trans (by positivity) (inv_lt_trigamma hy)
private lemma inv_sq_sub_succ_bounds {u : ℝ} (hu : 0 < u) :
    2 / (u + 1) ^ 3 < 1 / u ^ 2 - 1 / (u + 1) ^ 2 ∧
    1 / u ^ 2 - 1 / (u + 1) ^ 2 < 2 / u ^ 3 := by
  have h1 : (1 / u ^ 2 - 1 / (u + 1) ^ 2) - 2 / (u + 1) ^ 3 =
      (3 * u + 1) / (u ^ 2 * (u + 1) ^ 3) := by field_simp; ring
  have h2 : 2 / u ^ 3 - (1 / u ^ 2 - 1 / (u + 1) ^ 2) =
      (3 * u + 2) / (u ^ 3 * (u + 1) ^ 2) := by field_simp; ring
  exact ⟨by linarith [show 0 < (3 * u + 1) / (u ^ 2 * (u + 1) ^ 3) by positivity],
    by linarith [show 0 < (3 * u + 2) / (u ^ 3 * (u + 1) ^ 2) by positivity]⟩
lemma inv_sq_lt_neg_tetragamma {y : ℝ} (hy : 0 < y) : 1 / y ^ 2 < -tetragamma y := by
  rw [tetragamma, neg_neg, ← (hasSum_telescope_inv_sq hy).tsum_eq]
  exact Summable.tsum_lt_tsum (i := 0) (fun _ => (inv_sq_sub_succ_bounds (by positivity)).2.le)
    (by simpa using (inv_sq_sub_succ_bounds hy).2)
    (hasSum_telescope_inv_sq hy).summable (summable_one_div_add_cube hy)
lemma neg_tetragamma_lt {y : ℝ} (hy : 0 < y) : -tetragamma y < 1 / y ^ 2 + 2 / y ^ 3 := by
  rw [tetragamma, neg_neg, (summable_one_div_add_cube hy).tsum_eq_zero_add]
  have hlt : (∑' k : ℕ, 2 / (y + ((k + 1 : ℕ) : ℝ)) ^ 3) < 1 / y ^ 2 := by
    rw [← (hasSum_telescope_inv_sq hy).tsum_eq]
    exact Summable.tsum_lt_tsum (i := 0)
      (fun k => by
        simpa [add_assoc] using (inv_sq_sub_succ_bounds (by positivity : 0 < y + k)).1.le)
      (by simpa using (inv_sq_sub_succ_bounds hy).1)
      ((summable_nat_add_iff 1).mpr (summable_one_div_add_cube hy))
      (hasSum_telescope_inv_sq hy).summable
  linarith [show 2 / (y + ((0 : ℕ) : ℝ)) ^ 3 = 2 / y ^ 3 by simp]
lemma tetragamma_neg {y : ℝ} (hy : 0 < y) : tetragamma y < 0 := by
  linarith [inv_sq_lt_neg_tetragamma hy, show (0 : ℝ) < 1 / y ^ 2 by positivity]
lemma digamma_strictMonoOn : StrictMonoOn digamma (Set.Ioi 0) :=
  strictMonoOn_Ioi_of_deriv_pos (fun _ => hasDerivAt_digamma) (fun _ => trigamma_pos)
lemma trigamma_strictAntiOn : StrictAntiOn trigamma (Set.Ioi 0) :=
  strictAntiOn_Ioi_of_deriv_neg (fun _ => hasDerivAt_trigamma) (fun _ => tetragamma_neg)
noncomputable def logFact (x : ℝ) : ℝ := logGamma (x + 1)
noncomputable def logFactDeriv (x : ℝ) : ℝ := digamma (x + 1)
noncomputable def logFactDeriv2 (x : ℝ) : ℝ := trigamma (x + 1)
noncomputable def logFactDeriv3 (x : ℝ) : ℝ := tetragamma (x + 1)
lemma logFact_zero : logFact 0 = 0 := by simp [logFact, logGamma_one]
lemma logFact_nat (n : ℕ) : logFact (n : ℝ) = Real.log (n.factorial : ℝ) := logGamma_nat_succ n
lemma hasDerivAt_logFact {x : ℝ} (hx : -1 < x) : HasDerivAt logFact (logFactDeriv x) x := by
  have h := (hasDerivAt_logGamma (by linarith : 0 < x + 1)).comp x ((hasDerivAt_id' x).add_const 1)
  rwa [mul_one] at h
lemma hasDerivAt_logFactDeriv {x : ℝ} (hx : -1 < x) :
    HasDerivAt logFactDeriv (logFactDeriv2 x) x := by
  have h := (hasDerivAt_digamma (by linarith : 0 < x + 1)).comp x ((hasDerivAt_id' x).add_const 1)
  rwa [mul_one] at h
lemma hasDerivAt_logFactDeriv2 {x : ℝ} (hx : -1 < x) :
    HasDerivAt logFactDeriv2 (logFactDeriv3 x) x := by
  have h := (hasDerivAt_trigamma (by linarith : 0 < x + 1)).comp x ((hasDerivAt_id' x).add_const 1)
  rwa [mul_one] at h
lemma logFactDeriv_strictMonoOn : StrictMonoOn logFactDeriv (Set.Ioi (-1)) :=
  fun _ hx _ hy h => digamma_strictMonoOn
    (Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hx]))
    (Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hy])) (by linarith)
lemma logFactDeriv2_strictAntiOn : StrictAntiOn logFactDeriv2 (Set.Ioi (-1)) :=
  fun _ hx _ hy h => trigamma_strictAntiOn
    (Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hx]))
    (Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hy])) (by linarith)
lemma logFactDeriv2_pos {x : ℝ} (hx : -1 < x) : 0 < logFactDeriv2 x := trigamma_pos (by linarith)
lemma logFactDeriv3_neg {x : ℝ} (hx : -1 < x) : logFactDeriv3 x < 0 := tetragamma_neg (by linarith)
lemma logFact_bounds {x : ℝ} (hx : -1 < x) :
    (x + 1 / 2) * Real.log (x + 1) - x - 1 / 12 < logFact x ∧
    logFact x < (x + 1 / 2) * Real.log (x + 1) - x + 1 / (12 * (x + 1)) := by
  have hx1 : 0 < x + 1 := by linarith
  have hJ1 : binetJ 1 < 1 / 12 := by simpa using binetJ_lt zero_lt_one
  have hσx : stirlingMain (x + 1) = (x + 1 / 2) * Real.log (x + 1) - (x + 1) := by
    unfold stirlingMain; ring
  unfold logFact logGamma; rw [show stirlingMain 1 = -1 by simp [stirlingMain], hσx]
  exact ⟨by linarith [binetJ_pos hx1], by linarith [binetJ_pos zero_lt_one, binetJ_lt hx1]⟩
lemma logFact_div_bounds {x : ℝ} (hx : 1 ≤ x) :
    Real.log x - 2 < logFact x / x ∧
    logFact x / x < Real.log x - 1 / 2 + 13 / (12 * x) := by
  have hx0 : 0 < x := by linarith
  obtain ⟨hlo, hhi⟩ := logFact_bounds (by linarith : -1 < x)
  refine ⟨(lt_div_iff₀ hx0).mpr ?_, (div_lt_iff₀ hx0).mpr ?_⟩
  · nlinarith [Real.log_le_log hx0 (by linarith : x ≤ x + 1),
      Real.log_nonneg (by linarith : 1 ≤ x + 1)]
  · have hlog : Real.log (x + 1) ≤ Real.log x + 1 / x := by
      have : Real.log (x + 1) - Real.log x = Real.log (1 + 1 / x) := by
        rw [← Real.log_div (by linarith) hx0.ne']; congr 1; field_simp
      linarith [(log_one_add_inv_bounds hx0).2]
    have hmul := mul_le_mul_of_nonneg_left hlog hx0.le
    have hinv : 1 / (12 * (x + 1)) ≤ 1 / 12 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < x + 1),
      show x * (Real.log x + 1 / x) = x * Real.log x + 1 by field_simp,
      show (Real.log x - 1 / 2 + 13 / (12 * x)) * x = x * Real.log x - x / 2 + 13 / 12 by
        field_simp]
end SingmastersConjecture.Analytic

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

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Elementary Bounds and Zero-Free Region for the Riemann Zeta Function

This module establishes:
1. The Euler–Maclaurin continuation formula for `riemannZeta s` on `{s : ℂ | 0 < s.re} \ {1}`
   using the explicit integral terms
   `emTerm n s = ∫ x in (n : ℝ)..(n + 1 : ℝ), ((x - n : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))`.
2. Upper bounds on `‖riemannZeta s‖` and `‖deriv riemannZeta s‖` near the vertical line `Re s = 1`.
3. The classical 3–4–1 Mertens inequality for `riemannZeta` (via Mathlib's
   `DirichletCharacter.norm_LFunction_product_ge_one`) and the resulting elementary zero-free region
   and logarithmic-derivative bound for `riemannZeta₁ s = (s - 1) * riemannZeta s`:
   there exist `0 < c_zfr ≤ 1 / 4` and `0 < C_zfr` such that for all `s : ℂ` with
   `1 - c_zfr / (log (|s.im| + 3)) ^ 9 ≤ s.re ≤ 2`,
   `riemannZeta₁ s ≠ 0` and
   `‖deriv riemannZeta₁ s / riemannZeta₁ s‖ ≤ C_zfr * (log (|s.im| + 3)) ^ 9`.
-/

@[expose] public section

open Complex Filter Metric MeasureTheory Set Topology

namespace SingmastersConjecture.Prerequisites

/-! ## Section 1: Euler–Maclaurin Terms and Continuation Formula -/

/-- The `n`-th Euler–Maclaurin remainder integral on `[n, n + 1]`. -/
noncomputable def emTerm (n : ℕ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in (n : ℝ)..((n : ℝ) + 1), (((x - (n : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))

lemma emTerm_eq {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    emTerm n s =
      ((n : ℂ) ^ (1 - s) - ((n : ℂ) + 1) ^ (1 - s)) / (s - 1) -
      (n : ℂ) * ((n : ℂ) ^ (-s) - ((n : ℂ) + 1) ^ (-s)) / s := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnot0 : (0 : ℝ) ∉ uIcc (n : ℝ) ((n : ℝ) + 1) := by
    rw [uIcc_of_le (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)]
    intro h
    linarith [h.1]
  have hcongr : EqOn
      (fun x : ℝ => (((x - (n : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))))
      (fun x : ℝ => (x : ℂ) ^ (-s) - (n : ℂ) * (x : ℂ) ^ (-(s + 1)))
      (uIcc (n : ℝ) ((n : ℝ) + 1)) := by
    intro x hx
    rw [uIcc_of_le (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)] at hx
    have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le hn_pos hx.1
    have hx_ne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx_pos.ne'
    have hpow : (x : ℂ) * (x : ℂ) ^ (-(s + 1)) = (x : ℂ) ^ (-s) := by
      rw [show (x : ℂ) * (x : ℂ) ^ (-(s + 1)) = (x : ℂ) ^ (1 : ℂ) * (x : ℂ) ^ (-(s + 1)) by
        rw [cpow_one], ← cpow_add _ _ hx_ne]
      congr 1
      ring
    push_cast
    rw [sub_mul, hpow]
  rw [emTerm, intervalIntegral.integral_congr hcongr]
  have hint1 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s)) volume (n : ℝ) ((n : ℝ) + 1) :=
    intervalIntegral.intervalIntegrable_cpow (Or.inr hnot0)
  have hint2 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-(s + 1))) volume (n : ℝ)
      ((n : ℝ) + 1) :=
    intervalIntegral.intervalIntegrable_cpow (Or.inr hnot0)
  rw [intervalIntegral.integral_sub hint1 (hint2.const_mul _),
    intervalIntegral.integral_const_mul]
  have hne1 : (-s : ℂ) ≠ -1 := by
    intro h
    exact hs1 (neg_inj.mp h)
  have hne2 : (-(s + 1) : ℂ) ≠ -1 := by
    intro h
    apply hs0
    linear_combination -h
  rw [integral_cpow (Or.inr ⟨hne1, hnot0⟩), integral_cpow (Or.inr ⟨hne2, hnot0⟩)]
  have h1 : (-s : ℂ) + 1 = 1 - s := by ring
  have h2 : -(s + 1) + 1 = -s := by ring
  rw [h1, h2]
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h1s : (1 - s : ℂ) = -(s - 1) := by ring
  rw [h1s]
  push_cast
  field_simp [hs0, hs1']
  ring

lemma differentiableAt_emTerm {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ (emTerm n) s := by
  have hn0 : 0 < (n : ℂ).re := by simp only [natCast_re]; exact_mod_cast hn
  have hn1 : 0 < ((n : ℂ) + 1).re := by simp only [add_re, natCast_re, one_re]; positivity
  have hopen : IsOpen ({z : ℂ | z ≠ 0} ∩ {z : ℂ | z ≠ 1}) :=
    isOpen_ne.inter isOpen_ne
  have hmem : s ∈ {z : ℂ | z ≠ 0} ∩ {z : ℂ | z ≠ 1} := ⟨hs0, hs1⟩
  have hev : emTerm n =ᶠ[𝓝 s] fun z : ℂ =>
      ((n : ℂ) ^ (1 - z) - ((n : ℂ) + 1) ^ (1 - z)) / (z - 1) -
      (n : ℂ) * ((n : ℂ) ^ (-z) - ((n : ℂ) + 1) ^ (-z)) / z := by
    filter_upwards [hopen.mem_nhds hmem] with z hz
    exact emTerm_eq hn hz.1 hz.2
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have hd1 : DifferentiableAt ℂ (fun z : ℂ => (n : ℂ) ^ (1 - z)) s :=
    (differentiableAt_const _).cpow (differentiableAt_const _ |>.sub differentiableAt_id)
      (Or.inl hn0)
  have hd2 : DifferentiableAt ℂ (fun z : ℂ => ((n : ℂ) + 1) ^ (1 - z)) s :=
    (differentiableAt_const _).cpow (differentiableAt_const _ |>.sub differentiableAt_id)
      (Or.inl hn1)
  have hd3 : DifferentiableAt ℂ (fun z : ℂ => (n : ℂ) ^ (-z)) s :=
    (differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl hn0)
  have hd4 : DifferentiableAt ℂ (fun z : ℂ => ((n : ℂ) + 1) ^ (-z)) s :=
    (differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl hn1)
  exact ((hd1.sub hd2).div (differentiableAt_id.sub (differentiableAt_const _))
    (sub_ne_zero.mpr hs1)).sub
    (((differentiableAt_const _).mul (hd3.sub hd4)).div differentiableAt_id hs0)

lemma norm_emTerm_le_telescope {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 0 < s.re) :
    ‖emTerm n s‖ ≤ ((n : ℝ) ^ (-s.re) - ((n : ℝ) + 1) ^ (-s.re)) / s.re := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hle : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hnot0 : (0 : ℝ) ∉ uIcc (n : ℝ) ((n : ℝ) + 1) := by
    rw [uIcc_of_le hle]
    intro h
    linarith [h.1]
  have hint_rhs : IntervalIntegrable (fun x : ℝ => x ^ (-(s.re + 1))) volume (n : ℝ)
      ((n : ℝ) + 1) :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr hnot0)
  have hnorm : ‖emTerm n s‖ ≤ ∫ x : ℝ in (n : ℝ)..((n : ℝ) + 1), x ^ (-(s.re + 1)) := by
    rw [emTerm]
    refine (intervalIntegral.norm_integral_le_of_norm_le hle ?_ hint_rhs)
    filter_upwards with x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1.le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hx.1.le),
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    have hre : (-(s + 1)).re = -(s.re + 1) := by simp
    rw [hre]
    have hxm : x - (n : ℝ) ≤ 1 := by linarith [hx.2]
    nlinarith [Real.rpow_pos_of_pos hx_pos (-(s.re + 1))]
  refine hnorm.trans_eq ?_
  have hne : -(s.re + 1) ≠ -1 := by linarith
  rw [integral_rpow (Or.inr ⟨hne, hnot0⟩)]
  have h1 : -(s.re + 1) + 1 = -s.re := by ring
  rw [h1]
  field_simp [hs.ne']
  ring

lemma norm_emTerm_le_rpow {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 0 < s.re) :
    ‖emTerm n s‖ ≤ (n : ℝ) ^ (-(s.re + 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hle : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hnorm : ‖emTerm n s‖ ≤ ∫ _x : ℝ in (n : ℝ)..((n : ℝ) + 1), (n : ℝ) ^ (-(s.re + 1)) := by
    rw [emTerm]
    refine intervalIntegral.norm_integral_le_of_norm_le hle ?_ intervalIntegrable_const
    filter_upwards with x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1.le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hx.1.le),
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    have hre : (-(s + 1)).re = -(s.re + 1) := by simp
    rw [hre]
    have hxm : x - (n : ℝ) ≤ 1 := by linarith [hx.2]
    have hrpow : x ^ (-(s.re + 1)) ≤ (n : ℝ) ^ (-(s.re + 1)) :=
      Real.rpow_le_rpow_of_nonpos hn_pos hx.1.le (by linarith)
    nlinarith [Real.rpow_pos_of_pos hx_pos (-(s.re + 1))]
  simpa using hnorm

lemma summable_emTerm {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun k : ℕ => emTerm (N + k) s) := by
  have hsum : Summable (fun k : ℕ => ((N + k : ℕ) : ℝ) ^ (-(s.re + 1))) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-(s.re + 1))) := by
      have hp : 1 < s.re + 1 := by linarith
      simpa [Real.rpow_neg (Nat.cast_nonneg _), one_div] using
        Real.summable_one_div_nat_rpow.mpr hp
    exact (summable_nat_add_iff N).mpr h1 |>.congr fun k => by simp [add_comm]
  exact Summable.of_norm_bounded hsum fun k =>
    norm_emTerm_le_rpow (by omega) hs

lemma norm_tsum_emTerm_le {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    ‖∑' k : ℕ, emTerm (N + k) s‖ ≤ (N : ℝ) ^ (-s.re) / s.re := by
  have hsum := summable_emTerm hN hs
  have htel : HasSum (fun k : ℕ => (((N + k : ℕ) : ℝ) ^ (-s.re) -
      (((N + k : ℕ) : ℝ) + 1) ^ (-s.re)) / s.re) ((N : ℝ) ^ (-s.re) / s.re) := by
    have hnn : ∀ k : ℕ, 0 ≤ (((N + k : ℕ) : ℝ) ^ (-s.re) -
        (((N + k : ℕ) : ℝ) + 1) ^ (-s.re)) / s.re := fun k => by
      refine div_nonneg (sub_nonneg.mpr ?_) hs.le
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
    have hpart : ∀ K : ℕ, (∑ k ∈ Finset.range K, (((N + k : ℕ) : ℝ) ^ (-s.re) -
        (((N + k : ℕ) : ℝ) + 1) ^ (-s.re)) / s.re) =
        ((N : ℝ) ^ (-s.re) - ((N + K : ℕ) : ℝ) ^ (-s.re)) / s.re := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    simp_rw [hpart]
    have hlim : Tendsto (fun K : ℕ => ((N + K : ℕ) : ℝ) ^ (-s.re)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ (-s.re)) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop hs
      have h2 : Tendsto (fun K : ℕ => ((N + K : ℕ) : ℝ)) atTop atTop := by
        simpa [Nat.cast_add] using
          tendsto_atTop_add_const_left atTop (N : ℝ) tendsto_natCast_atTop_atTop
      exact h1.comp h2
    simpa using (tendsto_const_nhds.sub hlim).div_const s.re
  calc ‖∑' k : ℕ, emTerm (N + k) s‖
      ≤ ∑' k : ℕ, ‖emTerm (N + k) s‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' k : ℕ, (((N + k : ℕ) : ℝ) ^ (-s.re) - (((N + k : ℕ) : ℝ) + 1) ^ (-s.re)) / s.re :=
        hsum.norm.tsum_le_tsum (fun k => norm_emTerm_le_telescope (by omega) hs) htel.summable
    _ = (N : ℝ) ^ (-s.re) / s.re := htel.tsum_eq

lemma emSum_telescope {N : ℕ} (hN : 1 ≤ N) (K : ℕ) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    ∑ k ∈ Finset.range K, ((N + k : ℕ) : ℂ) ^ (-s) =
      ((N : ℂ) ^ (1 - s) - ((N + K : ℕ) : ℂ) ^ (1 - s)) / (s - 1) +
      (N : ℂ) ^ (-s) - ((N + K : ℕ) : ℂ) ^ (-s) -
      s * ∑ k ∈ Finset.range K, emTerm (N + k) s := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, mul_add]
    have hterm := emTerm_eq (n := N + K) (by omega) hs0 hs1
    rw [hterm]
    set m : ℕ := N + K
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
    have hmpow : (m : ℂ) ^ (1 - s) = (m : ℂ) * (m : ℂ) ^ (-s) := by
      rw [show (m : ℂ) * (m : ℂ) ^ (-s) = (m : ℂ) ^ (1 : ℂ) * (m : ℂ) ^ (-s) by rw [cpow_one],
        ← cpow_add _ _ hm0, sub_eq_add_neg]
    have hm1pow : ((m : ℂ) + 1) ^ (1 - s) = ((m : ℂ) + 1) * ((m : ℂ) + 1) ^ (-s) := by
      rw [show ((m : ℂ) + 1) * ((m : ℂ) + 1) ^ (-s) =
        ((m : ℂ) + 1) ^ (1 : ℂ) * ((m : ℂ) + 1) ^ (-s) by rw [cpow_one],
        ← cpow_add _ _ hm1, sub_eq_add_neg]
    have hcast : ((N + (K + 1) : ℕ) : ℂ) = (m : ℂ) + 1 := by
      simp [m, add_assoc]
    rw [hcast]
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    rw [hmpow, hm1pow]
    field_simp [hs0, hs1']
    ring

lemma riemannZeta_eulerMaclaurin_of_one_lt_re {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s =
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
      s * ∑' k : ℕ, emTerm (N + k) s := by
  have hs0 : s ≠ 0 := fun h => by
    rw [h, zero_re] at hs
    linarith
  have hs1 : s ≠ 1 := fun h => by
    rw [h, one_re] at hs
    exact lt_irrefl 1 hs
  have hsum_all : Summable (fun n : ℕ => (n : ℂ) ^ (-s)) := by
    simpa [cpow_neg, one_div] using (Complex.summable_one_div_nat_cpow (p := s)).mpr hs
  have hzeta : riemannZeta s = ∑' n : ℕ, (n : ℂ) ^ (-s) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs]
    refine tsum_congr fun n => ?_
    rw [one_div, cpow_neg]
  have hsplit : ∑' n : ℕ, (n : ℂ) ^ (-s) =
      (∑ n ∈ Finset.range N, (n : ℂ) ^ (-s)) + ∑' k : ℕ, ((N + k : ℕ) : ℂ) ^ (-s) := by
    simpa [add_comm] using (hsum_all.sum_add_tsum_nat_add N).symm
  have hrange : ∑ n ∈ Finset.range N, (n : ℂ) ^ (-s) =
      ∑ n ∈ Finset.Icc 1 (N - 1), (n : ℂ) ^ (-s) := by
    have h0 : (0 : ℂ) ^ (-s) = 0 := zero_cpow (neg_ne_zero.mpr hs0)
    have hsub : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
      ext n
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsub, Finset.sum_insert (by simp)]
    simp [h0]
  have htail_lim : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, ((N + k : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 (∑' k : ℕ, ((N + k : ℕ) : ℂ) ^ (-s))) := by
    have hsum_shift : Summable (fun k : ℕ => ((N + k : ℕ) : ℂ) ^ (-s)) :=
      ((summable_nat_add_iff N).mpr hsum_all).congr fun k => by simp [add_comm]
    exact hsum_shift.hasSum.tendsto_sum_nat
  have hM1 : Tendsto (fun K : ℕ => ((N + K : ℕ) : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hre : 0 < s.re - 1 := by linarith
    have h1 : Tendsto (fun x : ℝ => x ^ (-(s.re - 1))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hre
    have h2 : Tendsto (fun K : ℕ => ((N + K : ℕ) : ℝ)) atTop atTop := by
      simpa [Nat.cast_add] using
        tendsto_atTop_add_const_left atTop (N : ℝ) tendsto_natCast_atTop_atTop
    refine (h1.comp h2).congr fun K => ?_
    have hpos : (0 : ℝ) < ((N + K : ℕ) : ℝ) := by exact_mod_cast (show 0 < N + K by omega)
    rw [Function.comp_apply, ← ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    congr 1
    simp
  have hM2 : Tendsto (fun K : ℕ => ((N + K : ℕ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hre : 0 < s.re := by linarith
    have h1 : Tendsto (fun x : ℝ => x ^ (-s.re)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hre
    have h2 : Tendsto (fun K : ℕ => ((N + K : ℕ) : ℝ)) atTop atTop := by
      simpa [Nat.cast_add] using
        tendsto_atTop_add_const_left atTop (N : ℝ) tendsto_natCast_atTop_atTop
    refine (h1.comp h2).congr fun K => ?_
    have hpos : (0 : ℝ) < ((N + K : ℕ) : ℝ) := by exact_mod_cast (show 0 < N + K by omega)
    rw [Function.comp_apply, ← ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp
  have hem_lim : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, emTerm (N + k) s)
      atTop (𝓝 (∑' k : ℕ, emTerm (N + k) s)) :=
    (summable_emTerm hN (by linarith)).hasSum.tendsto_sum_nat
  have hrhs_lim : Tendsto (fun K : ℕ =>
      ((N : ℂ) ^ (1 - s) - ((N + K : ℕ) : ℂ) ^ (1 - s)) / (s - 1) +
      (N : ℂ) ^ (-s) - ((N + K : ℕ) : ℂ) ^ (-s) -
      s * ∑ k ∈ Finset.range K, emTerm (N + k) s) atTop
      (𝓝 (((N : ℂ) ^ (1 - s) - 0) / (s - 1) + (N : ℂ) ^ (-s) - 0 -
        s * ∑' k : ℕ, emTerm (N + k) s)) :=
    ((((tendsto_const_nhds.sub hM1).div_const (s - 1)).add tendsto_const_nhds).sub hM2).sub
      (tendsto_const_nhds.mul hem_lim)
  have htail_eq : ∑' k : ℕ, ((N + k : ℕ) : ℂ) ^ (-s) =
      (N : ℂ) ^ (1 - s) / (s - 1) + (N : ℂ) ^ (-s) - s * ∑' k : ℕ, emTerm (N + k) s := by
    have heq := tendsto_nhds_unique htail_lim
      (hrhs_lim.congr fun K => (emSum_telescope hN K hs0 hs1).symm)
    simpa using heq
  have hIcc : ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) =
      (∑ n ∈ Finset.Icc 1 (N - 1), (n : ℂ) ^ (-s)) + (N : ℂ) ^ (-s) := by
    have hsub : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsub, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
  rw [hzeta, hsplit, hrange, htail_eq, hIcc]
  ring

private lemma isPreconnected_re_gt_sdiff_one {δ : ℝ} (hδ : δ < 1) :
    IsPreconnected ({s : ℂ | δ < s.re} \ {1}) := by
  have hbase : (2 : ℂ) ∈ {s : ℂ | δ < s.re} \ {1} := by
    refine ⟨?_, by norm_num⟩
    simp only [Set.mem_ofPred_eq, re_ofNat]
    linarith
  have hre_seg : ∀ (t : ℝ) (a b : ℂ),
      ((1 - t) • a + t • b).re = (1 - t) * a.re + t * b.re := fun t a b => by
    simp [Complex.real_smul]
  have him_seg : ∀ (t : ℝ) (a b : ℂ),
      ((1 - t) • a + t • b).im = (1 - t) * a.im + t * b.im := fun t a b => by
    simp [Complex.real_smul]
  have hseg : ∀ a b : ℂ, (∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) • a + t • b ∈ {s : ℂ | δ < s.re} \ {1}) →
      JoinedIn ({s : ℂ | δ < s.re} \ {1}) a b := by
    intro a b hab
    refine ⟨⟨⟨fun t => (1 - (t : ℝ)) • a + (t : ℝ) • b, by fun_prop⟩,
      by simp, by simp⟩, fun t => hab t t.2⟩
  have hpc : IsPathConnected ({s : ℂ | δ < s.re} \ {1}) := by
    refine ⟨2, hbase, fun z hz => ?_⟩
    rcases eq_or_ne z.im 0 with him | him
    · have hre_ne : z.re ≠ 1 := fun hre => hz.2 (Complex.ext hre him)
      have h1 : JoinedIn ({s : ℂ | δ < s.re} \ {1}) 2 (2 + I) := by
        refine hseg 2 (2 + I) fun t _ => ⟨?_, ?_⟩
        · simp only [Set.mem_ofPred_eq, hre_seg, add_re, re_ofNat, I_re]; linarith
        · intro h
          have := congr_arg Complex.re h
          rw [hre_seg] at this
          simp only [add_re, re_ofNat, I_re, one_re] at this
          linarith
      have h2 : JoinedIn ({s : ℂ | δ < s.re} \ {1}) (2 + I) (z + I) := by
        refine hseg (2 + I) (z + I) fun t ht => ⟨?_, ?_⟩
        · simp only [Set.mem_ofPred_eq, hre_seg, add_re, re_ofNat, I_re]
          have hzr : δ < z.re := hz.1
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · linarith
          · nlinarith [ht.2, hδ, hzr]
        · intro h
          have := congr_arg Complex.im h
          rw [him_seg] at this
          simp only [add_im, im_ofNat, I_im, one_im, him] at this
          linarith
      have h3 : JoinedIn ({s : ℂ | δ < s.re} \ {1}) (z + I) z := by
        refine hseg (z + I) z fun t _ => ⟨?_, ?_⟩
        · simp only [Set.mem_ofPred_eq, hre_seg, add_re, I_re]
          have hzr : δ < z.re := hz.1
          linarith
        · intro h
          have := congr_arg Complex.re h
          rw [hre_seg] at this
          simp only [add_re, I_re, one_re] at this
          apply hre_ne
          linarith
      exact (h1.trans h2).trans h3
    · have h1 : JoinedIn ({s : ℂ | δ < s.re} \ {1}) 2 (2 + (z.im : ℂ) * I) := by
        refine hseg 2 (2 + (z.im : ℂ) * I) fun t _ => ⟨?_, ?_⟩
        · simp only [Set.mem_ofPred_eq, hre_seg, add_re, re_ofNat, mul_re, ofReal_re, I_re,
            ofReal_im, I_im]
          linarith
        · intro h
          have := congr_arg Complex.re h
          rw [hre_seg] at this
          simp only [add_re, re_ofNat, mul_re, ofReal_re, I_re, ofReal_im, I_im, one_re] at this
          linarith
      have h2 : JoinedIn ({s : ℂ | δ < s.re} \ {1}) (2 + (z.im : ℂ) * I) z := by
        refine hseg (2 + (z.im : ℂ) * I) z fun t ht => ⟨?_, ?_⟩
        · simp only [Set.mem_ofPred_eq, hre_seg, add_re, re_ofNat, mul_re, ofReal_re, I_re,
            ofReal_im, I_im]
          have hzr : δ < z.re := hz.1
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · linarith
          · nlinarith [ht.2, hδ, hzr]
        · intro h
          have := congr_arg Complex.im h
          rw [him_seg] at this
          simp only [add_im, im_ofNat, mul_im, ofReal_re, I_im, ofReal_im, I_re, one_im] at this
          apply him
          linarith
      exact h1.trans h2
  exact hpc.isConnected.isPreconnected

/-- The Euler–Maclaurin continuation formula for `riemannZeta s` valid on the entire
right half-plane `{s : ℂ | 0 < s.re}` away from `s = 1`. -/
theorem riemannZeta_eulerMaclaurin {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
      s * ∑' k : ℕ, emTerm (N + k) s := by
  let δ : ℝ := min (s.re / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hs) (by norm_num)
  have hδ_lt1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hs_gt : δ < s.re := (min_le_left _ _).trans_lt (by linarith)
  let U : Set ℂ := {z : ℂ | δ < z.re} \ {1}
  have hU_open : IsOpen U := (isOpen_lt continuous_const continuous_re).sdiff isClosed_singleton
  have hU_preconn : IsPreconnected U := isPreconnected_re_gt_sdiff_one hδ_lt1
  have htsum_diff : DifferentiableOn ℂ (fun z : ℂ => ∑' k : ℕ, emTerm (N + k) z) U := by
    have hu : Summable (fun k : ℕ => ((N + k : ℕ) : ℝ) ^ (-(δ + 1))) := by
      have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-(δ + 1))) := by
        simpa [Real.rpow_neg (Nat.cast_nonneg _), one_div] using
          Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < δ + 1)
      exact (summable_nat_add_iff N).mpr h1 |>.congr fun k => by simp [add_comm]
    refine differentiableOn_tsum_of_summable_norm hu (fun k => ?_) hU_open (fun k z hz => ?_)
    · intro z hz
      have hz_pos : 0 < z.re := hδ_pos.trans hz.1
      have hz0 : z ≠ 0 := fun h => by simp [h] at hz_pos
      exact (differentiableAt_emTerm (by omega) hz0 hz.2).differentiableWithinAt
    · have hzr : δ < z.re := hz.1
      have hz_pos : 0 < z.re := hδ_pos.trans hzr
      have h1 := norm_emTerm_le_rpow (n := N + k) (by omega) hz_pos
      refine h1.trans ?_
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N + k by omega))
        (by linarith)
  let rhs : ℂ → ℂ := fun z =>
    (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)) + (N : ℂ) ^ (1 - z) / (z - 1) -
    z * ∑' k : ℕ, emTerm (N + k) z
  have hrhs_diff : DifferentiableOn ℂ rhs U := by
    refine ((DifferentiableOn.fun_sum fun n hn => ?_).add ?_).sub
      (differentiableOn_id.mul htsum_diff)
    · intro z _
      have hn0 : 0 < (n : ℂ).re := by
        simp only [natCast_re]
        exact_mod_cast (Finset.mem_Icc.mp hn).1
      exact ((differentiableAt_const _).cpow differentiableAt_id.neg
        (Or.inl hn0)).differentiableWithinAt
    · intro z hz
      have hN0 : 0 < (N : ℂ).re := by simp only [natCast_re]; exact_mod_cast hN
      have hnum : DifferentiableAt ℂ (fun w : ℂ => (N : ℂ) ^ (1 - w)) z :=
        (differentiableAt_const _).cpow (differentiableAt_const _ |>.sub differentiableAt_id)
          (Or.inl hN0)
      exact (hnum.div (differentiableAt_id.sub (differentiableAt_const _))
        (sub_ne_zero.mpr hz.2)).differentiableWithinAt
  have hzeta_an : AnalyticOnNhd ℂ riemannZeta U :=
    analyticOn_riemannZeta.mono fun z hz => hz.2
  have hrhs_an : AnalyticOnNhd ℂ rhs U := hrhs_diff.analyticOnNhd hU_open
  have h2U : (2 : ℂ) ∈ U := ⟨by simp only [Set.mem_ofPred_eq, re_ofNat]; linarith, by norm_num⟩
  have hev : riemannZeta =ᶠ[𝓝 (2 : ℂ)] rhs := by
    have hopen2 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen2.mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact riemannZeta_eulerMaclaurin_of_one_lt_re hN hz
  exact hzeta_an.eqOn_of_preconnected_of_eventuallyEq hrhs_an hU_preconn h2U hev ⟨hs_gt, hs1⟩

/-! ## Section 2: Elementary Upper Bounds on `ζ` and `ζ'` -/

lemma norm_riemannZeta_one_add_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ‖riemannZeta (1 + (x : ℂ))‖ ≤ 3 / x := by
  have hs_re : (1 + (x : ℂ)).re = 1 + x := by simp
  have hs_pos : 0 < (1 + (x : ℂ)).re := by linarith
  have hs1 : (1 + (x : ℂ)) ≠ 1 := by
    intro h
    have := congr_arg Complex.re h
    simp at this
    linarith
  rw [riemannZeta_eulerMaclaurin (N := 1) le_rfl hs_pos hs1]
  have hsum : (∑ n ∈ Finset.Icc (1 : ℕ) 1, (n : ℂ) ^ (-(1 + (x : ℂ)))) = 1 := by simp
  rw [hsum]
  have h1pow : ((1 : ℕ) : ℂ) ^ (1 - (1 + (x : ℂ))) = 1 := by simp
  rw [h1pow]
  have hsub : (1 + (x : ℂ)) - 1 = (x : ℂ) := by ring
  rw [hsub]
  have hem : ‖∑' k : ℕ, emTerm (1 + k) (1 + (x : ℂ))‖ ≤ 1 / (1 + x) := by
    have h := norm_tsum_emTerm_le (N := 1) le_rfl hs_pos
    simpa [hs_re] using h
  have hnorm_s : ‖(1 + (x : ℂ))‖ = 1 + x := by
    rw [show (1 + (x : ℂ)) = ((1 + x : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have hnorm_div : ‖(1 : ℂ) / (x : ℂ)‖ = 1 / x := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hx0.le]
  calc ‖(1 : ℂ) + 1 / (x : ℂ) - (1 + (x : ℂ)) * ∑' k : ℕ, emTerm (1 + k) (1 + (x : ℂ))‖
      ≤ ‖(1 : ℂ)‖ + ‖(1 : ℂ) / (x : ℂ)‖ +
        ‖(1 + (x : ℂ)) * ∑' k : ℕ, emTerm (1 + k) (1 + (x : ℂ))‖ := by
        calc ‖(1 : ℂ) + 1 / (x : ℂ) - (1 + (x : ℂ)) * _‖
            ≤ ‖(1 : ℂ) + 1 / (x : ℂ)‖ + ‖(1 + (x : ℂ)) * _‖ := norm_sub_le _ _
          _ ≤ ‖(1 : ℂ)‖ + ‖(1 : ℂ) / (x : ℂ)‖ + ‖(1 + (x : ℂ)) * _‖ := by
              gcongr; exact norm_add_le _ _
    _ ≤ 1 + 1 / x + (1 + x) * (1 / (1 + x)) := by
        rw [norm_one, hnorm_div, norm_mul, hnorm_s]
        gcongr
    _ = 2 + 1 / x := by
        rw [mul_one_div_cancel (by linarith : (1 + x : ℝ) ≠ 0)]
        ring
    _ ≤ 3 / x := by
        rw [le_div_iff₀ hx0]
        have : (2 + 1 / x) * x = 2 * x + 1 := by field_simp [hx0.ne']
        linarith

private lemma harmonic_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, ((n : ℝ)⁻¹) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hNpos
    · simp
    · have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have ih' := ih hNpos
      have hstep : ((N + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((N + 1 : ℕ) : ℝ) - Real.log (N : ℝ) := by
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
        have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hN1_pos.ne' hN_pos.ne']
        have h1 : 1 - (N : ℝ) / ((N + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast; field_simp [hN1_pos.ne']; ring
        have h2 : 1 - (((N + 1 : ℕ) : ℝ) / (N : ℝ))⁻¹ ≤
            Real.log (((N + 1 : ℕ) : ℝ) / (N : ℝ)) :=
          Real.one_sub_inv_le_log_of_pos (div_pos hN1_pos hN_pos)
        rw [inv_div, h1] at h2
        exact h2
      linarith

private lemma one_le_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  have he : Real.exp 1 ≤ x := (Real.exp_one_lt_d9.trans (by norm_num)).le.trans hx
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) he

private lemma rpow_one_sub_le_three {a σ L : ℝ} (ha1 : 1 ≤ a) (haL : Real.log a ≤ L)
    (hL : 0 < L) (hσ : 1 - 1 / L ≤ σ) : a ^ (1 - σ) ≤ 3 := by
  by_cases h1 : 1 ≤ σ
  · have hle : a ^ (1 - σ) ≤ 1 := calc
      a ^ (1 - σ) ≤ a ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)
      _ = 1 := Real.rpow_zero a
    linarith
  · push Not at h1
    have ha_pos : 0 < a := by linarith
    have hlog_nn : 0 ≤ Real.log a := Real.log_nonneg ha1
    have h1σ_pos : 0 < 1 - σ := by linarith
    have h1σ_le : 1 - σ ≤ 1 / L := by linarith
    have hexp : (1 - σ) * Real.log a ≤ 1 := by
      calc (1 - σ) * Real.log a ≤ (1 / L) * L :=
            mul_le_mul h1σ_le haL hlog_nn (by positivity)
        _ = 1 := one_div_mul_cancel hL.ne'
    rw [Real.rpow_def_of_pos ha_pos, mul_comm]
    exact (Real.exp_le_exp.mpr hexp).trans (Real.exp_one_lt_d9.le.trans (by norm_num))

/-- Elementary bound on `‖riemannZeta s‖` near the line `Re s = 1` for `|s.im| ≥ 1`. -/
theorem norm_riemannZeta_le {s : ℂ} (ht : 1 ≤ |s.im|) (hre_lo : 1 / 2 ≤ s.re)
    (hre_log : 1 - 1 / Real.log (|s.im| + 2) ≤ s.re) (hre_hi : s.re ≤ 3) :
    ‖riemannZeta s‖ ≤ 33 * Real.log (|s.im| + 2) := by
  have hL_ge1 : 1 ≤ Real.log (|s.im| + 2) := one_le_log_of_three_le (by linarith)
  have hL_pos : 0 < Real.log (|s.im| + 2) := by linarith
  have hs1 : s ≠ 1 := by
    intro h
    rw [h, one_im, abs_zero] at ht
    linarith
  set N : ℕ := ⌈|s.im|⌉₊ + 1
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have hN_gt : |s.im| < (N : ℝ) := by
    have hceil : |s.im| ≤ (⌈|s.im|⌉₊ : ℝ) := Nat.le_ceil |s.im|
    push_cast [N]
    linarith
  have hN_le : (N : ℝ) ≤ |s.im| + 2 := by
    have hceil : (⌈|s.im|⌉₊ : ℝ) < |s.im| + 1 := Nat.ceil_lt_add_one (abs_nonneg _)
    push_cast [N]
    linarith
  have hlogN : Real.log (N : ℝ) ≤ Real.log (|s.im| + 2) :=
    Real.log_le_log (by positivity) hN_le
  rw [riemannZeta_eulerMaclaurin hN1 (by linarith) hs1]
  have hterm1 : ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ ≤ 6 * Real.log (|s.im| + 2) := by
    calc ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖(n : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, 3 * ((n : ℝ)⁻¹) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          rw [← ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, neg_re]
          have hdecomp : (n : ℝ) ^ (-s.re) = (n : ℝ) ^ (1 - s.re) * (n : ℝ)⁻¹ := by
            rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
            congr 1; ring
          rw [hdecomp]
          have hlogn : Real.log (n : ℝ) ≤ Real.log (|s.im| + 2) :=
            (Real.log_le_log hn_pos (by exact_mod_cast hnN)).trans hlogN
          have hpow3 := rpow_one_sub_le_three (by exact_mod_cast hn1) hlogn hL_pos hre_log
          exact mul_le_mul_of_nonneg_right hpow3 (by positivity)
      _ = 3 * ∑ n ∈ Finset.Icc 1 N, ((n : ℝ)⁻¹) := by rw [← Finset.mul_sum]
      _ ≤ 3 * (1 + Real.log (N : ℝ)) := by
          gcongr; exact harmonic_le_one_add_log N hN1
      _ ≤ 3 * (Real.log (|s.im| + 2) + Real.log (|s.im| + 2)) := by linarith
      _ = 6 * Real.log (|s.im| + 2) := by ring
  have hN_pow3 : (N : ℝ) ^ (1 - s.re) ≤ 3 :=
    rpow_one_sub_le_three (by exact_mod_cast hN1) hlogN hL_pos hre_log
  have hterm2 : ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 3 * Real.log (|s.im| + 2) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [norm_div, ← ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos]
    have hre1 : (1 - s).re = 1 - s.re := by simp
    rw [hre1]
    have hden : 1 ≤ ‖s - 1‖ := by
      calc (1 : ℝ) ≤ |s.im| := ht
        _ = |(s - 1).im| := by simp
        _ ≤ ‖s - 1‖ := abs_im_le_norm (s - 1)
    calc (N : ℝ) ^ (1 - s.re) / ‖s - 1‖
        ≤ (N : ℝ) ^ (1 - s.re) / 1 := by gcongr
      _ = (N : ℝ) ^ (1 - s.re) := div_one _
      _ ≤ 3 := hN_pow3
      _ ≤ 3 * Real.log (|s.im| + 2) := by nlinarith
  have hterm3 : ‖s * ∑' k : ℕ, emTerm (N + k) s‖ ≤ 24 * Real.log (|s.im| + 2) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hnorm_s : ‖s‖ ≤ 4 * (N : ℝ) := by
      calc ‖s‖ ≤ |s.re| + |s.im| := norm_le_abs_re_add_abs_im s
        _ ≤ 3 + |s.im| := by
            rw [abs_of_nonneg (by linarith : 0 ≤ s.re)]; linarith
        _ ≤ 4 * |s.im| := by linarith
        _ ≤ 4 * (N : ℝ) := by linarith
    have hem := norm_tsum_emTerm_le hN1 (by linarith : 0 < s.re)
    have hprod : (N : ℝ) * (N : ℝ) ^ (-s.re) = (N : ℝ) ^ (1 - s.re) := by
      rw [show (N : ℝ) * (N : ℝ) ^ (-s.re) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-s.re) by
        rw [Real.rpow_one], ← Real.rpow_add hN_pos, sub_eq_add_neg]
    calc ‖s * ∑' k : ℕ, emTerm (N + k) s‖
        = ‖s‖ * ‖∑' k : ℕ, emTerm (N + k) s‖ := norm_mul _ _
      _ ≤ (4 * (N : ℝ)) * ((N : ℝ) ^ (-s.re) / s.re) :=
          mul_le_mul hnorm_s hem (norm_nonneg _) (by positivity)
      _ = 4 * ((N : ℝ) ^ (1 - s.re)) / s.re := by rw [← mul_div_assoc, mul_assoc, hprod]
      _ ≤ 4 * 3 / (1 / 2) := by
          refine div_le_div₀ (by positivity) (by linarith) (by positivity) hre_lo
      _ = 24 := by norm_num
      _ ≤ 24 * Real.log (|s.im| + 2) := by nlinarith
  calc ‖(∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
        s * ∑' k : ℕ, emTerm (N + k) s‖
      ≤ ‖(∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1)‖ +
        ‖s * ∑' k : ℕ, emTerm (N + k) s‖ := norm_sub_le _ _
    _ ≤ ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ + ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ +
        ‖s * ∑' k : ℕ, emTerm (N + k) s‖ := by gcongr; exact norm_add_le _ _
    _ ≤ 6 * Real.log (|s.im| + 2) + 3 * Real.log (|s.im| + 2) + 24 * Real.log (|s.im| + 2) := by
        linarith
    _ = 33 * Real.log (|s.im| + 2) := by ring

/-- Cauchy derivative bound for `deriv riemannZeta s` near `Re s = 1` with `|s.im| ≥ 2`. -/
theorem norm_deriv_riemannZeta_le {s : ℂ} (ht : 2 ≤ |s.im|)
    (hre_log : 1 - 1 / (4 * Real.log (|s.im| + 2)) ≤ s.re) (hre_hi : s.re ≤ 2) :
    ‖deriv riemannZeta s‖ ≤ 264 * (Real.log (|s.im| + 2)) ^ 2 := by
  set L : ℝ := Real.log (|s.im| + 2)
  have hL_ge1 : 1 ≤ L := one_le_log_of_three_le (by linarith)
  have hL_pos : 0 < L := by linarith
  set r : ℝ := 1 / (4 * L)
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 1 / 4 := by
    rw [show r = 1 / (4 * L) from rfl]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hz_im : ∀ z ∈ closedBall s r, 1 ≤ |z.im| := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hdiff : |z.im - s.im| ≤ r := by
      simpa using (abs_im_le_norm (z - s)).trans hz
    have htri : |s.im| - |z.im| ≤ |z.im - s.im| := by
      have := abs_sub_abs_le_abs_sub s.im z.im
      rw [abs_sub_comm] at this
      exact this
    linarith
  have hdiff : DiffContOnCl ℂ riemannZeta (ball s r) := by
    have hsub : DifferentiableOn ℂ riemannZeta (closedBall s r) := by
      intro z hz
      have hzim := hz_im z hz
      have hz1 : z ≠ 1 := by
        intro h; rw [h, one_im, abs_zero] at hzim; linarith
      exact (differentiableAt_riemannZeta hz1).differentiableWithinAt
    exact (hsub.mono closure_ball_subset_closedBall).diffContOnCl
  have hbound : ∀ z ∈ sphere s r, ‖riemannZeta z‖ ≤ 66 * L := by
    intro z hz
    have hzcl : z ∈ closedBall s r := sphere_subset_closedBall hz
    have hzim := hz_im z hzcl
    rw [mem_closedBall, dist_eq_norm] at hzcl
    have hre_diff : |z.re - s.re| ≤ r := by
      simpa using (abs_re_le_norm (z - s)).trans hzcl
    have him_diff : |z.im - s.im| ≤ r := by
      simpa using (abs_im_le_norm (z - s)).trans hzcl
    have hz_im_hi : |z.im| + 2 ≤ (|s.im| + 2) ^ 2 := by
      have h1 : |z.im| ≤ |s.im| + r := by
        linarith [(abs_sub_abs_le_abs_sub z.im s.im).trans him_diff]
      nlinarith
    have hlog_z : Real.log (|z.im| + 2) ≤ 2 * L := by
      calc Real.log (|z.im| + 2)
          ≤ Real.log ((|s.im| + 2) ^ 2) := Real.log_le_log (by positivity) hz_im_hi
        _ = 2 * L := by rw [Real.log_pow]; simp [L]
    have hlog_z_pos : 0 < Real.log (|z.im| + 2) := by
      linarith [one_le_log_of_three_le (by linarith : 3 ≤ |z.im| + 2)]
    have hre_z_lo : 1 - 1 / (2 * L) ≤ z.re := by
      have h1 : s.re - r ≤ z.re := by linarith [(abs_le.mp hre_diff).1]
      have h2 : 1 - 1 / (4 * L) - 1 / (4 * L) = 1 - 1 / (2 * L) := by
        field_simp [hL_pos.ne']; ring
      linarith
    have hre_z_half : 1 / 2 ≤ z.re := by
      have : 1 / (2 * L) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hre_z_log : 1 - 1 / Real.log (|z.im| + 2) ≤ z.re := by
      have : 1 / (2 * L) ≤ 1 / Real.log (|z.im| + 2) :=
        one_div_le_one_div_of_le hlog_z_pos hlog_z
      linarith
    have hre_z_hi : z.re ≤ 3 := by
      have h1 : z.re ≤ s.re + r := by linarith [(abs_le.mp hre_diff).2]
      linarith
    calc ‖riemannZeta z‖
        ≤ 33 * Real.log (|z.im| + 2) := norm_riemannZeta_le hzim hre_z_half hre_z_log hre_z_hi
      _ ≤ 33 * (2 * L) := by linarith
      _ = 66 * L := by ring
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_pos hdiff hbound
  refine hcauchy.trans_eq ?_
  dsimp only [r]
  field_simp [hL_pos.ne']
  ring

/-! ## Section 3: Mertens 3–4–1 Inequality and Elementary Zero-Free Region -/

/-- The classical 3–4–1 Mertens inequality for `riemannZeta`:
`‖ζ(1 + x)‖^3 * ‖ζ(1 + x + iy)‖^4 * ‖ζ(1 + x + 2iy)‖ ≥ 1` for all `x > 0` and `y : ℝ`. -/
theorem norm_riemannZeta_341 {x : ℝ} (hx : 0 < x) (y : ℝ) :
    1 ≤ ‖riemannZeta (1 + (x : ℂ))‖ ^ 3 *
        ‖riemannZeta (1 + (x : ℂ) + (y : ℂ) * I)‖ ^ 4 *
        ‖riemannZeta (1 + (x : ℂ) + 2 * (y : ℂ) * I)‖ := by
  have h := DirichletCharacter.norm_LFunction_product_ge_one (N := 1) (1 : DirichletCharacter ℂ 1)
    hx y
  have htriv : ∀ z : ℂ, DirichletCharacter.LFunctionTrivChar 1 z = riemannZeta z := by
    intro z
    rw [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
  simp only [one_pow, htriv, norm_mul, norm_pow] at h
  have hI1 : (1 : ℂ) + (x : ℂ) + I * (y : ℂ) = 1 + (x : ℂ) + (y : ℂ) * I := by ring
  have hI2 : (1 : ℂ) + (x : ℂ) + 2 * I * (y : ℂ) = 1 + (x : ℂ) + 2 * (y : ℂ) * I := by ring
  rwa [hI1, hI2] at h

private lemma norm_riemannZeta_ge_of_gt_one {x t : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (ht : 2 ≤ |t|) :
    x ^ 3 / (2401 * Real.log (|t| + 2)) ≤ ‖riemannZeta (1 + (x : ℂ) + (t : ℂ) * I)‖ ^ 4 := by
  set L : ℝ := Real.log (|t| + 2)
  have hL_ge1 : 1 ≤ L := one_le_log_of_three_le (by linarith)
  have hL_pos : 0 < L := by linarith
  have h341 := norm_riemannZeta_341 hx0 t
  have h1 : ‖riemannZeta (1 + (x : ℂ))‖ ≤ 3 / x := norm_riemannZeta_one_add_le hx0 hx1
  have h2t_re : (1 + (x : ℂ) + 2 * (t : ℂ) * I).re = 1 + x := by simp
  have h2t_im : (1 + (x : ℂ) + 2 * (t : ℂ) * I).im = 2 * t := by simp
  have h2t_abs : |2 * t| = 2 * |t| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog2 : Real.log (|2 * t| + 2) ≤ 2 * L := by
    rw [h2t_abs]
    have hle : 2 * |t| + 2 ≤ (|t| + 2) ^ 2 := by nlinarith
    calc Real.log (2 * |t| + 2)
        ≤ Real.log ((|t| + 2) ^ 2) := Real.log_le_log (by positivity) hle
      _ = 2 * L := by rw [Real.log_pow]; simp [L]
  have h2 : ‖riemannZeta (1 + (x : ℂ) + 2 * (t : ℂ) * I)‖ ≤ 66 * L := by
    have hb := norm_riemannZeta_le (s := 1 + (x : ℂ) + 2 * (t : ℂ) * I)
      (by rw [h2t_im, h2t_abs]; linarith)
      (by rw [h2t_re]; linarith)
      (by
        rw [h2t_re, h2t_im]
        have hpos : 0 < Real.log (|2 * t| + 2) :=
          lt_of_lt_of_le zero_lt_one (one_le_log_of_three_le (by rw [h2t_abs]; linarith))
        linarith [div_pos zero_lt_one hpos])
      (by rw [h2t_re]; linarith)
    rw [h2t_im] at hb
    linarith
  have h1_pow : ‖riemannZeta (1 + (x : ℂ))‖ ^ 3 ≤ (3 / x) ^ 3 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 3
  have hcomb : 1 ≤ (3 / x) ^ 3 * ‖riemannZeta (1 + (x : ℂ) + (t : ℂ) * I)‖ ^ 4 * (66 * L) := by
    have hstep1 : ‖riemannZeta (1 + (x : ℂ))‖ ^ 3 *
        ‖riemannZeta (1 + (x : ℂ) + (t : ℂ) * I)‖ ^ 4 ≤
        (3 / x) ^ 3 * ‖riemannZeta (1 + (x : ℂ) + (t : ℂ) * I)‖ ^ 4 :=
      mul_le_mul_of_nonneg_right h1_pow (by positivity)
    exact h341.trans (mul_le_mul hstep1 h2 (norm_nonneg _) (by positivity))
  have hnum : (3 / x) ^ 3 * (66 * L) ≤ 2401 * L / x ^ 3 := by
    rw [div_pow]
    have hx3 : 0 < x ^ 3 := by positivity
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hx3]
    nlinarith
  have hcomb2 : 1 ≤ (2401 * L / x ^ 3) * ‖riemannZeta (1 + (x : ℂ) + (t : ℂ) * I)‖ ^ 4 := by
    calc (1 : ℝ)
        ≤ (3 / x) ^ 3 * (66 * L) * ‖riemannZeta (1 + (x : ℂ) + (t : ℂ) * I)‖ ^ 4 := by linarith
      _ ≤ (2401 * L / x ^ 3) * ‖riemannZeta (1 + (x : ℂ) + (t : ℂ) * I)‖ ^ 4 :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
  rw [div_le_iff₀ (by positivity : 0 < 2401 * L)]
  have hx3 : 0 < x ^ 3 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcomb2 hx3.le
  rw [mul_one, ← mul_assoc, mul_div_cancel₀ _ hx3.ne'] at hmul
  linarith

/-- Explicit constant `c_zfr_hi = 1 / (4 * 10^16)` for the zero-free region at `|t| ≥ 2`. -/
noncomputable def cZfrHi : ℝ := 1 / (4 * (10 : ℝ) ^ (16 : ℕ))

private lemma cZfrHi_pos : 0 < cZfrHi := by
  unfold cZfrHi; positivity

private lemma cZfrHi_le_quarter : cZfrHi ≤ 1 / 4 := by
  unfold cZfrHi; norm_num

/-- Quantitative lower bound on `‖riemannZeta s‖` and upper bound on
`‖deriv riemannZeta s / riemannZeta s‖` in the zero-free region for `|s.im| ≥ 2`. -/
theorem zeta_bounds_large_im {s : ℂ} (ht : 2 ≤ |s.im|)
    (hre_lo : 1 - cZfrHi / (Real.log (|s.im| + 2)) ^ 9 ≤ s.re) (hre_hi : s.re ≤ 2) :
    riemannZeta s ≠ 0 ∧
      ‖deriv riemannZeta s / riemannZeta s‖ ≤
        (264 / (1000 * cZfrHi)) * (Real.log (|s.im| + 2)) ^ 9 := by
  set t : ℝ := s.im
  set L : ℝ := Real.log (|t| + 2)
  have hL_ge1 : 1 ≤ L := one_le_log_of_three_le (by linarith)
  have hL_pos : 0 < L := by linarith
  set x0 : ℝ := cZfrHi / L ^ 9
  have hx0_pos : 0 < x0 := div_pos cZfrHi_pos (pow_pos hL_pos 9)
  have hx0_le : x0 ≤ 1 / 4 := by
    calc x0 = cZfrHi / L ^ 9 := rfl
      _ ≤ cZfrHi / 1 := div_le_div_of_nonneg_left cZfrHi_pos.le zero_lt_one (one_le_pow₀ hL_ge1)
      _ = cZfrHi := div_one _
      _ ≤ 1 / 4 := cZfrHi_le_quarter
  have ha_pow : (2000 * cZfrHi / L ^ 7) ^ 4 ≤ x0 ^ 3 / (2401 * L) := by
    have hL28 : 0 < L ^ 28 := pow_pos hL_pos 28
    have hconst : (2000 * cZfrHi) ^ 4 ≤ cZfrHi ^ 3 / 2401 := by
      unfold cZfrHi; norm_num
    have h1 : (2000 * cZfrHi / L ^ 7) ^ 4 = (2000 * cZfrHi) ^ 4 / L ^ 28 := by
      rw [div_pow, ← pow_mul]
    have h2 : x0 ^ 3 / (2401 * L) = (cZfrHi ^ 3 / 2401) / L ^ 28 := by
      dsimp only [x0]
      rw [div_pow, ← pow_mul]
      field_simp [hL_pos.ne']
    rw [h1, h2]
    exact div_le_div_of_nonneg_right hconst hL28.le
  have hlow_at : ∀ x : ℝ, x0 ≤ x → x ≤ 1 →
      2000 * cZfrHi / L ^ 7 ≤ ‖riemannZeta (1 + (x : ℂ) + (t : ℂ) * I)‖ := by
    intro x hxx0 hx1
    have h4 : (2000 * cZfrHi / L ^ 7) ^ 4 ≤ ‖riemannZeta (1 + (x : ℂ) + (t : ℂ) * I)‖ ^ 4 := by
      refine ha_pow.trans ?_
      refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx0_pos.le hxx0 3)
        (by positivity)).trans ?_
      exact norm_riemannZeta_ge_of_gt_one (hx0_pos.trans_le hxx0) hx1 ht
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (norm_nonneg _) h4
  have hnorm_lo : 1000 * cZfrHi / L ^ 7 ≤ ‖riemannZeta s‖ := by
    by_cases hgt : 1 + x0 ≤ s.re
    · have hs_eq : s = 1 + ((s.re - 1 : ℝ) : ℂ) + (t : ℂ) * I := by
        apply Complex.ext <;> simp [t]
      rw [hs_eq]
      have h := hlow_at (s.re - 1) (by linarith) (by linarith)
      have hc : 0 < 1000 * cZfrHi / L ^ 7 := by have := cZfrHi_pos; positivity
      have h2x : 2000 * cZfrHi / L ^ 7 = 2 * (1000 * cZfrHi / L ^ 7) := by ring
      linarith
    · push Not at hgt
      have h1 : 2000 * cZfrHi / L ^ 7 ≤ ‖riemannZeta (1 + (x0 : ℂ) + (t : ℂ) * I)‖ :=
        hlow_at x0 le_rfl (by linarith)
      let f : ℝ → ℂ := fun u => riemannZeta ((u : ℂ) + (t : ℂ) * I)
      have hseg_re : ∀ u ∈ Set.Icc s.re (1 + x0),
          1 - 1 / (4 * L) ≤ u ∧ u ≤ 2 := by
        intro u hu
        have h1' : cZfrHi / L ^ 9 ≤ 1 / (4 * L) := by
          have hL8 : 1 ≤ L ^ 8 := one_le_pow₀ hL_ge1
          have h1'' : cZfrHi / L ^ 9 = (cZfrHi / L ^ 8) / L := by
            rw [div_div, pow_succ]
          rw [h1'', show 1 / (4 * L) = (1 / 4) / L by ring]
          refine div_le_div_of_nonneg_right ?_ hL_pos.le
          exact (div_le_self cZfrHi_pos.le hL8).trans cZfrHi_le_quarter
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hdiff : ∀ u ∈ Set.Icc s.re (1 + x0),
          HasDerivAt f (deriv riemannZeta ((u : ℂ) + (t : ℂ) * I)) u := by
        intro u _
        have hne1 : ((u : ℂ) + (t : ℂ) * I) ≠ 1 := by
          intro h
          have := congr_arg Complex.im h
          simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
            add_zero, zero_add, one_im] at this
          rw [this, abs_zero] at ht
          linarith
        have hd1 : HasDerivAt riemannZeta (deriv riemannZeta ((u : ℂ) + (t : ℂ) * I))
            ((u : ℂ) + (t : ℂ) * I) := (differentiableAt_riemannZeta hne1).hasDerivAt
        have hd3 : HasDerivAt (fun z : ℂ => riemannZeta (z + (t : ℂ) * I))
            (deriv riemannZeta ((u : ℂ) + (t : ℂ) * I) * 1) (u : ℂ) :=
          hd1.comp (u : ℂ) ((hasDerivAt_id (u : ℂ)).add_const ((t : ℂ) * I))
        rw [mul_one] at hd3
        exact hd3.comp_ofReal
      have hderiv_le : ∀ u ∈ Set.Icc s.re (1 + x0),
          ‖deriv f u‖ ≤ 264 * L ^ 2 := by
        intro u hu
        rw [(hdiff u hu).deriv]
        have ⟨hlo, hhi⟩ := hseg_re u hu
        have hb := norm_deriv_riemannZeta_le (s := (u : ℂ) + (t : ℂ) * I)
          (by simpa [t] using ht) (by simpa [L, t] using hlo) (by simpa using hhi)
        simpa [L, t] using hb
      have hmvt := (convex_Icc s.re (1 + x0)).norm_image_sub_le_of_norm_deriv_le
        (fun u hu => (hdiff u hu).differentiableAt) hderiv_le
        (Set.left_mem_Icc.mpr hgt.le) (Set.right_mem_Icc.mpr hgt.le)
      have hf1 : f (1 + x0) = riemannZeta (1 + (x0 : ℂ) + (t : ℂ) * I) := by
        simp [f]
      have hfs : f s.re = riemannZeta s := by
        have : (s.re : ℂ) + (t : ℂ) * I = s := Complex.re_add_im s
        simp [f, this]
      rw [hf1, hfs, Real.norm_of_nonneg (by linarith)] at hmvt
      have hdist : 1 + x0 - s.re ≤ 2 * x0 := by linarith
      have hmvt2 : ‖riemannZeta (1 + (x0 : ℂ) + (t : ℂ) * I) - riemannZeta s‖ ≤
          1000 * cZfrHi / L ^ 7 := by
        calc ‖riemannZeta (1 + (x0 : ℂ) + (t : ℂ) * I) - riemannZeta s‖
            ≤ 264 * L ^ 2 * (1 + x0 - s.re) := hmvt
          _ ≤ 264 * L ^ 2 * (2 * x0) := by gcongr
          _ = 528 * cZfrHi / L ^ 7 := by
              dsimp only [x0]
              field_simp [hL_pos.ne']
              ring
          _ ≤ 1000 * cZfrHi / L ^ 7 := by
              have hpos : 0 < cZfrHi / L ^ 7 := div_pos cZfrHi_pos (pow_pos hL_pos 7)
              rw [mul_div_assoc, mul_div_assoc]
              linarith
      have htri := norm_sub_norm_le (riemannZeta (1 + (x0 : ℂ) + (t : ℂ) * I)) (riemannZeta s)
      have h2x : 2000 * cZfrHi / L ^ 7 = 2 * (1000 * cZfrHi / L ^ 7) := by ring
      linarith
  have hnorm_pos : 0 < 1000 * cZfrHi / L ^ 7 := by
    have := cZfrHi_pos; positivity
  have hne : riemannZeta s ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm_lo
    linarith
  refine ⟨hne, ?_⟩
  have hre_q : 1 - 1 / (4 * L) ≤ s.re := by
    have hL8 : 1 ≤ L ^ 8 := one_le_pow₀ hL_ge1
    have h1 : cZfrHi / L ^ 9 ≤ 1 / (4 * L) := by
      have h1'' : cZfrHi / L ^ 9 = (cZfrHi / L ^ 8) / L := by rw [div_div, pow_succ]
      rw [h1'', show 1 / (4 * L) = (1 / 4) / L by ring]
      refine div_le_div_of_nonneg_right ?_ hL_pos.le
      exact (div_le_self cZfrHi_pos.le hL8).trans cZfrHi_le_quarter
    linarith
  have hderiv := norm_deriv_riemannZeta_le ht hre_q hre_hi
  rw [norm_div]
  calc ‖deriv riemannZeta s‖ / ‖riemannZeta s‖
      ≤ (264 * L ^ 2) / (1000 * cZfrHi / L ^ 7) :=
        div_le_div₀ (by positivity) hderiv hnorm_pos hnorm_lo
    _ = (264 / (1000 * cZfrHi)) * L ^ 9 := by
        have hc := cZfrHi_pos.ne'
        field_simp [hL_pos.ne', hc]

/-! ## Section 4: Unified Zero-Free Region and Bound on `riemannZeta₁' / riemannZeta₁` -/

lemma riemannZeta₁_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : riemannZeta₁ s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hne
  · simp
  · intro h0
    have h := riemannZeta_eq_inv_sub_mul hne
    rw [h0, mul_zero] at h
    exact riemannZeta_ne_zero_of_one_le_re hs h

/-- Relation between logarithmic derivatives of `riemannZeta` and `riemannZeta₁` for `s ≠ 1`. -/
lemma logDeriv_riemannZeta_eq_inv_sub_sub_logDeriv_riemannZeta₁ {s : ℂ} (hs1 : s ≠ 1)
    (h1 : riemannZeta₁ s ≠ 0) :
    - deriv riemannZeta s / riemannZeta s =
      (s - 1)⁻¹ - deriv riemannZeta₁ s / riemannZeta₁ s := by
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs1, riemannZeta_eq_inv_sub_mul hs1]
  field_simp [hsub, h1]
  ring

private lemma exists_zero_free_box_small_im :
    ∃ (δ₀ M₀ : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧ 0 < M₀ ∧
      ∀ s : ℂ, 1 - δ₀ ≤ s.re → s.re ≤ 2 → |s.im| ≤ 2 →
        riemannZeta₁ s ≠ 0 ∧ ‖deriv riemannZeta₁ s / riemannZeta₁ s‖ ≤ M₀ := by
  let K : Set ℂ := Set.Icc (1 : ℝ) 2 ×ℂ Set.Icc (-2 : ℝ) 2
  have hK_compact : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  let U : Set ℂ := {s : ℂ | riemannZeta₁ s ≠ 0}
  have hU_open : IsOpen U :=
    isOpen_ne.preimage differentiable_riemannZeta₁.continuous
  have hKU : K ⊆ U := fun s hs => riemannZeta₁_ne_zero_of_one_le_re hs.1.1
  obtain ⟨ε, hε_pos, hthick⟩ := hK_compact.exists_thickening_subset_open hU_open hKU
  set δ₀ : ℝ := min (ε / 2) (1 / 4)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hε_pos) (by norm_num)
  have hδ₀_le : δ₀ ≤ 1 / 4 := min_le_right _ _
  have hδ₀_lt : δ₀ < ε := (min_le_left _ _).trans_lt (by linarith)
  let K' : Set ℂ := Set.Icc (1 - δ₀) 2 ×ℂ Set.Icc (-2 : ℝ) 2
  have hK'_compact : IsCompact K' := isCompact_Icc.reProdIm isCompact_Icc
  have hK'_sub : K' ⊆ U := by
    intro s hs
    refine hthick ?_
    rw [Metric.mem_thickening_iff]
    refine ⟨((max s.re 1 : ℝ) : ℂ) + (s.im : ℂ) * I, ⟨?_, ?_⟩, ?_⟩
    · change (((max s.re 1 : ℝ) : ℂ) + (s.im : ℂ) * I).re ∈ Set.Icc (1 : ℝ) 2
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero, add_zero, Set.mem_Icc]
      exact ⟨le_max_right _ _, max_le hs.1.2 (by norm_num)⟩
    · change (((max s.re 1 : ℝ) : ℂ) + (s.im : ℂ) * I).im ∈ Set.Icc (-2 : ℝ) 2
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]
      exact hs.2
    · rw [dist_eq_norm]
      have hdiff : s - (((max s.re 1 : ℝ) : ℂ) + (s.im : ℂ) * I) =
          ((s.re - max s.re 1 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |s.re - max s.re 1| ≤ δ₀ := by
        rw [abs_le]
        constructor
        · have : max s.re 1 ≤ s.re + δ₀ := max_le (by linarith) (by linarith [hs.1.1])
          linarith
        · linarith [le_max_left s.re 1]
      exact h1.trans_lt hδ₀_lt
  have hcont : ContinuousOn (fun s : ℂ => ‖deriv riemannZeta₁ s / riemannZeta₁ s‖) K' := by
    refine ContinuousOn.norm (ContinuousOn.div ?_ ?_ fun s hs => hK'_sub hs)
    · exact differentiable_riemannZeta₁.deriv.continuous.continuousOn
    · exact differentiable_riemannZeta₁.continuous.continuousOn
  obtain ⟨M, hM⟩ := hK'_compact.exists_bound_of_continuousOn hcont
  refine ⟨δ₀, max M 1, hδ₀_pos, hδ₀_le, lt_of_lt_of_le zero_lt_one (le_max_right M 1), ?_⟩
  intro s hlo hhi him
  have hsK' : s ∈ K' := ⟨⟨hlo, hhi⟩, abs_le.mp him⟩
  refine ⟨hK'_sub hsK', ?_⟩
  have h1 := hM s hsK'
  rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
  exact h1.trans (le_max_left M 1)

/-- Main exported zero-free region and bound on the holomorphic part `riemannZeta₁' / riemannZeta₁`
of the logarithmic derivative of `riemannZeta`. -/
theorem exists_zero_free_region :
    ∃ (c_zfr C_zfr : ℝ), 0 < c_zfr ∧ c_zfr ≤ 1 / 4 ∧ 0 < C_zfr ∧
      ∀ s : ℂ, 1 - c_zfr / (Real.log (|s.im| + 3)) ^ 9 ≤ s.re → s.re ≤ 2 →
        riemannZeta₁ s ≠ 0 ∧
        (s ≠ 1 → riemannZeta s ≠ 0) ∧
        ‖deriv riemannZeta₁ s / riemannZeta₁ s‖ ≤ C_zfr * (Real.log (|s.im| + 3)) ^ 9 := by
  obtain ⟨δ₀, M₀, hδ₀_pos, hδ₀_le, hM₀_pos, hbox⟩ := exists_zero_free_box_small_im
  set c_zfr : ℝ := min cZfrHi δ₀
  have hc_pos : 0 < c_zfr := lt_min cZfrHi_pos hδ₀_pos
  have hc_le : c_zfr ≤ 1 / 4 := (min_le_left _ _).trans cZfrHi_le_quarter
  set C_hi : ℝ := 264 / (1000 * cZfrHi) + 1
  set C_zfr : ℝ := max M₀ C_hi
  have hC_pos : 0 < C_zfr := lt_of_lt_of_le hM₀_pos (le_max_left _ _)
  refine ⟨c_zfr, C_zfr, hc_pos, hc_le, hC_pos, fun s hre_lo hre_hi => ?_⟩
  have hL3_ge1 : 1 ≤ Real.log (|s.im| + 3) := one_le_log_of_three_le (by linarith [abs_nonneg s.im])
  have hL3_pow : 1 ≤ (Real.log (|s.im| + 3)) ^ 9 := one_le_pow₀ hL3_ge1
  by_cases him : |s.im| ≤ 2
  · have hre_box : 1 - δ₀ ≤ s.re := by
      have h1 : c_zfr / (Real.log (|s.im| + 3)) ^ 9 ≤ δ₀ :=
        (div_le_self hc_pos.le hL3_pow).trans (min_le_right _ _)
      linarith
    obtain ⟨h1, hbound⟩ := hbox s hre_box hre_hi him
    refine ⟨h1, fun hs1 => ?_, ?_⟩
    · rw [riemannZeta_eq_inv_sub_mul hs1]
      exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hs1)) h1
    · calc ‖deriv riemannZeta₁ s / riemannZeta₁ s‖
          ≤ M₀ := hbound
        _ ≤ C_zfr := le_max_left _ _
        _ ≤ C_zfr * (Real.log (|s.im| + 3)) ^ 9 := le_mul_of_one_le_right hC_pos.le hL3_pow
  · push Not at him
    have ht2 : 2 ≤ |s.im| := him.le
    have hL2_pos : 0 < Real.log (|s.im| + 2) :=
      lt_of_lt_of_le zero_lt_one (one_le_log_of_three_le (by linarith))
    have hL2_le3 : Real.log (|s.im| + 2) ≤ Real.log (|s.im| + 3) :=
      Real.log_le_log (by positivity) (by linarith)
    have hre_hi2 : 1 - cZfrHi / (Real.log (|s.im| + 2)) ^ 9 ≤ s.re := by
      have h1 : c_zfr / (Real.log (|s.im| + 3)) ^ 9 ≤ cZfrHi / (Real.log (|s.im| + 2)) ^ 9 := by
        refine div_le_div₀ cZfrHi_pos.le (min_le_left _ _) (pow_pos hL2_pos 9) ?_
        exact pow_le_pow_left₀ hL2_pos.le hL2_le3 9
      linarith
    obtain ⟨hzeta_ne, hlogd⟩ := zeta_bounds_large_im ht2 hre_hi2 hre_hi
    have hs1 : s ≠ 1 := by
      intro h; rw [h, one_im, abs_zero] at ht2; linarith
    have h1_ne : riemannZeta₁ s ≠ 0 := by
      intro h0
      have h := riemannZeta_eq_inv_sub_mul hs1
      rw [h0, mul_zero] at h
      exact hzeta_ne h
    refine ⟨h1_ne, fun _ => hzeta_ne, ?_⟩
    have hrel := logDeriv_riemannZeta_eq_inv_sub_sub_logDeriv_riemannZeta₁ hs1 h1_ne
    rw [neg_div] at hrel
    have hrel' : deriv riemannZeta₁ s / riemannZeta₁ s =
        deriv riemannZeta s / riemannZeta s + (s - 1)⁻¹ := by
      linear_combination hrel
    rw [hrel']
    have hinv_le : ‖(s - 1)⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      have hden : 2 ≤ ‖s - 1‖ := by
        calc (2 : ℝ) ≤ |s.im| := ht2
          _ = |(s - 1).im| := by simp
          _ ≤ ‖s - 1‖ := abs_im_le_norm (s - 1)
      exact inv_le_one_of_one_le₀ (by linarith)
    calc ‖deriv riemannZeta s / riemannZeta s + (s - 1)⁻¹‖
        ≤ ‖deriv riemannZeta s / riemannZeta s‖ + ‖(s - 1)⁻¹‖ := norm_add_le _ _
      _ ≤ (264 / (1000 * cZfrHi)) * (Real.log (|s.im| + 2)) ^ 9 + 1 := add_le_add hlogd hinv_le
      _ ≤ (264 / (1000 * cZfrHi)) * (Real.log (|s.im| + 3)) ^ 9 +
            1 * (Real.log (|s.im| + 3)) ^ 9 := by
          gcongr
          · exact div_nonneg (by norm_num) (by linarith [cZfrHi_pos])
          · linarith
      _ = C_hi * (Real.log (|s.im| + 3)) ^ 9 := by dsimp only [C_hi]; ring
      _ ≤ C_zfr * (Real.log (|s.im| + 3)) ^ 9 := by
          gcongr; exact le_max_right _ _

end SingmastersConjecture.Prerequisites

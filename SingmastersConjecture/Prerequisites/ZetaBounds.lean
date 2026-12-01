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
-/

@[expose] public section

open Complex Filter Metric MeasureTheory Set Topology

namespace SingmastersConjecture.Prerequisites

/-- The `n`-th Euler–Maclaurin remainder integral on `[n, n + 1]`. -/
noncomputable def emTerm (n : ℕ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in (n : ℝ)..((n : ℝ) + 1), (((x - (n : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))

private lemma zero_notMem_uIcc_nat {n : ℕ} (hn : 1 ≤ n) :
    (0 : ℝ) ∉ uIcc (n : ℝ) ((n : ℝ) + 1) := by
  rw [uIcc_of_le (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)]
  exact fun h => by linarith [h.1, (by exact_mod_cast hn : (1 : ℝ) ≤ n)]
lemma emTerm_eq {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    emTerm n s = ((n : ℂ) ^ (1 - s) - ((n : ℂ) + 1) ^ (1 - s)) / (s - 1) -
      (n : ℂ) * ((n : ℂ) ^ (-s) - ((n : ℂ) + 1) ^ (-s)) / s := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnot0 := zero_notMem_uIcc_nat hn
  have hcongr : EqOn (fun x : ℝ => (((x - (n : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))))
      (fun x : ℝ => (x : ℂ) ^ (-s) - (n : ℂ) * (x : ℂ) ^ (-(s + 1)))
      (uIcc (n : ℝ) ((n : ℝ) + 1)) := fun x hx => by
    rw [uIcc_of_le (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)] at hx
    push_cast; rw [sub_mul, show (x : ℂ) * (x : ℂ) ^ (-(s + 1)) =
      (x : ℂ) ^ (1 : ℂ) * (x : ℂ) ^ (-(s + 1)) by rw [cpow_one],
      ← cpow_add _ _ (ofReal_ne_zero.mpr (hn_pos.trans_le hx.1).ne')]; ring_nf
  rw [emTerm, intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub
    (intervalIntegral.intervalIntegrable_cpow (Or.inr hnot0))
    ((intervalIntegral.intervalIntegrable_cpow (Or.inr hnot0)).const_mul _),
    intervalIntegral.integral_const_mul,
    integral_cpow (Or.inr ⟨fun h => hs1 (neg_inj.mp h), hnot0⟩),
    integral_cpow (Or.inr ⟨fun h => hs0 (by linear_combination -h), hnot0⟩),
    show (-s : ℂ) + 1 = -(s - 1) by ring, show -(s + 1) + 1 = -s by ring]
  push_cast; field_simp [hs0, sub_ne_zero.mpr hs1]; ring

lemma differentiableAt_emTerm {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ (emTerm n) s := by
  have hn0 : 0 < (n : ℂ).re := by simp only [natCast_re]; exact_mod_cast hn
  have hn1 : 0 < ((n : ℂ) + 1).re := by simp only [add_re, natCast_re, one_re]; positivity
  refine DifferentiableAt.congr_of_eventuallyEq ?_ (Filter.eventuallyEq_of_mem
    ((isOpen_ne.inter isOpen_ne).mem_nhds ⟨hs0, hs1⟩) fun z hz => emTerm_eq hn hz.1 hz.2)
  have hdc {c : ℂ} (hc : 0 < c.re) {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f s) :
      DifferentiableAt ℂ (fun z => c ^ f z) s := (differentiableAt_const c).cpow hf (Or.inl hc)
  have hid : DifferentiableAt ℂ (fun z => z) s := differentiableAt_id
  have h1z : DifferentiableAt ℂ (fun z => (1 : ℂ) - z) s := (differentiableAt_const _).sub hid
  exact (((hdc hn0 h1z).sub (hdc hn1 h1z)).div (hid.sub (differentiableAt_const _))
    (sub_ne_zero.mpr hs1)).sub (((differentiableAt_const _).mul
    ((hdc hn0 hid.neg).sub (hdc hn1 hid.neg))).div hid hs0)

private lemma norm_emTerm_integrand_le {n : ℕ} (hn : 1 ≤ n) {s : ℂ} {x : ℝ}
    (hx : x ∈ Ioc (n : ℝ) ((n : ℝ) + 1)) :
    ‖(((x - (n : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))‖ ≤ x ^ (-(s.re + 1)) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by exact_mod_cast hn) hx.1.le
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hx.1.le),
    Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, show (-(s + 1)).re = -(s.re + 1) by simp]
  nlinarith [hx.2, Real.rpow_pos_of_pos hx_pos (-(s.re + 1))]

lemma norm_emTerm_le_telescope {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 0 < s.re) :
    ‖emTerm n s‖ ≤ ((n : ℝ) ^ (-s.re) - ((n : ℝ) + 1) ^ (-s.re)) / s.re := by
  have hnot0 := zero_notMem_uIcc_nat hn
  refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith)
    (Eventually.of_forall fun x hx => norm_emTerm_integrand_le hn hx)
    (intervalIntegral.intervalIntegrable_rpow (Or.inr hnot0))).trans_eq ?_
  rw [integral_rpow (Or.inr ⟨by linarith, hnot0⟩), show -(s.re + 1) + 1 = -s.re by ring]
  field_simp [hs.ne']; ring

lemma norm_emTerm_le_rpow {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 0 < s.re) :
    ‖emTerm n s‖ ≤ (n : ℝ) ^ (-(s.re + 1)) :=
  (intervalIntegral.norm_integral_le_of_norm_le (by linarith)
    (Eventually.of_forall fun x hx => (norm_emTerm_integrand_le hn hx).trans
      (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hn) hx.1.le (by linarith)))
    intervalIntegrable_const).trans_eq (by simp)

private lemma summable_shift_rpow (N : ℕ) {p : ℝ} (hp : 1 < p) :
    Summable (fun k : ℕ => ((N + k : ℕ) : ℝ) ^ (-p)) := by
  have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-p)) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _), one_div] using Real.summable_one_div_nat_rpow.mpr hp
  exact ((summable_nat_add_iff N).mpr h1).congr fun _ => by simp [add_comm]
private lemma tendsto_shift_rpow_zero (N : ℕ) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun K : ℕ => ((N + K : ℕ) : ℝ) ^ (-p)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hp).comp (by
    simpa [Nat.cast_add] using
      tendsto_atTop_add_const_left atTop (N : ℝ) tendsto_natCast_atTop_atTop)
lemma summable_emTerm {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun k : ℕ => emTerm (N + k) s) :=
  Summable.of_norm_bounded (summable_shift_rpow N (p := s.re + 1) (by linarith)) fun _ =>
    norm_emTerm_le_rpow (by omega) hs

lemma norm_tsum_emTerm_le {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    ‖∑' k : ℕ, emTerm (N + k) s‖ ≤ (N : ℝ) ^ (-s.re) / s.re := by
  have hsum := summable_emTerm hN hs
  have htel : HasSum (fun k : ℕ => (((N + k : ℕ) : ℝ) ^ (-s.re) -
      (((N + k : ℕ) : ℝ) + 1) ^ (-s.re)) / s.re) ((N : ℝ) ^ (-s.re) / s.re) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun _ => div_nonneg (sub_nonneg.mpr
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith))) hs.le]
    have hpart (K : ℕ) : (∑ k ∈ Finset.range K, (((N + k : ℕ) : ℝ) ^ (-s.re) -
        (((N + k : ℕ) : ℝ) + 1) ^ (-s.re)) / s.re) =
        ((N : ℝ) ^ (-s.re) - ((N + K : ℕ) : ℝ) ^ (-s.re)) / s.re := by
      induction K with
      | zero => simp
      | succ K ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    simp_rw [hpart]
    simpa using (tendsto_const_nhds.sub (tendsto_shift_rpow_zero N hs)).div_const s.re
  exact (norm_tsum_le_tsum_norm hsum.norm).trans ((hsum.norm.tsum_le_tsum
    (fun _ => norm_emTerm_le_telescope (by omega) hs) htel.summable).trans_eq htel.tsum_eq)

lemma emSum_telescope {N : ℕ} (hN : 1 ≤ N) (K : ℕ) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    ∑ k ∈ Finset.range K, ((N + k : ℕ) : ℂ) ^ (-s) =
      ((N : ℂ) ^ (1 - s) - ((N + K : ℕ) : ℂ) ^ (1 - s)) / (s - 1) + (N : ℂ) ^ (-s) -
      ((N + K : ℕ) : ℂ) ^ (-s) - s * ∑ k ∈ Finset.range K, emTerm (N + k) s := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, mul_add,
      emTerm_eq (n := N + K) (by omega) hs0 hs1]
    set m := N + K
    have hpow {z : ℂ} (hz : z ≠ 0) : z ^ (1 - s) = z * z ^ (-s) := by
      rw [show z * z ^ (-s) = z ^ (1 : ℂ) * z ^ (-s) by rw [cpow_one], ← cpow_add _ _ hz,
        sub_eq_add_neg]
    rw [show ((N + (K + 1) : ℕ) : ℂ) = (m : ℂ) + 1 by push_cast [m]; ring,
      hpow (z := (m : ℂ)) (Nat.cast_ne_zero.mpr (by omega)),
      hpow (z := (m : ℂ) + 1) (by exact_mod_cast (show m + 1 ≠ 0 by omega))]
    field_simp [hs0, sub_ne_zero.mpr hs1]; ring

lemma riemannZeta_eulerMaclaurin_of_one_lt_re {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
      s * ∑' k : ℕ, emTerm (N + k) s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have hs1 : s ≠ 1 := fun h => by simp [h] at hs
  have hsum_all : Summable (fun n : ℕ => (n : ℂ) ^ (-s)) := by
    simpa [cpow_neg, one_div] using (Complex.summable_one_div_nat_cpow (p := s)).mpr hs
  have hzeta : riemannZeta s = ∑' n : ℕ, (n : ℂ) ^ (-s) :=
    (zeta_eq_tsum_one_div_nat_cpow hs).trans (tsum_congr fun _ => by rw [one_div, cpow_neg])
  have hsplit : ∑' n : ℕ, (n : ℂ) ^ (-s) =
      (∑ n ∈ Finset.range N, (n : ℂ) ^ (-s)) + ∑' k : ℕ, ((N + k : ℕ) : ℂ) ^ (-s) := by
    simpa [add_comm] using (hsum_all.sum_add_tsum_nat_add N).symm
  have hcpow0 {w : ℂ} (hw : 0 < -w.re) :
      Tendsto (fun K : ℕ => ((N + K : ℕ) : ℂ) ^ w) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| (tendsto_shift_rpow_zero N hw).congr fun K => by
      rw [← ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast (show 0 < N + K by omega)), neg_neg]
  have htail_sum : Summable (fun k : ℕ => ((N + k : ℕ) : ℂ) ^ (-s)) :=
    ((summable_nat_add_iff N).mpr hsum_all).congr fun _ => by rw [add_comm]
  have hrhs_lim := ((((tendsto_const_nhds (x := (N : ℂ) ^ (1 - s))).sub (hcpow0 (w := 1 - s)
    (by rw [show (1 - s).re = 1 - s.re by simp]; linarith))).div_const (s - 1)).add
    (tendsto_const_nhds (x := (N : ℂ) ^ (-s)))).sub (hcpow0 (w := -s)
    (by rw [neg_re, neg_neg]; linarith)) |>.sub
    ((tendsto_const_nhds (x := s)).mul (summable_emTerm hN (by linarith)).hasSum.tendsto_sum_nat)
  have htail_eq : ∑' k : ℕ, ((N + k : ℕ) : ℂ) ^ (-s) =
      (N : ℂ) ^ (1 - s) / (s - 1) + (N : ℂ) ^ (-s) - s * ∑' k : ℕ, emTerm (N + k) s := by
    simpa using tendsto_nhds_unique htail_sum.hasSum.tendsto_sum_nat
      (hrhs_lim.congr fun K => (emSum_telescope hN K hs0 hs1).symm)
  have hrange : ∑ n ∈ Finset.range N, (n : ℂ) ^ (-s) =
      ∑ n ∈ Finset.Icc 1 (N - 1), (n : ℂ) ^ (-s) := by
    rw [show Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) by ext; simp; omega,
      Finset.sum_insert (by simp), Nat.cast_zero, zero_cpow (neg_ne_zero.mpr hs0), zero_add]
  have hIcc : ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) =
      (∑ n ∈ Finset.Icc 1 (N - 1), (n : ℂ) ^ (-s)) + (N : ℂ) ^ (-s) := by
    rw [show Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) by ext; simp; omega,
      Finset.sum_insert (by simp; omega), add_comm]
  rw [hzeta, hsplit, hrange, htail_eq, hIcc]; ring

private lemma isPreconnected_re_gt_sdiff_one {δ : ℝ} (hδ : δ < 1) :
    IsPreconnected ({s : ℂ | δ < s.re} \ {1}) := by
  let U : Set ℂ := {s : ℂ | δ < s.re} \ {1}
  have hre_s (t : ℝ) (a b : ℂ) : ((1 - t) • a + t • b).re = (1 - t) * a.re + t * b.re := by
    simp [Complex.real_smul]
  have him_s (t : ℝ) (a b : ℂ) : ((1 - t) • a + t • b).im = (1 - t) * a.im + t * b.im := by
    simp [Complex.real_smul]
  have hseg {a b : ℂ} (hab : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • a + t • b ∈ U) : JoinedIn U a b :=
    ⟨⟨⟨fun t => (1 - (t : ℝ)) • a + (t : ℝ) • b, by fun_prop⟩, by simp, by simp⟩,
      fun t => hab t t.2⟩
  have hre {z : ℂ} (hz : δ < z.re) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      δ < (1 - t) * 2 + t * z.re := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0 <;> nlinarith [ht.2]
  have hpc : IsPathConnected U := by
    refine ⟨2 + I, ⟨by rw [Set.mem_ofPred_eq]; simp; linarith,
      fun h => by simpa using congr_arg Complex.im h⟩, fun z hz => ?_⟩
    rcases le_or_gt 0 z.im with hzim | hzim
    · refine hseg fun t ht => ⟨by rw [Set.mem_ofPred_eq, hre_s]; simpa using hre hz.1 ht,
        fun h => ?_⟩
      rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · exact hz.2 (by simpa using h)
      · have him := congr_arg Complex.im h
        rw [him_s] at him; simp only [add_im, im_ofNat, I_im, zero_add, one_im] at him
        nlinarith [mul_nonneg ht.1 hzim]
    · refine (hseg (b := 2 - I) fun t _ => ⟨by
          rw [Set.mem_ofPred_eq, hre_s]; simp only [add_re, sub_re, re_ofNat, I_re]; linarith,
        fun h => by
          have h1 := congr_arg Complex.re h
          rw [hre_s] at h1; simp only [add_re, sub_re, re_ofNat, I_re, one_re] at h1; linarith⟩
        ).trans (hseg fun t ht => ⟨by rw [Set.mem_ofPred_eq, hre_s]; simpa using hre hz.1 ht,
          fun h => by
            have him := congr_arg Complex.im h
            rw [him_s] at him; simp only [sub_im, im_ofNat, I_im, zero_sub, one_im] at him
            rcases eq_or_lt_of_le ht.1 with rfl | ht0 <;> nlinarith [ht.2]⟩)
  exact hpc.isConnected.isPreconnected

theorem riemannZeta_eulerMaclaurin {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
      s * ∑' k : ℕ, emTerm (N + k) s := by
  let δ := min (s.re / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hs) (by norm_num)
  let U : Set ℂ := {z : ℂ | δ < z.re} \ {1}
  have hU_open : IsOpen U := (isOpen_lt continuous_const continuous_re).sdiff isClosed_singleton
  have htsum_diff : DifferentiableOn ℂ (fun z : ℂ => ∑' k : ℕ, emTerm (N + k) z) U :=
    differentiableOn_tsum_of_summable_norm (summable_shift_rpow N (p := δ + 1) (by linarith))
      (fun k z hz => (differentiableAt_emTerm (by omega)
        (fun h => by have h1 := hz.1; rw [Set.mem_ofPred_eq, h, zero_re] at h1; linarith)
        hz.2).differentiableWithinAt) hU_open fun k z hz =>
          (norm_emTerm_le_rpow (by omega) (hδ_pos.trans hz.1)).trans
            (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N + k by omega))
              (by have h1 : δ < z.re := hz.1; linarith))
  let rhs (z : ℂ) : ℂ := (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)) +
    (N : ℂ) ^ (1 - z) / (z - 1) - z * ∑' k : ℕ, emTerm (N + k) z
  have hrhs_diff : DifferentiableOn ℂ rhs U := by
    refine ((DifferentiableOn.fun_sum fun n hn z _ => ?_).add fun z hz => ?_).sub
      (differentiableOn_id.mul htsum_diff)
    · exact ((differentiableAt_const (n : ℂ)).cpow differentiableAt_id.neg
        (Or.inl (by simp only [natCast_re]; exact_mod_cast (Finset.mem_Icc.mp hn).1)))
        |>.differentiableWithinAt
    · exact (((differentiableAt_const (N : ℂ)).cpow ((differentiableAt_const (1 : ℂ)).sub
        differentiableAt_id) (Or.inl (by simp only [natCast_re]; exact_mod_cast hN))).div
        (differentiableAt_id.sub (differentiableAt_const (1 : ℂ)))
        (sub_ne_zero.mpr hz.2)).differentiableWithinAt
  refine (analyticOn_riemannZeta.mono fun _ hz => hz.2).eqOn_of_preconnected_of_eventuallyEq
    (hrhs_diff.analyticOnNhd hU_open)
    (isPreconnected_re_gt_sdiff_one ((min_le_right _ _).trans_lt (by norm_num)))
    (show (2 : ℂ) ∈ U from ⟨by
      rw [Set.mem_ofPred_eq, re_ofNat]; linarith [min_le_right (s.re / 2) (1 / 2)],
      by norm_num⟩) ?_ ⟨by
      rw [Set.mem_ofPred_eq]; linarith [min_le_left (s.re / 2) (1 / 2)], hs1⟩
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (by simp : (1 : ℝ) < (2 : ℂ).re)] with z hz using riemannZeta_eulerMaclaurin_of_one_lt_re hN hz

lemma norm_riemannZeta_one_add_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ‖riemannZeta (1 + (x : ℂ))‖ ≤ 3 / x := by
  have hs_pos : 0 < (1 + (x : ℂ)).re := by rw [show (1 + (x : ℂ)).re = 1 + x by simp]; linarith
  have hs1 : (1 + (x : ℂ)) ≠ 1 := fun h => by
    have := congr_arg Complex.re h; simp at this; linarith
  rw [riemannZeta_eulerMaclaurin (N := 1) le_rfl hs_pos hs1,
    show (∑ n ∈ Finset.Icc (1 : ℕ) 1, (n : ℂ) ^ (-(1 + (x : ℂ)))) = 1 by simp,
    show ((1 : ℕ) : ℂ) ^ (1 - (1 + (x : ℂ))) = 1 by simp, show (1 + (x : ℂ)) - 1 = (x : ℂ) by ring]
  have hem : ‖∑' k : ℕ, emTerm (1 + k) (1 + (x : ℂ))‖ ≤ 1 / (1 + x) := by
    simpa using norm_tsum_emTerm_le (N := 1) le_rfl hs_pos
  have hns : ‖(1 + (x : ℂ))‖ = 1 + x := by
    rw [show (1 + (x : ℂ)) = ((1 + x : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have hnd : ‖(1 : ℂ) / (x : ℂ)‖ = 1 / x := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hx0.le]
  calc ‖(1 : ℂ) + 1 / (x : ℂ) - (1 + (x : ℂ)) * ∑' k : ℕ, emTerm (1 + k) (1 + (x : ℂ))‖
      ≤ ‖(1 : ℂ)‖ + ‖(1 : ℂ) / (x : ℂ)‖ +
          ‖(1 + (x : ℂ))‖ * ‖∑' k : ℕ, emTerm (1 + k) (1 + (x : ℂ))‖ := by
        rw [← norm_mul]; exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 1 + 1 / x + (1 + x) * (1 / (1 + x)) := by rw [norm_one, hnd, hns]; gcongr
    _ = 2 + 1 / x := by rw [mul_one_div_cancel (by linarith)]; ring
    _ ≤ 3 / x := by rw [le_div_iff₀ hx0, add_mul, div_mul_cancel₀ _ hx0.ne']; linarith

private lemma harmonic_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, ((n : ℝ)⁻¹) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hNpos
    · simp
    · rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by ext; simp; omega,
        Finset.sum_insert (by simp)]
      have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
      have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hN1 hN0)
      rw [inv_div, Real.log_div hN1.ne' hN0.ne', show 1 - (N : ℝ) / ((N + 1 : ℕ) : ℝ) =
        ((N + 1 : ℕ) : ℝ)⁻¹ by push_cast; field_simp [hN1.ne']; ring] at hlog
      linarith [ih hNpos]
private lemma one_le_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) ((Real.exp_one_lt_d9.trans (by norm_num)).le.trans hx)
private lemma rpow_one_sub_le_three {a σ L : ℝ} (ha1 : 1 ≤ a) (haL : Real.log a ≤ L)
    (hL : 0 < L) (hσ : 1 - 1 / L ≤ σ) : a ^ (1 - σ) ≤ 3 := by
  by_cases h1 : 1 ≤ σ
  · linarith [(Real.rpow_le_rpow_of_exponent_le ha1 (by linarith : 1 - σ ≤ 0)).trans_eq
      (Real.rpow_zero a)]
  · rw [Real.rpow_def_of_pos (by linarith), mul_comm]
    exact (Real.exp_le_exp.mpr ((mul_le_mul (by linarith) haL (Real.log_nonneg ha1)
      (by positivity)).trans_eq (one_div_mul_cancel hL.ne'))).trans
      (Real.exp_one_lt_d9.le.trans (by norm_num))
theorem norm_riemannZeta_le {s : ℂ} (ht : 1 ≤ |s.im|) (hre_lo : 1 / 2 ≤ s.re)
    (hre_log : 1 - 1 / Real.log (|s.im| + 2) ≤ s.re) (hre_hi : s.re ≤ 3) :
    ‖riemannZeta s‖ ≤ 33 * Real.log (|s.im| + 2) := by
  set L := Real.log (|s.im| + 2)
  have hL1 : 1 ≤ L := one_le_log_of_three_le (by linarith)
  have hL0 : 0 < L := by linarith
  have hs1 : s ≠ 1 := fun h => by rw [h, one_im, abs_zero] at ht; linarith
  set N : ℕ := ⌈|s.im|⌉₊ + 1
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have hN_gt : |s.im| < (N : ℝ) := by push_cast [N]; linarith [Nat.le_ceil |s.im|]
  have hlogN : Real.log (N : ℝ) ≤ L := Real.log_le_log (by positivity)
    (by push_cast [N]; linarith [Nat.ceil_lt_add_one (abs_nonneg s.im)])
  have hN_pow3 : (N : ℝ) ^ (1 - s.re) ≤ 3 :=
    rpow_one_sub_le_three (by exact_mod_cast hN1) hlogN hL0 hre_log
  rw [riemannZeta_eulerMaclaurin hN1 (by linarith) hs1]
  have h1 : ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ ≤ 6 * L := by
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun n : ℕ => 3 * (n : ℝ)⁻¹) fun n hn => ?_).trans ?_)
    · have ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      rw [← ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0, neg_re,
        show (n : ℝ) ^ (-s.re) = (n : ℝ) ^ (1 - s.re) * (n : ℝ)⁻¹ by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hn0]; ring_nf]
      exact mul_le_mul_of_nonneg_right (rpow_one_sub_le_three (by exact_mod_cast hn1)
        ((Real.log_le_log hn0 (by exact_mod_cast hnN)).trans hlogN) hL0 hre_log) (by positivity)
    · rw [← Finset.mul_sum]; linarith [harmonic_le_one_add_log N hN1]
  have h2 : ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 3 * L := by
    rw [norm_div, ← ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      show (1 - s).re = 1 - s.re by simp]
    nlinarith [div_le_self (Real.rpow_nonneg (Nat.cast_nonneg N) (1 - s.re))
      (ht.trans ((by simp : |s.im| = |(s - 1).im|).trans_le (abs_im_le_norm _)))]
  have h3 : ‖s * ∑' k : ℕ, emTerm (N + k) s‖ ≤ 24 * L := by
    have hns : ‖s‖ ≤ 4 * (N : ℝ) := by
      have := norm_le_abs_re_add_abs_im s
      rw [abs_of_nonneg (by linarith : 0 ≤ s.re)] at this; linarith
    have hem := norm_tsum_emTerm_le hN1 (by linarith : 0 < s.re)
    have hprod : (N : ℝ) * (N : ℝ) ^ (-s.re) = (N : ℝ) ^ (1 - s.re) := by
      rw [show (N : ℝ) * (N : ℝ) ^ (-s.re) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-s.re) by
        rw [Real.rpow_one], ← Real.rpow_add (by positivity), sub_eq_add_neg]
    rw [norm_mul]
    calc ‖s‖ * ‖∑' k : ℕ, emTerm (N + k) s‖
        ≤ (4 * (N : ℝ)) * ((N : ℝ) ^ (-s.re) / s.re) :=
          mul_le_mul hns hem (norm_nonneg _) (by positivity)
      _ = 4 * (N : ℝ) ^ (1 - s.re) / s.re := by rw [← mul_div_assoc, mul_assoc, hprod]
      _ ≤ 4 * 3 / (1 / 2) := div_le_div₀ (by positivity) (by linarith) (by positivity) hre_lo
      _ ≤ 24 * L := by nlinarith
  linarith [(norm_sub_le ((∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1))
    (s * ∑' k : ℕ, emTerm (N + k) s)).trans (add_le_add (norm_add_le _ _) le_rfl)]

theorem norm_deriv_riemannZeta_le {s : ℂ} (ht : 2 ≤ |s.im|)
    (hre_log : 1 - 1 / (4 * Real.log (|s.im| + 2)) ≤ s.re) (hre_hi : s.re ≤ 2) :
    ‖deriv riemannZeta s‖ ≤ 264 * (Real.log (|s.im| + 2)) ^ 2 := by
  set L := Real.log (|s.im| + 2)
  have hL1 : 1 ≤ L := one_le_log_of_three_le (by linarith)
  have hL0 : 0 < L := by linarith
  set r := 1 / (4 * L)
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hz_im {z : ℂ} (hz : z ∈ closedBall s r) : 1 ≤ |z.im| := by
    rw [mem_closedBall, dist_eq_norm] at hz
    linarith [abs_sub_abs_le_abs_sub s.im z.im,
      (abs_sub_comm s.im z.im).trans_le ((by simp : |z.im - s.im| = |(z - s).im|).trans_le
        ((abs_im_le_norm (z - s)).trans hz))]
  have hdiff : DiffContOnCl ℂ riemannZeta (ball s r) :=
    ((show DifferentiableOn ℂ riemannZeta (closedBall s r) from fun z hz =>
      (differentiableAt_riemannZeta fun h => by
        have := hz_im hz; simp [h] at this; linarith).differentiableWithinAt).mono
      closure_ball_subset_closedBall).diffContOnCl
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C := 66 * L) hr_pos hdiff
    fun z hz => ?_).trans_eq (by dsimp [r]; field_simp [hL0.ne']; ring)
  have hzcl := sphere_subset_closedBall hz
  have hzim := hz_im hzcl
  rw [mem_closedBall, dist_eq_norm] at hzcl
  have hre_d : |z.re - s.re| ≤ r := (by simp : |z.re - s.re| = |(z - s).re|).trans_le
    ((abs_re_le_norm (z - s)).trans hzcl)
  have him_d : |z.im - s.im| ≤ r := (by simp : |z.im - s.im| = |(z - s).im|).trans_le
    ((abs_im_le_norm (z - s)).trans hzcl)
  have hlog_z : Real.log (|z.im| + 2) ≤ 2 * L :=
    (Real.log_le_log (by positivity) (show |z.im| + 2 ≤ (|s.im| + 2) ^ 2 by
      nlinarith [(abs_sub_abs_le_abs_sub z.im s.im).trans him_d])).trans_eq
      (by rw [Real.log_pow]; simp [L])
  have hlog_z0 : 0 < Real.log (|z.im| + 2) := by
    linarith [one_le_log_of_three_le (by linarith : 3 ≤ |z.im| + 2)]
  have hre_zlo : 1 - 1 / (2 * L) ≤ z.re := by
    have : 1 - 1 / (4 * L) - 1 / (4 * L) = 1 - 1 / (2 * L) := by field_simp [hL0.ne']; ring
    linarith [(abs_le.mp hre_d).1]
  linarith [norm_riemannZeta_le hzim
    (by linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ 2 * L)])
    (by linarith [one_div_le_one_div_of_le hlog_z0 hlog_z]) (by linarith [(abs_le.mp hre_d).2])]

theorem norm_riemannZeta_341 {x : ℝ} (hx : 0 < x) (y : ℝ) :
    1 ≤ ‖riemannZeta (1 + (x : ℂ))‖ ^ 3 * ‖riemannZeta (1 + (x : ℂ) + (y : ℂ) * I)‖ ^ 4 *
      ‖riemannZeta (1 + (x : ℂ) + 2 * (y : ℂ) * I)‖ := by
  have h := DirichletCharacter.norm_LFunction_product_ge_one (N := 1) 1 hx y
  simp only [one_pow, DirichletCharacter.LFunctionTrivChar,
    DirichletCharacter.LFunction_modOne_eq, norm_mul, norm_pow] at h
  rwa [show (1 : ℂ) + (x : ℂ) + I * (y : ℂ) = 1 + (x : ℂ) + (y : ℂ) * I by ring,
    show (1 : ℂ) + (x : ℂ) + 2 * I * (y : ℂ) = 1 + (x : ℂ) + 2 * (y : ℂ) * I by ring] at h

private lemma norm_riemannZeta_ge_of_gt_one {x t : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (ht : 2 ≤ |t|) :
    x ^ 3 / (2401 * Real.log (|t| + 2)) ≤ ‖riemannZeta (1 + (x : ℂ) + (t : ℂ) * I)‖ ^ 4 := by
  set L := Real.log (|t| + 2)
  have hL1 : 1 ≤ L := one_le_log_of_three_le (by linarith)
  have h2t_abs : |2 * t| = 2 * |t| := by rw [abs_mul, abs_of_pos two_pos]
  have hlog2 : Real.log (|2 * t| + 2) ≤ 2 * L := by
    rw [h2t_abs]
    exact (Real.log_le_log (by positivity) (by nlinarith : 2 * |t| + 2 ≤ (|t| + 2) ^ 2)).trans_eq
      (by rw [Real.log_pow]; simp [L])
  have h2 : ‖riemannZeta (1 + (x : ℂ) + 2 * (t : ℂ) * I)‖ ≤ 66 * L := by
    have hb := norm_riemannZeta_le (s := 1 + (x : ℂ) + 2 * (t : ℂ) * I)
      (by rw [show (1 + (x : ℂ) + 2 * (t : ℂ) * I).im = 2 * t by simp, h2t_abs]; linarith)
      (by rw [show (1 + (x : ℂ) + 2 * (t : ℂ) * I).re = 1 + x by simp]; linarith)
      (by rw [show (1 + (x : ℂ) + 2 * (t : ℂ) * I).re = 1 + x by simp,
              show (1 + (x : ℂ) + 2 * (t : ℂ) * I).im = 2 * t by simp]
          linarith [div_pos zero_lt_one (lt_of_lt_of_le zero_lt_one
            (one_le_log_of_three_le (by rw [h2t_abs]; linarith : 3 ≤ |2 * t| + 2)))])
      (by rw [show (1 + (x : ℂ) + 2 * (t : ℂ) * I).re = 1 + x by simp]; linarith)
    rw [show (1 + (x : ℂ) + 2 * (t : ℂ) * I).im = 2 * t by simp] at hb; linarith
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_riemannZeta_one_add_le hx0 hx1) 3
  have h341 := (norm_riemannZeta_341 hx0 t).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right h1 (by positivity)) h2 (norm_nonneg _) (by positivity))
  have hx3 : 0 < x ^ 3 := by positivity
  have hnum : (3 / x) ^ 3 * (66 * L) ≤ 2401 * L / x ^ 3 := by
    rw [div_pow, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hx3]; nlinarith
  have hcomb : 1 ≤ (2401 * L / x ^ 3) * ‖riemannZeta (1 + (x : ℂ) + (t : ℂ) * I)‖ ^ 4 :=
    (by linarith : 1 ≤ (3 / x) ^ 3 * (66 * L) * _).trans
      (mul_le_mul_of_nonneg_right hnum (by positivity))
  rw [div_le_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hcomb hx3.le
  rw [mul_one, ← mul_assoc, mul_div_cancel₀ _ hx3.ne'] at hmul; linarith

/-- Explicit constant `c_zfr_hi = 1 / (4 * 10^16)` for the zero-free region at `|t| ≥ 2`. -/
noncomputable def cZfrHi : ℝ := 1 / (4 * (10 : ℝ) ^ (16 : ℕ))
private lemma cZfrHi_pos : 0 < cZfrHi := by unfold cZfrHi; positivity
private lemma cZfrHi_le_quarter : cZfrHi ≤ 1 / 4 := by unfold cZfrHi; norm_num
theorem zeta_bounds_large_im {s : ℂ} (ht : 2 ≤ |s.im|)
    (hre_lo : 1 - cZfrHi / (Real.log (|s.im| + 2)) ^ 9 ≤ s.re) (hre_hi : s.re ≤ 2) :
    riemannZeta s ≠ 0 ∧ ‖deriv riemannZeta s / riemannZeta s‖ ≤
      (264 / (1000 * cZfrHi)) * (Real.log (|s.im| + 2)) ^ 9 := by
  set L := Real.log (|s.im| + 2); set x0 := cZfrHi / L ^ 9
  have hL1 : 1 ≤ L := one_le_log_of_three_le (by linarith)
  have hL0 : 0 < L := by linarith
  have hc_pos := cZfrHi_pos
  have hx0_pos : 0 < x0 := by positivity
  have hx0_le : x0 ≤ 1 / 4 := (div_le_self hc_pos.le (one_le_pow₀ hL1)).trans cZfrHi_le_quarter
  have hq : cZfrHi / L ^ 9 ≤ 1 / (4 * L) := by
    rw [show cZfrHi / L ^ 9 = (cZfrHi / L ^ 8) / L by rw [div_div, pow_succ],
      show 1 / (4 * L) = (1 / 4) / L by ring]
    exact div_le_div_of_nonneg_right
      ((div_le_self hc_pos.le (one_le_pow₀ hL1)).trans cZfrHi_le_quarter) hL0.le
  have hlow_at {x : ℝ} (hxx0 : x0 ≤ x) (hx1 : x ≤ 1) :
      2000 * cZfrHi / L ^ 7 ≤ ‖riemannZeta (1 + (x : ℂ) + (s.im : ℂ) * I)‖ := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (norm_nonneg _) ?_
    have ha : (2000 * cZfrHi / L ^ 7) ^ 4 ≤ x0 ^ 3 / (2401 * L) := by
      rw [div_pow, ← pow_mul, show x0 ^ 3 / (2401 * L) = (cZfrHi ^ 3 / 2401) / L ^ 28 by
        dsimp [x0]; rw [div_pow, ← pow_mul]; field_simp [hL0.ne']]
      exact div_le_div_of_nonneg_right (by unfold cZfrHi; norm_num) (by positivity)
    exact (ha.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx0_pos.le hxx0 3)
      (by positivity))).trans (norm_riemannZeta_ge_of_gt_one (hx0_pos.trans_le hxx0) hx1 ht)
  have h2x : 2000 * cZfrHi / L ^ 7 = 2 * (1000 * cZfrHi / L ^ 7) := by ring
  have hpos_lo : 0 < 1000 * cZfrHi / L ^ 7 := by positivity
  have hnorm_lo : 1000 * cZfrHi / L ^ 7 ≤ ‖riemannZeta s‖ := by
    by_cases hgt : 1 + x0 ≤ s.re
    · rw [show s = 1 + ((s.re - 1 : ℝ) : ℂ) + (s.im : ℂ) * I by apply Complex.ext <;> simp]
      linarith [hlow_at (x := s.re - 1) (by linarith) (by linarith)]
    · push Not at hgt
      let f (u : ℝ) : ℂ := riemannZeta ((u : ℂ) + (s.im : ℂ) * I)
      have hdiff (u : ℝ) : HasDerivAt f (deriv riemannZeta ((u : ℂ) + (s.im : ℂ) * I)) u := by
        have hne1 : ((u : ℂ) + (s.im : ℂ) * I) ≠ 1 := fun h => by
          rw [show s.im = 0 by simpa using congr_arg Complex.im h, abs_zero] at ht; linarith
        simpa using ((differentiableAt_riemannZeta hne1).hasDerivAt.comp (u : ℂ)
          ((hasDerivAt_id (u : ℂ)).add_const ((s.im : ℂ) * I))).comp_ofReal
      have hmvt := (convex_Icc s.re (1 + x0)).norm_image_sub_le_of_norm_deriv_le
        (fun u _ => (hdiff u).differentiableAt)
        (fun u hu => by
          rw [(hdiff u).deriv]
          simpa [L] using norm_deriv_riemannZeta_le (s := (u : ℂ) + (s.im : ℂ) * I)
            (by simpa using ht) (by rw [show ((u : ℂ) + (s.im : ℂ) * I).im = s.im by simp,
              show ((u : ℂ) + (s.im : ℂ) * I).re = u by simp]; linarith [hu.1])
            (by rw [show ((u : ℂ) + (s.im : ℂ) * I).re = u by simp]; linarith [hu.2]))
        (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le)
      rw [show f (1 + x0) = riemannZeta (1 + (x0 : ℂ) + (s.im : ℂ) * I) by simp [f],
        show f s.re = riemannZeta s by dsimp [f]; rw [Complex.re_add_im],
        Real.norm_of_nonneg (by linarith)] at hmvt
      have hmvt2 : ‖riemannZeta (1 + (x0 : ℂ) + (s.im : ℂ) * I) - riemannZeta s‖ ≤
          1000 * cZfrHi / L ^ 7 :=
        (hmvt.trans (by gcongr; linarith)).trans ((show 264 * L ^ 2 * (2 * x0) =
          528 * (cZfrHi / L ^ 7) by dsimp [x0]; field_simp [hL0.ne']; ring).trans_le
          (by rw [mul_div_assoc]; linarith [(by positivity : 0 < cZfrHi / L ^ 7)]))
      linarith [hlow_at le_rfl (by linarith),
        norm_sub_norm_le (riemannZeta (1 + (x0 : ℂ) + (s.im : ℂ) * I)) (riemannZeta s)]
  refine ⟨fun h0 => by rw [h0, norm_zero] at hnorm_lo; linarith, ?_⟩
  rw [norm_div]
  exact (div_le_div₀ (by positivity) (norm_deriv_riemannZeta_le ht (by linarith) hre_hi)
    hpos_lo hnorm_lo).trans_eq (by dsimp [L]; field_simp [hL0.ne', hc_pos.ne'])
lemma riemannZeta₁_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : riemannZeta₁ s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hne
  · simp
  · exact fun h0 => riemannZeta_ne_zero_of_one_le_re hs
      (by rw [riemannZeta_eq_inv_sub_mul hne, h0, mul_zero])
lemma logDeriv_riemannZeta_eq_inv_sub_sub_logDeriv_riemannZeta₁ {s : ℂ} (hs1 : s ≠ 1)
    (h1 : riemannZeta₁ s ≠ 0) :
    - deriv riemannZeta s / riemannZeta s =
      (s - 1)⁻¹ - deriv riemannZeta₁ s / riemannZeta₁ s := by
  rw [deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs1, riemannZeta_eq_inv_sub_mul hs1]
  field_simp [sub_ne_zero.mpr hs1, h1]; ring
private lemma exists_zero_free_box_small_im :
    ∃ (δ₀ M₀ : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧ 0 < M₀ ∧
      ∀ s : ℂ, 1 - δ₀ ≤ s.re → s.re ≤ 2 → |s.im| ≤ 2 →
        riemannZeta₁ s ≠ 0 ∧ ‖deriv riemannZeta₁ s / riemannZeta₁ s‖ ≤ M₀ := by
  obtain ⟨ε, hε_pos, hthick⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_thickening_subset_open
    (isOpen_ne.preimage differentiable_riemannZeta₁.continuous)
    (s := Icc (1 : ℝ) 2 ×ℂ Icc (-2 : ℝ) 2) fun s hs => riemannZeta₁_ne_zero_of_one_le_re hs.1.1
  set δ₀ := min (ε / 2) (1 / 4)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hε_pos) (by norm_num)
  have hδ₀_lt : δ₀ < ε := (min_le_left _ _).trans_lt (by linarith)
  let K' : Set ℂ := Icc (1 - δ₀) 2 ×ℂ Icc (-2 : ℝ) 2
  have hK'_compact : IsCompact K' := isCompact_Icc.reProdIm isCompact_Icc
  have hK'_sub : K' ⊆ {s : ℂ | riemannZeta₁ s ≠ 0} := fun s hs => hthick <|
    Metric.mem_thickening_iff.mpr ⟨((max s.re 1 : ℝ) : ℂ) + (s.im : ℂ) * I,
      ⟨⟨by simp, by simp [hs.1.2]⟩, by simpa using hs.2⟩, by
        rw [dist_eq_norm, show s - (((max s.re 1 : ℝ) : ℂ) + (s.im : ℂ) * I) =
          ((s.re - max s.re 1 : ℝ) : ℂ) by apply Complex.ext <;> simp,
          Complex.norm_real, Real.norm_eq_abs]
        have hm : max s.re 1 ≤ s.re + δ₀ := max_le (by linarith) (by linarith [hs.1.1])
        exact (abs_le.mpr ⟨by linarith, by linarith [le_max_left s.re 1]⟩).trans_lt hδ₀_lt⟩
  obtain ⟨M, hM⟩ := hK'_compact.exists_bound_of_continuousOn (ContinuousOn.div
    differentiable_riemannZeta₁.deriv.continuous.continuousOn
    differentiable_riemannZeta₁.continuous.continuousOn fun _ hs => hK'_sub hs)
  refine ⟨δ₀, max M 1, hδ₀_pos, min_le_right _ _, zero_lt_one.trans_le (le_max_right M 1),
    fun s hlo hhi him => ?_⟩
  have hsK' : s ∈ K' := ⟨⟨hlo, hhi⟩, abs_le.mp him⟩
  exact ⟨hK'_sub hsK', (hM s hsK').trans (le_max_left M 1)⟩

theorem exists_zero_free_region :
    ∃ (c_zfr C_zfr : ℝ), 0 < c_zfr ∧ c_zfr ≤ 1 / 4 ∧ 0 < C_zfr ∧
      ∀ s : ℂ, 1 - c_zfr / (Real.log (|s.im| + 3)) ^ 9 ≤ s.re → s.re ≤ 2 →
        riemannZeta₁ s ≠ 0 ∧ (s ≠ 1 → riemannZeta s ≠ 0) ∧
        ‖deriv riemannZeta₁ s / riemannZeta₁ s‖ ≤ C_zfr * (Real.log (|s.im| + 3)) ^ 9 := by
  obtain ⟨δ₀, M₀, hδ₀_pos, _, hM₀_pos, hbox⟩ := exists_zero_free_box_small_im
  set c_zfr := min cZfrHi δ₀; set C_zfr := max M₀ (264 / (1000 * cZfrHi) + 1)
  have hc_pos : 0 < c_zfr := lt_min cZfrHi_pos hδ₀_pos
  have hC_pos : 0 < C_zfr := hM₀_pos.trans_le (le_max_left _ _)
  refine ⟨c_zfr, C_zfr, hc_pos, (min_le_left _ _).trans cZfrHi_le_quarter, hC_pos,
    fun s hre_lo hre_hi => ?_⟩
  have hL3_pow : 1 ≤ (Real.log (|s.im| + 3)) ^ 9 :=
    one_le_pow₀ (one_le_log_of_three_le (by linarith [abs_nonneg s.im]))
  by_cases him : |s.im| ≤ 2
  · obtain ⟨h1, hb⟩ := hbox s
      (by linarith [(div_le_self hc_pos.le hL3_pow).trans (min_le_right cZfrHi δ₀)]) hre_hi him
    exact ⟨h1, (fun hs1 => by
        rw [riemannZeta_eq_inv_sub_mul hs1]
        exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hs1)) h1),
      (hb.trans (le_max_left _ _)).trans (le_mul_of_one_le_right hC_pos.le hL3_pow)⟩
  · push Not at him
    have hL2_pos : 0 < Real.log (|s.im| + 2) :=
      zero_lt_one.trans_le (one_le_log_of_three_le (by linarith))
    have hL2_le3 : Real.log (|s.im| + 2) ≤ Real.log (|s.im| + 3) :=
      Real.log_le_log (by positivity) (by linarith)
    have hre2 : 1 - cZfrHi / (Real.log (|s.im| + 2)) ^ 9 ≤ s.re := by
      linarith [div_le_div₀ cZfrHi_pos.le (min_le_left cZfrHi δ₀) (pow_pos hL2_pos 9)
        (pow_le_pow_left₀ hL2_pos.le hL2_le3 9)]
    obtain ⟨hzeta_ne, hlogd⟩ := zeta_bounds_large_im him.le hre2 hre_hi
    have hs1 : s ≠ 1 := fun h => by rw [h, one_im, abs_zero] at him; linarith
    have h1_ne : riemannZeta₁ s ≠ 0 := fun h0 =>
      hzeta_ne (by rw [riemannZeta_eq_inv_sub_mul hs1, h0, mul_zero])
    refine ⟨h1_ne, fun _ => hzeta_ne, ?_⟩
    have hrel := logDeriv_riemannZeta_eq_inv_sub_sub_logDeriv_riemannZeta₁ hs1 h1_ne
    rw [neg_div] at hrel
    rw [show deriv riemannZeta₁ s / riemannZeta₁ s =
      deriv riemannZeta s / riemannZeta s + (s - 1)⁻¹ by linear_combination hrel]
    have hinv : ‖(s - 1)⁻¹‖ ≤ 1 := by
      rw [norm_inv]; exact inv_le_one_of_one_le₀ ((by linarith : 1 ≤ |s.im|).trans
        ((by simp : |s.im| = |(s - 1).im|).trans_le (abs_im_le_norm _)))
    have hc0 : 0 ≤ 264 / (1000 * cZfrHi) := by have := cZfrHi_pos; positivity
    calc ‖deriv riemannZeta s / riemannZeta s + (s - 1)⁻¹‖
        ≤ (264 / (1000 * cZfrHi)) * (Real.log (|s.im| + 2)) ^ 9 + 1 :=
          (norm_add_le _ _).trans (add_le_add hlogd hinv)
      _ ≤ (264 / (1000 * cZfrHi)) * (Real.log (|s.im| + 3)) ^ 9 +
            1 * (Real.log (|s.im| + 3)) ^ 9 := by gcongr; linarith
      _ = (264 / (1000 * cZfrHi) + 1) * (Real.log (|s.im| + 3)) ^ 9 := by ring
      _ ≤ C_zfr * (Real.log (|s.im| + 3)) ^ 9 := by gcongr; exact le_max_right _ _

end SingmastersConjecture.Prerequisites

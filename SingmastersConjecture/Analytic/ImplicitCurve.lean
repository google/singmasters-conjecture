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
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import SingmastersConjecture.Analytic.LogFactorial
@[expose] public section
open Real Filter Topology
namespace SingmastersConjecture.Analytic
noncomputable def binomLog (n m : ℝ) : ℝ := logFact n - logFact m - logFact (n - m)
lemma binomLog_self (m : ℝ) : binomLog m m = 0 := by simp [binomLog, logFact_zero]
lemma binomLog_nat {n m : ℕ} (hmn : m ≤ n) :
    binomLog (n : ℝ) (m : ℝ) = Real.log (n.choose m : ℝ) := by
  unfold binomLog; rw [← Nat.cast_sub hmn, logFact_nat, logFact_nat, logFact_nat]
  have hc : (0 : ℝ) < n.choose m := Nat.cast_pos.mpr (Nat.choose_pos hmn)
  have hm : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hnm : (0 : ℝ) < (n - m).factorial := Nat.cast_pos.mpr (Nat.factorial_pos (n - m))
  have hmul : (n.factorial : ℝ) = (n.choose m : ℝ) * m.factorial * (n - m).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hmn).symm
  rw [hmul, Real.log_mul (mul_ne_zero hc.ne' hm.ne') hnm.ne', Real.log_mul hc.ne' hm.ne']; ring
lemma hasDerivAt_binomLog_left {n m : ℝ} (hn : -1 < n) (hnm : m - 1 < n) :
    HasDerivAt (fun x => binomLog x m) (logFactDeriv n - logFactDeriv (n - m)) n := by
  have hc := (hasDerivAt_logFact (by linarith : -1 < n - m)).comp n ((hasDerivAt_id' n).sub_const m)
  rw [mul_one] at hc; exact ((hasDerivAt_logFact hn).sub_const (logFact m)).fun_sub hc
lemma hasDerivAt_binomLog_right {n m : ℝ} (hm : -1 < m) (hnm : -1 < n - m) :
    HasDerivAt (fun x => binomLog n x) (-logFactDeriv m + logFactDeriv (n - m)) m := by
  have hsub : HasDerivAt (fun x => n - x) (-1) m := by simpa using (hasDerivAt_id' m).const_sub n
  have hc := (hasDerivAt_logFact hnm).comp m hsub
  exact (((hasDerivAt_logFact hm).const_sub (logFact n)).fun_sub hc).congr_deriv (by ring)
private lemma logFactDeriv_lt_of_lt {x y : ℝ} (hx : -1 < x) (hxy : x < y) :
    logFactDeriv x < logFactDeriv y :=
  logFactDeriv_strictMonoOn (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr (by linarith)) hxy
private lemma logFactDeriv_le_of_le {x y : ℝ} (hx : -1 < x) (hxy : x ≤ y) :
    logFactDeriv x ≤ logFactDeriv y :=
  logFactDeriv_strictMonoOn.monotoneOn (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr (by linarith)) hxy
lemma binomLog_strictMonoOn_left {m : ℝ} (hm : 0 < m) :
    StrictMonoOn (fun x => binomLog x m) (Set.Ici m) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici m)
    (fun x hx => (hasDerivAt_binomLog_left (by linarith [Set.mem_Ici.mp hx])
      (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ici] at hx; have hxm : m < x := Set.mem_Ioi.mp hx
  rw [(hasDerivAt_binomLog_left (by linarith) (by linarith)).deriv]
  exact sub_pos.mpr (logFactDeriv_lt_of_lt (by linarith) (by linarith))
private lemma exists_deriv_mul_sub {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) :
    ∃ ξ ∈ Set.Ioo a b, f b - f a = (b - a) * f' ξ := by
  obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope f f' hab
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x ⟨hx.1.le, hx.2.le⟩)
  exact ⟨ξ, hξ, by linarith [(eq_div_iff (sub_pos.mpr hab).ne').mp h, mul_comm (f' ξ) (b - a)]⟩
private lemma logFactDeriv_approx {x : ℝ} (hx : 0 < x) :
    Real.log x - 1 / x < logFactDeriv x ∧ Real.log (x + 1) - 1 < logFactDeriv x ∧
    logFactDeriv x < Real.log (x + 1) ∧ logFactDeriv x < Real.log x + 1 / x := by
  have hx1 : 0 < x + 1 := by linarith
  have hlo := lt_digamma hx1; have hhi := digamma_lt hx1
  have ⟨hd1, hd2⟩ : 1 / (2 * (x + 1)) < 1 / (2 * x) ∧ 1 / (12 * (x + 1) ^ 2) < 1 / (2 * x) :=
    ⟨one_div_lt_one_div_of_lt (by positivity) (by linarith),
      one_div_lt_one_div_of_lt (by positivity) (by nlinarith)⟩
  have ⟨hc1, hc2⟩ : 1 / (2 * (x + 1)) < 1 / 2 ∧ 1 / (12 * (x + 1) ^ 2) < 1 / 12 :=
    ⟨one_div_lt_one_div_of_lt zero_lt_two (by linarith),
      one_div_lt_one_div_of_lt (by norm_num) (by nlinarith)⟩
  have hlog1 : Real.log x < Real.log (x + 1) := Real.log_lt_log hx (by linarith)
  have hlog2 : Real.log (x + 1) ≤ Real.log x + 1 / x := by
    have : Real.log (x + 1) - Real.log x = Real.log (1 + 1 / x) := by
      rw [← Real.log_div hx1.ne' hx.ne']; congr 1; field_simp
    linarith [(log_one_add_inv_bounds hx).2]
  have hp : 0 < 1 / (2 * (x + 1)) := by positivity
  unfold logFactDeriv
  exact ⟨by linarith [show 1 / (2 * x) + 1 / (2 * x) = 1 / x by ring], by linarith,
    by linarith, by linarith⟩
lemma exists_unique_curve {t m : ℝ} (ht : 1 < t) (hm : 0 < m) :
    ∃! n : ℝ, m ≤ n ∧ binomLog n m = Real.log t := by
  set R := Real.exp ((Real.log t + logFact m) / m + 1); have hR : 0 < R := Real.exp_pos _
  obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_mul_sub (by linarith : R < m + R)
    fun _ hx => hasDerivAt_logFact (by linarith [hx.1])
  have hlogξ : (Real.log t + logFact m) / m + 1 < Real.log (ξ + 1) := by
    simpa [R, Real.log_exp] using Real.log_lt_log hR (by linarith [hξ.1] : R < ξ + 1)
  have hmul := mul_lt_mul_of_pos_left
    (by linarith [(logFactDeriv_approx (by linarith [hξ.1] : 0 < ξ)).2.1] :
      (Real.log t + logFact m) / m < logFactDeriv ξ) hm
  have hbinom : Real.log t < binomLog (m + R) m := by
    unfold binomLog; rw [add_sub_cancel_left]
    linarith [mul_div_cancel₀ (Real.log t + logFact m) hm.ne', show m + R - R = m by ring]
  have hcont : ContinuousOn (fun x => binomLog x m) (Set.Icc m (m + R)) := fun _ hx =>
    (hasDerivAt_binomLog_left (by linarith [hx.1]) (by linarith [hx.1])).continuousAt
      |>.continuousWithinAt
  obtain ⟨n, hn_mem, hn_eq⟩ := intermediate_value_Icc (by linarith : m ≤ m + R) hcont
    ⟨by rw [binomLog_self]; exact (Real.log_pos ht).le, hbinom.le⟩
  exact ⟨n, ⟨hn_mem.1, hn_eq⟩, fun n' ⟨hge, heq⟩ => (binomLog_strictMonoOn_left hm).injOn
    (Set.mem_Ici.mpr hge) (Set.mem_Ici.mpr hn_mem.1) (heq.trans hn_eq.symm)⟩
noncomputable def curve (t m : ℝ) : ℝ :=
  if h : 1 < t ∧ 0 < m then Classical.choose (exists_unique_curve h.1 h.2).exists else 0
lemma curve_ge {t m : ℝ} (ht : 1 < t) (hm : 0 < m) : m ≤ curve t m := by
  unfold curve; rw [dif_pos ⟨ht, hm⟩]
  exact (Classical.choose_spec (exists_unique_curve ht hm).exists).1
lemma binomLog_curve {t m : ℝ} (ht : 1 < t) (hm : 0 < m) :
    binomLog (curve t m) m = Real.log t := by
  unfold curve; rw [dif_pos ⟨ht, hm⟩]
  exact (Classical.choose_spec (exists_unique_curve ht hm).exists).2
lemma curve_gt {t m : ℝ} (ht : 1 < t) (hm : 0 < m) : m < curve t m :=
  (curve_ge ht hm).lt_of_ne fun h => by
    have := binomLog_curve ht hm; rw [← h, binomLog_self] at this; linarith [Real.log_pos ht]
lemma curve_unique {t m n : ℝ} (ht : 1 < t) (hm : 0 < m) (hmn : m ≤ n)
    (heq : binomLog n m = Real.log t) : n = curve t m :=
  (binomLog_strictMonoOn_left hm).injOn (Set.mem_Ici.mpr hmn)
    (Set.mem_Ici.mpr (curve_ge ht hm)) (heq.trans (binomLog_curve ht hm).symm)
lemma curve_nat_eq {t n m : ℕ} (ht : 2 ≤ t) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hch : n.choose m = t) : curve (t : ℝ) (m : ℝ) = (n : ℝ) :=
  (curve_unique (by exact_mod_cast (by omega : 1 < t)) (by exact_mod_cast (by omega : 0 < m))
    (by exact_mod_cast hmn) (by rw [binomLog_nat hmn, hch])).symm
lemma continuousAt_curve {t m₀ : ℝ} (ht : 1 < t) (hm₀ : 0 < m₀) :
    ContinuousAt (curve t) m₀ := by
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  set n₀ := curve t m₀; have hgt : m₀ < n₀ := curve_gt ht hm₀
  set η := min (ε / 2) ((n₀ - m₀) / 2); have hη : 0 < η := lt_min (by linarith) (by linarith)
  have ⟨hη1, hη2⟩ : η ≤ ε / 2 ∧ η ≤ (n₀ - m₀) / 2 := ⟨min_le_left _ _, min_le_right _ _⟩
  have hlo : binomLog (n₀ - η) m₀ < Real.log t := by
    rw [← binomLog_curve ht hm₀]
    exact binomLog_strictMonoOn_left hm₀ (Set.mem_Ici.mpr (by linarith))
      (Set.mem_Ici.mpr hgt.le) (by linarith)
  have hhi : Real.log t < binomLog (n₀ + η) m₀ := by
    rw [← binomLog_curve ht hm₀]
    exact binomLog_strictMonoOn_left hm₀ (Set.mem_Ici.mpr hgt.le)
      (Set.mem_Ici.mpr (by linarith)) (by linarith)
  filter_upwards [(hasDerivAt_binomLog_right (by linarith) (by linarith)).continuousAt.eventually
      (Iio_mem_nhds hlo),
    (hasDerivAt_binomLog_right (by linarith) (by linarith)).continuousAt.eventually
      (Ioi_mem_nhds hhi),
    Ioi_mem_nhds hm₀, Iio_mem_nhds (by linarith : m₀ < n₀ - η)] with m hm1 hm2 hm_pos hm_lt
  rw [← binomLog_curve ht hm_pos] at hm1 hm2
  have hmono := (binomLog_strictMonoOn_left hm_pos).monotoneOn
  have hmlt : m < n₀ - η := Set.mem_Iio.mp hm_lt
  have hc1 : n₀ - η < curve t m := not_le.mp fun h =>
    (hmono (Set.mem_Ici.mpr (curve_ge ht hm_pos)) (Set.mem_Ici.mpr hmlt.le) h).not_gt hm1
  have hc2 : curve t m < n₀ + η := not_le.mp fun h =>
    (hmono (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (curve_ge ht hm_pos)) h).not_gt hm2
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
noncomputable def curveDeriv (t m : ℝ) : ℝ :=
  (logFactDeriv m - logFactDeriv (curve t m - m)) /
    (logFactDeriv (curve t m) - logFactDeriv (curve t m - m))
noncomputable def curveDeriv2 (t m : ℝ) : ℝ :=
  let n := curve t m
  let d := logFactDeriv n - logFactDeriv (n - m)
  ((logFactDeriv n - logFactDeriv (n - m)) ^ 2 * logFactDeriv2 m +
   (logFactDeriv n - logFactDeriv m) ^ 2 * logFactDeriv2 (n - m) -
   (logFactDeriv (n - m) - logFactDeriv m) ^ 2 * logFactDeriv2 n) / d ^ 3
lemma curve_denom_pos {t m : ℝ} (ht : 1 < t) (hm : 0 < m) :
    0 < logFactDeriv (curve t m) - logFactDeriv (curve t m - m) := by
  have := curve_gt ht hm; exact sub_pos.mpr (logFactDeriv_lt_of_lt (by linarith) (by linarith))
private lemma tendsto_dslope_logFact {g : ℝ → ℝ} {m₀ : ℝ} (hg : ContinuousAt g m₀)
    (ha : -1 < g m₀) :
    Tendsto (fun m => dslope logFact (g m₀) (g m)) (𝓝 m₀) (𝓝 (logFactDeriv (g m₀))) := by
  have hd := hasDerivAt_logFact ha
  simpa [Function.comp_def, dslope_same, hd.deriv] using
    (continuousAt_dslope_same.mpr hd.differentiableAt).tendsto.comp hg.tendsto
lemma hasDerivAt_curve {t m₀ : ℝ} (ht : 1 < t) (hm₀ : 0 < m₀) :
    HasDerivAt (curve t) (curveDeriv t m₀) m₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hgt := curve_gt ht hm₀; have hc := continuousAt_curve ht hm₀
  have hA := tendsto_dslope_logFact hc (by linarith)
  have hB := tendsto_dslope_logFact (g := fun m => m) (m₀ := m₀) continuousAt_id (by linarith)
  have hC := tendsto_dslope_logFact (g := fun m => curve t m - m)
    (hc.sub continuousAt_id) (by linarith)
  have hden := curve_denom_pos ht hm₀
  refine (((hB.sub hC).div (hA.sub hC) hden.ne').mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hm₀),
    nhdsWithin_le_nhds (((hA.sub hC).eventually (Ioi_mem_nhds hden)).mono fun _ h => h.ne'),
    self_mem_nhdsWithin] with m hm_pos hden_ne hm_ne
  have hEq : binomLog (curve t m) m = binomLog (curve t m₀) m₀ := by
    rw [binomLog_curve ht hm_pos, binomLog_curve ht hm₀]
  have h1 : (curve t m - curve t m₀) * dslope logFact (curve t m₀) (curve t m) =
      logFact (curve t m) - logFact (curve t m₀) := by
    simpa only [smul_eq_mul] using sub_smul_dslope logFact (curve t m₀) (curve t m)
  have h2 : (m - m₀) * dslope logFact m₀ m = logFact m - logFact m₀ := by
    simpa only [smul_eq_mul] using sub_smul_dslope logFact m₀ m
  have h3 : ((curve t m - m) - (curve t m₀ - m₀)) *
      dslope logFact (curve t m₀ - m₀) (curve t m - m) =
      logFact (curve t m - m) - logFact (curve t m₀ - m₀) := by
    simpa only [smul_eq_mul] using sub_smul_dslope logFact (curve t m₀ - m₀) (curve t m - m)
  rw [Pi.div_apply, slope_def_field, div_eq_div_iff hden_ne (sub_ne_zero.mpr hm_ne)]
  unfold binomLog at hEq; linarith
lemma hasDerivAt_curveDeriv {t m₀ : ℝ} (ht : 1 < t) (hm₀ : 0 < m₀) :
    HasDerivAt (curveDeriv t) (curveDeriv2 t m₀) m₀ := by
  have hgt : m₀ < curve t m₀ := curve_gt ht hm₀; have hf := hasDerivAt_curve ht hm₀
  have hd_m := hasDerivAt_logFactDeriv (by linarith : -1 < m₀)
  have hd_n := (hasDerivAt_logFactDeriv (by linarith)).comp m₀ hf
  have hd_nm := (hasDerivAt_logFactDeriv (by linarith)).comp m₀ (hf.fun_sub (hasDerivAt_id' m₀))
  have hden := (curve_denom_pos ht hm₀).ne'
  refine ((hd_m.fun_sub hd_nm).fun_div (hd_n.fun_sub hd_nm) hden).congr_deriv ?_
  unfold curveDeriv2 curveDeriv; simp only [Function.comp_apply]; field_simp [hden]; ring
lemma central_binomLog_strictMonoOn :
    StrictMonoOn (fun x => binomLog (2 * x) x) (Set.Ici 0) := by
  have hd : ∀ x : ℝ, -1 / 2 < x → HasDerivAt (fun u => binomLog (2 * u) u)
      (2 * (logFactDeriv (2 * x) - logFactDeriv x)) x := fun x hx => by
    have hm : HasDerivAt (fun u : ℝ => 2 * u) 2 x := by simpa using (hasDerivAt_id' x).const_mul 2
    have h1 := (hasDerivAt_logFact (by linarith)).comp x hm
    have h2 := hasDerivAt_logFact (by linarith : -1 < x)
    refine (((h1.fun_sub h2).fun_sub h2).congr_of_eventuallyEq
      (Eventually.of_forall fun u => ?_)).congr_deriv (by ring)
    simp only [binomLog, Function.comp_apply, show 2 * u - u = u by ring]
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun x hx => (hd x (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt)
    fun x hx => ?_
  rw [interior_Ici] at hx; have hx0 : 0 < x := Set.mem_Ioi.mp hx; rw [(hd x (by linarith)).deriv]
  linarith [logFactDeriv_lt_of_lt (x := x) (y := 2 * x) (by linarith) (by linarith)]
lemma two_mul_le_curve_of_le {t x m : ℝ} (ht : 1 < t) (hx : 0 < x) (hxm : x ≤ m)
    (h2m : 2 * m ≤ curve t m) : 2 * x ≤ curve t x := by
  have hm : 0 < m := by linarith
  have h1 := central_binomLog_strictMonoOn.monotoneOn
    (Set.mem_Ici.mpr hx.le) (Set.mem_Ici.mpr hm.le) hxm
  have h2 := (binomLog_strictMonoOn_left hm).monotoneOn
    (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (curve_ge ht hm)) h2m
  have hle : binomLog (2 * x) x ≤ binomLog (curve t x) x := by
    rw [binomLog_curve ht hx, ← binomLog_curve ht hm]; exact h1.trans h2
  exact not_lt.mp fun hc => (binomLog_strictMonoOn_left hx
    (Set.mem_Ici.mpr (curve_ge ht hx)) (Set.mem_Ici.mpr (by linarith)) hc).not_ge hle
lemma curveDeriv_nonpos {t m : ℝ} (ht : 1 < t) (hm : 0 < m) (h2m : 2 * m ≤ curve t m) :
    curveDeriv t m ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr <| logFactDeriv_le_of_le (by linarith) (by linarith)) (curve_denom_pos ht hm).le
lemma curveDeriv2_pos {t m : ℝ} (ht : 1 < t) (hm : 0 < m) (h2m : 2 * m ≤ curve t m) :
    0 < curveDeriv2 t m := by
  unfold curveDeriv2; set n := curve t m; set d := logFactDeriv n - logFactDeriv (n - m)
  have hd : 0 < d := curve_denom_pos ht hm
  have hA : 0 ≤ logFactDeriv (n - m) - logFactDeriv m :=
    sub_nonneg.mpr <| logFactDeriv_le_of_le (by linarith) (by linarith)
  have h1 : 0 < d ^ 2 * logFactDeriv2 m :=
    mul_pos (sq_pos_of_pos hd) (logFactDeriv2_pos (by linarith))
  have h2 : 0 < (logFactDeriv n - logFactDeriv m) ^ 2 *
      (logFactDeriv2 (n - m) - logFactDeriv2 n) :=
    mul_pos (sq_pos_of_pos (by linarith))
      (sub_pos.mpr <| logFactDeriv2_strictAntiOn
        (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) (by linarith))
  have h3 : 0 < logFactDeriv2 n *
      ((logFactDeriv n - logFactDeriv m) ^ 2 - (logFactDeriv (n - m) - logFactDeriv m) ^ 2) :=
    mul_pos (logFactDeriv2_pos (by linarith)) (by nlinarith)
  exact div_pos (by linarith) (pow_pos hd 3)
lemma curveDeriv_strictMonoOn_leftHalf {t m : ℝ} (ht : 1 < t) (_hm : 0 < m)
    (h2m : 2 * m ≤ curve t m) : StrictMonoOn (curveDeriv t) (Set.Ioc 0 m) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 m)
    (fun _ hx => (hasDerivAt_curveDeriv ht hx.1).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioc] at hx; rw [(hasDerivAt_curveDeriv ht hx.1).deriv]
  exact curveDeriv2_pos ht hx.1 (two_mul_le_curve_of_le ht hx.1 hx.2.le h2m)
lemma curve_sub_gt_neg_deriv_mul {t m' m : ℝ} (ht : 1 < t) (hm' : 0 < m') (hlt : m' < m)
    (h2m : 2 * m ≤ curve t m) : (-curveDeriv t m) * (m - m') < curve t m' - curve t m := by
  have hm : 0 < m := hm'.trans hlt
  obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_mul_sub hlt
    fun _ hx => hasDerivAt_curve ht (by linarith [hx.1])
  have h := curveDeriv_strictMonoOn_leftHalf ht hm h2m ⟨by linarith [hξ.1], hξ.2.le⟩
    ⟨hm, le_rfl⟩ hξ.2
  nlinarith
private lemma log_two_bounds : (0.693 : ℝ) < Real.log 2 ∧ Real.log 2 < 0.694 :=
  ⟨lt_trans (by norm_num) Real.log_two_gt_d9, lt_trans Real.log_two_lt_d9 (by norm_num)⟩
private lemma log_div_ge_log2 {n m : ℝ} (hm : 0 < m) (h2m : 2 * m ≤ n) :
    Real.log 2 ≤ Real.log (n / m) :=
  Real.log_le_log zero_lt_two ((le_div_iff₀ hm).mpr (by linarith))
lemma prop2_1_size {t m : ℝ} (ht : 1 < t) (hm : 10 ≤ m) (h2m : 2 * m ≤ curve t m) :
    (1 / 4) * Real.log (curve t m / m) < Real.log t / m ∧
    Real.log t / m < 6 * Real.log (curve t m / m) ∧
    Real.exp (-3) * m * t ^ (1 / m) < curve t m ∧
    curve t m < Real.exp 1 * m * t ^ (1 / m) := by
  set n := curve t m; have ⟨hm_pos, hn_pos⟩ : 0 < m ∧ 0 < n := ⟨by linarith, by linarith⟩
  obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_mul_sub (by linarith : n - m < n)
    fun _ hx => hasDerivAt_logFact (by linarith [hx.1])
  have hlogt : Real.log t / m = logFactDeriv ξ - logFact m / m := by
    have hb := binomLog_curve ht hm_pos; unfold binomLog at hb
    rw [show n - (n - m) = m by ring] at hEq
    rw [div_eq_iff hm_pos.ne', sub_mul, div_mul_cancel₀ _ hm_pos.ne']
    linarith [mul_comm m (logFactDeriv ξ)]
  obtain ⟨hLm_lo, hLm_hi⟩ := logFact_div_bounds (by linarith : 1 ≤ m)
  obtain ⟨hl2_lo, hl2_hi⟩ := log_two_bounds
  have hl_ge := log_div_ge_log2 hm_pos h2m; have hl_eq := Real.log_div hn_pos.ne' hm_pos.ne'
  have hψ_hi : logFactDeriv ξ < Real.log n + 1 / 20 := by
    have h1 := (logFactDeriv_lt_of_lt (by linarith [hξ.1]) hξ.2).trans
      (logFactDeriv_approx hn_pos).2.2.2
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 20) (by linarith : 20 ≤ n)]
  have hψ_lo : Real.log n - Real.log 2 - 1 / 10 < logFactDeriv ξ := by
    have h1 := (logFactDeriv_approx (by linarith [hξ.1] : 0 < ξ)).1
    have h2 : Real.log (n / 2) < Real.log ξ := Real.log_lt_log (by positivity) (by linarith [hξ.1])
    have h3 : 1 / ξ < 1 / 10 := one_div_lt_one_div_of_lt (by norm_num) (by linarith [hξ.1])
    linarith [Real.log_div hn_pos.ne' two_ne_zero]
  have h13m : 13 / (12 * m) ≤ 13 / 120 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hpow : t ^ (1 / m) = Real.exp (Real.log t / m) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < t)]; congr 1; ring
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rw [hpow, show Real.exp (-3) * m * Real.exp (Real.log t / m) =
        Real.exp (Real.log t / m - 3) * m by rw [Real.exp_sub, Real.exp_neg]; ring,
      ← lt_div_iff₀ hm_pos, ← Real.exp_log (div_pos hn_pos hm_pos)]
    exact Real.exp_lt_exp.mpr (by linarith)
  · rw [hpow, show Real.exp 1 * m * Real.exp (Real.log t / m) =
        Real.exp (Real.log t / m + 1) * m by rw [Real.exp_add]; ring,
      ← div_lt_iff₀ hm_pos, ← Real.exp_log (div_pos hn_pos hm_pos)]
    exact Real.exp_lt_exp.mpr (by linarith)
lemma prop2_1_denom {n m : ℝ} (hm : 10 ≤ m) (h2m : 2 * m ≤ n) :
    m / (2 * n) < logFactDeriv n - logFactDeriv (n - m) ∧
    logFactDeriv n - logFactDeriv (n - m) < 3 * m / n := by
  have ⟨hm_pos, hn_pos⟩ : 0 < m ∧ 0 < n := ⟨by linarith, by linarith⟩
  obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_mul_sub (by linarith : n - m < n)
    fun _ hx => hasDerivAt_logFactDeriv (by linarith [hx.1])
  rw [hEq, show n - (n - m) = m by ring]; have hξ1 : 0 < ξ + 1 := by linarith [hξ.1]
  have hlo : 1 / (2 * n) < logFactDeriv2 ξ := by
    unfold logFactDeriv2
    linarith [inv_lt_trigamma hξ1,
      one_div_lt_one_div_of_lt hξ1 (by linarith [hξ.2] : ξ + 1 < 2 * n)]
  have hhi : logFactDeriv2 ξ < 3 / n := by
    have h1 : 1 / (ξ + 1) < 2 / n := by rw [div_lt_div_iff₀ hξ1 hn_pos]; linarith [hξ.1]
    have h2 : 1 / (ξ + 1) ^ 2 < 1 / n :=
      one_div_lt_one_div_of_lt hn_pos (by nlinarith [hξ.1] : n < (ξ + 1) ^ 2)
    unfold logFactDeriv2; linarith [trigamma_lt hξ1, show 2 / n + 1 / n = 3 / n by ring]
  exact ⟨by linarith [mul_lt_mul_of_pos_left hlo hm_pos,
      show m * (1 / (2 * n)) = m / (2 * n) by ring],
    by linarith [mul_lt_mul_of_pos_left hhi hm_pos, show m * (3 / n) = 3 * m / n by ring]⟩
lemma prop2_1_deriv1_num {n m : ℝ} (hm : 10 ≤ m) (h2m : 2 * m ≤ n) :
    (1 / 4) * ((n - 2 * m) / n) * Real.log (n / m) ≤ logFactDeriv (n - m) - logFactDeriv m ∧
    logFactDeriv (n - m) - logFactDeriv m ≤ 16 * ((n - 2 * m) / n) * Real.log (n / m) := by
  rcases eq_or_lt_of_le h2m with heq | hlt
  · rw [show n - m = m by linarith, show n - 2 * m = 0 by linarith]; simp
  have ⟨hm_pos, hn_pos⟩ : 0 < m ∧ 0 < n := ⟨by linarith, by linarith⟩
  obtain ⟨hl2_lo, hl2_hi⟩ := log_two_bounds; have hl_ge := log_div_ge_log2 hm_pos h2m
  have hl4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  by_cases h4m : n ≤ 4 * m
  · obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_mul_sub (by linarith : m < n - m)
      fun _ hx => hasDerivAt_logFactDeriv (by linarith [hx.1])
    rw [hEq, show n - m - m = n - 2 * m by ring]
    have ⟨hξ1, hn2m⟩ : 0 < ξ + 1 ∧ 0 < n - 2 * m := ⟨by linarith [hξ.1], by linarith⟩
    have hl_le : Real.log (n / m) ≤ 2 * Real.log 2 := by
      linarith [Real.log_le_log (div_pos hn_pos hm_pos) ((div_le_iff₀ hm_pos).mpr h4m)]
    refine ⟨?_, ?_⟩
    · have h1 : 1 / (2 * n) < logFactDeriv2 ξ := by
        unfold logFactDeriv2
        linarith [inv_lt_trigamma hξ1,
          one_div_lt_one_div_of_lt hξ1 (by linarith [hξ.2] : ξ + 1 < 2 * n)]
      have h2 : (1 / 4) * (1 / n) * Real.log (n / m) ≤ 1 / (2 * n) := by
        calc (1 / 4) * (1 / n) * Real.log (n / m) ≤ (1 / 4) * (1 / n) * 2 := by gcongr; linarith
          _ = 1 / (2 * n) := by ring
      rw [show (1 / 4) * ((n - 2 * m) / n) * Real.log (n / m) =
        (n - 2 * m) * ((1 / 4) * (1 / n) * Real.log (n / m)) by ring]
      exact mul_le_mul_of_nonneg_left (h2.trans h1.le) hn2m.le
    · have h1 : logFactDeriv2 ξ < 8 / n := by
        have ha : 1 / (ξ + 1) < 1 / m := one_div_lt_one_div_of_lt hm_pos (by linarith [hξ.1])
        have hb : 1 / (ξ + 1) ^ 2 < 1 / m :=
          one_div_lt_one_div_of_lt hm_pos (by nlinarith [hξ.1] : m < (ξ + 1) ^ 2)
        have hc : 2 / m ≤ 8 / n := by rw [div_le_div_iff₀ hm_pos hn_pos]; linarith
        unfold logFactDeriv2; linarith [trigamma_lt hξ1, show 1 / m + 1 / m = 2 / m by ring]
      have h2 : 8 / n ≤ 16 * (1 / n) * Real.log (n / m) := by
        calc 8 / n = 16 * (1 / n) * (1 / 2) := by ring
          _ ≤ 16 * (1 / n) * Real.log (n / m) := by gcongr; linarith
      rw [show 16 * ((n - 2 * m) / n) * Real.log (n / m) =
        (n - 2 * m) * (16 * (1 / n) * Real.log (n / m)) by ring]
      exact mul_le_mul_of_nonneg_left (h1.le.trans h2) hn2m.le
  · push Not at h4m
    have hl_gt : 2 * Real.log 2 < Real.log (n / m) := by
      linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 4) ((lt_div_iff₀ hm_pos).mpr h4m)]
    have hl_eq := Real.log_div hn_pos.ne' hm_pos.ne'
    have hfr_gt : (1 / 2 : ℝ) < (n - 2 * m) / n := (lt_div_iff₀ hn_pos).mpr (by linarith)
    have hfr_lt : (n - 2 * m) / n < 1 := (div_lt_one hn_pos).mpr (by linarith)
    have hm_app := logFactDeriv_approx hm_pos
    have hnm_app := logFactDeriv_approx (by linarith : 0 < n - m)
    have h1m : 1 / m ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hm
    refine ⟨?_, ?_⟩
    · have h1 : Real.log ((3 / 4 : ℝ) * n) < Real.log (n - m) :=
        Real.log_lt_log (by positivity) (by linarith)
      have h2 : 1 / (n - m) < 1 / 30 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
      have h3 : -(1 / 3 : ℝ) ≤ Real.log (3 / 4) := by
        have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
        norm_num at h; linarith
      have hbig : (1 / 2 : ℝ) * Real.log (n / m) < logFactDeriv (n - m) - logFactDeriv m := by
        linarith [hnm_app.1, hm_app.2.2.2, Real.log_mul (by norm_num : (3 / 4 : ℝ) ≠ 0) hn_pos.ne']
      nlinarith
    · have h1 : Real.log (n - m + 1) < Real.log n := Real.log_lt_log (by linarith) (by linarith)
      have hsmall : logFactDeriv (n - m) - logFactDeriv m < 2 * Real.log (n / m) := by
        linarith [hnm_app.2.2.1, hm_app.1]
      nlinarith
lemma prop2_1_deriv1 {t m : ℝ} (ht : 1 < t) (hm : 10 ≤ m) (h2m : 2 * m ≤ curve t m) :
    (1 / 72) * (curve t m - 2 * m) * (Real.log t / m ^ 2) ≤ -curveDeriv t m ∧
    -curveDeriv t m ≤ 128 * (curve t m - 2 * m) * (Real.log t / m ^ 2) := by
  set n := curve t m
  have ⟨hm_pos, hn_pos, hn2m⟩ : 0 < m ∧ 0 < n ∧ 0 ≤ n - 2 * m :=
    ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨hlog_lo, hlog_hi, _, _⟩ := prop2_1_size ht hm h2m
  obtain ⟨hden_lo, hden_hi⟩ := prop2_1_denom hm h2m
  obtain ⟨hnum_lo, hnum_hi⟩ := prop2_1_deriv1_num hm h2m
  have hden_pos : 0 < logFactDeriv n - logFactDeriv (n - m) := curve_denom_pos ht hm_pos
  have hlog_pos : 0 < Real.log (n / m) := Real.log_pos ((one_lt_div hm_pos).mpr (by linarith))
  rw [show -curveDeriv t m =
      (logFactDeriv (n - m) - logFactDeriv m) / (logFactDeriv n - logFactDeriv (n - m)) by
    unfold curveDeriv; ring]
  refine ⟨?_, ?_⟩
  · refine (?_ : _ ≤ (1 / 12) * ((n - 2 * m) / m) * Real.log (n / m)).trans
      ((le_div_iff₀ hden_pos).mpr ?_)
    · rw [show (1 / 72) * (n - 2 * m) * (Real.log t / m ^ 2) =
        (1 / 12) * ((n - 2 * m) / m) * ((1 / 6) * (Real.log t / m)) by ring]
      gcongr; linarith
    · calc (1 / 12) * ((n - 2 * m) / m) * Real.log (n / m) *
              (logFactDeriv n - logFactDeriv (n - m))
          ≤ (1 / 12) * ((n - 2 * m) / m) * Real.log (n / m) * (3 * m / n) := by gcongr
        _ = (1 / 4) * ((n - 2 * m) / n) * Real.log (n / m) := by field_simp; ring
        _ ≤ logFactDeriv (n - m) - logFactDeriv m := hnum_lo
  · refine ((div_le_iff₀ hden_pos).mpr ?_).trans
      (?_ : 32 * ((n - 2 * m) / m) * Real.log (n / m) ≤ _)
    · calc logFactDeriv (n - m) - logFactDeriv m
          ≤ 16 * ((n - 2 * m) / n) * Real.log (n / m) := hnum_hi
        _ = 32 * ((n - 2 * m) / m) * Real.log (n / m) * (m / (2 * n)) := by field_simp; ring
        _ ≤ 32 * ((n - 2 * m) / m) * Real.log (n / m) *
              (logFactDeriv n - logFactDeriv (n - m)) := by gcongr
    · rw [show 128 * (n - 2 * m) * (Real.log t / m ^ 2) =
        32 * ((n - 2 * m) / m) * (4 * (Real.log t / m)) by ring]
      gcongr; linarith
lemma prop2_1_logFactDeriv_diff {n m : ℝ} (hm : 10 ≤ m) (h2m : 2 * m ≤ n) :
    (1 / 2) * Real.log (n / m) < logFactDeriv n - logFactDeriv m ∧
    logFactDeriv n - logFactDeriv m < 2 * Real.log (n / m) := by
  have ⟨hm_pos, hn_pos⟩ : 0 < m ∧ 0 < n := ⟨by linarith, by linarith⟩
  have hl_ge : (0.693 : ℝ) < Real.log (n / m) :=
    log_two_bounds.1.trans_le (log_div_ge_log2 hm_pos h2m)
  have hl_eq := Real.log_div hn_pos.ne' hm_pos.ne'
  have hn_app := logFactDeriv_approx hn_pos; have hm_app := logFactDeriv_approx hm_pos
  have h1n : 1 / n ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h1m : 1 / m ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hm
  exact ⟨by linarith [hn_app.1, hm_app.2.2.2], by linarith [hn_app.2.2.2, hm_app.1]⟩
lemma prop2_1_trigamma_diff {n m : ℝ} (hm : 10 ≤ m) (h2m : 2 * m ≤ n) :
    m / (2 * n ^ 2) < logFactDeriv2 (n - m) - logFactDeriv2 n ∧
    logFactDeriv2 (n - m) - logFactDeriv2 n < 5 * m / n ^ 2 := by
  have ⟨hm_pos, hn_ge20, hn_pos⟩ : 0 < m ∧ 20 ≤ n ∧ 0 < n :=
    ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_mul_sub (by linarith : n - m < n)
    fun _ hx => hasDerivAt_logFactDeriv2 (by linarith [hx.1])
  rw [show logFactDeriv2 (n - m) - logFactDeriv2 n = m * (-logFactDeriv3 ξ) by
    rw [show n - (n - m) = m by ring] at hEq; linarith]
  have ⟨hξ1, hξ_lo, hξ_hi⟩ : 0 < ξ + 1 ∧ n / 2 < ξ ∧ ξ < n :=
    ⟨by linarith [hξ.1], by linarith [hξ.1], hξ.2⟩
  have hlo : 1 / (2 * n ^ 2) < -logFactDeriv3 ξ := by
    unfold logFactDeriv3
    linarith [inv_sq_lt_neg_tetragamma hξ1,
      one_div_lt_one_div_of_lt (by positivity) (by nlinarith : (ξ + 1) ^ 2 < 2 * n ^ 2)]
  have hhi : -logFactDeriv3 ξ < 5 / n ^ 2 := by
    have h2 : 1 / (ξ + 1) ^ 2 < 4 / n ^ 2 := by
      linarith [one_div_lt_one_div_of_lt (by positivity) (by nlinarith : (n / 2) ^ 2 < (ξ + 1) ^ 2),
        show 1 / (n / 2) ^ 2 = 4 / n ^ 2 by field_simp; ring]
    have hcb : 2 * n ^ 2 < (ξ + 1) ^ 3 :=
      (by nlinarith : 2 * n ^ 2 < (n / 2) ^ 3).trans
        (pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num))
    have h3 : 2 / (ξ + 1) ^ 3 < 1 / n ^ 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    unfold logFactDeriv3
    linarith [neg_tetragamma_lt hξ1, show 4 / n ^ 2 + 1 / n ^ 2 = 5 / n ^ 2 by ring]
  exact ⟨by linarith [mul_lt_mul_of_pos_left hlo hm_pos,
      show m * (1 / (2 * n ^ 2)) = m / (2 * n ^ 2) by ring],
    by linarith [mul_lt_mul_of_pos_left hhi hm_pos, show m * (5 / n ^ 2) = 5 * m / n ^ 2 by ring]⟩
lemma logFactDeriv2_lt_two_div {x : ℝ} (hx : 1 ≤ x) : logFactDeriv2 x < 2 / x := by
  unfold logFactDeriv2; have hx0 : 0 < x := by linarith
  linarith [trigamma_lt (by linarith : 0 < x + 1),
    one_div_lt_one_div_of_lt hx0 (by linarith : x < x + 1),
    one_div_lt_one_div_of_lt hx0 (by nlinarith : x < (x + 1) ^ 2),
    show 1 / x + 1 / x = 2 / x by ring]
lemma prop2_1_deriv2 {t m : ℝ} (ht : 1 < t) (hm : 10 ≤ m) (h2m : 2 * m ≤ curve t m) :
    (1 / 7776) * curve t m * (Real.log t / m ^ 2) ^ 2 < curveDeriv2 t m ∧
    curveDeriv2 t m < 17920 * curve t m * (Real.log t / m ^ 2) ^ 2 := by
  set n := curve t m; set D := logFactDeriv n - logFactDeriv (n - m)
  have ⟨hm_pos, hn_pos⟩ : 0 < m ∧ 0 < n := ⟨by linarith only [hm], by linarith only [hm, h2m]⟩
  obtain ⟨hlog_lo, hlog_hi, _, _⟩ := prop2_1_size ht hm h2m
  obtain ⟨hD_lo, hD_hi⟩ := prop2_1_denom hm h2m
  obtain ⟨hLnm_lo, hLnm_hi⟩ := prop2_1_logFactDeriv_diff hm h2m
  obtain ⟨htrig_lo, htrig_hi⟩ := prop2_1_trigamma_diff hm h2m
  have hD_pos := curve_denom_pos ht hm_pos; have hltm_pos := div_pos (Real.log_pos ht) hm_pos
  have hl_ge : (0.693 : ℝ) < Real.log (n / m) :=
    log_two_bounds.1.trans_le (log_div_ge_log2 hm_pos h2m)
  have hlog_pos : 0 < Real.log (n / m) := by linarith only [hl_ge]
  set T1 := D ^ 2 * logFactDeriv2 m
  set T2 := (logFactDeriv n - logFactDeriv m) ^ 2 * (logFactDeriv2 (n - m) - logFactDeriv2 n)
  set T3 := logFactDeriv2 n *
    ((logFactDeriv n - logFactDeriv m) ^ 2 - (logFactDeriv (n - m) - logFactDeriv m) ^ 2)
  have hEq : curveDeriv2 t m = (T1 + T2 + T3) / D ^ 3 := by
    unfold curveDeriv2; dsimp only [n, D, T1, T2, T3]; ring
  have hT1_pos : 0 < T1 :=
    mul_pos (sq_pos_of_pos hD_pos) (logFactDeriv2_pos (by linarith only [hm]))
  have hmn2 : 0 < m / n ^ 2 := by positivity
  have hT1_hi : T1 < 72 * (m / n ^ 2) * Real.log (n / m) ^ 2 := by
    have h1 : T1 < (3 * m / n) ^ 2 * (2 / m) :=
      mul_lt_mul'' (by nlinarith only [hD_pos, hD_hi])
        (logFactDeriv2_lt_two_div (by linarith only [hm]))
        (sq_nonneg D) (logFactDeriv2_pos (by linarith only [hm])).le
    have h2 : (3 * m / n) ^ 2 * (2 / m) = 18 * (m / n ^ 2) := by field_simp; ring
    have h3 : (1 / 4 : ℝ) < Real.log (n / m) ^ 2 := by nlinarith only [hl_ge]
    nlinarith only [h1, h2, h3, hmn2]
  have hT2_lo : (1 / 8) * (m / n ^ 2) * Real.log (n / m) ^ 2 < T2 := by
    have h1 : ((1 / 2) * Real.log (n / m)) ^ 2 * (m / (2 * n ^ 2)) < T2 :=
      mul_lt_mul'' (by nlinarith only [hLnm_lo, hlog_pos]) htrig_lo (by positivity) (by positivity)
    have h2 : ((1 / 2) * Real.log (n / m)) ^ 2 * (m / (2 * n ^ 2)) =
        (1 / 8) * (m / n ^ 2) * Real.log (n / m) ^ 2 := by ring
    linarith only [h1, h2]
  have hT2_hi : T2 < 20 * (m / n ^ 2) * Real.log (n / m) ^ 2 := by
    have h1 : T2 < (2 * Real.log (n / m)) ^ 2 * (5 * m / n ^ 2) :=
      mul_lt_mul'' (by nlinarith only [hLnm_lo, hLnm_hi, hlog_pos]) htrig_hi
        (sq_nonneg _) (lt_trans (by positivity) htrig_lo).le
    have h2 : (2 * Real.log (n / m)) ^ 2 * (5 * m / n ^ 2) =
        20 * (m / n ^ 2) * Real.log (n / m) ^ 2 := by ring
    linarith only [h1, h2]
  have hA_nn : 0 ≤ logFactDeriv (n - m) - logFactDeriv m :=
    sub_nonneg.mpr <| logFactDeriv_le_of_le (by linarith only [hm]) (by linarith only [h2m])
  have hT3_pos : 0 < T3 := by
    have hB : logFactDeriv (n - m) - logFactDeriv m < logFactDeriv n - logFactDeriv m := by
      linarith only [hD_pos]
    exact mul_pos (logFactDeriv2_pos (by linarith only [hn_pos])) (by nlinarith only [hA_nn, hB])
  have hT3_hi : T3 < 48 * (m / n ^ 2) * Real.log (n / m) ^ 2 := by
    set S := logFactDeriv n + logFactDeriv (n - m) - 2 * logFactDeriv m
    have hS_pos : 0 < S := by linarith only [hA_nn, hD_pos]
    have hp1 := mul_lt_mul'' (by linarith only [hD_pos, hLnm_hi] : S < 4 * Real.log (n / m))
      hD_hi hS_pos.le hD_pos.le
    have h1 : T3 < (2 / n) * (4 * Real.log (n / m) * (3 * m / n)) := by
      rw [show T3 = logFactDeriv2 n * (S * D) by dsimp only [T3, S, D]; ring]
      exact mul_lt_mul'' (logFactDeriv2_lt_two_div (by linarith only [hm, h2m])) hp1
        (logFactDeriv2_pos (by linarith only [hn_pos])).le (mul_pos hS_pos hD_pos).le
    have h2 : (2 / n) * (4 * Real.log (n / m) * (3 * m / n)) =
        24 * (m / n ^ 2) * Real.log (n / m) := by ring
    have h3 : Real.log (n / m) < 2 * Real.log (n / m) ^ 2 := by nlinarith only [hl_ge]
    nlinarith only [h1, h2, h3, hmn2]
  rw [hEq]
  have hD3_lo : (m / (2 * n)) ^ 3 < D ^ 3 := pow_lt_pow_left₀ hD_lo (by positivity) (by norm_num)
  have hD3_hi : D ^ 3 < (3 * m / n) ^ 3 := pow_lt_pow_left₀ hD_hi hD_pos.le (by norm_num)
  refine ⟨(lt_div_iff₀ (pow_pos hD_pos 3)).mpr ?_, (div_lt_iff₀ (pow_pos hD_pos 3)).mpr ?_⟩
  · have h1 : (1 / 7776) * n * (Real.log t / m ^ 2) ^ 2 <
        (1 / 216) * (n / m ^ 2) * Real.log (n / m) ^ 2 := by
      rw [show (1 / 7776) * n * (Real.log t / m ^ 2) ^ 2 =
          (1 / 7776) * (n / m ^ 2) * (Real.log t / m) ^ 2 by ring,
        show (1 / 216) * (n / m ^ 2) * Real.log (n / m) ^ 2 =
          (1 / 7776) * (n / m ^ 2) * (6 * Real.log (n / m)) ^ 2 by ring]
      exact mul_lt_mul_of_pos_left (by nlinarith only [hlog_hi, hltm_pos]) (by positivity)
    have h2 : (1 / 216) * (n / m ^ 2) * Real.log (n / m) ^ 2 * (3 * m / n) ^ 3 =
        (1 / 8) * (m / n ^ 2) * Real.log (n / m) ^ 2 := by field_simp; ring
    have h3 := mul_lt_mul'' h1 hD3_hi (by positivity) (pow_nonneg hD_pos.le 3)
    linarith only [hT1_pos, hT2_lo, hT3_pos, h2, h3]
  · have hsum_hi : T1 + T2 + T3 < 140 * (m / n ^ 2) * Real.log (n / m) ^ 2 := by
      linarith only [hT1_hi, hT2_hi, hT3_hi]
    have h1 : 1120 * (n / m ^ 2) * Real.log (n / m) ^ 2 <
        17920 * n * (Real.log t / m ^ 2) ^ 2 := by
      rw [show 1120 * (n / m ^ 2) * Real.log (n / m) ^ 2 =
          17920 * (n / m ^ 2) * ((1 / 4) * Real.log (n / m)) ^ 2 by ring,
        show 17920 * n * (Real.log t / m ^ 2) ^ 2 =
          17920 * (n / m ^ 2) * (Real.log t / m) ^ 2 by ring]
      exact mul_lt_mul_of_pos_left (by nlinarith only [hlog_lo, hlog_pos]) (by positivity)
    have h2 : 140 * (m / n ^ 2) * Real.log (n / m) ^ 2 =
        1120 * (n / m ^ 2) * Real.log (n / m) ^ 2 * (m / (2 * n)) ^ 3 := by field_simp; ring
    have h3 := mul_lt_mul'' h1 hD3_lo (by positivity) (by positivity)
    linarith only [hsum_hi, h2, h3]
end SingmastersConjecture.Analytic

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

/-!
# The Implicit Binomial Curve `f_t(m)` and Proposition 2.1

For fixed real `t > 1` and `m > 0`, this module defines the smooth log-binomial function
`binomLog n m = logFact n - logFact m - logFact (n - m)` and its unique implicit solution
`curve t m > m` satisfying `binomLog (curve t m) m = log t`, corresponding to `f_t(m)` in
Section 2 of Matomäki–Radziwiłł–Shao–Tao–Teräväinen (arXiv:2106.03335).

We establish:
- Exact first and second derivatives `curveDeriv` and `curveDeriv2` (equations (2.9) and Section 2);
- Global strict convexity (`0 < curveDeriv2 t m`) and monotonicity in the entire left half
  `0 < m ≤ curve t m / 2`;
- **Proposition 2.1** (`prop2_1_size`, `prop2_1_deriv1`, `prop2_1_deriv2`) with explicit constants
  for all `t > 1`, `m ≥ 10`, and `2 * m ≤ curve t m`.
-/

@[expose] public section

open Real Filter Topology

namespace SingmastersConjecture.Analytic

/-! ## The Smooth Log-Binomial Function `binomLog` -/

/-- Smooth real log-binomial `binomLog n m = log Γ(n + 1) - log Γ(m + 1) - log Γ(n - m + 1)`. -/
noncomputable def binomLog (n m : ℝ) : ℝ :=
  logFact n - logFact m - logFact (n - m)

lemma binomLog_self (m : ℝ) : binomLog m m = 0 := by
  simp [binomLog, logFact_zero]

lemma binomLog_nat {n m : ℕ} (hmn : m ≤ n) :
    binomLog (n : ℝ) (m : ℝ) = Real.log (n.choose m : ℝ) := by
  unfold binomLog
  have hsub : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hmn
  rw [← hsub, logFact_nat n, logFact_nat m, logFact_nat (n - m)]
  have hmul : (n.choose m : ℝ) * (m.factorial : ℝ) * ((n - m).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
  have hc_pos : (0 : ℝ) < (n.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmn)
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hnm_pos : (0 : ℝ) < ((n - m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (n - m))
  have hlog : Real.log (n.factorial : ℝ) =
      Real.log (n.choose m : ℝ) + Real.log (m.factorial : ℝ) +
        Real.log ((n - m).factorial : ℝ) := by
    rw [← hmul, Real.log_mul (mul_ne_zero hc_pos.ne' hm_pos.ne') hnm_pos.ne',
      Real.log_mul hc_pos.ne' hm_pos.ne']
  linarith

lemma hasDerivAt_binomLog_left {n m : ℝ} (hn : -1 < n) (hnm : m - 1 < n) :
    HasDerivAt (fun x => binomLog x m) (logFactDeriv n - logFactDeriv (n - m)) n := by
  have h1 : HasDerivAt logFact (logFactDeriv n) n := hasDerivAt_logFact hn
  have h2 : HasDerivAt (fun x => logFact (x - m)) (logFactDeriv (n - m)) n := by
    have h := (hasDerivAt_logFact (by linarith : -1 < n - m)).comp n ((hasDerivAt_id n).sub_const m)
    rw [mul_one] at h
    exact h
  have h3 := (h1.sub_const (logFact m)).fun_sub h2
  exact h3

lemma hasDerivAt_binomLog_right {n m : ℝ} (hm : -1 < m) (hnm : -1 < n - m) :
    HasDerivAt (fun x => binomLog n x) (-logFactDeriv m + logFactDeriv (n - m)) m := by
  have h1 : HasDerivAt logFact (logFactDeriv m) m := hasDerivAt_logFact hm
  have h2 : HasDerivAt (fun x => logFact (n - x)) (-logFactDeriv (n - m)) m := by
    have hsub : HasDerivAt (fun x => n - x) (-1) m := by
      have := (hasDerivAt_id m).const_sub n
      simpa using this
    have h := (hasDerivAt_logFact hnm).comp m hsub
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    ring
  have h3 := (h1.const_sub (logFact n)).fun_sub h2
  refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  ring

lemma binomLog_strictMonoOn_left {m : ℝ} (hm : 0 < m) :
    StrictMonoOn (fun x => binomLog x m) (Set.Ici m) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici m) ?_ ?_
  · intro x hx
    have hxm : m ≤ x := Set.mem_Ici.mp hx
    exact (hasDerivAt_binomLog_left (by linarith) (by linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hxm : m < x := Set.mem_Ioi.mp hx
    rw [(hasDerivAt_binomLog_left (by linarith) (by linarith)).deriv]
    exact sub_pos.mpr (logFactDeriv_strictMonoOn
      (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) (by linarith))

/-! ## Existence, Uniqueness, and Definition of `curve t m` -/

lemma exists_unique_curve {t m : ℝ} (ht : 1 < t) (hm : 0 < m) :
    ∃! n : ℝ, m ≤ n ∧ binomLog n m = Real.log t := by
  have hlogt_pos : 0 < Real.log t := Real.log_pos ht
  set R : ℝ := Real.exp ((Real.log t + logFact m) / m + 1) with hR_def
  have hR_pos : 0 < R := Real.exp_pos _
  set N : ℝ := m + R with hN_def
  have hN_gt : m < N := by linarith
  have hbinom_N : Real.log t < binomLog N m := by
    have hcont : ContinuousOn logFact (Set.Icc (N - m) N) := fun x hx => by
      have : -1 < x := by linarith [hx.1]
      exact (hasDerivAt_logFact this).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo (N - m) N, HasDerivAt logFact (logFactDeriv x) x := fun x hx =>
      hasDerivAt_logFact (by linarith [hx.1])
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope logFact logFactDeriv
      (by linarith : N - m < N) hcont hdiff
    have hξ_gt : R < ξ := by linarith [hξ.1]
    have hξ1_gt1 : 1 < ξ + 1 := by linarith
    have hdig : Real.log (ξ + 1) - 1 < logFactDeriv ξ := by
      have h1 := lt_digamma (by linarith : 0 < ξ + 1)
      have h2 : 1 / (2 * (ξ + 1)) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have h3 : 1 / (12 * (ξ + 1) ^ 2) < 1 / 12 := by
        have hsq : (1 : ℝ) < (ξ + 1) ^ 2 := by nlinarith
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      unfold logFactDeriv
      linarith
    have hlogξ : (Real.log t + logFact m) / m + 1 < Real.log (ξ + 1) := by
      have hlt : R < ξ + 1 := by linarith
      have := Real.log_lt_log hR_pos hlt
      rwa [hR_def, Real.log_exp] at this
    have hslope' : (logFact N - logFact (N - m)) / m = logFactDeriv ξ := by
      have hsub : N - (N - m) = m := by ring
      rw [hsub] at hslope
      exact hslope.symm
    have hgt : (Real.log t + logFact m) / m < (logFact N - logFact (N - m)) / m := by linarith
    have hmul := (div_lt_div_iff_of_pos_right hm).mp hgt
    unfold binomLog
    linarith
  have hcontN : ContinuousOn (fun x => binomLog x m) (Set.Icc m N) := fun x hx =>
    (hasDerivAt_binomLog_left
      (by linarith [hx.1]) (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hmem : Real.log t ∈ Set.Icc (binomLog m m) (binomLog N m) := by
    rw [binomLog_self]
    exact ⟨hlogt_pos.le, hbinom_N.le⟩
  obtain ⟨n, hn_mem, hn_eq⟩ := intermediate_value_Icc hN_gt.le hcontN hmem
  refine ⟨n, ⟨hn_mem.1, hn_eq⟩, ?_⟩
  rintro n' ⟨hn'_ge, hn'_eq⟩
  exact (binomLog_strictMonoOn_left hm).injOn
    (Set.mem_Ici.mpr hn'_ge) (Set.mem_Ici.mpr hn_mem.1) (hn'_eq.trans hn_eq.symm)

/-- The implicit curve `f_t(m)` solving `binomLog (curve t m) m = log t` with `curve t m > m`
for `t > 1` and `m > 0`. -/
noncomputable def curve (t m : ℝ) : ℝ :=
  if h : 1 < t ∧ 0 < m then Classical.choose (exists_unique_curve h.1 h.2).exists else 0

lemma curve_ge {t m : ℝ} (ht : 1 < t) (hm : 0 < m) : m ≤ curve t m := by
  unfold curve
  rw [dif_pos ⟨ht, hm⟩]
  exact (Classical.choose_spec (exists_unique_curve ht hm).exists).1

lemma binomLog_curve {t m : ℝ} (ht : 1 < t) (hm : 0 < m) :
    binomLog (curve t m) m = Real.log t := by
  unfold curve
  rw [dif_pos ⟨ht, hm⟩]
  exact (Classical.choose_spec (exists_unique_curve ht hm).exists).2

lemma curve_gt {t m : ℝ} (ht : 1 < t) (hm : 0 < m) : m < curve t m := by
  rcases eq_or_lt_of_le (curve_ge ht hm) with heq | hlt
  · exfalso
    have h1 := binomLog_curve ht hm
    rw [← heq, binomLog_self] at h1
    linarith [Real.log_pos ht]
  · exact hlt

lemma curve_unique {t m n : ℝ} (ht : 1 < t) (hm : 0 < m) (hmn : m ≤ n)
    (heq : binomLog n m = Real.log t) : n = curve t m := by
  exact (binomLog_strictMonoOn_left hm).injOn
    (Set.mem_Ici.mpr hmn) (Set.mem_Ici.mpr (curve_ge ht hm))
    (heq.trans (binomLog_curve ht hm).symm)

lemma curve_nat_eq {t n m : ℕ} (ht : 2 ≤ t) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hch : n.choose m = t) : curve (t : ℝ) (m : ℝ) = (n : ℝ) := by
  have ht1 : (1 : ℝ) < (t : ℝ) := by exact_mod_cast (show 1 < t by omega)
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  symm
  refine curve_unique ht1 hm0 hmnR ?_
  rw [binomLog_nat hmn, hch]

/-! ## Continuity and First Two Derivatives of `curve t` -/

lemma continuousAt_curve {t m₀ : ℝ} (ht : 1 < t) (hm₀ : 0 < m₀) :
    ContinuousAt (curve t) m₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set n₀ : ℝ := curve t m₀
  have hgt : m₀ < n₀ := curve_gt ht hm₀
  set η : ℝ := min (ε / 2) ((n₀ - m₀) / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  have hη_le1 : η ≤ ε / 2 := min_le_left _ _
  have hη_le2 : η ≤ (n₀ - m₀) / 2 := min_le_right _ _
  have hlo_lt : binomLog (n₀ - η) m₀ < Real.log t := by
    rw [← binomLog_curve ht hm₀]
    exact binomLog_strictMonoOn_left hm₀
      (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr hgt.le) (by linarith)
  have hhi_gt : Real.log t < binomLog (n₀ + η) m₀ := by
    rw [← binomLog_curve ht hm₀]
    exact binomLog_strictMonoOn_left hm₀
      (Set.mem_Ici.mpr hgt.le) (Set.mem_Ici.mpr (by linarith)) (by linarith)
  have hcont_lo : ContinuousAt (fun x => binomLog (n₀ - η) x) m₀ :=
    (hasDerivAt_binomLog_right (by linarith) (by linarith)).continuousAt
  have hcont_hi : ContinuousAt (fun x => binomLog (n₀ + η) x) m₀ :=
    (hasDerivAt_binomLog_right (by linarith) (by linarith)).continuousAt
  have hev_lo : ∀ᶠ x in 𝓝 m₀, binomLog (n₀ - η) x < Real.log t :=
    hcont_lo.eventually (Iio_mem_nhds hlo_lt)
  have hev_hi : ∀ᶠ x in 𝓝 m₀, Real.log t < binomLog (n₀ + η) x :=
    hcont_hi.eventually (Ioi_mem_nhds hhi_gt)
  rw [Metric.eventually_nhds_iff] at hev_lo hev_hi
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hev_lo
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hev_hi
  set δ : ℝ := min (min δ₁ δ₂) (min (m₀ / 2) ((n₀ - η - m₀) / 2))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos hδ₂_pos) (lt_min (by linarith) (by linarith))
  refine ⟨δ, hδ_pos, fun {m} hm_dist => ?_⟩
  have hm_abs : |m - m₀| < δ := by simpa [Real.dist_eq] using hm_dist
  have hm_d1 : dist m m₀ < δ₁ :=
    lt_of_lt_of_le hm_dist (le_trans (min_le_left _ _) (min_le_left _ _))
  have hm_d2 : dist m m₀ < δ₂ :=
    lt_of_lt_of_le hm_dist (le_trans (min_le_left _ _) (min_le_right _ _))
  have hδ_m₀ : δ ≤ m₀ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_gap : δ ≤ (n₀ - η - m₀) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hm_bounds := abs_lt.mp hm_abs
  have hm_pos : 0 < m := by linarith
  have hm_le_lo : m ≤ n₀ - η := by linarith
  have hm_le_hi : m ≤ n₀ + η := by linarith
  have h1 : binomLog (n₀ - η) m < binomLog (curve t m) m := by
    rw [binomLog_curve ht hm_pos]; exact hδ₁ hm_d1
  have h2 : binomLog (curve t m) m < binomLog (n₀ + η) m := by
    rw [binomLog_curve ht hm_pos]; exact hδ₂ hm_d2
  have hmono := binomLog_strictMonoOn_left hm_pos
  have hlt1 : n₀ - η < curve t m := by
    by_contra hc
    push Not at hc
    rcases eq_or_lt_of_le hc with heq | hlt
    · rw [heq] at h1; exact lt_irrefl _ h1
    · exact lt_asymm h1 (hmono (Set.mem_Ici.mpr (curve_ge ht hm_pos))
        (Set.mem_Ici.mpr hm_le_lo) hlt)
  have hlt2 : curve t m < n₀ + η := by
    by_contra hc
    push Not at hc
    rcases eq_or_lt_of_le hc with heq | hlt
    · rw [heq] at h2; exact lt_irrefl _ h2
    · exact lt_asymm h2 (hmono (Set.mem_Ici.mpr hm_le_hi)
        (Set.mem_Ici.mpr (curve_ge ht hm_pos)) hlt)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- First derivative formula (2.9) for `curve t`:
`f'_t(m) = (ψ(m + 1) - ψ(n - m + 1)) / (ψ(n + 1) - ψ(n - m + 1))`. -/
noncomputable def curveDeriv (t m : ℝ) : ℝ :=
  (logFactDeriv m - logFactDeriv (curve t m - m)) /
    (logFactDeriv (curve t m) - logFactDeriv (curve t m - m))

/-- Second derivative formula for `curve t` (Section 2, lines 420–424 of arXiv:2106.03335). -/
noncomputable def curveDeriv2 (t m : ℝ) : ℝ :=
  let n := curve t m
  let d := logFactDeriv n - logFactDeriv (n - m)
  ((logFactDeriv n - logFactDeriv (n - m)) ^ 2 * logFactDeriv2 m +
   (logFactDeriv n - logFactDeriv m) ^ 2 * logFactDeriv2 (n - m) -
   (logFactDeriv (n - m) - logFactDeriv m) ^ 2 * logFactDeriv2 n) / d ^ 3

lemma curve_denom_pos {t m : ℝ} (ht : 1 < t) (hm : 0 < m) :
    0 < logFactDeriv (curve t m) - logFactDeriv (curve t m - m) := by
  have hgt : m < curve t m := curve_gt ht hm
  exact sub_pos.mpr (logFactDeriv_strictMonoOn
    (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) (by linarith))

lemma hasDerivAt_curve {t m₀ : ℝ} (ht : 1 < t) (hm₀ : 0 < m₀) :
    HasDerivAt (curve t) (curveDeriv t m₀) m₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  set n₀ : ℝ := curve t m₀
  have hgt : m₀ < n₀ := curve_gt ht hm₀
  have hcont : ContinuousAt (curve t) m₀ := continuousAt_curve ht hm₀
  have hcont_sub : ContinuousAt (fun m => curve t m - m) m₀ := hcont.sub continuousAt_id
  let A : ℝ → ℝ := fun m => dslope logFact n₀ (curve t m)
  let B : ℝ → ℝ := fun m => dslope logFact m₀ m
  let C : ℝ → ℝ := fun m => dslope logFact (n₀ - m₀) (curve t m - m)
  have hd_n₀ : deriv logFact n₀ = logFactDeriv n₀ := (hasDerivAt_logFact (by linarith)).deriv
  have hd_m₀ : deriv logFact m₀ = logFactDeriv m₀ := (hasDerivAt_logFact (by linarith)).deriv
  have hd_nm₀ : deriv logFact (n₀ - m₀) = logFactDeriv (n₀ - m₀) :=
    (hasDerivAt_logFact (by linarith)).deriv
  have hA : Tendsto A (𝓝 m₀) (𝓝 (logFactDeriv n₀)) := by
    have hc : ContinuousAt (dslope logFact n₀) n₀ :=
      continuousAt_dslope_same.mpr (hasDerivAt_logFact (by linarith)).differentiableAt
    have htend : Tendsto A (𝓝 m₀) (𝓝 (dslope logFact n₀ n₀)) := hc.tendsto.comp hcont.tendsto
    simpa [dslope_same, hd_n₀] using htend
  have hB : Tendsto B (𝓝 m₀) (𝓝 (logFactDeriv m₀)) := by
    have hc : ContinuousAt (dslope logFact m₀) m₀ :=
      continuousAt_dslope_same.mpr (hasDerivAt_logFact (by linarith)).differentiableAt
    simpa [B, dslope_same, hd_m₀] using hc.tendsto
  have hC : Tendsto C (𝓝 m₀) (𝓝 (logFactDeriv (n₀ - m₀))) := by
    have hc : ContinuousAt (dslope logFact (n₀ - m₀)) (n₀ - m₀) :=
      continuousAt_dslope_same.mpr (hasDerivAt_logFact (by linarith)).differentiableAt
    have htend : Tendsto C (𝓝 m₀) (𝓝 (dslope logFact (n₀ - m₀) (n₀ - m₀))) :=
      hc.tendsto.comp hcont_sub.tendsto
    simpa [dslope_same, hd_nm₀] using htend
  have hden_pos : 0 < logFactDeriv n₀ - logFactDeriv (n₀ - m₀) := curve_denom_pos ht hm₀
  have hquot : Tendsto (fun m => (B m - C m) / (A m - C m)) (𝓝 m₀) (𝓝 (curveDeriv t m₀)) := by
    unfold curveDeriv
    exact (hB.sub hC).div (hA.sub hC) hden_pos.ne'
  have hquot_ne : Tendsto (fun m => (B m - C m) / (A m - C m)) (𝓝[≠] m₀) (𝓝 (curveDeriv t m₀)) :=
    hquot.mono_left nhdsWithin_le_nhds
  refine hquot_ne.congr' ?_
  have hev_pos : ∀ᶠ m in 𝓝[≠] m₀, 0 < m :=
    nhdsWithin_le_nhds (Ioi_mem_nhds hm₀)
  have hev_den : ∀ᶠ m in 𝓝[≠] m₀, A m - C m ≠ 0 :=
    nhdsWithin_le_nhds (((hA.sub hC).eventually (Ioi_mem_nhds hden_pos)).mono (fun _ h => h.ne'))
  have hev_ne : ∀ᶠ m in 𝓝[≠] m₀, m ≠ m₀ := self_mem_nhdsWithin
  filter_upwards [hev_pos, hev_den, hev_ne] with m hm_pos hden_ne hm_ne
  have hEq : binomLog (curve t m) m = binomLog n₀ m₀ := by
    rw [binomLog_curve ht hm_pos, binomLog_curve ht hm₀]
  have h1 : (curve t m - n₀) * A m = logFact (curve t m) - logFact n₀ := by
    simpa [A, smul_eq_mul] using sub_smul_dslope logFact n₀ (curve t m)
  have h2 : (m - m₀) * B m = logFact m - logFact m₀ := by
    simpa [B, smul_eq_mul] using sub_smul_dslope logFact m₀ m
  have h3 : ((curve t m - m) - (n₀ - m₀)) * C m =
      logFact (curve t m - m) - logFact (n₀ - m₀) := by
    simpa [C, smul_eq_mul] using sub_smul_dslope logFact (n₀ - m₀) (curve t m - m)
  have hlin : (A m - C m) * (curve t m - n₀) = (B m - C m) * (m - m₀) := by
    unfold binomLog at hEq
    linarith
  rw [slope_def_field]
  have hsub_ne : m - m₀ ≠ 0 := sub_ne_zero.mpr hm_ne
  rw [div_eq_div_iff hden_ne hsub_ne]
  linarith

lemma hasDerivAt_curveDeriv {t m₀ : ℝ} (ht : 1 < t) (hm₀ : 0 < m₀) :
    HasDerivAt (curveDeriv t) (curveDeriv2 t m₀) m₀ := by
  set n₀ : ℝ := curve t m₀
  have hgt : m₀ < n₀ := curve_gt ht hm₀
  have hf : HasDerivAt (curve t) (curveDeriv t m₀) m₀ := hasDerivAt_curve ht hm₀
  have hsub : HasDerivAt (fun m => curve t m - m) (curveDeriv t m₀ - 1) m₀ :=
    hf.fun_sub (hasDerivAt_id m₀)
  have hd_m : HasDerivAt logFactDeriv (logFactDeriv2 m₀) m₀ :=
    hasDerivAt_logFactDeriv (by linarith)
  have hd_n : HasDerivAt (fun m => logFactDeriv (curve t m))
      (logFactDeriv2 n₀ * curveDeriv t m₀) m₀ :=
    (hasDerivAt_logFactDeriv (by linarith)).comp m₀ hf
  have hd_nm : HasDerivAt (fun m => logFactDeriv (curve t m - m))
      (logFactDeriv2 (n₀ - m₀) * (curveDeriv t m₀ - 1)) m₀ :=
    (hasDerivAt_logFactDeriv (by linarith)).comp m₀ hsub
  have hnum := hd_m.fun_sub hd_nm
  have hden := hd_n.fun_sub hd_nm
  have hden_ne : logFactDeriv n₀ - logFactDeriv (n₀ - m₀) ≠ 0 := (curve_denom_pos ht hm₀).ne'
  have hq := hnum.fun_div hden hden_ne
  refine (hq.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  have hden_ne' : logFactDeriv (curve t m₀) - logFactDeriv (curve t m₀ - m₀) ≠ 0 := hden_ne
  unfold curveDeriv2 curveDeriv
  dsimp only [n₀]
  field_simp [hden_ne']
  ring

/-! ## Global Convexity and Monotonicity in the Left Half `2 * m ≤ curve t m` -/

lemma central_binomLog_strictMonoOn :
    StrictMonoOn (fun x => binomLog (2 * x) x) (Set.Ici 0) := by
  have hd : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun u => binomLog (2 * u) u) (2 * (logFactDeriv (2 * x) - logFactDeriv x)) x := by
    intro x hx
    have h1 : HasDerivAt (fun u => logFact (2 * u)) (logFactDeriv (2 * x) * 2) x := by
      have hm : HasDerivAt (fun u => 2 * u) 2 x := by
        simpa using (hasDerivAt_id x).const_mul 2
      exact (hasDerivAt_logFact (by linarith)).comp x hm
    have h2 : HasDerivAt logFact (logFactDeriv x) x := hasDerivAt_logFact (by linarith)
    have hcomb := (h1.fun_sub h2).fun_sub h2
    refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)).congr_deriv ?_
    · unfold binomLog
      have : 2 * u - u = u := by ring
      rw [this]
    · ring
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
  · intro x hx
    have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
    have h1 : ContinuousAt (fun u => logFact (2 * u)) x := by
      have hm : HasDerivAt (fun u : ℝ => 2 * u) 2 x := by
        simpa using (hasDerivAt_id x).const_mul 2
      exact ((hasDerivAt_logFact (by linarith)).comp x hm).continuousAt
    have h2 : ContinuousAt logFact x := (hasDerivAt_logFact (by linarith)).continuousAt
    have heq : (fun u => binomLog (2 * u) u) =
        (fun u => logFact (2 * u) - logFact u - logFact u) := by
      ext u
      unfold binomLog
      have : 2 * u - u = u := by ring
      rw [this]
    rw [heq]
    exact ((h1.sub h2).sub h2).continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    rw [(hd x hx0).deriv]
    have hlt : logFactDeriv x < logFactDeriv (2 * x) :=
      logFactDeriv_strictMonoOn (Set.mem_Ioi.mpr (by linarith))
        (Set.mem_Ioi.mpr (by linarith)) (by linarith)
    linarith

/-- If `0 < x ≤ m` and `2 * m ≤ curve t m`, then `2 * x ≤ curve t x`. -/
lemma two_mul_le_curve_of_le {t x m : ℝ} (ht : 1 < t) (hx : 0 < x) (hxm : x ≤ m)
    (h2m : 2 * m ≤ curve t m) : 2 * x ≤ curve t x := by
  have hm : 0 < m := by linarith
  have h1 : binomLog (2 * x) x ≤ binomLog (2 * m) m := by
    rcases eq_or_lt_of_le hxm with rfl | hlt
    · exact le_rfl
    · exact (central_binomLog_strictMonoOn
        (Set.mem_Ici.mpr hx.le) (Set.mem_Ici.mpr hm.le) hlt).le
  have h2 : binomLog (2 * m) m ≤ binomLog (curve t m) m := by
    rcases eq_or_lt_of_le h2m with heq | hlt
    · rw [heq]
    · exact (binomLog_strictMonoOn_left hm
        (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (curve_ge ht hm)) hlt).le
  have hle : binomLog (2 * x) x ≤ binomLog (curve t x) x := by
    rw [binomLog_curve ht hx, ← binomLog_curve ht hm]
    exact le_trans h1 h2
  by_contra hc
  push Not at hc
  have hgt := binomLog_strictMonoOn_left hx
    (Set.mem_Ici.mpr (curve_ge ht hx)) (Set.mem_Ici.mpr (by linarith)) hc
  linarith

lemma curveDeriv_nonpos {t m : ℝ} (ht : 1 < t) (hm : 0 < m) (h2m : 2 * m ≤ curve t m) :
    curveDeriv t m ≤ 0 := by
  unfold curveDeriv
  have hden : 0 < logFactDeriv (curve t m) - logFactDeriv (curve t m - m) := curve_denom_pos ht hm
  have hnum : logFactDeriv m - logFactDeriv (curve t m - m) ≤ 0 := by
    rcases eq_or_lt_of_le h2m with heq | hlt
    · have : curve t m - m = m := by linarith
      rw [this, sub_self]
    · exact sub_nonpos.mpr (logFactDeriv_strictMonoOn
        (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) (by linarith)).le
  exact div_nonpos_of_nonpos_of_nonneg hnum hden.le

/-- Global strict convexity in the entire left half: `0 < curveDeriv2 t m` whenever
`1 < t`, `0 < m`, and `2 * m ≤ curve t m`. -/
lemma curveDeriv2_pos {t m : ℝ} (ht : 1 < t) (hm : 0 < m) (h2m : 2 * m ≤ curve t m) :
    0 < curveDeriv2 t m := by
  unfold curveDeriv2
  set n : ℝ := curve t m
  set d : ℝ := logFactDeriv n - logFactDeriv (n - m)
  have hd_pos : 0 < d := curve_denom_pos ht hm
  have hpart1 : 0 < d ^ 2 * logFactDeriv2 m :=
    mul_pos (sq_pos_of_pos hd_pos) (logFactDeriv2_pos (by linarith))
  have hpart2 : 0 < (logFactDeriv n - logFactDeriv m) ^ 2 *
      (logFactDeriv2 (n - m) - logFactDeriv2 n) := by
    have h1 : 0 < logFactDeriv n - logFactDeriv m :=
      sub_pos.mpr (logFactDeriv_strictMonoOn
        (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) (by linarith))
    have h2 : 0 < logFactDeriv2 (n - m) - logFactDeriv2 n :=
      sub_pos.mpr (logFactDeriv2_strictAntiOn
        (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) (by linarith))
    exact mul_pos (sq_pos_of_pos h1) h2
  have hpart3 : 0 < logFactDeriv2 n *
      ((logFactDeriv n - logFactDeriv m) ^ 2 - (logFactDeriv (n - m) - logFactDeriv m) ^ 2) := by
    have hA : 0 ≤ logFactDeriv (n - m) - logFactDeriv m := by
      rcases eq_or_lt_of_le h2m with heq | hlt
      · have : n - m = m := by linarith
        rw [this, sub_self]
      · exact sub_nonneg.mpr (logFactDeriv_strictMonoOn
          (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) (by linarith)).le
    have hB : logFactDeriv (n - m) - logFactDeriv m < logFactDeriv n - logFactDeriv m := by
      linarith [hd_pos]
    have hsq :
        (logFactDeriv (n - m) - logFactDeriv m) ^ 2 < (logFactDeriv n - logFactDeriv m) ^ 2 := by
      nlinarith
    exact mul_pos (logFactDeriv2_pos (by linarith)) (sub_pos.mpr hsq)
  have hnum_eq :
      d ^ 2 * logFactDeriv2 m +
      (logFactDeriv n - logFactDeriv m) ^ 2 * logFactDeriv2 (n - m) -
      (logFactDeriv (n - m) - logFactDeriv m) ^ 2 * logFactDeriv2 n =
      d ^ 2 * logFactDeriv2 m +
      (logFactDeriv n - logFactDeriv m) ^ 2 * (logFactDeriv2 (n - m) - logFactDeriv2 n) +
      logFactDeriv2 n *
        ((logFactDeriv n - logFactDeriv m) ^ 2 - (logFactDeriv (n - m) - logFactDeriv m) ^ 2) := by
    ring
  have hnum_pos : 0 < d ^ 2 * logFactDeriv2 m +
      (logFactDeriv n - logFactDeriv m) ^ 2 * logFactDeriv2 (n - m) -
      (logFactDeriv (n - m) - logFactDeriv m) ^ 2 * logFactDeriv2 n := by
    linarith
  exact div_pos hnum_pos (pow_pos hd_pos 3)

lemma curveDeriv_strictMonoOn_leftHalf {t m : ℝ} (ht : 1 < t) (_hm : 0 < m)
    (h2m : 2 * m ≤ curve t m) : StrictMonoOn (curveDeriv t) (Set.Ioc 0 m) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 m) ?_ ?_
  · intro x hx
    exact (hasDerivAt_curveDeriv ht hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_curveDeriv ht hx.1).deriv]
    exact curveDeriv2_pos ht hx.1 (two_mul_le_curve_of_le ht hx.1 hx.2.le h2m)

/-- Convexity lower bound: for `0 < m' < m` and `2 * m ≤ curve t m`,
`(-curveDeriv t m) * (m - m') < curve t m' - curve t m`. -/
lemma curve_sub_gt_neg_deriv_mul {t m' m : ℝ} (ht : 1 < t) (hm' : 0 < m') (hlt : m' < m)
    (h2m : 2 * m ≤ curve t m) :
    (-curveDeriv t m) * (m - m') < curve t m' - curve t m := by
  have hm : 0 < m := lt_trans hm' hlt
  have hcont : ContinuousOn (curve t) (Set.Icc m' m) := fun x hx =>
    (continuousAt_curve ht (by linarith [hx.1])).continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo m' m, HasDerivAt (curve t) (curveDeriv t x) x := fun x hx =>
    hasDerivAt_curve ht (by linarith [hx.1])
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (curve t) (curveDeriv t) hlt hcont hdiff
  have hmono := curveDeriv_strictMonoOn_leftHalf ht hm h2m
  have hξ_lt : curveDeriv t ξ < curveDeriv t m :=
    hmono ⟨by linarith [hξ.1], hξ.2.le⟩ ⟨hm, le_rfl⟩ hξ.2
  rw [hslope, div_lt_iff₀ (sub_pos.mpr hlt)] at hξ_lt
  linarith

/-! ## Proposition 2.1: Quantitative Estimates on `f_t`, `-f'_t`, and `f''_t` -/

/-- **Proposition 2.1 (size estimate, equation (2.6))**: for `t > 1`, `m ≥ 10`, and
`2 * m ≤ curve t m`, both `(log t) / m ≍ log (n / m)` and `n ≍ m * t^(1/m)` hold with explicit
constants. -/
lemma prop2_1_size {t m : ℝ} (ht : 1 < t) (hm : 10 ≤ m) (h2m : 2 * m ≤ curve t m) :
    (1 / 4) * Real.log (curve t m / m) < Real.log t / m ∧
    Real.log t / m < 6 * Real.log (curve t m / m) ∧
    Real.exp (-3) * m * t ^ (1 / m) < curve t m ∧
    curve t m < Real.exp 1 * m * t ^ (1 / m) := by
  set n : ℝ := curve t m
  have hm_pos : 0 < m := by linarith
  have hn_ge20 : 20 ≤ n := by linarith
  have hn_pos : 0 < n := by linarith
  have hnm_ge10 : 10 ≤ n - m := by linarith
  have hnm_half : n / 2 ≤ n - m := by linarith
  have hcont : ContinuousOn logFact (Set.Icc (n - m) n) := fun x hx =>
    (hasDerivAt_logFact (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo (n - m) n, HasDerivAt logFact (logFactDeriv x) x := fun x hx =>
    hasDerivAt_logFact (by linarith [hx.1])
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope logFact logFactDeriv
    (by linarith : n - m < n) hcont hdiff
  have hlogt_eq : Real.log t / m = logFactDeriv ξ - logFact m / m := by
    have hb : logFact n - logFact (n - m) - logFact m = Real.log t := by
      have := binomLog_curve ht hm_pos
      unfold binomLog at this
      linarith
    have hsub : n - (n - m) = m := by ring
    rw [hsub] at hslope
    rw [← hb, sub_div, hslope]
  obtain ⟨hLm_lo, hLm_hi⟩ := logFact_div_bounds (by linarith : 1 ≤ m)
  have hξ_pos : 0 < ξ + 1 := by linarith [hξ.1]
  have hξ_ge10 : 10 < ξ := by linarith [hξ.1]
  have hlog_ratio : Real.log (n / m) = Real.log n - Real.log m :=
    Real.log_div hn_pos.ne' hm_pos.ne'
  have hlog_ge_log2 : Real.log 2 ≤ Real.log (n / m) := by
    refine Real.log_le_log (by norm_num) ?_
    rw [le_div_iff₀ hm_pos]
    linarith
  have hlog2_lo : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.694 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  -- Upper bound on logFactDeriv ξ
  have hψ_hi : logFactDeriv ξ < Real.log n + 1 / n := by
    have h1 := digamma_lt hξ_pos
    have h2 : Real.log (ξ + 1) ≤ Real.log (n + 1) := Real.log_le_log hξ_pos (by linarith [hξ.2])
    have h3 : Real.log (n + 1) - Real.log n = Real.log (1 + 1 / n) := by
      rw [← Real.log_div (by linarith) hn_pos.ne']; congr 1; field_simp
    have h4 := (log_one_add_inv_bounds hn_pos).2
    have h5 : (0 : ℝ) < 1 / (2 * (ξ + 1)) := by positivity
    unfold logFactDeriv
    linarith
  -- Lower bound on logFactDeriv ξ
  have hψ_lo : Real.log n - Real.log 2 - 0.06 < logFactDeriv ξ := by
    have h1 := lt_digamma hξ_pos
    have h2 : Real.log (n / 2) ≤ Real.log (ξ + 1) :=
      Real.log_le_log (by positivity) (by linarith [hξ.1])
    have h3 : Real.log (n / 2) = Real.log n - Real.log 2 :=
      Real.log_div hn_pos.ne' two_ne_zero
    have h4 : 1 / (2 * (ξ + 1)) < 1 / 22 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h5 : 1 / (12 * (ξ + 1) ^ 2) < 1 / 1200 := by
      have hsq : (100 : ℝ) < (ξ + 1) ^ 2 := by nlinarith
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    unfold logFactDeriv
    linarith
  have h13m : 13 / (12 * m) ≤ 13 / 120 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h1n : 1 / n ≤ 1 / 20 := by
    rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
  have hlt_lo_add : Real.log (n / m) - Real.log 2 + 0.33 < Real.log t / m := by
    linarith
  have hlt_hi_add : Real.log t / m < Real.log (n / m) + 3 := by
    linarith
  have hpow : t ^ (1 / m) = Real.exp (Real.log t / m) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < t)]
    congr 1; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · rw [hpow]
    have h1 : Real.log (n / m) > Real.log t / m - 3 := by linarith
    have h2 : Real.exp (Real.log t / m - 3) < n / m := by
      rw [← Real.exp_log (div_pos hn_pos hm_pos)]
      exact Real.exp_lt_exp.mpr h1
    rw [lt_div_iff₀ hm_pos, Real.exp_sub] at h2
    have heq : Real.exp (-3) * m * Real.exp (Real.log t / m) =
        Real.exp (Real.log t / m) / Real.exp 3 * m := by
      rw [Real.exp_neg]; ring
    linarith
  · rw [hpow]
    have h1 : Real.log (n / m) < Real.log t / m + 1 := by linarith
    have h2 : n / m < Real.exp (Real.log t / m + 1) := by
      rw [← Real.exp_log (div_pos hn_pos hm_pos)]
      exact Real.exp_lt_exp.mpr h1
    rw [div_lt_iff₀ hm_pos, Real.exp_add] at h2
    linarith

/-- **Equation (2.10)**: `m / (2 n) < ψ(n + 1) - ψ(n - m + 1) < 3 m / n` for `m ≥ 10` and
`2 * m ≤ n`. -/
lemma prop2_1_denom {n m : ℝ} (hm : 10 ≤ m) (h2m : 2 * m ≤ n) :
    m / (2 * n) < logFactDeriv n - logFactDeriv (n - m) ∧
    logFactDeriv n - logFactDeriv (n - m) < 3 * m / n := by
  have hm_pos : 0 < m := by linarith
  have hn_ge20 : 20 ≤ n := by linarith
  have hn_pos : 0 < n := by linarith
  have hcont : ContinuousOn logFactDeriv (Set.Icc (n - m) n) := fun x hx =>
    (hasDerivAt_logFactDeriv (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo (n - m) n, HasDerivAt logFactDeriv (logFactDeriv2 x) x := fun x hx =>
    hasDerivAt_logFactDeriv (by linarith [hx.1])
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope logFactDeriv logFactDeriv2
    (by linarith : n - m < n) hcont hdiff
  have hdiff_eq : logFactDeriv n - logFactDeriv (n - m) = m * logFactDeriv2 ξ := by
    have hsub : n - (n - m) = m := by ring
    rw [hsub] at hslope
    have := (eq_div_iff hm_pos.ne').mp hslope
    linarith
  rw [hdiff_eq]
  have hξ1_pos : 0 < ξ + 1 := by linarith [hξ.1]
  have hξ_lo : n / 2 < ξ := by linarith [hξ.1]
  have hξ_hi : ξ < n := hξ.2
  constructor
  · have h1 : 1 / (2 * n) < logFactDeriv2 ξ := by
      have hlo := inv_lt_trigamma hξ1_pos
      have h2 : 1 / (2 * n) < 1 / (ξ + 1) :=
        one_div_lt_one_div_of_lt hξ1_pos (by linarith)
      unfold logFactDeriv2
      linarith
    have hmul := mul_lt_mul_of_pos_left h1 hm_pos
    have heq : m * (1 / (2 * n)) = m / (2 * n) := by ring
    linarith
  · have h1 : logFactDeriv2 ξ < 3 / n := by
      have hhi := trigamma_lt hξ1_pos
      have h2 : 1 / (ξ + 1) < 2 / n := by
        rw [div_lt_div_iff₀ hξ1_pos hn_pos]; linarith
      have h3 : 1 / (ξ + 1) ^ 2 < 1 / n := by
        have hsq : n < (ξ + 1) ^ 2 := by nlinarith
        exact one_div_lt_one_div_of_lt hn_pos hsq
      have hsum : 2 / n + 1 / n = 3 / n := by ring
      unfold logFactDeriv2
      linarith
    have hmul := mul_lt_mul_of_pos_left h1 hm_pos
    have heq : m * (3 / n) = 3 * m / n := by ring
    linarith

/-- Numerator estimate for `f'_t(m)`:
`ψ(n - m + 1) - ψ(m + 1) ≍ ((n - 2m) / n) * log (n / m)`. -/
lemma prop2_1_deriv1_num {n m : ℝ} (hm : 10 ≤ m) (h2m : 2 * m ≤ n) :
    (1 / 4) * ((n - 2 * m) / n) * Real.log (n / m) ≤ logFactDeriv (n - m) - logFactDeriv m ∧
    logFactDeriv (n - m) - logFactDeriv m ≤ 16 * ((n - 2 * m) / n) * Real.log (n / m) := by
  rcases eq_or_lt_of_le h2m with heq | hlt
  · have hnm : n - m = m := by linarith
    have h2 : n - 2 * m = 0 := by linarith
    rw [hnm, h2]
    simp
  have hm_pos : 0 < m := by linarith
  have hn_ge20 : 20 ≤ n := by linarith
  have hn_pos : 0 < n := by linarith
  have hlog2_lo : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.694 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog_ge2 : Real.log 2 ≤ Real.log (n / m) := by
    refine Real.log_le_log (by norm_num) ?_
    rw [le_div_iff₀ hm_pos]; linarith
  by_cases h4m : n ≤ 4 * m
  · -- Case 1: `2 * m < n ≤ 4 * m`, use MVT on `[m, n - m]`
    have hcont : ContinuousOn logFactDeriv (Set.Icc m (n - m)) := fun x hx =>
      (hasDerivAt_logFactDeriv (by linarith [hx.1])).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo m (n - m), HasDerivAt logFactDeriv (logFactDeriv2 x) x := fun x hx =>
      hasDerivAt_logFactDeriv (by linarith [hx.1])
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope logFactDeriv logFactDeriv2
      (by linarith : m < n - m) hcont hdiff
    have hdiff_eq : logFactDeriv (n - m) - logFactDeriv m = (n - 2 * m) * logFactDeriv2 ξ := by
      have hsub : n - m - m = n - 2 * m := by ring
      rw [hsub] at hslope
      have := (eq_div_iff (by linarith : n - 2 * m ≠ 0)).mp hslope
      linarith
    rw [hdiff_eq]
    have hξ1_pos : 0 < ξ + 1 := by linarith [hξ.1]
    have hlog_le4 : Real.log (n / m) ≤ 2 * Real.log 2 := by
      have h1 : Real.log (n / m) ≤ Real.log 4 := by
        refine Real.log_le_log (div_pos hn_pos hm_pos) ?_
        rw [div_le_iff₀ hm_pos]; linarith
      have h4eq : Real.log 4 = 2 * Real.log 2 := by
        have : (4 : ℝ) = 2 ^ 2 := by norm_num
        rw [this, Real.log_pow]; norm_num
      linarith
    have hn2m_pos : 0 < n - 2 * m := by linarith
    constructor
    · have h1 : 1 / (2 * n) < logFactDeriv2 ξ := by
        have hlo := inv_lt_trigamma hξ1_pos
        have h2 : 1 / (2 * n) < 1 / (ξ + 1) :=
          one_div_lt_one_div_of_lt hξ1_pos (by linarith [hξ.2])
        unfold logFactDeriv2; linarith
      have h2 : (1 / 4) * (1 / n) * Real.log (n / m) ≤ 1 / (2 * n) := by
        have hlog_le2 : Real.log (n / m) ≤ 2 := by linarith
        calc (1 / 4) * (1 / n) * Real.log (n / m) ≤ (1 / 4) * (1 / n) * 2 := by
              gcongr
          _ = 1 / (2 * n) := by ring
      have h3 : (1 / 4) * ((n - 2 * m) / n) * Real.log (n / m) =
          (n - 2 * m) * ((1 / 4) * (1 / n) * Real.log (n / m)) := by ring
      rw [h3]
      exact mul_le_mul_of_nonneg_left (le_trans h2 h1.le) hn2m_pos.le
    · have h1 : logFactDeriv2 ξ < 8 / n := by
        have hhi := trigamma_lt hξ1_pos
        have h2 : 1 / (ξ + 1) < 1 / m := one_div_lt_one_div_of_lt hm_pos (by linarith [hξ.1])
        have h3 : 1 / (ξ + 1) ^ 2 < 1 / m := by
          have hsq : m < (ξ + 1) ^ 2 := by nlinarith [hξ.1]
          exact one_div_lt_one_div_of_lt hm_pos hsq
        have h4 : 2 / m ≤ 8 / n := by
          rw [div_le_div_iff₀ hm_pos hn_pos]; linarith
        have hsum : 1 / m + 1 / m = 2 / m := by ring
        unfold logFactDeriv2; linarith
      have h2 : 8 / n ≤ 16 * (1 / n) * Real.log (n / m) := by
        have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log (n / m) := by linarith
        calc 8 / n = 16 * (1 / n) * (1 / 2) := by ring
          _ ≤ 16 * (1 / n) * Real.log (n / m) := by gcongr
      have h3 : 16 * ((n - 2 * m) / n) * Real.log (n / m) =
          (n - 2 * m) * (16 * (1 / n) * Real.log (n / m)) := by ring
      rw [h3]
      exact mul_le_mul_of_nonneg_left (le_trans h1.le h2) hn2m_pos.le
  · -- Case 2: `4 * m < n`, use asymptotic bounds on `digamma`
    push Not at h4m
    have hlog_gt4 : 2 * Real.log 2 < Real.log (n / m) := by
      have h1 : Real.log 4 < Real.log (n / m) := by
        refine Real.log_lt_log (by norm_num) ?_
        rw [lt_div_iff₀ hm_pos]; linarith
      have h4eq : Real.log 4 = 2 * Real.log 2 := by
        have : (4 : ℝ) = 2 ^ 2 := by norm_num
        rw [this, Real.log_pow]; norm_num
      linarith
    have hlog_ratio : Real.log (n / m) = Real.log n - Real.log m :=
      Real.log_div hn_pos.ne' hm_pos.ne'
    have hnm_gt30 : 30 < n - m := by linarith
    have hnm_ge34 : (3 / 4 : ℝ) * n < n - m := by linarith
    have hfrac_gt : (1 / 2 : ℝ) < (n - 2 * m) / n := by
      rw [lt_div_iff₀ hn_pos]; linarith
    have hfrac_lt : (n - 2 * m) / n < 1 := by
      rw [div_lt_one hn_pos]; linarith
    constructor
    · -- Lower bound: `logFactDeriv (n - m) - logFactDeriv m > (1/2) * log (n/m)`
      have hlo_nm : Real.log ((3 / 4 : ℝ) * n) - 1 / 30 < logFactDeriv (n - m) := by
        have h1 := lt_digamma (by linarith : 0 < n - m + 1)
        have h2 : Real.log ((3 / 4 : ℝ) * n) < Real.log (n - m + 1) :=
          Real.log_lt_log (by positivity) (by linarith)
        have h3 : 1 / (2 * (n - m + 1)) < 1 / 60 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
        have h4 : 1 / (12 * (n - m + 1) ^ 2) < 1 / 60 := by
          have hsq : (5 : ℝ) < (n - m + 1) ^ 2 := by nlinarith
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
        unfold logFactDeriv; linarith
      have hhi_m : logFactDeriv m < Real.log m + 1 / 10 := by
        have h1 := digamma_lt (by linarith : 0 < m + 1)
        have h2 : Real.log (m + 1) - Real.log m = Real.log (1 + 1 / m) := by
          rw [← Real.log_div (by linarith) hm_pos.ne']; congr 1; field_simp
        have h3 := (log_one_add_inv_bounds hm_pos).2
        have h4 : 1 / m ≤ 1 / 10 := by
          rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith
        have h5 : (0 : ℝ) < 1 / (2 * (m + 1)) := by positivity
        unfold logFactDeriv; linarith
      have hlog34 : -(1 / 3 : ℝ) ≤ Real.log (3 / 4) := by
        have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
        norm_num at h
        linarith
      have hlog_mul : Real.log ((3 / 4 : ℝ) * n) = Real.log (3 / 4) + Real.log n :=
        Real.log_mul (by norm_num) hn_pos.ne'
      have hbig : (1 / 2 : ℝ) * Real.log (n / m) < logFactDeriv (n - m) - logFactDeriv m := by
        linarith
      have hpos_log : 0 < Real.log (n / m) := by linarith
      have hstep : (1 / 4 : ℝ) * ((n - 2 * m) / n) * Real.log (n / m) ≤
          (1 / 2) * Real.log (n / m) := by
        nlinarith
      linarith
    · -- Upper bound: `logFactDeriv (n - m) - logFactDeriv m < 2 * log (n/m)`
      have hhi_nm : logFactDeriv (n - m) < Real.log n := by
        have h1 := digamma_lt (by linarith : 0 < n - m + 1)
        have h2 : Real.log (n - m + 1) < Real.log n :=
          Real.log_lt_log (by linarith) (by linarith)
        have h3 : (0 : ℝ) < 1 / (2 * (n - m + 1)) := by positivity
        unfold logFactDeriv; linarith
      have hlo_m : Real.log m - 1 / 10 < logFactDeriv m := by
        have h1 := lt_digamma (by linarith : 0 < m + 1)
        have h2 : Real.log m < Real.log (m + 1) := Real.log_lt_log hm_pos (by linarith)
        have h3 : 1 / (2 * (m + 1)) < 1 / 20 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
        have h4 : 1 / (12 * (m + 1) ^ 2) < 1 / 20 := by
          have hsq : (2 : ℝ) < (m + 1) ^ 2 := by nlinarith
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
        unfold logFactDeriv; linarith
      have hsmall : logFactDeriv (n - m) - logFactDeriv m < 2 * Real.log (n / m) := by
        linarith
      have hpos_log : 0 < Real.log (n / m) := by linarith
      nlinarith

/-- **Proposition 2.1 (first derivative estimate, equation (2.7))**: for `t > 1`, `m ≥ 10`, and
`2 * m ≤ curve t m`, `-f'_t(m) ≍ (f_t(m) - 2m) * (log t / m^2)`. -/
lemma prop2_1_deriv1 {t m : ℝ} (ht : 1 < t) (hm : 10 ≤ m) (h2m : 2 * m ≤ curve t m) :
    (1 / 72) * (curve t m - 2 * m) * (Real.log t / m ^ 2) ≤ -curveDeriv t m ∧
    -curveDeriv t m ≤ 128 * (curve t m - 2 * m) * (Real.log t / m ^ 2) := by
  set n : ℝ := curve t m
  have hm_pos : 0 < m := by linarith
  have hn_pos : 0 < n := by linarith
  have hn2m_nn : 0 ≤ n - 2 * m := by linarith
  obtain ⟨hlog_lo, hlog_hi, _, _⟩ := prop2_1_size ht hm h2m
  obtain ⟨hden_lo, hden_hi⟩ := prop2_1_denom hm h2m
  obtain ⟨hnum_lo, hnum_hi⟩ := prop2_1_deriv1_num hm h2m
  have hden_pos : 0 < logFactDeriv n - logFactDeriv (n - m) := curve_denom_pos ht hm_pos
  have hneg_eq : -curveDeriv t m =
      (logFactDeriv (n - m) - logFactDeriv m) / (logFactDeriv n - logFactDeriv (n - m)) := by
    unfold curveDeriv
    change -((logFactDeriv m - logFactDeriv (n - m)) / (logFactDeriv n - logFactDeriv (n - m))) = _
    ring
  rw [hneg_eq]
  have hlog_pos : 0 < Real.log (n / m) :=
    Real.log_pos (by rw [one_lt_div hm_pos]; linarith)
  constructor
  · have hstep1 : (1 / 12) * ((n - 2 * m) / m) * Real.log (n / m) ≤
        (logFactDeriv (n - m) - logFactDeriv m) / (logFactDeriv n - logFactDeriv (n - m)) := by
      rw [le_div_iff₀ hden_pos]
      have h1 : (1 / 12) * ((n - 2 * m) / m) * Real.log (n / m) * (3 * m / n) =
          (1 / 4) * ((n - 2 * m) / n) * Real.log (n / m) := by field_simp; ring
      calc (1 / 12) * ((n - 2 * m) / m) * Real.log (n / m) *
              (logFactDeriv n - logFactDeriv (n - m))
          ≤ (1 / 12) * ((n - 2 * m) / m) * Real.log (n / m) * (3 * m / n) := by
            gcongr
        _ = (1 / 4) * ((n - 2 * m) / n) * Real.log (n / m) := h1
        _ ≤ logFactDeriv (n - m) - logFactDeriv m := hnum_lo
    have hstep2 : (1 / 72) * (n - 2 * m) * (Real.log t / m ^ 2) ≤
        (1 / 12) * ((n - 2 * m) / m) * Real.log (n / m) := by
      have heq : (1 / 72) * (n - 2 * m) * (Real.log t / m ^ 2) =
          (1 / 12) * ((n - 2 * m) / m) * ((1 / 6) * (Real.log t / m)) := by ring
      rw [heq]
      gcongr
      linarith
    exact le_trans hstep2 hstep1
  · have hstep1 :
        (logFactDeriv (n - m) - logFactDeriv m) / (logFactDeriv n - logFactDeriv (n - m)) ≤
        32 * ((n - 2 * m) / m) * Real.log (n / m) := by
      rw [div_le_iff₀ hden_pos]
      have h1 : 32 * ((n - 2 * m) / m) * Real.log (n / m) * (m / (2 * n)) =
          16 * ((n - 2 * m) / n) * Real.log (n / m) := by field_simp; ring
      calc logFactDeriv (n - m) - logFactDeriv m
          ≤ 16 * ((n - 2 * m) / n) * Real.log (n / m) := hnum_hi
        _ = 32 * ((n - 2 * m) / m) * Real.log (n / m) * (m / (2 * n)) := h1.symm
        _ ≤ 32 * ((n - 2 * m) / m) * Real.log (n / m) *
              (logFactDeriv n - logFactDeriv (n - m)) := by
            gcongr
    have hstep2 : 32 * ((n - 2 * m) / m) * Real.log (n / m) ≤
        128 * (n - 2 * m) * (Real.log t / m ^ 2) := by
      have heq : 128 * (n - 2 * m) * (Real.log t / m ^ 2) =
          32 * ((n - 2 * m) / m) * (4 * (Real.log t / m)) := by ring
      rw [heq]
      gcongr
      linarith
    exact le_trans hstep1 hstep2

lemma prop2_1_logFactDeriv_diff {n m : ℝ} (hm : 10 ≤ m) (h2m : 2 * m ≤ n) :
    (1 / 2) * Real.log (n / m) < logFactDeriv n - logFactDeriv m ∧
    logFactDeriv n - logFactDeriv m < 2 * Real.log (n / m) := by
  have hm_pos : 0 < m := by linarith
  have hn_ge20 : 20 ≤ n := by linarith
  have hn_pos : 0 < n := by linarith
  have hlog2_lo : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog_ge : (0.693 : ℝ) < Real.log (n / m) := by
    refine lt_of_lt_of_le hlog2_lo (Real.log_le_log (by norm_num) ?_)
    rw [le_div_iff₀ hm_pos]; linarith
  have hlog_ratio : Real.log (n / m) = Real.log n - Real.log m :=
    Real.log_div hn_pos.ne' hm_pos.ne'
  have hn_lo : Real.log n - 1 / 20 < logFactDeriv n := by
    have h1 := lt_digamma (by linarith : 0 < n + 1)
    have h2 : Real.log n < Real.log (n + 1) := Real.log_lt_log hn_pos (by linarith)
    have h3 : 1 / (2 * (n + 1)) < 1 / 40 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h4 : 1 / (12 * (n + 1) ^ 2) < 1 / 40 := by
      have hsq : (4 : ℝ) < (n + 1) ^ 2 := by nlinarith only [hn_ge20]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    unfold logFactDeriv; linarith
  have hn_hi : logFactDeriv n < Real.log n + 1 / 20 := by
    have h1 := digamma_lt (by linarith : 0 < n + 1)
    have h2 : Real.log (n + 1) - Real.log n = Real.log (1 + 1 / n) := by
      rw [← Real.log_div (by linarith) hn_pos.ne']; congr 1; field_simp
    have h3 := (log_one_add_inv_bounds hn_pos).2
    have h4 : 1 / n ≤ 1 / 20 := by rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
    have h5 : (0 : ℝ) < 1 / (2 * (n + 1)) := by positivity
    unfold logFactDeriv; linarith
  have hm_lo : Real.log m - 1 / 10 < logFactDeriv m := by
    have h1 := lt_digamma (by linarith : 0 < m + 1)
    have h2 : Real.log m < Real.log (m + 1) := Real.log_lt_log hm_pos (by linarith)
    have h3 : 1 / (2 * (m + 1)) < 1 / 20 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h4 : 1 / (12 * (m + 1) ^ 2) < 1 / 20 := by
      have hsq : (2 : ℝ) < (m + 1) ^ 2 := by nlinarith only [hm]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    unfold logFactDeriv; linarith
  have hm_hi : logFactDeriv m < Real.log m + 1 / 10 := by
    have h1 := digamma_lt (by linarith : 0 < m + 1)
    have h2 : Real.log (m + 1) - Real.log m = Real.log (1 + 1 / m) := by
      rw [← Real.log_div (by linarith) hm_pos.ne']; congr 1; field_simp
    have h3 := (log_one_add_inv_bounds hm_pos).2
    have h4 : 1 / m ≤ 1 / 10 := by rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith
    have h5 : (0 : ℝ) < 1 / (2 * (m + 1)) := by positivity
    unfold logFactDeriv; linarith
  constructor <;> linarith

lemma prop2_1_trigamma_diff {n m : ℝ} (hm : 10 ≤ m) (h2m : 2 * m ≤ n) :
    m / (2 * n ^ 2) < logFactDeriv2 (n - m) - logFactDeriv2 n ∧
    logFactDeriv2 (n - m) - logFactDeriv2 n < 5 * m / n ^ 2 := by
  have hm_pos : 0 < m := by linarith
  have hn_ge20 : 20 ≤ n := by linarith
  have hn_pos : 0 < n := by linarith
  have hcont : ContinuousOn logFactDeriv2 (Set.Icc (n - m) n) := fun x hx =>
    (hasDerivAt_logFactDeriv2 (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo (n - m) n, HasDerivAt logFactDeriv2 (logFactDeriv3 x) x :=
    fun x hx => hasDerivAt_logFactDeriv2 (by linarith [hx.1])
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope logFactDeriv2 logFactDeriv3
    (by linarith : n - m < n) hcont hdiff
  have heq : logFactDeriv2 (n - m) - logFactDeriv2 n = m * (-logFactDeriv3 ξ) := by
    have hsub : n - (n - m) = m := by ring
    rw [hsub] at hslope
    have := (eq_div_iff hm_pos.ne').mp hslope
    linarith
  rw [heq]
  have hξ1_pos : 0 < ξ + 1 := by linarith [hξ.1]
  have hξ_lo : n / 2 < ξ := by linarith [hξ.1]
  have hξ_hi : ξ < n := hξ.2
  constructor
  · have h1 : 1 / (2 * n ^ 2) < -logFactDeriv3 ξ := by
      have hlo := inv_sq_lt_neg_tetragamma hξ1_pos
      have hsq : (ξ + 1) ^ 2 < 2 * n ^ 2 := by nlinarith only [hξ_hi, hξ1_pos, hn_ge20]
      have h2 : 1 / (2 * n ^ 2) < 1 / (ξ + 1) ^ 2 :=
        one_div_lt_one_div_of_lt (by positivity) hsq
      unfold logFactDeriv3; linarith
    have hmul := mul_lt_mul_of_pos_left h1 hm_pos
    have hrew : m * (1 / (2 * n ^ 2)) = m / (2 * n ^ 2) := by ring
    linarith
  · have h1 : -logFactDeriv3 ξ < 5 / n ^ 2 := by
      have hhi := neg_tetragamma_lt hξ1_pos
      have hsq : (n / 2) ^ 2 < (ξ + 1) ^ 2 := by nlinarith only [hξ_lo, hn_pos]
      have h2 : 1 / (ξ + 1) ^ 2 < 4 / n ^ 2 := by
        have : 1 / (ξ + 1) ^ 2 < 1 / (n / 2) ^ 2 :=
          one_div_lt_one_div_of_lt (by positivity) hsq
        have hrw : 1 / (n / 2) ^ 2 = 4 / n ^ 2 := by field_simp; ring
        linarith
      have hcb : (n / 2) ^ 3 < (ξ + 1) ^ 3 :=
        pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num : 3 ≠ 0)
      have h3 : 2 / (ξ + 1) ^ 3 < 1 / n ^ 2 := by
        have hstep : 2 * n ^ 2 < (n / 2) ^ 3 := by nlinarith only [hn_ge20]
        have : 2 * n ^ 2 < (ξ + 1) ^ 3 := lt_trans hstep hcb
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hsum : 4 / n ^ 2 + 1 / n ^ 2 = 5 / n ^ 2 := by ring
      unfold logFactDeriv3; linarith
    have hmul := mul_lt_mul_of_pos_left h1 hm_pos
    have hrew : m * (5 / n ^ 2) = 5 * m / n ^ 2 := by ring
    linarith

lemma logFactDeriv2_lt_two_div {x : ℝ} (hx : 1 ≤ x) : logFactDeriv2 x < 2 / x := by
  have hx_pos : 0 < x := by linarith
  have hhi := trigamma_lt (by linarith : 0 < x + 1)
  have h1 : 1 / (x + 1) < 1 / x := one_div_lt_one_div_of_lt hx_pos (by linarith)
  have h2 : 1 / (x + 1) ^ 2 < 1 / x := by
    have hsq : x < (x + 1) ^ 2 := by nlinarith only [hx_pos]
    exact one_div_lt_one_div_of_lt hx_pos hsq
  have hsum : 1 / x + 1 / x = 2 / x := by ring
  unfold logFactDeriv2
  linarith

/-- **Proposition 2.1 (second derivative estimate, equation (2.8))**: for `t > 1`, `m ≥ 10`, and
`2 * m ≤ curve t m`, `f''_t(m) ≍ f_t(m) * (log t / m^2)^2`. -/
lemma prop2_1_deriv2 {t m : ℝ} (ht : 1 < t) (hm : 10 ≤ m) (h2m : 2 * m ≤ curve t m) :
    (1 / 7776) * curve t m * (Real.log t / m ^ 2) ^ 2 < curveDeriv2 t m ∧
    curveDeriv2 t m < 17920 * curve t m * (Real.log t / m ^ 2) ^ 2 := by
  set n : ℝ := curve t m
  set D : ℝ := logFactDeriv n - logFactDeriv (n - m)
  have hm_pos : 0 < m := by linarith
  have hn_ge20 : 20 ≤ n := by linarith
  have hn_pos : 0 < n := by linarith
  obtain ⟨hlog_lo, hlog_hi, _, _⟩ := prop2_1_size ht hm h2m
  obtain ⟨hD_lo, hD_hi⟩ := prop2_1_denom hm h2m
  obtain ⟨hLnm_lo, hLnm_hi⟩ := prop2_1_logFactDeriv_diff hm h2m
  obtain ⟨htrig_lo, htrig_hi⟩ := prop2_1_trigamma_diff hm h2m
  have hD_pos : 0 < D := curve_denom_pos ht hm_pos
  have hlog2_lo : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog_ge : (0.693 : ℝ) < Real.log (n / m) := by
    refine lt_of_lt_of_le hlog2_lo (Real.log_le_log (by norm_num) ?_)
    rw [le_div_iff₀ hm_pos]; linarith
  have hlog_pos : 0 < Real.log (n / m) := by linarith
  set T1 : ℝ := D ^ 2 * logFactDeriv2 m
  set T2 : ℝ := (logFactDeriv n - logFactDeriv m) ^ 2 * (logFactDeriv2 (n - m) - logFactDeriv2 n)
  set T3 : ℝ := logFactDeriv2 n *
    ((logFactDeriv n - logFactDeriv m) ^ 2 - (logFactDeriv (n - m) - logFactDeriv m) ^ 2)
  have hcurve2_eq : curveDeriv2 t m = (T1 + T2 + T3) / D ^ 3 := by
    unfold curveDeriv2
    dsimp only [n, D, T1, T2, T3]
    ring
  have hT1_pos : 0 < T1 := mul_pos (sq_pos_of_pos hD_pos) (logFactDeriv2_pos (by linarith))
  have hT1_hi : T1 < 72 * (m / n ^ 2) * Real.log (n / m) ^ 2 := by
    have hLm2 : logFactDeriv2 m < 2 / m := logFactDeriv2_lt_two_div (by linarith)
    have hDsq : D ^ 2 < (3 * m / n) ^ 2 := by nlinarith only [hD_pos, hD_hi]
    have hT1_1 : T1 < 18 * (m / n ^ 2) := by
      have h1 : D ^ 2 * logFactDeriv2 m < (3 * m / n) ^ 2 * (2 / m) :=
        mul_lt_mul'' hDsq hLm2 (sq_nonneg D) (logFactDeriv2_pos (by linarith)).le
      have h2 : (3 * m / n) ^ 2 * (2 / m) = 18 * (m / n ^ 2) := by field_simp; ring
      linarith only [h1, h2]
    have hlog_sq : (1 / 4 : ℝ) < Real.log (n / m) ^ 2 := by nlinarith only [hlog_ge]
    have hmn2 : 0 < m / n ^ 2 := by positivity
    nlinarith only [hT1_1, hlog_sq, hmn2]
  have hT2_lo : (1 / 8) * (m / n ^ 2) * Real.log (n / m) ^ 2 < T2 := by
    have hsq : ((1 / 2) * Real.log (n / m)) ^ 2 < (logFactDeriv n - logFactDeriv m) ^ 2 := by
      nlinarith only [hLnm_lo, hlog_pos]
    have h1 := mul_lt_mul'' hsq htrig_lo (by positivity) (by positivity)
    have h2 : ((1 / 2) * Real.log (n / m)) ^ 2 * (m / (2 * n ^ 2)) =
        (1 / 8) * (m / n ^ 2) * Real.log (n / m) ^ 2 := by ring
    linarith only [h1, h2]
  have hT2_hi : T2 < 20 * (m / n ^ 2) * Real.log (n / m) ^ 2 := by
    have hsq : (logFactDeriv n - logFactDeriv m) ^ 2 < (2 * Real.log (n / m)) ^ 2 := by
      nlinarith only [hLnm_lo, hLnm_hi, hlog_pos]
    have h1 := mul_lt_mul'' hsq htrig_hi (sq_nonneg _) (lt_trans (by positivity) htrig_lo).le
    have h2 : (2 * Real.log (n / m)) ^ 2 * (5 * m / n ^ 2) =
        20 * (m / n ^ 2) * Real.log (n / m) ^ 2 := by ring
    linarith only [h1, h2]
  have hA_nn : 0 ≤ logFactDeriv (n - m) - logFactDeriv m := by
    rcases eq_or_lt_of_le h2m with heq | hlt
    · have : n - m = m := by linarith
      rw [this, sub_self]
    · exact sub_nonneg.mpr (logFactDeriv_strictMonoOn
        (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) (by linarith)).le
  have hT3_pos : 0 < T3 := by
    have hB : logFactDeriv (n - m) - logFactDeriv m < logFactDeriv n - logFactDeriv m := by
      linarith only [hD_pos]
    have hsq : (logFactDeriv (n - m) - logFactDeriv m) ^ 2 <
        (logFactDeriv n - logFactDeriv m) ^ 2 := by nlinarith only [hA_nn, hB]
    exact mul_pos (logFactDeriv2_pos (by linarith)) (sub_pos.mpr hsq)
  have hT3_hi : T3 < 48 * (m / n ^ 2) * Real.log (n / m) ^ 2 := by
    have hLn2 : logFactDeriv2 n < 2 / n := logFactDeriv2_lt_two_div (by linarith)
    have hfact :
        (logFactDeriv n - logFactDeriv m) ^ 2 - (logFactDeriv (n - m) - logFactDeriv m) ^ 2 =
        (logFactDeriv n + logFactDeriv (n - m) - 2 * logFactDeriv m) * D := by
      dsimp only [D]; ring
    have hsum_hi : logFactDeriv n + logFactDeriv (n - m) - 2 * logFactDeriv m <
        4 * Real.log (n / m) := by
      linarith only [hD_pos, hLnm_hi]
    have hsum_pos : 0 < logFactDeriv n + logFactDeriv (n - m) - 2 * logFactDeriv m := by
      linarith only [hA_nn, hD_pos]
    have hprod1 : (logFactDeriv n + logFactDeriv (n - m) - 2 * logFactDeriv m) * D <
        4 * Real.log (n / m) * (3 * m / n) :=
      mul_lt_mul'' hsum_hi hD_hi hsum_pos.le hD_pos.le
    have hT3_1 : T3 < 24 * (m / n ^ 2) * Real.log (n / m) := by
      have h1 : T3 < (2 / n) * (4 * Real.log (n / m) * (3 * m / n)) := by
        rw [show T3 = logFactDeriv2 n *
            ((logFactDeriv n + logFactDeriv (n - m) - 2 * logFactDeriv m) * D) by
          dsimp only [T3]; rw [hfact]]
        exact mul_lt_mul'' hLn2 hprod1 (logFactDeriv2_pos (by linarith)).le
          (mul_pos hsum_pos hD_pos).le
      have h2 : (2 / n) * (4 * Real.log (n / m) * (3 * m / n)) =
          24 * (m / n ^ 2) * Real.log (n / m) := by ring
      linarith only [h1, h2]
    have hmn2 : 0 < m / n ^ 2 := by positivity
    have hlog_sq : Real.log (n / m) < 2 * Real.log (n / m) ^ 2 := by nlinarith only [hlog_ge]
    nlinarith only [hT3_1, hlog_sq, hmn2]
  rw [hcurve2_eq]
  have hD3_lo : (m / (2 * n)) ^ 3 < D ^ 3 :=
    pow_lt_pow_left₀ hD_lo (by positivity) (by norm_num : 3 ≠ 0)
  have hD3_hi : D ^ 3 < (3 * m / n) ^ 3 :=
    pow_lt_pow_left₀ hD_hi hD_pos.le (by norm_num : 3 ≠ 0)
  have hlogt_pos : 0 < Real.log t := Real.log_pos ht
  have hltm_pos : 0 < Real.log t / m := div_pos hlogt_pos hm_pos
  constructor
  · rw [lt_div_iff₀ (pow_pos hD_pos 3)]
    have h1 : (1 / 7776) * n * (Real.log t / m ^ 2) ^ 2 <
        (1 / 216) * (n / m ^ 2) * Real.log (n / m) ^ 2 := by
      have hsq : (Real.log t / m) ^ 2 < (6 * Real.log (n / m)) ^ 2 := by
        nlinarith only [hlog_hi, hltm_pos]
      have heq1 : (1 / 7776) * n * (Real.log t / m ^ 2) ^ 2 =
          (1 / 7776) * (n / m ^ 2) * (Real.log t / m) ^ 2 := by ring
      have heq2 : (1 / 216) * (n / m ^ 2) * Real.log (n / m) ^ 2 =
          (1 / 7776) * (n / m ^ 2) * (6 * Real.log (n / m)) ^ 2 := by ring
      rw [heq1, heq2]
      exact mul_lt_mul_of_pos_left hsq (by positivity)
    have h2 : (1 / 216) * (n / m ^ 2) * Real.log (n / m) ^ 2 * (3 * m / n) ^ 3 =
        (1 / 8) * (m / n ^ 2) * Real.log (n / m) ^ 2 := by field_simp; ring
    have h3 : (1 / 7776) * n * (Real.log t / m ^ 2) ^ 2 * D ^ 3 <
        (1 / 216) * (n / m ^ 2) * Real.log (n / m) ^ 2 * (3 * m / n) ^ 3 :=
      mul_lt_mul'' h1 hD3_hi (by positivity) (pow_nonneg hD_pos.le 3)
    linarith only [hT1_pos, hT2_lo, hT3_pos, h2, h3]
  · rw [div_lt_iff₀ (pow_pos hD_pos 3)]
    have hsum_hi : T1 + T2 + T3 < 140 * (m / n ^ 2) * Real.log (n / m) ^ 2 := by
      linarith only [hT1_hi, hT2_hi, hT3_hi]
    have h1 : 1120 * (n / m ^ 2) * Real.log (n / m) ^ 2 <
        17920 * n * (Real.log t / m ^ 2) ^ 2 := by
      have hsq : ((1 / 4) * Real.log (n / m)) ^ 2 < (Real.log t / m) ^ 2 := by
        nlinarith only [hlog_lo, hlog_pos]
      have heq1 : 1120 * (n / m ^ 2) * Real.log (n / m) ^ 2 =
          17920 * (n / m ^ 2) * ((1 / 4) * Real.log (n / m)) ^ 2 := by ring
      have heq2 : 17920 * n * (Real.log t / m ^ 2) ^ 2 =
          17920 * (n / m ^ 2) * (Real.log t / m) ^ 2 := by ring
      rw [heq1, heq2]
      exact mul_lt_mul_of_pos_left hsq (by positivity)
    have h2 : 140 * (m / n ^ 2) * Real.log (n / m) ^ 2 =
        1120 * (n / m ^ 2) * Real.log (n / m) ^ 2 * (m / (2 * n)) ^ 3 := by field_simp; ring
    have h3 : 1120 * (n / m ^ 2) * Real.log (n / m) ^ 2 * (m / (2 * n)) ^ 3 <
        17920 * n * (Real.log t / m ^ 2) ^ 2 * D ^ 3 :=
      mul_lt_mul'' h1 hD3_lo (by positivity) (by positivity)
    linarith only [hsum_hi, h2, h3]

end SingmastersConjecture.Analytic

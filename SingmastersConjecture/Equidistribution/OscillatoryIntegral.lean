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

public import SingmastersConjecture.Statements
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Oscillatory Integral Bounds

This module proves first- and second-derivative bounds for weighted oscillatory integrals
`∫ s in u..v, w(s) * e(φ(s))` (Iwaniec–Kowalski Lemma 8.9 and van der Corput's second-derivative
integral estimate) and specializes them to the phase `t ↦ N / t + M / t ^ j` on short intervals
`[a, b] ⊆ [P, 2P]` via the substitution `t = P / s`.
-/

@[expose] public section

open Real MeasureTheory Set intervalIntegral
open scoped Topology Interval

namespace SingmastersConjecture.Equidistribution

/-! ## Elementary Properties of `eChar` -/

lemma hasDerivAt_eChar (x : ℝ) :
    HasDerivAt eChar ((2 * Real.pi * Complex.I) * eChar x) x := by
  unfold eChar
  have h1 : HasDerivAt (fun t : ℝ => (2 * Real.pi * Complex.I) * (t : ℂ))
      (2 * Real.pi * Complex.I) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (2 * Real.pi * Complex.I)
  have h2 := h1.cexp
  convert h2 using 1
  ring

lemma hasDerivAt_eChar_comp {φ : ℝ → ℝ} {φ' x : ℝ} (hφ : HasDerivAt φ φ' x) :
    HasDerivAt (fun t => eChar (φ t))
      (2 * Real.pi * Complex.I * (φ' : ℂ) * eChar (φ x)) x := by
  refine ((hasDerivAt_eChar (φ x)).scomp x hφ).congr_deriv ?_
  simp only [Complex.real_smul]
  ring

lemma continuous_eChar : Continuous eChar := by
  unfold eChar
  fun_prop

lemma norm_eChar_sub_one_le (x : ℝ) : ‖eChar x - 1‖ ≤ 2 * Real.pi * |x| := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt eChar ((2 * Real.pi * Complex.I) * eChar t) t :=
    fun t _ => hasDerivAt_eChar t
  have hint : IntervalIntegrable (fun t => (2 * Real.pi * Complex.I) * eChar t) volume 0 x :=
    (continuous_const.mul continuous_eChar).intervalIntegrable 0 x
  have hftc : ∫ t in (0 : ℝ)..x, (2 * Real.pi * Complex.I) * eChar t = eChar x - 1 := by
    rw [integral_eq_sub_of_hasDerivAt hderiv hint, eChar_zero]
  rw [← hftc]
  calc ‖∫ t in (0 : ℝ)..x, (2 * Real.pi * Complex.I) * eChar t‖
      ≤ (2 * Real.pi) * |x - 0| := by
        refine norm_integral_le_of_norm_le_const (fun t _ => ?_)
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, norm_eChar]
        ring_nf
        exact le_rfl
    _ = 2 * Real.pi * |x| := by simp

lemma star_eChar (x : ℝ) : star (eChar x) = eChar (-x) :=
  (eChar_neg x).symm

/-! ## Helper for Constant-Sign Integrals -/

private lemma integral_abs_eq_abs_integral_of_nonneg {u v : ℝ} (huv : u ≤ v) {f : ℝ → ℝ}
    (hf : ∀ s ∈ Set.Icc u v, 0 ≤ f s) :
    ∫ s in u..v, |f s| = |∫ s in u..v, f s| := by
  have h1 : ∫ s in u..v, |f s| = ∫ s in u..v, f s := by
    refine integral_congr (fun s hs => ?_)
    rw [Set.uIcc_of_le huv] at hs
    exact abs_of_nonneg (hf s hs)
  rw [h1, abs_of_nonneg]
  exact integral_nonneg huv (fun s hs => hf s hs)

private lemma integral_abs_eq_abs_integral_of_nonpos {u v : ℝ} (huv : u ≤ v) {f : ℝ → ℝ}
    (hf : ∀ s ∈ Set.Icc u v, f s ≤ 0) :
    ∫ s in u..v, |f s| = |∫ s in u..v, f s| := by
  have h1 : ∫ s in u..v, |f s| = ∫ s in u..v, -f s := by
    refine integral_congr (fun s hs => ?_)
    rw [Set.uIcc_of_le huv] at hs
    exact abs_of_nonpos (hf s hs)
  rw [h1, intervalIntegral.integral_neg, abs_of_nonpos]
  have hnn : 0 ≤ ∫ s in u..v, -f s :=
    intervalIntegral.integral_nonneg huv (fun s hs => neg_nonneg.mpr (hf s hs))
  rw [intervalIntegral.integral_neg] at hnn
  linarith

/-! ## First-Derivative Weighted Oscillatory Integral Bound -/

/-- Weighted first-derivative oscillatory integral bound (generalizing Iwaniec–Kowalski Lemma 8.9):
if `φ` is `C²` with `φ''` of constant sign and `|φ'| ≥ lam > 0`, and `w` is `C¹` with `w'` of
constant sign and `|w| ≤ W` on `[u, v]`, then
`‖∫ s in u..v, (w s : ℂ) * eChar (φ s)‖ ≤ 3 * W / (Real.pi * lam)`. -/
theorem norm_integral_eChar_mul_le_of_deriv_ge {u v lam W : ℝ}
    {φ φ' φ'' w w' : ℝ → ℝ}
    (huv : u ≤ v) (hlam : 0 < lam) (hW : 0 ≤ W)
    (hφ : ∀ s ∈ Set.Icc u v, HasDerivAt φ (φ' s) s)
    (hφ' : ∀ s ∈ Set.Icc u v, HasDerivAt φ' (φ'' s) s)
    (hφ''_cont : ContinuousOn φ'' (Set.Icc u v))
    (hw : ∀ s ∈ Set.Icc u v, HasDerivAt w (w' s) s)
    (hw'_cont : ContinuousOn w' (Set.Icc u v))
    (hφ''_sign : (∀ s ∈ Set.Icc u v, 0 ≤ φ'' s) ∨ (∀ s ∈ Set.Icc u v, φ'' s ≤ 0))
    (hw'_sign : (∀ s ∈ Set.Icc u v, 0 ≤ w' s) ∨ (∀ s ∈ Set.Icc u v, w' s ≤ 0))
    (hderiv_ge : ∀ s ∈ Set.Icc u v, lam ≤ |φ' s|)
    (hw_le : ∀ s ∈ Set.Icc u v, |w s| ≤ W) :
    ‖∫ s in u..v, (w s : ℂ) * eChar (φ s)‖ ≤ 3 * W / (Real.pi * lam) := by
  have hφ'_ne : ∀ s ∈ Set.Icc u v, φ' s ≠ 0 := by
    intro s hs h0
    have := hderiv_ge s hs
    rw [h0, abs_zero] at this
    linarith
  have hφ_cont : ContinuousOn φ (Set.Icc u v) :=
    fun s hs => (hφ s hs).continuousAt.continuousWithinAt
  have hφ'_cont : ContinuousOn φ' (Set.Icc u v) :=
    fun s hs => (hφ' s hs).continuousAt.continuousWithinAt
  have hw_cont : ContinuousOn w (Set.Icc u v) :=
    fun s hs => (hw s hs).continuousAt.continuousWithinAt
  let g : ℝ → ℝ := fun s => w s / φ' s
  let g' : ℝ → ℝ := fun s => (w' s * φ' s - w s * φ'' s) / (φ' s) ^ 2
  have hg : ∀ s ∈ Set.Icc u v, HasDerivAt g (g' s) s :=
    fun s hs => (hw s hs).div (hφ' s hs) (hφ'_ne s hs)
  have hg'_cont : ContinuousOn g' (Set.Icc u v) := by
    refine ((hw'_cont.mul hφ'_cont).sub (hw_cont.mul hφ''_cont)).div (hφ'_cont.pow 2) ?_
    intro s hs
    exact pow_ne_zero 2 (hφ'_ne s hs)
  let c : ℂ := 2 * Real.pi * Complex.I
  have hc_norm : ‖c‖ = 2 * Real.pi := by
    simp only [c, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  -- Integration by parts on `u_fun(s) = g(s)` and `v_fun(s) = eChar (φ s)`.
  have hibp :
      ∫ s in u..v, (g s : ℂ) * (c * (φ' s : ℂ) * eChar (φ s)) =
        (g v : ℂ) * eChar (φ v) - (g u : ℂ) * eChar (φ u) -
          ∫ s in u..v, (g' s : ℂ) * eChar (φ s) := by
    refine integral_mul_deriv_eq_deriv_mul
      (u := fun s => (g s : ℂ)) (u' := fun s => (g' s : ℂ))
      (v := fun s => eChar (φ s)) (v' := fun s => c * (φ' s : ℂ) * eChar (φ s)) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Set.uIcc_of_le huv] at hs
      exact (hg s hs).ofReal_comp
    · intro s hs
      rw [Set.uIcc_of_le huv] at hs
      simpa [c] using hasDerivAt_eChar_comp (hφ s hs)
    · exact (Complex.continuous_ofReal.comp_continuousOn hg'_cont).intervalIntegrable_of_Icc huv
    · refine (ContinuousOn.mul (ContinuousOn.mul continuousOn_const
        (Complex.continuous_ofReal.comp_continuousOn hφ'_cont))
        (continuous_eChar.comp_continuousOn hφ_cont)).intervalIntegrable_of_Icc huv
  have hlhs :
      ∫ s in u..v, (g s : ℂ) * (c * (φ' s : ℂ) * eChar (φ s)) =
        c * ∫ s in u..v, (w s : ℂ) * eChar (φ s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_congr (fun s hs => ?_)
    rw [Set.uIcc_of_le huv] at hs
    have hne : (φ' s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hφ'_ne s hs)
    simp only [g, Complex.ofReal_div]
    field_simp [hne]
  -- Bound the integral of `|g' s|`.
  have hg'_bound : ∫ s in u..v, |g' s| ≤ 4 * W / lam := by
    have hpt : ∀ s ∈ Set.Icc u v,
        |g' s| ≤ |w' s| / lam + W * |φ'' s / (φ' s) ^ 2| := by
      intro s hs
      have hne := hφ'_ne s hs
      have hge := hderiv_ge s hs
      have hsplit : g' s = w' s / φ' s - w s * (φ'' s / (φ' s) ^ 2) := by
        simp only [g']
        field_simp [hne]
      rw [hsplit]
      calc |w' s / φ' s - w s * (φ'' s / (φ' s) ^ 2)|
          ≤ |w' s / φ' s| + |w s * (φ'' s / (φ' s) ^ 2)| := abs_sub _ _
        _ = |w' s| / |φ' s| + |w s| * |φ'' s / (φ' s) ^ 2| := by rw [abs_div, abs_mul]
        _ ≤ |w' s| / lam + W * |φ'' s / (φ' s) ^ 2| := by
            gcongr
            exact hw_le s hs
    have hint1 : IntervalIntegrable (fun s => |g' s|) volume u v :=
      hg'_cont.abs.intervalIntegrable_of_Icc huv
    have hint_w' : IntervalIntegrable (fun s => |w' s|) volume u v :=
      hw'_cont.abs.intervalIntegrable_of_Icc huv
    have hq_cont : ContinuousOn (fun s => φ'' s / (φ' s) ^ 2) (Set.Icc u v) :=
      hφ''_cont.div (hφ'_cont.pow 2) (fun s hs => pow_ne_zero 2 (hφ'_ne s hs))
    have hint_q : IntervalIntegrable (fun s => |φ'' s / (φ' s) ^ 2|) volume u v :=
      hq_cont.abs.intervalIntegrable_of_Icc huv
    have hstep1 : ∫ s in u..v, |g' s| ≤
        (∫ s in u..v, |w' s|) / lam + W * (∫ s in u..v, |φ'' s / (φ' s) ^ 2|) := by
      calc ∫ s in u..v, |g' s|
          ≤ ∫ s in u..v, (|w' s| / lam + W * |φ'' s / (φ' s) ^ 2|) :=
            integral_mono_on huv hint1 ((hint_w'.div_const lam).add (hint_q.const_mul W)) hpt
        _ = (∫ s in u..v, |w' s| / lam) + ∫ s in u..v, W * |φ'' s / (φ' s) ^ 2| :=
            integral_add (hint_w'.div_const lam) (hint_q.const_mul W)
        _ = (∫ s in u..v, |w' s|) / lam + W * ∫ s in u..v, |φ'' s / (φ' s) ^ 2| := by
            rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
    have hbound_w' : ∫ s in u..v, |w' s| ≤ 2 * W := by
      have hftc_w : ∫ s in u..v, w' s = w v - w u :=
        integral_eq_sub_of_hasDerivAt
          (fun s hs => hw s (by rwa [Set.uIcc_of_le huv] at hs))
          (hw'_cont.intervalIntegrable_of_Icc huv)
      have habs_eq : ∫ s in u..v, |w' s| = |∫ s in u..v, w' s| := by
        rcases hw'_sign with hpos | hneg
        · exact integral_abs_eq_abs_integral_of_nonneg huv hpos
        · exact integral_abs_eq_abs_integral_of_nonpos huv hneg
      rw [habs_eq, hftc_w]
      have hwu := hw_le u ⟨le_rfl, huv⟩
      have hwv := hw_le v ⟨huv, le_rfl⟩
      calc |w v - w u| ≤ |w v| + |w u| := abs_sub _ _
        _ ≤ W + W := add_le_add hwv hwu
        _ = 2 * W := by ring
    have hbound_q : ∫ s in u..v, |φ'' s / (φ' s) ^ 2| ≤ 2 / lam := by
      have hinv_deriv : ∀ s ∈ Set.uIcc u v,
          HasDerivAt (fun t => -(φ' t)⁻¹) (φ'' s / (φ' s) ^ 2) s := by
        intro s hs
        rw [Set.uIcc_of_le huv] at hs
        exact (((hφ' s hs).inv (hφ'_ne s hs)).neg).congr_deriv (by ring)
      have hftc_q : ∫ s in u..v, φ'' s / (φ' s) ^ 2 = -(φ' v)⁻¹ - -(φ' u)⁻¹ :=
        integral_eq_sub_of_hasDerivAt hinv_deriv (hq_cont.intervalIntegrable_of_Icc huv)
      have habs_eq : ∫ s in u..v, |φ'' s / (φ' s) ^ 2| = |∫ s in u..v, φ'' s / (φ' s) ^ 2| := by
        rcases hφ''_sign with hpos | hneg
        · exact integral_abs_eq_abs_integral_of_nonneg huv
            (fun s hs => div_nonneg (hpos s hs) (sq_nonneg _))
        · exact integral_abs_eq_abs_integral_of_nonpos huv
            (fun s hs => div_nonpos_of_nonpos_of_nonneg (hneg s hs) (sq_nonneg _))
      rw [habs_eq, hftc_q]
      have h1 : |(φ' u)⁻¹| ≤ lam⁻¹ := by
        rw [abs_inv]
        exact inv_anti₀ hlam (hderiv_ge u ⟨le_rfl, huv⟩)
      have h2 : |(φ' v)⁻¹| ≤ lam⁻¹ := by
        rw [abs_inv]
        exact inv_anti₀ hlam (hderiv_ge v ⟨huv, le_rfl⟩)
      calc |-(φ' v)⁻¹ - -(φ' u)⁻¹|
          = |(φ' u)⁻¹ - (φ' v)⁻¹| := by ring_nf
        _ ≤ |(φ' u)⁻¹| + |(φ' v)⁻¹| := abs_sub _ _
        _ ≤ lam⁻¹ + lam⁻¹ := add_le_add h1 h2
        _ = 2 / lam := by ring
    calc ∫ s in u..v, |g' s|
        ≤ (∫ s in u..v, |w' s|) / lam + W * (∫ s in u..v, |φ'' s / (φ' s) ^ 2|) := hstep1
      _ ≤ (2 * W) / lam + W * (2 / lam) := by gcongr
      _ = 4 * W / lam := by ring
  -- Combine boundary terms and integral bound.
  have hgu : ‖(g u : ℂ) * eChar (φ u)‖ ≤ W / lam := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_eChar, mul_one]
    simp only [g, abs_div]
    exact div_le_div₀ hW (hw_le u ⟨le_rfl, huv⟩) hlam (hderiv_ge u ⟨le_rfl, huv⟩)
  have hgv : ‖(g v : ℂ) * eChar (φ v)‖ ≤ W / lam := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_eChar, mul_one]
    simp only [g, abs_div]
    exact div_le_div₀ hW (hw_le v ⟨huv, le_rfl⟩) hlam (hderiv_ge v ⟨huv, le_rfl⟩)
  have hint_norm : ‖∫ s in u..v, (g' s : ℂ) * eChar (φ s)‖ ≤ 4 * W / lam := by
    calc ‖∫ s in u..v, (g' s : ℂ) * eChar (φ s)‖
        ≤ ∫ s in u..v, ‖(g' s : ℂ) * eChar (φ s)‖ := norm_integral_le_integral_norm huv
      _ = ∫ s in u..v, |g' s| := by
          refine integral_congr (fun s _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_eChar, mul_one]
      _ ≤ 4 * W / lam := hg'_bound
  have htotal : 2 * Real.pi * ‖∫ s in u..v, (w s : ℂ) * eChar (φ s)‖ ≤ 6 * W / lam := by
    calc 2 * Real.pi * ‖∫ s in u..v, (w s : ℂ) * eChar (φ s)‖
        = ‖c * ∫ s in u..v, (w s : ℂ) * eChar (φ s)‖ := by rw [norm_mul, hc_norm]
      _ = ‖(g v : ℂ) * eChar (φ v) - (g u : ℂ) * eChar (φ u) -
            ∫ s in u..v, (g' s : ℂ) * eChar (φ s)‖ := by rw [← hlhs, hibp]
      _ ≤ ‖(g v : ℂ) * eChar (φ v) - (g u : ℂ) * eChar (φ u)‖ +
            ‖∫ s in u..v, (g' s : ℂ) * eChar (φ s)‖ := norm_sub_le _ _
      _ ≤ ‖(g v : ℂ) * eChar (φ v)‖ + ‖(g u : ℂ) * eChar (φ u)‖ +
            ‖∫ s in u..v, (g' s : ℂ) * eChar (φ s)‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ W / lam + W / lam + 4 * W / lam := by linarith
      _ = 6 * W / lam := by ring
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  rw [le_div_iff₀ (mul_pos Real.pi_pos hlam)]
  have hmul := (le_div_iff₀ hlam).mp htotal
  linarith

/-! ## Second-Derivative Weighted Oscillatory Integral Bound -/

/-- If `f` is continuous on `[u, v]` and `|f s| ≥ c > 0` everywhere on `[u, v]`, then `f` has
constant sign on `[u, v]`. -/
lemma constant_sign_of_abs_ge {u v c : ℝ} {f : ℝ → ℝ} (huv : u ≤ v) (hc : 0 < c)
    (hf_cont : ContinuousOn f (Set.Icc u v)) (hf_ge : ∀ s ∈ Set.Icc u v, c ≤ |f s|) :
    (∀ s ∈ Set.Icc u v, c ≤ f s) ∨ (∀ s ∈ Set.Icc u v, f s ≤ -c) := by
  have hu_mem : u ∈ Set.Icc u v := ⟨le_rfl, huv⟩
  rcases le_or_gt 0 (f u) with hu_pos | hu_neg
  · left
    intro s hs
    by_contra hlt
    push Not at hlt
    have hneg : f s ≤ -c := by
      have hge := hf_ge s hs
      rcases le_or_gt 0 (f s) with h0 | h0
      · rw [abs_of_nonneg h0] at hge; linarith
      · rw [abs_of_neg h0] at hge; linarith
    have hpos : c ≤ f u := by
      have hge := hf_ge u hu_mem
      rwa [abs_of_nonneg hu_pos] at hge
    have h0_mem : (0 : ℝ) ∈ Set.Icc (f s) (f u) := ⟨by linarith, by linarith⟩
    have hsub : Set.Icc u s ⊆ Set.Icc u v := Set.Icc_subset_Icc_right hs.2
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hs.1 (hf_cont.mono hsub) h0_mem
    have := hf_ge t (hsub ht)
    rw [hft, abs_zero] at this
    linarith
  · right
    intro s hs
    by_contra hgt
    push Not at hgt
    have hpos : c ≤ f s := by
      have hge := hf_ge s hs
      rcases le_or_gt 0 (f s) with h0 | h0
      · rwa [abs_of_nonneg h0] at hge
      · rw [abs_of_neg h0] at hge; linarith
    have hneg : f u ≤ -c := by
      have hge := hf_ge u hu_mem
      rw [abs_of_neg hu_neg] at hge; linarith
    have h0_mem : (0 : ℝ) ∈ Set.Icc (f u) (f s) := ⟨by linarith, by linarith⟩
    have hsub : Set.Icc u s ⊆ Set.Icc u v := Set.Icc_subset_Icc_right hs.2
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hs.1 (hf_cont.mono hsub) h0_mem
    have := hf_ge t (hsub ht)
    rw [hft, abs_zero] at this
    linarith

private lemma norm_integral_eChar_mul_le_of_secondDeriv_pos {u v c W lam : ℝ}
    {φ φ' φ'' w w' : ℝ → ℝ}
    (huv : u ≤ v) (hc : 0 < c) (hW : 0 ≤ W) (hlam : 0 < lam)
    (hφ : ∀ s ∈ Set.Icc u v, HasDerivAt φ (φ' s) s)
    (hφ' : ∀ s ∈ Set.Icc u v, HasDerivAt φ' (φ'' s) s)
    (hφ''_cont : ContinuousOn φ'' (Set.Icc u v))
    (hw : ∀ s ∈ Set.Icc u v, HasDerivAt w (w' s) s)
    (hw'_cont : ContinuousOn w' (Set.Icc u v))
    (hw'_sign : (∀ s ∈ Set.Icc u v, 0 ≤ w' s) ∨ (∀ s ∈ Set.Icc u v, w' s ≤ 0))
    (hφ''_ge : ∀ s ∈ Set.Icc u v, c ≤ φ'' s)
    (hw_le : ∀ s ∈ Set.Icc u v, |w s| ≤ W) :
    ‖∫ s in u..v, (w s : ℂ) * eChar (φ s)‖ ≤ 6 * W / (Real.pi * lam) + 2 * W * lam / c := by
  have hφ_cont : ContinuousOn φ (Set.Icc u v) :=
    fun s hs => (hφ s hs).continuousAt.continuousWithinAt
  have hφ'_cont : ContinuousOn φ' (Set.Icc u v) :=
    fun s hs => (hφ' s hs).continuousAt.continuousWithinAt
  have hw_cont : ContinuousOn w (Set.Icc u v) :=
    fun s hs => (hw s hs).continuousAt.continuousWithinAt
  have hintegrand_cont : ContinuousOn (fun s => (w s : ℂ) * eChar (φ s)) (Set.Icc u v) :=
    (Complex.continuous_ofReal.comp_continuousOn hw_cont).mul
      (continuous_eChar.comp_continuousOn hφ_cont)
  -- Growth lower bound on `φ'`: `c * (s₂ - s₁) ≤ φ' s₂ - φ' s₁`.
  have hφ'_growth : ∀ s₁ ∈ Set.Icc u v, ∀ s₂ ∈ Set.Icc u v, s₁ ≤ s₂ →
      c * (s₂ - s₁) ≤ φ' s₂ - φ' s₁ := by
    intro s₁ hs₁ s₂ hs₂ h12
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · simp
    · have hsub : Set.Icc s₁ s₂ ⊆ Set.Icc u v := Set.Icc_subset_Icc hs₁.1 hs₂.2
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ' φ'' hlt
        (hφ'_cont.mono hsub) (fun x hx => hφ' x (hsub (Set.Ioo_subset_Icc_self hx)))
      have hge := hφ''_ge ξ (hsub (Set.Ioo_subset_Icc_self hξ))
      have hpos : 0 < s₂ - s₁ := sub_pos.mpr hlt
      rw [eq_div_iff hpos.ne'] at hslope
      nlinarith
  have hφ'_mono : MonotoneOn φ' (Set.Icc u v) := by
    intro s₁ hs₁ s₂ hs₂ h12
    have := hφ'_growth s₁ hs₁ s₂ hs₂ h12
    nlinarith
  -- Choose `s₁ ∈ [u, v]` where `φ'` crosses `-lam`.
  have hs₁_ex : ∃ s₁ ∈ Set.Icc u v,
      (∀ s ∈ Set.Icc u s₁, u < s₁ → φ' s ≤ -lam) ∧
      (s₁ < v → -lam ≤ φ' s₁) := by
    by_cases h1 : -lam ≤ φ' u
    · exact ⟨u, ⟨le_rfl, huv⟩, fun _ _ h => (lt_irrefl _ h).elim, fun _ => h1⟩
    · push Not at h1
      by_cases h2 : φ' v ≤ -lam
      · refine ⟨v, ⟨huv, le_rfl⟩, ?_, fun h => (lt_irrefl _ h).elim⟩
        intro s hs _
        exact (hφ'_mono hs ⟨huv, le_rfl⟩ hs.2).trans h2
      · push Not at h2
        obtain ⟨s₁, hs₁, hfs₁⟩ :=
          intermediate_value_Icc huv hφ'_cont ⟨h1.le, h2.le⟩
        refine ⟨s₁, hs₁, ?_, fun _ => hfs₁.ge⟩
        intro s hs _
        exact (hφ'_mono ⟨hs.1, hs.2.trans hs₁.2⟩ hs₁ hs.2).trans hfs₁.le
  -- Choose `s₂ ∈ [u, v]` where `φ'` crosses `lam`.
  have hs₂_ex : ∃ s₂ ∈ Set.Icc u v,
      (u < s₂ → φ' s₂ ≤ lam) ∧
      (∀ s ∈ Set.Icc s₂ v, s₂ < v → lam ≤ φ' s) := by
    by_cases h1 : lam ≤ φ' u
    · refine ⟨u, ⟨le_rfl, huv⟩, fun h => (lt_irrefl _ h).elim, ?_⟩
      intro s hs _
      exact h1.trans (hφ'_mono ⟨le_rfl, huv⟩ hs hs.1)
    · push Not at h1
      by_cases h2 : φ' v ≤ lam
      · exact ⟨v, ⟨huv, le_rfl⟩, fun _ => h2, fun _ _ h => (lt_irrefl _ h).elim⟩
      · push Not at h2
        obtain ⟨s₂, hs₂, hfs₂⟩ :=
          intermediate_value_Icc huv hφ'_cont ⟨h1.le, h2.le⟩
        refine ⟨s₂, hs₂, fun _ => hfs₂.le, ?_⟩
        intro s hs _
        exact hfs₂.ge.trans (hφ'_mono hs₂ ⟨hs₂.1.trans hs.1, hs.2⟩ hs.1)
  obtain ⟨s₁, hs₁, hleft_le, hs₁_ge⟩ := hs₁_ex
  obtain ⟨s₂, hs₂, hs₂_le, hright_ge⟩ := hs₂_ex
  have hs₁₂ : s₁ ≤ s₂ := by
    by_contra hgt
    push Not at hgt
    have h1 : φ' s₂ ≤ -lam := hleft_le s₂ ⟨hs₂.1, hgt.le⟩ (lt_of_le_of_lt hs₂.1 hgt)
    have h2 : lam ≤ φ' s₁ := hright_ge s₁ ⟨hgt.le, hs₁.2⟩ (lt_of_lt_of_le hgt hs₁.2)
    have h3 : φ' s₂ ≤ φ' s₁ := hφ'_mono hs₂ hs₁ hgt.le
    -- Actually `hleft_le` already implies `φ' s₁ ≤ -lam` too!
    have h4 : φ' s₁ ≤ -lam := hleft_le s₁ ⟨hs₁.1, le_rfl⟩ (lt_of_le_of_lt hs₂.1 hgt)
    linarith
  -- Split integral into `[u, s₁]`, `[s₁, s₂]`, `[s₂, v]`.
  have hI1 : IntervalIntegrable (fun s => (w s : ℂ) * eChar (φ s)) volume u s₁ :=
    (hintegrand_cont.mono (Set.Icc_subset_Icc_right hs₁.2)).intervalIntegrable_of_Icc hs₁.1
  have hI2 : IntervalIntegrable (fun s => (w s : ℂ) * eChar (φ s)) volume s₁ s₂ :=
    (hintegrand_cont.mono (Set.Icc_subset_Icc hs₁.1 hs₂.2)).intervalIntegrable_of_Icc hs₁₂
  have hI3 : IntervalIntegrable (fun s => (w s : ℂ) * eChar (φ s)) volume s₂ v :=
    (hintegrand_cont.mono (Set.Icc_subset_Icc_left hs₂.1)).intervalIntegrable_of_Icc hs₂.2
  have hsplit : ∫ s in u..v, (w s : ℂ) * eChar (φ s) =
      (∫ s in u..s₁, (w s : ℂ) * eChar (φ s)) +
      (∫ s in s₁..s₂, (w s : ℂ) * eChar (φ s)) +
      (∫ s in s₂..v, (w s : ℂ) * eChar (φ s)) := by
    rw [integral_add_adjacent_intervals hI1 hI2,
      integral_add_adjacent_intervals (hI1.trans hI2) hI3]
  -- Bound part 1: `[u, s₁]`.
  have hb1 : ‖∫ s in u..s₁, (w s : ℂ) * eChar (φ s)‖ ≤ 3 * W / (Real.pi * lam) := by
    rcases eq_or_lt_of_le hs₁.1 with rfl | hlt
    · simp only [integral_same, norm_zero]; positivity
    · have hsub : Set.Icc u s₁ ⊆ Set.Icc u v := Set.Icc_subset_Icc_right hs₁.2
      exact norm_integral_eChar_mul_le_of_deriv_ge hs₁.1 hlam hW
        (fun s hs => hφ s (hsub hs)) (fun s hs => hφ' s (hsub hs)) (hφ''_cont.mono hsub)
        (fun s hs => hw s (hsub hs)) (hw'_cont.mono hsub)
        (Or.inl fun s hs => (hc.le.trans (hφ''_ge s (hsub hs))))
        (hw'_sign.imp (fun h s hs => h s (hsub hs)) (fun h s hs => h s (hsub hs)))
        (fun s hs => by
          have := hleft_le s hs hlt
          rw [abs_of_nonpos (by linarith)]; linarith)
        (fun s hs => hw_le s (hsub hs))
  -- Bound part 3: `[s₂, v]`.
  have hb3 : ‖∫ s in s₂..v, (w s : ℂ) * eChar (φ s)‖ ≤ 3 * W / (Real.pi * lam) := by
    rcases eq_or_lt_of_le hs₂.2 with rfl | hlt
    · simp only [integral_same, norm_zero]; positivity
    · have hsub : Set.Icc s₂ v ⊆ Set.Icc u v := Set.Icc_subset_Icc_left hs₂.1
      exact norm_integral_eChar_mul_le_of_deriv_ge hs₂.2 hlam hW
        (fun s hs => hφ s (hsub hs)) (fun s hs => hφ' s (hsub hs)) (hφ''_cont.mono hsub)
        (fun s hs => hw s (hsub hs)) (hw'_cont.mono hsub)
        (Or.inl fun s hs => (hc.le.trans (hφ''_ge s (hsub hs))))
        (hw'_sign.imp (fun h s hs => h s (hsub hs)) (fun h s hs => h s (hsub hs)))
        (fun s hs => by
          have := hright_ge s hs hlt
          rw [abs_of_nonneg (by linarith)]; linarith)
        (fun s hs => hw_le s (hsub hs))
  -- Bound part 2: `[s₁, s₂]` has length at most `2 * lam / c`.
  have hb2 : ‖∫ s in s₁..s₂, (w s : ℂ) * eChar (φ s)‖ ≤ 2 * W * lam / c := by
    rcases eq_or_lt_of_le hs₁₂ with rfl | hlt
    · simp only [integral_same, norm_zero]; positivity
    · have hlen : s₂ - s₁ ≤ 2 * lam / c := by
        have h1 : -lam ≤ φ' s₁ := hs₁_ge (lt_of_lt_of_le hlt hs₂.2)
        have h2 : φ' s₂ ≤ lam := hs₂_le (lt_of_le_of_lt hs₁.1 hlt)
        have h3 := hφ'_growth s₁ hs₁ s₂ hs₂ hs₁₂
        rw [le_div_iff₀ hc]
        linarith
      have hsub : Set.Icc s₁ s₂ ⊆ Set.Icc u v := Set.Icc_subset_Icc hs₁.1 hs₂.2
      calc ‖∫ s in s₁..s₂, (w s : ℂ) * eChar (φ s)‖
          ≤ W * |s₂ - s₁| := by
            refine norm_integral_le_of_norm_le_const (fun s hs => ?_)
            rw [Set.uIoc_of_le hs₁₂] at hs
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_eChar, mul_one]
            exact hw_le s (hsub (Set.Ioc_subset_Icc_self hs))
        _ = W * (s₂ - s₁) := by rw [abs_of_nonneg (sub_nonneg.mpr hs₁₂)]
        _ ≤ W * (2 * lam / c) := mul_le_mul_of_nonneg_left hlen hW
        _ = 2 * W * lam / c := by ring
  rw [hsplit]
  calc ‖(∫ s in u..s₁, (w s : ℂ) * eChar (φ s)) +
          (∫ s in s₁..s₂, (w s : ℂ) * eChar (φ s)) +
          (∫ s in s₂..v, (w s : ℂ) * eChar (φ s))‖
      ≤ ‖(∫ s in u..s₁, (w s : ℂ) * eChar (φ s)) +
          (∫ s in s₁..s₂, (w s : ℂ) * eChar (φ s))‖ +
        ‖∫ s in s₂..v, (w s : ℂ) * eChar (φ s)‖ := norm_add_le _ _
    _ ≤ ‖∫ s in u..s₁, (w s : ℂ) * eChar (φ s)‖ +
        ‖∫ s in s₁..s₂, (w s : ℂ) * eChar (φ s)‖ +
        ‖∫ s in s₂..v, (w s : ℂ) * eChar (φ s)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ 3 * W / (Real.pi * lam) + 2 * W * lam / c + 3 * W / (Real.pi * lam) := by linarith
    _ = 6 * W / (Real.pi * lam) + 2 * W * lam / c := by ring

/-- Weighted van der Corput second-derivative oscillatory integral bound:
if `|φ''(s)| ≥ c > 0` on `[u, v]` and `w` is `C¹` monotone with `|w| ≤ W`, then
`‖∫ s in u..v, (w s : ℂ) * eChar (φ s)‖ ≤ 4 * W / Real.sqrt c`. -/
theorem norm_integral_eChar_mul_le_of_secondDeriv_ge {u v c W : ℝ}
    {φ φ' φ'' w w' : ℝ → ℝ}
    (huv : u ≤ v) (hc : 0 < c) (hW : 0 ≤ W)
    (hφ : ∀ s ∈ Set.Icc u v, HasDerivAt φ (φ' s) s)
    (hφ' : ∀ s ∈ Set.Icc u v, HasDerivAt φ' (φ'' s) s)
    (hφ''_cont : ContinuousOn φ'' (Set.Icc u v))
    (hw : ∀ s ∈ Set.Icc u v, HasDerivAt w (w' s) s)
    (hw'_cont : ContinuousOn w' (Set.Icc u v))
    (hw'_sign : (∀ s ∈ Set.Icc u v, 0 ≤ w' s) ∨ (∀ s ∈ Set.Icc u v, w' s ≤ 0))
    (hφ''_ge : ∀ s ∈ Set.Icc u v, c ≤ |φ'' s|)
    (hw_le : ∀ s ∈ Set.Icc u v, |w s| ≤ W) :
    ‖∫ s in u..v, (w s : ℂ) * eChar (φ s)‖ ≤ 4 * W / Real.sqrt c := by
  have hlam : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hcoef : 6 * W / (Real.pi * Real.sqrt c) + 2 * W * Real.sqrt c / c ≤ 4 * W / Real.sqrt c := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h1 : 6 * W / (Real.pi * Real.sqrt c) ≤ 2 * W / Real.sqrt c := by
      have hmul : 6 * W / (Real.pi * Real.sqrt c) = (6 / Real.pi) * (W / Real.sqrt c) := by ring
      have hmul2 : 2 * W / Real.sqrt c = 2 * (W / Real.sqrt c) := by ring
      rw [hmul, hmul2]
      gcongr
      rw [div_le_iff₀ Real.pi_pos]
      linarith
    have h2 : 2 * W * Real.sqrt c / c = 2 * W / Real.sqrt c := by
      have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
      field_simp [hc.ne', hlam.ne']
      nlinarith
    have hadd : 2 * W / Real.sqrt c + 2 * W / Real.sqrt c = 4 * W / Real.sqrt c := by ring
    linarith
  rcases constant_sign_of_abs_ge huv hc hφ''_cont hφ''_ge with hpos | hneg
  · exact (norm_integral_eChar_mul_le_of_secondDeriv_pos huv hc hW hlam
      hφ hφ' hφ''_cont hw hw'_cont hw'_sign hpos hw_le).trans hcoef
  · -- Negate `φ`, taking complex conjugate of the integral.
    have hconj : ‖∫ s in u..v, (w s : ℂ) * eChar (φ s)‖ =
        ‖∫ s in u..v, (w s : ℂ) * eChar (-φ s)‖ := by
      have hint : IntervalIntegrable (fun s => (w s : ℂ) * eChar (φ s)) volume u v :=
        ((Complex.continuous_ofReal.comp_continuousOn
          (fun s hs => (hw s hs).continuousAt.continuousWithinAt)).mul
          (continuous_eChar.comp_continuousOn
            (fun s hs => (hφ s hs).continuousAt.continuousWithinAt))).intervalIntegrable_of_Icc huv
      have hstar : star (∫ s in u..v, (w s : ℂ) * eChar (φ s)) =
          ∫ s in u..v, (w s : ℂ) * eChar (-φ s) := by
        have hc_comm := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint
        change (starRingEnd ℂ) (∫ s in u..v, (w s : ℂ) * eChar (φ s)) = _
        rw [← Complex.conjCLE_apply, ← ContinuousLinearEquiv.coe_coe, ← hc_comm]
        refine integral_congr (fun s _ => ?_)
        simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul,
          Complex.conj_ofReal, ← Complex.star_def, star_eChar]
      rw [← norm_star, hstar]
    rw [hconj]
    refine (norm_integral_eChar_mul_le_of_secondDeriv_pos huv hc hW hlam
      (fun s hs => (hφ s hs).neg) (fun s hs => (hφ' s hs).neg) hφ''_cont.neg
      hw hw'_cont hw'_sign (fun s hs => by linarith [hneg s hs]) hw_le).trans hcoef

/-! ## Application to the Phase `t ↦ N / t + M / t ^ j` -/

/-- Substitution `t = P / s` for the oscillatory integral `∫ t in a..b, e(N / t + M / t ^ j)`. -/
theorem integral_eChar_phase_eq_subst {P a b N M : ℝ} {j : ℕ}
    (hP : 0 < P) (ha : P ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, eChar (N / t + M / t ^ j) =
      (P : ℂ) * ∫ s in (P / b)..(P / a),
        ((1 / s ^ 2 : ℝ) : ℂ) * eChar ((N / P) * s + (M / P ^ j) * s ^ j) := by
  have hb_pos : 0 < b := lt_of_lt_of_le (lt_of_lt_of_le hP ha) hab
  have ha_pos : 0 < a := lt_of_lt_of_le hP ha
  have hPb_le_Pa : P / b ≤ P / a := div_le_div_of_nonneg_left hP.le ha_pos hab
  have hPb_pos : 0 < P / b := div_pos hP hb_pos
  have hsub := integral_deriv_smul_comp' (a := P / b) (b := P / a)
    (f := fun s => P / s) (f' := fun s => -P / s ^ 2)
    (g := fun t => eChar (N / t + M / t ^ j))
    (fun s hs => by
      rw [Set.uIcc_of_le hPb_le_Pa] at hs
      have hs_pos : 0 < s := lt_of_lt_of_le hPb_pos hs.1
      exact ((hasDerivAt_const s P).div (hasDerivAt_id s) hs_pos.ne').congr_deriv
        (by simp only [id_eq]; ring))
    (by
      rw [Set.uIcc_of_le hPb_le_Pa]
      refine continuousOn_const.div (continuousOn_id.pow 2) (fun s hs => ?_)
      exact pow_ne_zero 2 (lt_of_lt_of_le hPb_pos hs.1).ne')
    (by
      refine continuous_eChar.comp_continuousOn ?_
      rintro t ⟨s, hs, rfl⟩
      rw [Set.uIcc_of_le hPb_le_Pa] at hs
      have hs_pos : 0 < s := lt_of_lt_of_le hPb_pos hs.1
      have ht_pos : 0 < P / s := div_pos hP hs_pos
      refine ContinuousAt.continuousWithinAt ?_
      have hne : P / s ≠ 0 := ht_pos.ne'
      fun_prop (disch := positivity))
  have hfa : P / (P / a) = a := div_div_cancel₀ hP.ne'
  have hfb : P / (P / b) = b := div_div_cancel₀ hP.ne'
  rw [hfa, hfb, integral_symm a b] at hsub
  simp only [Function.comp_apply] at hsub
  have hneg_eq : ∫ t in a..b, eChar (N / t + M / t ^ j) =
      -(∫ s in (P / b)..(P / a), (-P / s ^ 2) • eChar (N / (P / s) + M / (P / s) ^ j)) := by
    rw [hsub, neg_neg]
  rw [hneg_eq, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
  refine integral_congr (fun s hs => ?_)
  rw [Set.uIcc_of_le hPb_le_Pa] at hs
  have hs_pos : 0 < s := lt_of_lt_of_le hPb_pos hs.1
  have hphase : N / (P / s) + M / (P / s) ^ j = (N / P) * s + (M / P ^ j) * s ^ j := by
    rw [div_pow]
    field_simp [hP.ne', hs_pos.ne']
  rw [hphase, Complex.real_smul]
  push_cast
  ring

/-- Main oscillatory integral bound for Section 4 (`main.tex` lines 905–910):
for `0 < P ≤ a ≤ b ≤ 2 * P`, `2 ≤ j`, `(P / b) ^ (j - 1) ≥ 1 / 2`, and `F = |N|/P + |M|/P^j ≥ 1`,
we have `‖∫ t in a..b, e(N / t + M / t ^ j)‖ ≤ 40 * P / √F`. -/
theorem norm_integral_eChar_phase_le {P a b N M : ℝ} {j : ℕ}
    (hP : 0 < P) (ha : P ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * P)
    (hj : 2 ≤ j) (hpow : (1 : ℝ) / 2 ≤ (P / b) ^ (j - 1))
    (hF : 1 ≤ |N| / P + |M| / P ^ j) :
    ‖∫ t in a..b, eChar (N / t + M / t ^ j)‖ ≤ 40 * P / Real.sqrt (|N| / P + |M| / P ^ j) := by
  set F : ℝ := |N| / P + |M| / P ^ j
  set u : ℝ := P / b
  set v : ℝ := P / a
  set a₀ : ℝ := N / P
  set b₀ : ℝ := M / P ^ j
  have hF_pos : 0 < F := lt_of_lt_of_le zero_lt_one hF
  have ha_pos : 0 < a := lt_of_lt_of_le hP ha
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have huv : u ≤ v := div_le_div_of_nonneg_left hP.le ha_pos hab
  have hu_ge_half : (1 : ℝ) / 2 ≤ u := by
    rw [div_le_div_iff₀ two_pos hb_pos]
    linarith
  have hv_le_one : v ≤ 1 := (div_le_one ha_pos).mpr ha
  have hs_bounds : ∀ s ∈ Set.Icc u v, (1 : ℝ) / 2 ≤ s ∧ s ≤ 1 :=
    fun s hs => ⟨hu_ge_half.trans hs.1, hs.2.trans hv_le_one⟩
  have hF_eq : |a₀| + |b₀| = F := by
    simp only [a₀, b₀, F, abs_div, abs_of_pos hP, abs_of_pos (pow_pos hP j)]
  rw [integral_eChar_phase_eq_subst hP ha hab, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hP.le]
  -- Define phase `φ(s) = a₀ * s + b₀ * s ^ j` and weight `w(s) = 1 / s ^ 2`.
  let φ : ℝ → ℝ := fun s => a₀ * s + b₀ * s ^ j
  let φ' : ℝ → ℝ := fun s => a₀ + (j : ℝ) * b₀ * s ^ (j - 1)
  let φ'' : ℝ → ℝ := fun s => (j : ℝ) * ((j - 1 : ℕ) : ℝ) * b₀ * s ^ (j - 2)
  let w : ℝ → ℝ := fun s => 1 / s ^ 2
  let w' : ℝ → ℝ := fun s => -2 / s ^ 3
  have hφ_deriv : ∀ s ∈ Set.Icc u v, HasDerivAt φ (φ' s) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ => a₀ * t) a₀ s := by
      simpa using (hasDerivAt_id s).const_mul a₀
    have h2 : HasDerivAt (fun t : ℝ => b₀ * t ^ j) ((j : ℝ) * b₀ * s ^ (j - 1)) s :=
      ((hasDerivAt_pow j s).const_mul b₀).congr_deriv (by ring)
    exact h1.add h2
  have hφ'_deriv : ∀ s ∈ Set.Icc u v, HasDerivAt φ' (φ'' s) s := by
    intro s _
    have h1 : HasDerivAt (fun _ : ℝ => a₀) 0 s := hasDerivAt_const s a₀
    have h2 : HasDerivAt (fun t : ℝ => (j : ℝ) * b₀ * t ^ (j - 1))
        ((j : ℝ) * ((j - 1 : ℕ) : ℝ) * b₀ * s ^ (j - 2)) s := by
      refine ((hasDerivAt_pow (j - 1) s).const_mul ((j : ℝ) * b₀)).congr_deriv ?_
      have hj2 : j - 1 - 1 = j - 2 := by omega
      rw [hj2]
      ring
    exact (h1.add h2).congr_deriv (by simp [φ''])
  have hφ''_cont : ContinuousOn φ'' (Set.Icc u v) := by
    unfold φ''
    fun_prop
  have hw_deriv : ∀ s ∈ Set.Icc u v, HasDerivAt w (w' s) s := by
    intro s hs
    have hs_pos : 0 < s := by linarith [(hs_bounds s hs).1]
    refine ((hasDerivAt_const s (1 : ℝ)).div (hasDerivAt_pow 2 s)
      (pow_ne_zero 2 hs_pos.ne')).congr_deriv ?_
    simp only [w', Nat.cast_ofNat]
    field_simp [hs_pos.ne']
    ring
  have hw'_cont : ContinuousOn w' (Set.Icc u v) := by
    refine continuousOn_const.div (continuousOn_id.pow 3) (fun s hs => ?_)
    have hs_pos : 0 < s := by linarith [(hs_bounds s hs).1]
    exact pow_ne_zero 3 hs_pos.ne'
  have hw'_nonpos : ∀ s ∈ Set.Icc u v, w' s ≤ 0 := by
    intro s hs
    have hs_pos : 0 < s := by linarith [(hs_bounds s hs).1]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_nonneg hs_pos.le 3)
  have hw_le : ∀ s ∈ Set.Icc u v, |w s| ≤ 4 := by
    intro s hs
    have hs_half := (hs_bounds s hs).1
    have hs_pos : 0 < s := by linarith
    simp only [w, abs_of_pos (div_pos one_pos (pow_pos hs_pos 2))]
    rw [div_le_iff₀ (pow_pos hs_pos 2)]
    nlinarith
  -- Show the integral norm is at most `40 / √F`.
  suffices hmain : ‖∫ s in u..v, ((w s : ℝ) : ℂ) * eChar (φ s)‖ ≤ 40 / Real.sqrt F by
    calc P * ‖∫ s in u..v, ((w s : ℝ) : ℂ) * eChar (φ s)‖
        ≤ P * (40 / Real.sqrt F) := mul_le_mul_of_nonneg_left hmain hP.le
      _ = 40 * P / Real.sqrt F := by ring
  by_cases hcase : (j : ℝ) * |b₀| ≤ |a₀| / 2
  · -- Case 1: first derivative is uniformly bounded below by `F / 3`.
    have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
    have hb₀_le : |b₀| ≤ |a₀| / 2 := by
      calc |b₀| = 1 * |b₀| := (one_mul _).symm
        _ ≤ (j : ℝ) * |b₀| := mul_le_mul_of_nonneg_right hj_ge1 (abs_nonneg _)
        _ ≤ |a₀| / 2 := hcase
    have ha₀_ge : 2 * F / 3 ≤ |a₀| := by linarith
    have hderiv_ge : ∀ s ∈ Set.Icc u v, F / 3 ≤ |φ' s| := by
      intro s hs
      have ⟨hs_half, hs_one⟩ := hs_bounds s hs
      have hs_pow_le : s ^ (j - 1) ≤ 1 := pow_le_one₀ (by linarith) hs_one
      have hterm : |(j : ℝ) * b₀ * s ^ (j - 1)| ≤ |a₀| / 2 := by
        have hs0 : 0 ≤ s := by linarith
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j),
          abs_of_nonneg (pow_nonneg hs0 (j - 1))]
        calc (j : ℝ) * |b₀| * s ^ (j - 1) ≤ (j : ℝ) * |b₀| * 1 := by gcongr
          _ = (j : ℝ) * |b₀| := mul_one _
          _ ≤ |a₀| / 2 := hcase
      have htri : |a₀| ≤ |a₀ + (j : ℝ) * b₀ * s ^ (j - 1)| + |(j : ℝ) * b₀ * s ^ (j - 1)| := by
        have h := abs_add_le (a₀ + (j : ℝ) * b₀ * s ^ (j - 1)) (-((j : ℝ) * b₀ * s ^ (j - 1)))
        simpa [abs_neg] using h
      simp only [φ']
      linarith
    have hφ''_sign : (∀ s ∈ Set.Icc u v, 0 ≤ φ'' s) ∨ (∀ s ∈ Set.Icc u v, φ'' s ≤ 0) := by
      rcases le_or_gt 0 b₀ with hb0 | hb0
      · left; intro s hs
        have hs_pos : 0 ≤ s := by linarith [(hs_bounds s hs).1]
        exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hb0)
          (pow_nonneg hs_pos _)
      · right; intro s hs
        have hs_pos : 0 ≤ s := by linarith [(hs_bounds s hs).1]
        have hcoef : 0 ≤ (j : ℝ) * ((j - 1 : ℕ) : ℝ) := by positivity
        have h1 : (j : ℝ) * ((j - 1 : ℕ) : ℝ) * b₀ ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hcoef hb0.le
        exact mul_nonpos_of_nonpos_of_nonneg h1 (pow_nonneg hs_pos _)
    have h1 := norm_integral_eChar_mul_le_of_deriv_ge huv (by positivity : 0 < F / 3)
      (by norm_num : (0 : ℝ) ≤ 4) hφ_deriv hφ'_deriv hφ''_cont hw_deriv hw'_cont
      hφ''_sign (Or.inr hw'_nonpos) hderiv_ge hw_le
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsqrt_le : Real.sqrt F ≤ F := by
      have hsq : Real.sqrt F * Real.sqrt F = F := Real.mul_self_sqrt hF_pos.le
      have h1_le : 1 ≤ Real.sqrt F := Real.one_le_sqrt.mpr hF
      nlinarith
    calc ‖∫ s in u..v, ((w s : ℝ) : ℂ) * eChar (φ s)‖
        ≤ 3 * 4 / (Real.pi * (F / 3)) := h1
      _ = (36 / Real.pi) / F := by ring
      _ ≤ 12 / F := by
          gcongr
          rw [div_le_iff₀ Real.pi_pos]
          linarith
      _ ≤ 40 / Real.sqrt F := by
          rw [div_le_div_iff₀ hF_pos (Real.sqrt_pos.mpr hF_pos)]
          nlinarith
  · -- Case 2: second derivative has magnitude at least `F / 6`.
    push Not at hcase
    have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
    have hjb₀_ge : F / 3 ≤ (j : ℝ) * |b₀| := by
      have hb₀_le : |b₀| ≤ (j : ℝ) * |b₀| := le_mul_of_one_le_left (abs_nonneg _) hj_ge1
      linarith
    have hφ''_ge : ∀ s ∈ Set.Icc u v, F / 6 ≤ |φ'' s| := by
      intro s hs
      have ⟨hs_half, hs_one⟩ := hs_bounds s hs
      have hs_pos : 0 < s := by linarith
      have hj1_ge1 : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j - 1)
      have hs_pow_ge : (1 : ℝ) / 2 ≤ s ^ (j - 2) := by
        have h1 : (1 : ℝ) / 2 ≤ u ^ (j - 1) := hpow
        have h2 : u ^ (j - 1) ≤ s ^ (j - 1) := pow_le_pow_left₀ (by linarith) hs.1 (j - 1)
        have h3 : s ^ (j - 1) ≤ s ^ (j - 2) := by
          have hj_eq : j - 1 = (j - 2) + 1 := by omega
          rw [hj_eq, pow_succ]
          calc s ^ (j - 2) * s ≤ s ^ (j - 2) * 1 :=
                mul_le_mul_of_nonneg_left hs_one (pow_nonneg hs_pos.le _)
            _ = s ^ (j - 2) := mul_one _
        linarith
      simp only [φ'', abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (j - 1)),
        abs_of_nonneg (pow_nonneg hs_pos.le (j - 2))]
      have h1 : (j : ℝ) * |b₀| ≤ (j : ℝ) * ((j - 1 : ℕ) : ℝ) * |b₀| := by
        have : (j : ℝ) * |b₀| * 1 ≤ (j : ℝ) * |b₀| * ((j - 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hj1_ge1 (by positivity)
        linarith
      calc F / 6 = (F / 3) * (1 / 2) := by ring
        _ ≤ ((j : ℝ) * |b₀|) * (1 / 2) := by gcongr
        _ ≤ ((j : ℝ) * ((j - 1 : ℕ) : ℝ) * |b₀|) * s ^ (j - 2) := by gcongr
    have h2 := norm_integral_eChar_mul_le_of_secondDeriv_ge huv (by positivity : 0 < F / 6)
      (by norm_num : (0 : ℝ) ≤ 4) hφ_deriv hφ'_deriv hφ''_cont hw_deriv hw'_cont
      (Or.inr hw'_nonpos) hφ''_ge hw_le
    have hsqrt6 : Real.sqrt 6 ≤ (5 : ℝ) / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    calc ‖∫ s in u..v, ((w s : ℝ) : ℂ) * eChar (φ s)‖
        ≤ 4 * 4 / Real.sqrt (F / 6) := h2
      _ = 16 * Real.sqrt 6 / Real.sqrt F := by
          rw [Real.sqrt_div hF_pos.le]
          field_simp [(Real.sqrt_pos.mpr hF_pos).ne',
            (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne']
          ring
      _ ≤ 16 * (5 / 2) / Real.sqrt F := by gcongr
      _ = 40 / Real.sqrt F := by ring

end SingmastersConjecture.Equidistribution

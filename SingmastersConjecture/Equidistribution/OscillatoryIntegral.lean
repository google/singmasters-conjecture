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

First- and second-derivative bounds for weighted oscillatory integrals `∫ s in u..v, w(s) * e(φ(s))`
and specialization to the phase `t ↦ N / t + M / t ^ j` on `[a, b] ⊆ [P, 2P]`.
-/

@[expose] public section

open Real MeasureTheory Set intervalIntegral
open scoped Topology Interval

namespace SingmastersConjecture.Equidistribution

lemma hasDerivAt_eChar (x : ℝ) :
    HasDerivAt eChar ((2 * Real.pi * Complex.I) * eChar x) x := by
  unfold eChar
  have h1 : HasDerivAt (fun t : ℝ => (2 * Real.pi * Complex.I) * (t : ℂ))
      (2 * Real.pi * Complex.I) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (2 * Real.pi * Complex.I)
  convert h1.cexp using 1; ring

lemma hasDerivAt_eChar_comp {φ : ℝ → ℝ} {φ' x : ℝ} (hφ : HasDerivAt φ φ' x) :
    HasDerivAt (fun t => eChar (φ t))
      (2 * Real.pi * Complex.I * (φ' : ℂ) * eChar (φ x)) x :=
  ((hasDerivAt_eChar (φ x)).scomp x hφ).congr_deriv (by simp only [Complex.real_smul]; ring)

lemma continuous_eChar : Continuous eChar := by unfold eChar; fun_prop

lemma norm_eChar_sub_one_le (x : ℝ) : ‖eChar x - 1‖ ≤ 2 * Real.pi * |x| := by
  rw [← eChar_zero, ← integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_eChar t)
    ((continuous_const.mul continuous_eChar).intervalIntegrable 0 x)]
  refine (norm_integral_le_of_norm_le_const (C := 2 * Real.pi) fun t _ => le_of_eq ?_).trans_eq
    (by simp)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, norm_eChar]
  ring

lemma star_eChar (x : ℝ) : star (eChar x) = eChar (-x) := (eChar_neg x).symm

private lemma integral_abs_eq_abs_integral_of_sign {u v : ℝ} (huv : u ≤ v) {f : ℝ → ℝ}
    (hf : (∀ s ∈ Set.Icc u v, 0 ≤ f s) ∨ (∀ s ∈ Set.Icc u v, f s ≤ 0)) :
    ∫ s in u..v, |f s| = |∫ s in u..v, f s| := by
  rcases hf with hp | hn
  · rw [integral_congr fun s hs => abs_of_nonneg (hp s (by rwa [Set.uIcc_of_le huv] at hs)),
      abs_of_nonneg (integral_nonneg huv hp)]
  · rw [integral_congr fun s hs => abs_of_nonpos (hn s (by rwa [Set.uIcc_of_le huv] at hs)),
      intervalIntegral.integral_neg]
    have hnn : 0 ≤ ∫ s in u..v, -f s :=
      intervalIntegral.integral_nonneg huv fun s hs => neg_nonneg.mpr (hn s hs)
    rw [intervalIntegral.integral_neg] at hnn
    rw [abs_of_nonpos (by linarith)]

/-- Weighted first-derivative oscillatory integral bound (Iwaniec–Kowalski Lemma 8.9):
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
  have hφ'_ne (s) (hs : s ∈ Set.Icc u v) : φ' s ≠ 0 := fun h0 => by
    have := hderiv_ge s hs; rw [h0, abs_zero] at this; linarith
  have hφ_cont : ContinuousOn φ (Set.Icc u v) :=
    fun s hs => (hφ s hs).continuousAt.continuousWithinAt
  have hφ'_cont : ContinuousOn φ' (Set.Icc u v) :=
    fun s hs => (hφ' s hs).continuousAt.continuousWithinAt
  have hw_cont : ContinuousOn w (Set.Icc u v) :=
    fun s hs => (hw s hs).continuousAt.continuousWithinAt
  let g : ℝ → ℝ := fun s => w s / φ' s
  let g' : ℝ → ℝ := fun s => (w' s * φ' s - w s * φ'' s) / (φ' s) ^ 2
  have hg (s) (hs : s ∈ Set.Icc u v) : HasDerivAt g (g' s) s :=
    (hw s hs).div (hφ' s hs) (hφ'_ne s hs)
  have hg'_cont : ContinuousOn g' (Set.Icc u v) :=
    ((hw'_cont.mul hφ'_cont).sub (hw_cont.mul hφ''_cont)).div (hφ'_cont.pow 2)
      fun s hs => pow_ne_zero 2 (hφ'_ne s hs)
  let c : ℂ := 2 * Real.pi * Complex.I
  have hc_norm : ‖c‖ = 2 * Real.pi := by simp [c, Real.norm_of_nonneg Real.pi_pos.le]
  have hibp : c * ∫ s in u..v, (w s : ℂ) * eChar (φ s) =
      (g v : ℂ) * eChar (φ v) - (g u : ℂ) * eChar (φ u) -
        ∫ s in u..v, (g' s : ℂ) * eChar (φ s) := by
    have hInt := integral_mul_deriv_eq_deriv_mul
      (u := fun s => (g s : ℂ)) (u' := fun s => (g' s : ℂ))
      (v := fun s => eChar (φ s)) (v' := fun s => c * (φ' s : ℂ) * eChar (φ s))
      (fun s hs => (hg s (by rwa [Set.uIcc_of_le huv] at hs)).ofReal_comp)
      (fun s hs => by
        rw [Set.uIcc_of_le huv] at hs; simpa [c] using hasDerivAt_eChar_comp (hφ s hs))
      ((Complex.continuous_ofReal.comp_continuousOn hg'_cont).intervalIntegrable_of_Icc huv)
      (((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ'_cont)).mul
        (continuous_eChar.comp_continuousOn hφ_cont)).intervalIntegrable_of_Icc huv)
    rw [← intervalIntegral.integral_const_mul, ← hInt]
    refine integral_congr fun s hs => ?_
    have hne : (φ' s : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hφ'_ne s (by rwa [Set.uIcc_of_le huv] at hs))
    simp only [g, Complex.ofReal_div]; field_simp [hne]
  have hq_cont : ContinuousOn (fun s => φ'' s / (φ' s) ^ 2) (Set.Icc u v) :=
    hφ''_cont.div (hφ'_cont.pow 2) fun s hs => pow_ne_zero 2 (hφ'_ne s hs)
  have hint_w' := hw'_cont.abs.intervalIntegrable_of_Icc (μ := volume) huv
  have hint_q := hq_cont.abs.intervalIntegrable_of_Icc (μ := volume) huv
  have hstep1 : ∫ s in u..v, |g' s| ≤
      (∫ s in u..v, |w' s|) / lam + W * ∫ s in u..v, |φ'' s / (φ' s) ^ 2| := by
    rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_const_mul,
      ← integral_add (hint_w'.div_const lam) (hint_q.const_mul W)]
    refine integral_mono_on huv (hg'_cont.abs.intervalIntegrable_of_Icc huv)
      ((hint_w'.div_const lam).add (hint_q.const_mul W)) fun s hs => ?_
    have hne := hφ'_ne s hs
    have hge := hderiv_ge s hs
    have hws := hw_le s hs
    have hsp : g' s = w' s / φ' s - w s * (φ'' s / (φ' s) ^ 2) := by
      simp only [g']; field_simp [hne]
    rw [hsp]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_mul]
    gcongr
  have hbound_w' : ∫ s in u..v, |w' s| ≤ 2 * W := by
    rw [integral_abs_eq_abs_integral_of_sign huv hw'_sign, integral_eq_sub_of_hasDerivAt
      (fun s hs => hw s (by rwa [Set.uIcc_of_le huv] at hs))
      (hw'_cont.intervalIntegrable_of_Icc huv)]
    linarith [abs_sub (w v) (w u), hw_le u ⟨le_rfl, huv⟩, hw_le v ⟨huv, le_rfl⟩]
  have hbound_q : ∫ s in u..v, |φ'' s / (φ' s) ^ 2| ≤ 2 / lam := by
    rw [integral_abs_eq_abs_integral_of_sign huv (hφ''_sign.imp
        (fun h s hs => div_nonneg (h s hs) (sq_nonneg _))
        (fun h s hs => div_nonpos_of_nonpos_of_nonneg (h s hs) (sq_nonneg _))),
      integral_eq_sub_of_hasDerivAt (f := fun x => -(φ' x)⁻¹) (fun s hs => by
        rw [Set.uIcc_of_le huv] at hs
        exact (((hφ' s hs).inv (hφ'_ne s hs)).neg).congr_deriv (by ring))
      (hq_cont.intervalIntegrable_of_Icc huv),
      congrArg abs (by ring : -(φ' v)⁻¹ - -(φ' u)⁻¹ = (φ' u)⁻¹ - (φ' v)⁻¹)]
    have h1 : |(φ' u)⁻¹| ≤ lam⁻¹ := by
      rw [abs_inv]; exact inv_anti₀ hlam (hderiv_ge u ⟨le_rfl, huv⟩)
    have h2 : |(φ' v)⁻¹| ≤ lam⁻¹ := by
      rw [abs_inv]; exact inv_anti₀ hlam (hderiv_ge v ⟨huv, le_rfl⟩)
    linarith [abs_sub (φ' u)⁻¹ (φ' v)⁻¹, show lam⁻¹ + lam⁻¹ = 2 / lam by ring]
  have hg'_bound : ∫ s in u..v, |g' s| ≤ 4 * W / lam := by
    calc ∫ s in u..v, |g' s|
        ≤ (∫ s in u..v, |w' s|) / lam + W * ∫ s in u..v, |φ'' s / (φ' s) ^ 2| := hstep1
      _ ≤ (2 * W) / lam + W * (2 / lam) := by gcongr
      _ = 4 * W / lam := by ring
  have hg_end (s) (hs : s ∈ Set.Icc u v) : ‖(g s : ℂ) * eChar (φ s)‖ ≤ W / lam := by
    simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_eChar, mul_one, abs_div]
    exact div_le_div₀ hW (hw_le s hs) hlam (hderiv_ge s hs)
  have hint_norm : ‖∫ s in u..v, (g' s : ℂ) * eChar (φ s)‖ ≤ 4 * W / lam := by
    refine (intervalIntegral.norm_integral_le_integral_norm huv).trans <|
      (integral_congr fun s _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_eChar, mul_one]).le.trans hg'_bound
  have htot : 2 * Real.pi * ‖∫ s in u..v, (w s : ℂ) * eChar (φ s)‖ ≤ 6 * W / lam := by
    rw [← hc_norm, ← norm_mul, hibp]
    linarith [norm_sub_le ((g v : ℂ) * eChar (φ v) - (g u : ℂ) * eChar (φ u))
        (∫ s in u..v, (g' s : ℂ) * eChar (φ s)),
      norm_sub_le ((g v : ℂ) * eChar (φ v)) ((g u : ℂ) * eChar (φ u)),
      hg_end u ⟨le_rfl, huv⟩, hg_end v ⟨huv, le_rfl⟩, hint_norm,
      show W / lam + W / lam + 4 * W / lam = 6 * W / lam by ring]
  rw [le_div_iff₀ (mul_pos Real.pi_pos hlam)]
  linarith [(le_div_iff₀ hlam).mp htot]

private lemma pos_of_abs_ge {u v c : ℝ} {f : ℝ → ℝ} (huv : u ≤ v) (hc : 0 < c)
    (hf_cont : ContinuousOn f (Set.Icc u v)) (hf_ge : ∀ s ∈ Set.Icc u v, c ≤ |f s|)
    (hu : 0 ≤ f u) : ∀ s ∈ Set.Icc u v, c ≤ f s := by
  intro s hs; by_contra! hlt
  have hneg : f s ≤ -c := by
    rcases le_or_gt 0 (f s) with h0 | h0
    · linarith [hf_ge s hs, abs_of_nonneg h0]
    · linarith [hf_ge s hs, abs_of_neg h0]
  have hpos : c ≤ f u := by simpa [abs_of_nonneg hu] using hf_ge u ⟨le_rfl, huv⟩
  have hsub : Set.Icc u s ⊆ Set.Icc u v := Set.Icc_subset_Icc_right hs.2
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hs.1 (hf_cont.mono hsub)
    (show (0 : ℝ) ∈ Set.Icc (f s) (f u) from ⟨by linarith, by linarith⟩)
  have := hf_ge t (hsub ht); rw [hft, abs_zero] at this; linarith

/-- If `f` is continuous on `[u, v]` and `|f s| ≥ c > 0`, then `f` has constant sign. -/
lemma constant_sign_of_abs_ge {u v c : ℝ} {f : ℝ → ℝ} (huv : u ≤ v) (hc : 0 < c)
    (hf_cont : ContinuousOn f (Set.Icc u v)) (hf_ge : ∀ s ∈ Set.Icc u v, c ≤ |f s|) :
    (∀ s ∈ Set.Icc u v, c ≤ f s) ∨ (∀ s ∈ Set.Icc u v, f s ≤ -c) := by
  rcases le_or_gt 0 (f u) with hu | hu
  · exact Or.inl (pos_of_abs_ge huv hc hf_cont hf_ge hu)
  · refine Or.inr fun s hs => ?_
    have h := pos_of_abs_ge (f := fun x => -f x) huv hc hf_cont.neg
      (fun t ht => by simpa using hf_ge t ht) (by linarith) s hs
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
  let f (s : ℝ) : ℂ := (w s : ℂ) * eChar (φ s)
  have hint_cont : ContinuousOn f (Set.Icc u v) :=
    (Complex.continuous_ofReal.comp_continuousOn hw_cont).mul
      (continuous_eChar.comp_continuousOn hφ_cont)
  have hφ'_growth (s₁) (hs₁ : s₁ ∈ Set.Icc u v) (s₂) (hs₂ : s₂ ∈ Set.Icc u v) (h12 : s₁ ≤ s₂) :
      c * (s₂ - s₁) ≤ φ' s₂ - φ' s₁ := by
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · simp
    · have hsub := Set.Icc_subset_Icc hs₁.1 hs₂.2
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ' φ'' hlt (hφ'_cont.mono hsub)
        fun x hx => hφ' x (hsub (Set.Ioo_subset_Icc_self hx))
      rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
      nlinarith [hφ''_ge ξ (hsub (Set.Ioo_subset_Icc_self hξ)), sub_pos.mpr hlt]
  have hφ'_mono : MonotoneOn φ' (Set.Icc u v) := fun s₁ hs₁ s₂ hs₂ h12 => by
    nlinarith [hφ'_growth s₁ hs₁ s₂ hs₂ h12]
  have hs₁_ex : ∃ s₁ ∈ Set.Icc u v,
      (∀ s ∈ Set.Icc u s₁, u < s₁ → φ' s ≤ -lam) ∧ (s₁ < v → -lam ≤ φ' s₁) := by
    by_cases h1 : -lam ≤ φ' u
    · exact ⟨u, ⟨le_rfl, huv⟩, fun _ _ h => (lt_irrefl _ h).elim, fun _ => h1⟩
    · by_cases h2 : φ' v ≤ -lam
      · exact ⟨v, ⟨huv, le_rfl⟩, fun s hs _ => (hφ'_mono hs ⟨huv, le_rfl⟩ hs.2).trans h2,
          fun h => (lt_irrefl _ h).elim⟩
      · obtain ⟨s₁, hs₁, hfs₁⟩ := intermediate_value_Icc huv hφ'_cont
          (show -lam ∈ Set.Icc (φ' u) (φ' v) from ⟨by linarith, by linarith⟩)
        exact ⟨s₁, hs₁, fun s hs _ =>
          (hφ'_mono ⟨hs.1, hs.2.trans hs₁.2⟩ hs₁ hs.2).trans hfs₁.le, fun _ => hfs₁.ge⟩
  have hs₂_ex : ∃ s₂ ∈ Set.Icc u v,
      (u < s₂ → φ' s₂ ≤ lam) ∧ (∀ s ∈ Set.Icc s₂ v, s₂ < v → lam ≤ φ' s) := by
    by_cases h1 : lam ≤ φ' u
    · exact ⟨u, ⟨le_rfl, huv⟩, fun h => (lt_irrefl _ h).elim,
        fun s hs _ => h1.trans (hφ'_mono ⟨le_rfl, huv⟩ hs hs.1)⟩
    · by_cases h2 : φ' v ≤ lam
      · exact ⟨v, ⟨huv, le_rfl⟩, fun _ => h2, fun _ _ h => (lt_irrefl _ h).elim⟩
      · obtain ⟨s₂, hs₂, hfs₂⟩ := intermediate_value_Icc huv hφ'_cont
          (show lam ∈ Set.Icc (φ' u) (φ' v) from ⟨by linarith, by linarith⟩)
        exact ⟨s₂, hs₂, fun _ => hfs₂.le, fun s hs _ =>
          hfs₂.ge.trans (hφ'_mono hs₂ ⟨hs₂.1.trans hs.1, hs.2⟩ hs.1)⟩
  obtain ⟨s₁, hs₁, hleft_le, hs₁_ge⟩ := hs₁_ex
  obtain ⟨s₂, hs₂, hs₂_le, hright_ge⟩ := hs₂_ex
  have hs₁₂ : s₁ ≤ s₂ := by
    by_contra! hgt
    linarith [hleft_le s₁ ⟨hs₁.1, le_rfl⟩ (lt_of_le_of_lt hs₂.1 hgt),
      hright_ge s₁ ⟨hgt.le, hs₁.2⟩ (lt_of_lt_of_le hgt hs₁.2)]
  have hb_sub {a' b' : ℝ} (hab' : a' ≤ b') (hsub : Set.Icc a' b' ⊆ Set.Icc u v)
      (hd : a' < b' → ∀ s ∈ Set.Icc a' b', lam ≤ |φ' s|) :
      ‖∫ s in a'..b', f s‖ ≤ 3 * W / (Real.pi * lam) := by
    rcases eq_or_lt_of_le hab' with rfl | hlt
    · simp only [integral_same, norm_zero]; positivity
    · exact norm_integral_eChar_mul_le_of_deriv_ge hab' hlam hW
        (fun s hs => hφ s (hsub hs)) (fun s hs => hφ' s (hsub hs)) (hφ''_cont.mono hsub)
        (fun s hs => hw s (hsub hs)) (hw'_cont.mono hsub)
        (Or.inl fun s hs => hc.le.trans (hφ''_ge s (hsub hs)))
        (hw'_sign.imp (fun h s hs => h s (hsub hs)) (fun h s hs => h s (hsub hs)))
        (hd hlt) (fun s hs => hw_le s (hsub hs))
  have hb1 := hb_sub hs₁.1 (Set.Icc_subset_Icc_right hs₁.2) fun hlt s hs => by
    have := hleft_le s hs hlt; rw [abs_of_nonpos (by linarith)]; linarith
  have hb3 := hb_sub hs₂.2 (Set.Icc_subset_Icc_left hs₂.1) fun hlt s hs => by
    have := hright_ge s hs hlt; rw [abs_of_nonneg (by linarith)]; linarith
  have hb2 : ‖∫ s in s₁..s₂, f s‖ ≤ 2 * W * lam / c := by
    rcases eq_or_lt_of_le hs₁₂ with rfl | hlt
    · simp only [integral_same, norm_zero]; positivity
    · have hlen : s₂ - s₁ ≤ 2 * lam / c := by
        rw [le_div_iff₀ hc]
        linarith [hs₁_ge (lt_of_lt_of_le hlt hs₂.2), hs₂_le (lt_of_le_of_lt hs₁.1 hlt),
          hφ'_growth s₁ hs₁ s₂ hs₂ hs₁₂]
      refine (norm_integral_le_of_norm_le_const (C := W) fun s hs => ?_).trans ?_
      · rw [Set.uIoc_of_le hs₁₂] at hs
        simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_eChar, mul_one]
        exact hw_le s ⟨hs₁.1.trans hs.1.le, hs.2.trans hs₂.2⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr hs₁₂)]
        exact (mul_le_mul_of_nonneg_left hlen hW).trans_eq (by ring)
  have hI1 := (hint_cont.mono (Set.Icc_subset_Icc_right hs₁.2)).intervalIntegrable_of_Icc
    (μ := volume) hs₁.1
  have hI2 := (hint_cont.mono (Set.Icc_subset_Icc hs₁.1 hs₂.2)).intervalIntegrable_of_Icc
    (μ := volume) hs₁₂
  have hI3 := (hint_cont.mono (Set.Icc_subset_Icc_left hs₂.1)).intervalIntegrable_of_Icc
    (μ := volume) hs₂.2
  change ‖∫ s in u..v, f s‖ ≤ _
  rw [← integral_add_adjacent_intervals (hI1.trans hI2) hI3,
    ← integral_add_adjacent_intervals hI1 hI2]
  linarith [norm_add_le ((∫ s in u..s₁, f s) + ∫ s in s₁..s₂, f s) (∫ s in s₂..v, f s),
    norm_add_le (∫ s in u..s₁, f s) (∫ s in s₁..s₂, f s), hb1, hb2, hb3,
    show 3 * W / (Real.pi * lam) + 2 * W * lam / c + 3 * W / (Real.pi * lam) =
      6 * W / (Real.pi * lam) + 2 * W * lam / c by ring]

/-- Weighted van der Corput second-derivative oscillatory integral bound:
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
    have h1 : 6 * W / (Real.pi * Real.sqrt c) ≤ 2 * W / Real.sqrt c := by
      rw [show 6 * W / (Real.pi * Real.sqrt c) = (6 / Real.pi) * (W / Real.sqrt c) by ring,
        show 2 * W / Real.sqrt c = 2 * (W / Real.sqrt c) by ring]
      gcongr; rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
    have h2 : 2 * W * Real.sqrt c / c = 2 * W / Real.sqrt c := by
      field_simp [hc.ne', hlam.ne']; nlinarith [Real.mul_self_sqrt hc.le]
    rw [h2]; linarith [h1, show 2 * W / Real.sqrt c + 2 * W / Real.sqrt c = 4 * W / Real.sqrt c
      by ring]
  rcases constant_sign_of_abs_ge huv hc hφ''_cont hφ''_ge with hpos | hneg
  · exact (norm_integral_eChar_mul_le_of_secondDeriv_pos huv hc hW hlam
      hφ hφ' hφ''_cont hw hw'_cont hw'_sign hpos hw_le).trans hcoef
  · have hint : IntervalIntegrable (fun s => (w s : ℂ) * eChar (φ s)) volume u v :=
      ((Complex.continuous_ofReal.comp_continuousOn
        fun s hs => (hw s hs).continuousAt.continuousWithinAt).mul
        (continuous_eChar.comp_continuousOn
          fun s hs => (hφ s hs).continuousAt.continuousWithinAt)).intervalIntegrable_of_Icc huv
    have hstar : star (∫ s in u..v, (w s : ℂ) * eChar (φ s)) =
        ∫ s in u..v, (w s : ℂ) * eChar (-φ s) := by
      change (starRingEnd ℂ) (∫ s in u..v, (w s : ℂ) * eChar (φ s)) = _
      rw [← Complex.conjCLE_apply, ← ContinuousLinearEquiv.coe_coe,
        ← Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint]
      exact integral_congr fun s _ => by
        simp [ContinuousLinearEquiv.coe_coe, ← Complex.star_def, star_eChar]
    rw [← norm_star, hstar]
    exact (norm_integral_eChar_mul_le_of_secondDeriv_pos huv hc hW hlam
      (fun s hs => (hφ s hs).neg) (fun s hs => (hφ' s hs).neg) hφ''_cont.neg
      hw hw'_cont hw'_sign (fun s hs => by linarith [hneg s hs]) hw_le).trans hcoef

/-- Substitution `t = P / s` for `∫ t in a..b, e(N / t + M / t ^ j)`. -/
theorem integral_eChar_phase_eq_subst {P a b N M : ℝ} {j : ℕ}
    (hP : 0 < P) (ha : P ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, eChar (N / t + M / t ^ j) =
      (P : ℂ) * ∫ s in (P / b)..(P / a),
        ((1 / s ^ 2 : ℝ) : ℂ) * eChar ((N / P) * s + (M / P ^ j) * s ^ j) := by
  have ha_pos : 0 < a := lt_of_lt_of_le hP ha
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hPb_le_Pa : P / b ≤ P / a := div_le_div_of_nonneg_left hP.le ha_pos hab
  have hPb_pos : 0 < P / b := div_pos hP hb_pos
  have hsub := integral_deriv_smul_comp' (a := P / b) (b := P / a)
    (f := fun s => P / s) (f' := fun s => -P / s ^ 2) (g := fun t => eChar (N / t + M / t ^ j))
    (fun s hs => by
      rw [Set.uIcc_of_le hPb_le_Pa] at hs
      exact ((hasDerivAt_const s P).div (hasDerivAt_id s)
        (lt_of_lt_of_le hPb_pos hs.1).ne').congr_deriv (by simp only [id_eq]; ring))
    (by
      rw [Set.uIcc_of_le hPb_le_Pa]
      exact continuousOn_const.div (continuousOn_id.pow 2) fun s hs =>
        pow_ne_zero 2 (lt_of_lt_of_le hPb_pos hs.1).ne')
    (continuous_eChar.comp_continuousOn (by
      rintro _ ⟨s, hs, rfl⟩
      rw [Set.uIcc_of_le hPb_le_Pa] at hs
      have hne : P / s ≠ 0 := (div_pos hP (lt_of_lt_of_le hPb_pos hs.1)).ne'
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))))
  rw [div_div_cancel₀ hP.ne', div_div_cancel₀ hP.ne', integral_symm a b] at hsub
  simp only [Function.comp_apply] at hsub
  rw [show ∫ t in a..b, eChar (N / t + M / t ^ j) =
      -(∫ s in (P / b)..(P / a), (-P / s ^ 2) • eChar (N / (P / s) + M / (P / s) ^ j)) by
        rw [hsub, neg_neg],
    ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
  refine integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le hPb_le_Pa] at hs
  have hs_pos : 0 < s := lt_of_lt_of_le hPb_pos hs.1
  rw [show N / (P / s) + M / (P / s) ^ j = (N / P) * s + (M / P ^ j) * s ^ j by
    rw [div_pow]; field_simp [hP.ne', hs_pos.ne'], Complex.real_smul]
  push_cast; ring

/-- Main oscillatory integral bound: `‖∫ t in a..b, e(N / t + M / t ^ j)‖ ≤ 40 * P / √F`. -/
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
  have hu_ge : (1 : ℝ) / 2 ≤ u := by rw [div_le_div_iff₀ two_pos hb_pos]; linarith
  have hs_bounds (s) (hs : s ∈ Set.Icc u v) : (1 : ℝ) / 2 ≤ s ∧ s ≤ 1 :=
    ⟨hu_ge.trans hs.1, hs.2.trans ((div_le_one ha_pos).mpr ha)⟩
  have hF_eq : |a₀| + |b₀| = F := by
    simp only [a₀, b₀, F, abs_div, abs_of_pos hP, abs_of_pos (pow_pos hP j)]
  rw [integral_eChar_phase_eq_subst hP ha hab, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hP.le]
  let φ : ℝ → ℝ := fun s => a₀ * s + b₀ * s ^ j
  let φ' : ℝ → ℝ := fun s => a₀ + (j : ℝ) * b₀ * s ^ (j - 1)
  let φ'' : ℝ → ℝ := fun s => (j : ℝ) * ((j - 1 : ℕ) : ℝ) * b₀ * s ^ (j - 2)
  let w : ℝ → ℝ := fun s => 1 / s ^ 2
  let w' : ℝ → ℝ := fun s => -2 / s ^ 3
  have hφ_deriv (s) (_ : s ∈ Set.Icc u v) : HasDerivAt φ (φ' s) s :=
    (((hasDerivAt_id s).const_mul a₀).congr_deriv (by ring)).add
      (((hasDerivAt_pow j s).const_mul b₀).congr_deriv (by ring))
  have hφ'_deriv (s) (_ : s ∈ Set.Icc u v) : HasDerivAt φ' (φ'' s) s := by
    have h2 : HasDerivAt (fun t : ℝ => (j : ℝ) * b₀ * t ^ (j - 1)) (φ'' s) s :=
      ((hasDerivAt_pow (j - 1) s).const_mul ((j : ℝ) * b₀)).congr_deriv
        (by simp only [φ'']; rw [show j - 1 - 1 = j - 2 by omega]; ring)
    exact ((hasDerivAt_const s a₀).add h2).congr_deriv (zero_add _)
  have hφ''_cont : ContinuousOn φ'' (Set.Icc u v) := by unfold φ''; fun_prop
  have hw_deriv (s) (hs : s ∈ Set.Icc u v) : HasDerivAt w (w' s) s := by
    have hs_pos : 0 < s := by linarith [(hs_bounds s hs).1]
    refine ((hasDerivAt_const s (1 : ℝ)).div (hasDerivAt_pow 2 s)
      (pow_ne_zero 2 hs_pos.ne')).congr_deriv ?_
    simp only [w', Nat.cast_ofNat]; field_simp [hs_pos.ne']; ring
  have hw'_cont : ContinuousOn w' (Set.Icc u v) :=
    continuousOn_const.div (continuousOn_id.pow 3) fun s hs =>
      pow_ne_zero 3 (by linarith [(hs_bounds s hs).1])
  have hw'_nonpos (s) (hs : s ∈ Set.Icc u v) : w' s ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_nonneg (by linarith [(hs_bounds s hs).1]) 3)
  have hw_le (s) (hs : s ∈ Set.Icc u v) : |w s| ≤ 4 := by
    have hs_half := (hs_bounds s hs).1
    have hs_pos : 0 < s := by linarith
    simp only [w, abs_of_pos (div_pos one_pos (pow_pos hs_pos 2))]
    rw [div_le_iff₀ (pow_pos hs_pos 2)]; nlinarith
  suffices hmain : ‖∫ s in u..v, ((w s : ℝ) : ℂ) * eChar (φ s)‖ ≤ 40 / Real.sqrt F from
    (mul_le_mul_of_nonneg_left hmain hP.le).trans_eq (by ring)
  have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
  have hb₀_le_jb₀ : |b₀| ≤ (j : ℝ) * |b₀| := le_mul_of_one_le_left (abs_nonneg _) hj_ge1
  by_cases hcase : (j : ℝ) * |b₀| ≤ |a₀| / 2
  · have hderiv_ge (s) (hs : s ∈ Set.Icc u v) : F / 3 ≤ |φ' s| := by
      have ⟨hs_half, hs_one⟩ := hs_bounds s hs
      have hs0 : 0 ≤ s := by linarith
      have hterm : |(j : ℝ) * b₀ * s ^ (j - 1)| ≤ |a₀| / 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j),
          abs_of_nonneg (pow_nonneg hs0 _)]
        exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hs0 hs_one) (by positivity)).trans
          ((mul_one _).le.trans hcase)
      have htri : |a₀| ≤ |a₀ + (j : ℝ) * b₀ * s ^ (j - 1)| + |(j : ℝ) * b₀ * s ^ (j - 1)| := by
        simpa [abs_neg] using
          abs_add_le (a₀ + (j : ℝ) * b₀ * s ^ (j - 1)) (-((j : ℝ) * b₀ * s ^ (j - 1)))
      simp only [φ']; linarith
    have hφ''_sign : (∀ s ∈ Set.Icc u v, 0 ≤ φ'' s) ∨ (∀ s ∈ Set.Icc u v, φ'' s ≤ 0) := by
      rcases le_or_gt 0 b₀ with hb0 | hb0
      · exact Or.inl fun s hs => mul_nonneg (mul_nonneg (by positivity) hb0)
          (pow_nonneg (by linarith [(hs_bounds s hs).1]) _)
      · exact Or.inr fun s hs => mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) hb0.le)
          (pow_nonneg (by linarith [(hs_bounds s hs).1]) _)
    refine (norm_integral_eChar_mul_le_of_deriv_ge huv (by positivity : 0 < F / 3)
      (by norm_num : (0 : ℝ) ≤ 4) hφ_deriv hφ'_deriv hφ''_cont hw_deriv hw'_cont
      hφ''_sign (Or.inr hw'_nonpos) hderiv_ge hw_le).trans ?_
    rw [show 3 * (4 : ℝ) / (Real.pi * (F / 3)) = (36 / Real.pi) / F by ring]
    refine (div_le_div_of_nonneg_right ((div_le_iff₀ Real.pi_pos).mpr
      (by linarith [Real.pi_gt_three] : (36 : ℝ) ≤ 12 * Real.pi)) hF_pos.le).trans ?_
    rw [div_le_div_iff₀ hF_pos (Real.sqrt_pos.mpr hF_pos)]
    nlinarith [Real.mul_self_sqrt hF_pos.le, Real.one_le_sqrt.mpr hF]
  · push Not at hcase
    have hφ''_ge (s) (hs : s ∈ Set.Icc u v) : F / 6 ≤ |φ'' s| := by
      have ⟨hs_half, hs_one⟩ := hs_bounds s hs
      have hs_pos : 0 < s := by linarith
      have hj1_ge1 : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j - 1)
      have hs_pow_ge : (1 : ℝ) / 2 ≤ s ^ (j - 2) := by
        refine (hpow.trans (pow_le_pow_left₀ (by linarith) hs.1 (j - 1))).trans ?_
        rw [show j - 1 = (j - 2) + 1 by omega, pow_succ]
        exact (mul_le_mul_of_nonneg_left hs_one (pow_nonneg hs_pos.le _)).trans_eq (mul_one _)
      simp only [φ'', abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (j - 1)), abs_of_nonneg (pow_nonneg hs_pos.le _)]
      have hjb : F / 3 ≤ (j : ℝ) * ((j - 1 : ℕ) : ℝ) * |b₀| := by
        linarith [le_mul_of_one_le_right (by positivity : 0 ≤ (j : ℝ) * |b₀|) hj1_ge1]
      calc F / 6 = (F / 3) * (1 / 2) := by ring
        _ ≤ ((j : ℝ) * ((j - 1 : ℕ) : ℝ) * |b₀|) * s ^ (j - 2) :=
          mul_le_mul hjb hs_pow_ge (by positivity) (by positivity)
    refine (norm_integral_eChar_mul_le_of_secondDeriv_ge huv (by positivity : 0 < F / 6)
      (by norm_num : (0 : ℝ) ≤ 4) hφ_deriv hφ'_deriv hφ''_cont hw_deriv hw'_cont
      (Or.inr hw'_nonpos) hφ''_ge hw_le).trans ?_
    rw [Real.sqrt_div hF_pos.le, show (4 : ℝ) * 4 / (Real.sqrt F / Real.sqrt 6) =
        16 * Real.sqrt 6 / Real.sqrt F by
      field_simp [(Real.sqrt_pos.mpr hF_pos).ne',
        (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne']; ring]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num) : Real.sqrt 6 ≤ 5 / 2)
      (by norm_num)) (Real.sqrt_nonneg F)).trans_eq (by ring)

end SingmastersConjecture.Equidistribution

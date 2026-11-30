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

public import SingmastersConjecture.Equidistribution.OscillatoryIntegral
public import SingmastersConjecture.Equidistribution.IntegerExpSum
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# 2D Fourier Inversion and Proposition 1.12(ii)

This module proves:
1. Integration-by-parts decay of 1D Fourier coefficients for `1`-periodic `C³` functions.
2. 2D Fourier inversion and `O(B / max(1, |n|, |m|)^3)` coefficient decay for any
   `SmoothPeriodic2D W B` function by iterating 1D `AddCircle` Fourier convergence and Fubini.
3. **Proposition 1.12(ii)** (`proposition1_12_ii : Proposition1_12_i → Proposition1_12_ii`).
-/

@[expose] public section

open Real Finset MeasureTheory intervalIntegral
open scoped BigOperators Topology

namespace SingmastersConjecture.Equidistribution

/-! ## Part 1: 1D Periodic Integration by Parts and Fourier Decay -/

private lemma contDiff_iteratedDeriv_complex {m i : ℕ} {n : WithTop ℕ∞} {f : ℝ → ℂ}
    (hf : ContDiff ℝ n f) (hmn : (m : WithTop ℕ∞) + i ≤ n) :
    ContDiff ℝ m (iteratedDeriv i f) := by
  have h : iteratedDeriv i f =
      (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin i) ℂ).symm ∘ iteratedFDeriv ℝ i f := by
    ext x; rfl
  rw [h]
  exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin i) ℂ).symm.contDiff).comp
    (hf.iteratedFDeriv_right hmn)

lemma iteratedDeriv_periodic {f : ℝ → ℂ} (hper : ∀ x : ℝ, f (x + 1) = f x) :
    ∀ k : ℕ, ∀ x : ℝ, iteratedDeriv k f (x + 1) = iteratedDeriv k f x := by
  intro k
  induction k with
  | zero => intro x; simpa using hper x
  | succ k ih =>
    intro x
    rw [iteratedDeriv_succ]
    have heq : (fun t => iteratedDeriv k f (t + 1)) = iteratedDeriv k f := funext ih
    have hcomp : deriv (fun t => iteratedDeriv k f (t + 1)) x = deriv (iteratedDeriv k f) (x + 1) :=
      deriv_comp_add_const (iteratedDeriv k f) 1 x
    rw [← hcomp, heq]

lemma fourier_ibp_one {f : ℝ → ℂ} {n : ℤ} (hn : n ≠ 0)
    (hper : ∀ x : ℝ, f (x + 1) = f x) (hcd : ContDiff ℝ 1 f) :
    ∫ x in (0 : ℝ)..1, eChar (-(n : ℝ) * x) * f x =
      (1 / (2 * Real.pi * Complex.I * (n : ℂ))) *
        ∫ x in (0 : ℝ)..1, eChar (-(n : ℝ) * x) * deriv f x := by
  set c : ℂ := -2 * Real.pi * Complex.I * (n : ℂ)
  have hc_ne : c ≠ 0 := by
    simp only [c]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
        Complex.I_ne_zero)
      (Int.cast_ne_zero.mpr hn)
  have hv_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => eChar (-(n : ℝ) * t) / c) (eChar (-(n : ℝ) * x)) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ => -(n : ℝ) * t) (-(n : ℝ)) x := by
      simpa using (hasDerivAt_id x).const_mul (-(n : ℝ))
    have he := hasDerivAt_eChar_comp hlin
    refine (he.div_const c).congr_deriv ?_
    have hnum : 2 * Real.pi * Complex.I * ((-(n : ℝ) : ℝ) : ℂ) = c := by
      simp only [c, Complex.ofReal_neg, Complex.ofReal_intCast]; ring
    rw [hnum]
    field_simp [hc_ne]
  have hf_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (deriv f x) x :=
    fun x _ => (hcd.differentiable (by norm_num) x).hasDerivAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := f) (u' := deriv f)
    (v := fun t : ℝ => eChar (-(n : ℝ) * t) / c) (v' := fun t : ℝ => eChar (-(n : ℝ) * t))
    hf_deriv hv_deriv
    ((hcd.continuous_deriv le_rfl).intervalIntegrable 0 1)
    ((continuous_eChar.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
  have hcomm1 : ∫ x in (0 : ℝ)..1, eChar (-(n : ℝ) * x) * f x =
      ∫ x in (0 : ℝ)..1, f x * eChar (-(n : ℝ) * x) :=
    intervalIntegral.integral_congr (fun x _ => mul_comm _ _)
  have hbdry : f 1 * (eChar (-(n : ℝ) * 1) / c) - f 0 * (eChar (-(n : ℝ) * 0) / c) = 0 := by
    have hf1 : f 1 = f 0 := by simpa using hper 0
    have he1 : eChar (-(n : ℝ) * 1) = 1 := by
      rw [mul_one]
      have : -(n : ℝ) = ((-n : ℤ) : ℝ) := by push_cast; ring
      rw [this, eChar_int]
    have he0 : eChar (-(n : ℝ) * 0) = 1 := by simp
    rw [hf1, he1, he0, sub_self]
  rw [hcomm1, hibp, hbdry, zero_sub]
  have hpull : -(∫ x in (0 : ℝ)..1, deriv f x * (eChar (-(n : ℝ) * x) / c)) =
      (-1 / c) * ∫ x in (0 : ℝ)..1, eChar (-(n : ℝ) * x) * deriv f x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun x _ => by ring)
  rw [hpull]
  congr 1
  simp only [c]
  field_simp [hc_ne]

lemma norm_fourier_coeff_le_of_contDiff3 {f : ℝ → ℂ} {B : ℝ}
    (_hB : 0 ≤ B) (hper : ∀ x : ℝ, f (x + 1) = f x) (hcd : ContDiff ℝ 3 f)
    (hbound : ∀ k ≤ 3, ∀ x : ℝ, ‖iteratedDeriv k f x‖ ≤ B) (n : ℤ) :
    ‖∫ x in (0 : ℝ)..1, eChar (-(n : ℝ) * x) * f x‖ ≤
      if n = 0 then B else B / (n.natAbs : ℝ) ^ (3 : ℕ) := by
  split_ifs with hn
  · calc ‖∫ x in (0 : ℝ)..1, eChar (-(n : ℝ) * x) * f x‖
        ≤ B * |(1 : ℝ) - 0| := by
          refine norm_integral_le_of_norm_le_const (fun x _ => ?_)
          rw [norm_mul, norm_eChar, one_mul]
          simpa using hbound 0 (by norm_num) x
      _ = B := by simp
  · have hcd1 : ContDiff ℝ 1 f := hcd.of_le (by norm_num)
    have hcd2 : ContDiff ℝ 1 (iteratedDeriv 1 f) :=
      contDiff_iteratedDeriv_complex (m := 1) (i := 1) hcd (by norm_num)
    have hcd3 : ContDiff ℝ 1 (iteratedDeriv 2 f) :=
      contDiff_iteratedDeriv_complex (m := 1) (i := 2) hcd (by norm_num)
    have h1 := fourier_ibp_one hn hper hcd1
    have h2 := fourier_ibp_one hn (iteratedDeriv_periodic hper 1) hcd2
    have h3 := fourier_ibp_one hn (iteratedDeriv_periodic hper 2) hcd3
    rw [← iteratedDeriv_one] at h1
    rw [← iteratedDeriv_succ] at h2
    rw [← iteratedDeriv_succ] at h3
    rw [h1, h2, h3]
    set w : ℂ := 1 / (2 * Real.pi * Complex.I * (n : ℂ))
    have hw_norm : ‖w‖ ≤ 1 / (n.natAbs : ℝ) := by
      simp only [w, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast]
      have hn_abs : |(n : ℝ)| = (n.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hn_abs]
      have hn_pos : (0 : ℝ) < (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hn
      have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      have hle : (n.natAbs : ℝ) ≤ 2 * Real.pi * (n.natAbs : ℝ) := by nlinarith
      exact one_div_le_one_div_of_le hn_pos hle
    have hint3 : ‖∫ x in (0 : ℝ)..1, eChar (-(n : ℝ) * x) * iteratedDeriv 3 f x‖ ≤ B := by
      calc ‖∫ x in (0 : ℝ)..1, eChar (-(n : ℝ) * x) * iteratedDeriv 3 f x‖
          ≤ B * |(1 : ℝ) - 0| := by
            refine norm_integral_le_of_norm_le_const (fun x _ => ?_)
            rw [norm_mul, norm_eChar, one_mul]
            exact hbound 3 le_rfl x
        _ = B := by simp
    rw [norm_mul, norm_mul, norm_mul]
    calc ‖w‖ * (‖w‖ * (‖w‖ * ‖∫ x in (0 : ℝ)..1, eChar (-(n : ℝ) * x) * iteratedDeriv 3 f x‖))
        ≤ (1 / (n.natAbs : ℝ)) * ((1 / (n.natAbs : ℝ)) * ((1 / (n.natAbs : ℝ)) * B)) := by
          gcongr
      _ = B / (n.natAbs : ℝ) ^ (3 : ℕ) := by ring

/-! ## Part 2: 1D `AddCircle` Inversion Helper -/

lemma hasSum_fourier_of_periodic_continuous {f : ℝ → ℂ}
    (hcont : Continuous f) (hper : ∀ x : ℝ, f (x + 1) = f x)
    (hsumm : Summable (fun n : ℤ => ∫ t in (0 : ℝ)..1, eChar (-(n : ℝ) * t) * f t))
    (x : ℝ) :
    HasSum (fun n : ℤ => (∫ t in (0 : ℝ)..1, eChar (-(n : ℝ) * t) * f t) * eChar ((n : ℝ) * x))
      (f x) := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hper' : Function.Periodic f 1 := hper
  let F : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨hper'.lift, continuous_coinduced_dom.mpr hcont⟩
  have hcoeff : ∀ n : ℤ, fourierCoeff F n = ∫ t in (0 : ℝ)..1, eChar (-(n : ℝ) * t) * f t := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral F n 0]
    simp only [div_one, one_smul, zero_add, smul_eq_mul]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    have hfn : F (t : AddCircle (1 : ℝ)) = f t := Function.Periodic.lift_coe hper' t
    rw [hfn, fourier_coe_apply]
    congr 1
    unfold eChar
    push_cast
    congr 1
    ring
  have hsum_F : Summable (fourierCoeff F) := by
    change Summable (fun n : ℤ => fourierCoeff F n)
    simp_rw [hcoeff]
    exact hsumm
  have hinv := has_pointwise_sum_fourier_series_of_summable hsum_F (x : AddCircle (1 : ℝ))
  have hFx : F (x : AddCircle (1 : ℝ)) = f x := Function.Periodic.lift_coe hper' x
  rw [hFx] at hinv
  refine hinv.congr_fun (fun n => ?_)
  rw [hcoeff n, smul_eq_mul, fourier_coe_apply]
  congr 1
  unfold eChar
  push_cast
  congr 1
  ring

/-! ## Part 3: 2D Fourier Inversion and Tail Estimates for `SmoothPeriodic2D` -/

/-- The `(n, m)`-th 2D Fourier coefficient of `W : ℝ → ℝ → ℂ`. -/
noncomputable def fourierCoeff2D (W : ℝ → ℝ → ℂ) (nm : ℤ × ℤ) : ℂ :=
  ∫ y in (0 : ℝ)..1, eChar (-(nm.2 : ℝ) * y) *
    (∫ x in (0 : ℝ)..1, eChar (-(nm.1 : ℝ) * x) * W x y)

lemma norm_fourierCoeff2D_le {W : ℝ → ℝ → ℂ} {B : ℝ} (hW : SmoothPeriodic2D W B) (nm : ℤ × ℤ) :
    ‖fourierCoeff2D W nm‖ ≤
      if max nm.1.natAbs nm.2.natAbs = 0 then B
      else B / (max nm.1.natAbs nm.2.natAbs : ℝ) ^ (3 : ℕ) := by
  rcases nm with ⟨n, m⟩
  have hB : 0 ≤ B := hW.nonneg_B
  -- Bound in terms of `n`.
  have hbound_n : ∀ y : ℝ,
      ‖∫ x in (0 : ℝ)..1, eChar (-(n : ℝ) * x) * W x y‖ ≤
        if n = 0 then B else B / (n.natAbs : ℝ) ^ (3 : ℕ) :=
    fun y => norm_fourier_coeff_le_of_contDiff3 hB (fun x => hW.periodic_x x y) (hW.contDiff_x y)
      (fun k hk x => hW.bound_x k hk x y) n
  have hn_est : ‖fourierCoeff2D W (n, m)‖ ≤
      if n = 0 then B else B / (n.natAbs : ℝ) ^ (3 : ℕ) := by
    unfold fourierCoeff2D
    calc ‖∫ y in (0 : ℝ)..1, eChar (-(m : ℝ) * y) *
            (∫ x in (0 : ℝ)..1, eChar (-(n : ℝ) * x) * W x y)‖
        ≤ (if n = 0 then B else B / (n.natAbs : ℝ) ^ (3 : ℕ)) * |(1 : ℝ) - 0| := by
          refine norm_integral_le_of_norm_le_const (fun y _ => ?_)
          rw [norm_mul, norm_eChar, one_mul]
          exact hbound_n y
      _ = if n = 0 then B else B / (n.natAbs : ℝ) ^ (3 : ℕ) := by simp
  -- Swap integrals via Fubini to bound in terms of `m`.
  have hswap : fourierCoeff2D W (n, m) =
      ∫ x in (0 : ℝ)..1, eChar (-(n : ℝ) * x) *
        (∫ y in (0 : ℝ)..1, eChar (-(m : ℝ) * y) * W x y) := by
    unfold fourierCoeff2D
    have h1 : ∀ y : ℝ, eChar (-(m : ℝ) * y) * (∫ x in (0 : ℝ)..1, eChar (-(n : ℝ) * x) * W x y) =
        ∫ x in (0 : ℝ)..1, eChar (-(m : ℝ) * y) * (eChar (-(n : ℝ) * x) * W x y) :=
      fun y => (intervalIntegral.integral_const_mul _ _).symm
    have h2 : ∀ x : ℝ, eChar (-(n : ℝ) * x) * (∫ y in (0 : ℝ)..1, eChar (-(m : ℝ) * y) * W x y) =
        ∫ y in (0 : ℝ)..1, eChar (-(m : ℝ) * y) * (eChar (-(n : ℝ) * x) * W x y) := by
      intro x
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun y _ => by ring)
    simp_rw [h1, h2]
    refine MeasureTheory.intervalIntegral_intervalIntegral_swap ?_
    have hcont_prod : Continuous (Function.uncurry
        (fun y x : ℝ => eChar (-(m : ℝ) * y) * (eChar (-(n : ℝ) * x) * W x y))) := by
      have hW_swap : Continuous (fun p : ℝ × ℝ => W p.2 p.1) :=
        hW.continuous_W.comp continuous_swap
      have he1 : Continuous (fun p : ℝ × ℝ => eChar (-(m : ℝ) * p.1)) :=
        continuous_eChar.comp (continuous_const.mul continuous_fst)
      have he2 : Continuous (fun p : ℝ × ℝ => eChar (-(n : ℝ) * p.2)) :=
        continuous_eChar.comp (continuous_const.mul continuous_snd)
      exact he1.mul (he2.mul hW_swap)
    exact (hcont_prod.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono (by rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self)
        (by rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self))
  have hm_est : ‖fourierCoeff2D W (n, m)‖ ≤
      if m = 0 then B else B / (m.natAbs : ℝ) ^ (3 : ℕ) := by
    rw [hswap]
    have hbound_m : ∀ x : ℝ,
        ‖∫ y in (0 : ℝ)..1, eChar (-(m : ℝ) * y) * W x y‖ ≤
          if m = 0 then B else B / (m.natAbs : ℝ) ^ (3 : ℕ) :=
      fun x => norm_fourier_coeff_le_of_contDiff3 hB (fun y => hW.periodic_y x y) (hW.contDiff_y x)
        (fun k hk y => hW.bound_y k hk x y) m
    calc ‖∫ x in (0 : ℝ)..1, eChar (-(n : ℝ) * x) *
            (∫ y in (0 : ℝ)..1, eChar (-(m : ℝ) * y) * W x y)‖
        ≤ (if m = 0 then B else B / (m.natAbs : ℝ) ^ (3 : ℕ)) * |(1 : ℝ) - 0| := by
          refine norm_integral_le_of_norm_le_const (fun x _ => ?_)
          rw [norm_mul, norm_eChar, one_mul]
          exact hbound_m x
      _ = if m = 0 then B else B / (m.natAbs : ℝ) ^ (3 : ℕ) := by simp
  -- Combine `hn_est` and `hm_est` depending on which achieves `max n.natAbs m.natAbs`.
  dsimp only
  split_ifs with hmax0
  · have hn0 : n = 0 := Int.natAbs_eq_zero.mp (by omega)
    simpa [hn0] using hn_est
  · rcases le_total n.natAbs m.natAbs with hnm | hmn
    · have hm_ne : m ≠ 0 := fun h0 => hmax0 (by simp [h0] at hnm ⊢; omega)
      rw [max_eq_right (Nat.cast_le.mpr hnm)]
      simpa [hm_ne] using hm_est
    · have hn_ne : n ≠ 0 := fun h0 => hmax0 (by simp [h0] at hmn ⊢; omega)
      rw [max_eq_left (Nat.cast_le.mpr hmn)]
      simpa [hn_ne] using hn_est

/-! ## Part 4: Summability & Tail Bounds on `ℤ × ℤ` Layers -/

private lemma card_layer_le (k : ℕ) (hk : 1 ≤ k) :
    (((Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k).filter
      (fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs = k)).card : ℝ) ≤ 12 * (k : ℝ) := by
  set S : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(k : ℤ)) k ×ˢ ({-(k : ℤ), (k : ℤ)} : Finset ℤ)) ∪
    (({-(k : ℤ), (k : ℤ)} : Finset ℤ) ×ˢ Finset.Icc (-(k : ℤ)) k)
  have hsub : (Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k).filter
      (fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs = k) ⊆ S := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    simp only [S, Finset.mem_union, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton]
    have hcases : p.1.natAbs = k ∨ p.2.natAbs = k := by
      have hp2 := hp.2
      rcases le_total p.1.natAbs p.2.natAbs with h | h
      · right; rwa [max_eq_right h] at hp2
      · left; rwa [max_eq_left h] at hp2
    rcases hcases with h1 | h2
    · right
      refine ⟨?_, hp.1.2⟩
      rcases Int.natAbs_eq p.1 with hpos | hneg
      · right; omega
      · left; omega
    · left
      refine ⟨hp.1.1, ?_⟩
      rcases Int.natAbs_eq p.2 with hpos | hneg
      · right; omega
      · left; omega
  have hcard_Icc : (Finset.Icc (-(k : ℤ)) k).card = 2 * k + 1 := by
    rw [Int.card_Icc]; omega
  have hcard_pair : ({-(k : ℤ), (k : ℤ)} : Finset ℤ).card ≤ 2 := Finset.card_le_two
  have hcard_S : S.card ≤ 4 * (2 * k + 1) := by
    calc S.card ≤ (Finset.Icc (-(k : ℤ)) k ×ˢ ({-(k : ℤ), (k : ℤ)} : Finset ℤ)).card +
            (({-(k : ℤ), (k : ℤ)} : Finset ℤ) ×ˢ Finset.Icc (-(k : ℤ)) k).card :=
          Finset.card_union_le _ _
      _ = (2 * k + 1) * ({-(k : ℤ), (k : ℤ)} : Finset ℤ).card +
            ({-(k : ℤ), (k : ℤ)} : Finset ℤ).card * (2 * k + 1) := by
          rw [Finset.card_product, Finset.card_product, hcard_Icc]
      _ ≤ (2 * k + 1) * 2 + 2 * (2 * k + 1) := by
          have := Nat.mul_le_mul_left (2 * k + 1) hcard_pair
          have := Nat.mul_le_mul_right (2 * k + 1) hcard_pair
          omega
      _ = 4 * (2 * k + 1) := by ring
  have hle : ((Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k).filter
      (fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs = k)).card ≤ 12 * k := by
    calc _ ≤ S.card := Finset.card_le_card hsub
      _ ≤ 4 * (2 * k + 1) := hcard_S
      _ ≤ 12 * k := by omega
  exact_mod_cast hle

private lemma sum_inv_sq_tail_le (L N : ℕ) (hL : 1 ≤ L) :
    ∑ k ∈ Finset.Icc (L + 1) N, (1 : ℝ) / (k : ℝ) ^ (2 : ℕ) ≤ 1 / (L : ℝ) := by
  have hstep : ∀ k : ℕ, 2 ≤ k →
      (1 : ℝ) / (k : ℝ) ^ (2 : ℕ) ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hdiff : 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) = 1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
      field_simp [hk_pos.ne', hk1_pos.ne']
      linarith
    rw [hdiff]
    exact one_div_le_one_div_of_le (mul_pos hk1_pos hk_pos) (by nlinarith)
  induction N with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega : ¬L + 1 ≤ 0), Finset.sum_empty]; positivity
  | succ N ih =>
    by_cases hLN : L + 1 ≤ N + 1
    · rw [Finset.sum_Icc_succ_top hLN]
      have htele : ∑ k ∈ Finset.Icc (L + 1) (N + 1),
          (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) = 1 / (L : ℝ) - 1 / ((N + 1 : ℕ) : ℝ) := by
        clear ih hstep
        induction N with
        | zero =>
          have hL0 : L = 0 := by omega
          omega
        | succ m ihm =>
          rcases eq_or_lt_of_le hLN with heq | hlt
          · have : L = m + 1 := by omega
            subst this; simp
          · rw [Finset.sum_Icc_succ_top hLN, ihm (by omega)]
            simp only [Nat.add_sub_cancel]
            ring
      have hle_sum : ∑ k ∈ Finset.Icc (L + 1) (N + 1), (1 : ℝ) / (k : ℝ) ^ (2 : ℕ) ≤
          ∑ k ∈ Finset.Icc (L + 1) (N + 1), (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) :=
        Finset.sum_le_sum (fun k hk => hstep k (by have := (Finset.mem_Icc.mp hk).1; omega))
      rw [← Finset.sum_Icc_succ_top hLN]
      calc _ ≤ 1 / (L : ℝ) - 1 / ((N + 1 : ℕ) : ℝ) := hle_sum.trans htele.le
        _ ≤ 1 / (L : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) by positivity]
    · rw [Finset.Icc_eq_empty hLN, Finset.sum_empty]; positivity

/-- Uniform `L¹` bound and tail decay for the 2D Fourier coefficients of `SmoothPeriodic2D W B`. -/
lemma summable_fourierCoeff2D {W : ℝ → ℝ → ℂ} {B : ℝ} (hW : SmoothPeriodic2D W B) :
    Summable (fun nm : ℤ × ℤ => ‖fourierCoeff2D W nm‖) ∧
    (∀ s : Finset (ℤ × ℤ), ∑ nm ∈ s, ‖fourierCoeff2D W nm‖ ≤ 25 * B) ∧
    (∀ L : ℕ, 1 ≤ L →
      ∀ s : Finset (ℤ × ℤ),
        (∀ nm ∈ s, nm ∉ Finset.Icc (-(L : ℤ)) L ×ˢ Finset.Icc (-(L : ℤ)) L) →
        ∑ nm ∈ s, ‖fourierCoeff2D W nm‖ ≤ 12 * B / (L : ℝ)) := by
  have hB : 0 ≤ B := hW.nonneg_B
  -- Bound sum over any finite subset `s` lying in layers `[L_lo, N]`.
  have hlayer_bound : ∀ k : ℕ, 1 ≤ k →
      ∑ nm ∈ (Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k).filter
        (fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs = k), ‖fourierCoeff2D W nm‖ ≤
      12 * B / (k : ℝ) ^ (2 : ℕ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    calc _ ≤ ∑ _nm ∈ (Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k).filter
              (fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs = k), (B / (k : ℝ) ^ (3 : ℕ)) := by
            refine Finset.sum_le_sum (fun nm hnm => ?_)
            have hmax := (Finset.mem_filter.mp hnm).2
            have hbd := norm_fourierCoeff2D_le hW nm
            rw [hmax, if_neg (by omega)] at hbd
            have hmax_r : max (nm.1.natAbs : ℝ) (nm.2.natAbs : ℝ) = (k : ℝ) := by
              rw [← Nat.cast_max, hmax]
            rwa [hmax_r] at hbd
      _ = (((Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k).filter
              (fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs = k)).card : ℝ) *
            (B / (k : ℝ) ^ (3 : ℕ)) := by simp
      _ ≤ (12 * (k : ℝ)) * (B / (k : ℝ) ^ (3 : ℕ)) := by gcongr; exact card_layer_le k hk
      _ = 12 * B / (k : ℝ) ^ (2 : ℕ) := by field_simp [hk_pos.ne']
  -- Bound sum over `[-N, N]^2 \ [-L, L]^2` for `L ≥ 1`.
  have htail_box : ∀ L N : ℕ, 1 ≤ L →
      ∑ nm ∈ (Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N) \
        (Finset.Icc (-(L : ℤ)) L ×ˢ Finset.Icc (-(L : ℤ)) L), ‖fourierCoeff2D W nm‖ ≤
      12 * B / (L : ℝ) := by
    intro L N hL
    have hmaps : ∀ nm ∈ (Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N) \
        (Finset.Icc (-(L : ℤ)) L ×ˢ Finset.Icc (-(L : ℤ)) L),
        max nm.1.natAbs nm.2.natAbs ∈ Finset.Icc (L + 1) N := by
      intro nm hnm
      rw [Finset.mem_sdiff, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc,
        Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hnm
      rw [Finset.mem_Icc]
      constructor <;> omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc ∑ k ∈ Finset.Icc (L + 1) N,
          ∑ nm ∈ ((Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N) \
            (Finset.Icc (-(L : ℤ)) L ×ˢ Finset.Icc (-(L : ℤ)) L)).filter
              (fun p => max p.1.natAbs p.2.natAbs = k), ‖fourierCoeff2D W nm‖
        ≤ ∑ k ∈ Finset.Icc (L + 1) N, (12 * B / (k : ℝ) ^ (2 : ℕ)) := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
          refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)).trans
            (hlayer_bound k hk1)
          intro p hp
          rw [Finset.mem_filter] at hp ⊢
          rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
          exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hp.2⟩
      _ = 12 * B * ∑ k ∈ Finset.Icc (L + 1) N, (1 : ℝ) / (k : ℝ) ^ (2 : ℕ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => by ring)
      _ ≤ 12 * B * (1 / (L : ℝ)) := by gcongr; exact sum_inv_sq_tail_le L N hL
      _ = 12 * B / (L : ℝ) := by ring
  -- Bound sum over `[-N, N]^2` by `25 * B`.
  have hfull_box : ∀ N : ℕ,
      ∑ nm ∈ Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N,
        ‖fourierCoeff2D W nm‖ ≤ 25 * B := by
    intro N
    set N' := max N 1
    have hsubN : Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N ⊆
        Finset.Icc (-(N' : ℤ)) N' ×ˢ Finset.Icc (-(N' : ℤ)) N' := by
      intro p hp
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp ⊢
      have : N ≤ N' := le_max_left _ _
      omega
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsubN (fun _ _ _ => norm_nonneg _)).trans ?_
    have hsub1 : Finset.Icc (-(1 : ℤ)) 1 ×ˢ Finset.Icc (-(1 : ℤ)) 1 ⊆
        Finset.Icc (-(N' : ℤ)) N' ×ˢ Finset.Icc (-(N' : ℤ)) N' := by
      intro p hp
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp ⊢
      have : 1 ≤ N' := le_max_right _ _
      omega
    rw [← Finset.sum_sdiff hsub1]
    have htail1 : ∑ nm ∈ (Finset.Icc (-(N' : ℤ)) N' ×ˢ Finset.Icc (-(N' : ℤ)) N') \
        (Finset.Icc (-(1 : ℤ)) 1 ×ˢ Finset.Icc (-(1 : ℤ)) 1), ‖fourierCoeff2D W nm‖ ≤ 12 * B := by
      simpa using htail_box 1 N' le_rfl
    have hbox1 : ∑ nm ∈ Finset.Icc (-(1 : ℤ)) 1 ×ˢ Finset.Icc (-(1 : ℤ)) 1,
        ‖fourierCoeff2D W nm‖ ≤ 9 * B := by
      calc _ ≤ ∑ _nm ∈ Finset.Icc (-(1 : ℤ)) 1 ×ˢ Finset.Icc (-(1 : ℤ)) 1, B := by
            refine Finset.sum_le_sum (fun nm _ => ?_)
            have hbd := norm_fourierCoeff2D_le hW nm
            split_ifs at hbd with h0
            · exact hbd
            · refine hbd.trans (div_le_self hB ?_)
              have : (1 : ℝ) ≤ (max nm.1.natAbs nm.2.natAbs : ℝ) := by
                exact_mod_cast (by omega : 1 ≤ max nm.1.natAbs nm.2.natAbs)
              exact one_le_pow₀ this
        _ = ((Finset.Icc (-(1 : ℤ)) 1 ×ˢ Finset.Icc (-(1 : ℤ)) 1).card : ℝ) * B := by simp
        _ = 9 * B := by
            have hcard9 : (Finset.Icc (-(1 : ℤ)) 1 ×ˢ Finset.Icc (-(1 : ℤ)) 1).card = 9 := by
              decide
            rw [hcard9]; norm_num
    linarith
  have hall_fin : ∀ s : Finset (ℤ × ℤ), ∑ nm ∈ s, ‖fourierCoeff2D W nm‖ ≤ 25 * B := by
    intro s
    set N := s.sup (fun p => max p.1.natAbs p.2.natAbs)
    have hsub : s ⊆ Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N := by
      intro p hp
      have hle : max p.1.natAbs p.2.natAbs ≤ N :=
        Finset.le_sup (f := fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs) hp
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => norm_nonneg _)).trans (hfull_box N)
  have htail_fin : ∀ L : ℕ, 1 ≤ L → ∀ s : Finset (ℤ × ℤ),
      (∀ nm ∈ s, nm ∉ Finset.Icc (-(L : ℤ)) L ×ˢ Finset.Icc (-(L : ℤ)) L) →
      ∑ nm ∈ s, ‖fourierCoeff2D W nm‖ ≤ 12 * B / (L : ℝ) := by
    intro L hL s hs
    set N := s.sup (fun p => max p.1.natAbs p.2.natAbs)
    have hsub : s ⊆ (Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N) \
        (Finset.Icc (-(L : ℤ)) L ×ˢ Finset.Icc (-(L : ℤ)) L) := by
      intro p hp
      have hle : max p.1.natAbs p.2.natAbs ≤ N :=
        Finset.le_sup (f := fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs) hp
      rw [Finset.mem_sdiff]
      exact ⟨by rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]; omega, hs p hp⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)).trans
      (htail_box L N hL)
  refine ⟨summable_of_sum_le (fun _ => norm_nonneg _) hall_fin, hall_fin, htail_fin⟩

/-- Pointwise 2D Fourier inversion and uniform truncation error for `SmoothPeriodic2D W B`:
for every `L ≥ 1` and `(x, y) ∈ ℝ²`,
`‖W x y - ∑_{nm ∈ [-L, L]²} fourierCoeff2D W nm * eChar (nm.1 * x + nm.2 * y)‖ ≤ 12 * B / L`. -/
theorem norm_sub_fourierTrunc2D_le {W : ℝ → ℝ → ℂ} {B : ℝ} (hW : SmoothPeriodic2D W B)
    {L : ℕ} (hL : 1 ≤ L) (x y : ℝ) :
    ‖W x y - ∑ nm ∈ Finset.Icc (-(L : ℤ)) L ×ˢ Finset.Icc (-(L : ℤ)) L,
        fourierCoeff2D W nm * eChar ((nm.1 : ℝ) * x + (nm.2 : ℝ) * y)‖ ≤
      12 * B / (L : ℝ) := by
  obtain ⟨hsumm_norm, _, htail_fin⟩ := summable_fourierCoeff2D hW
  have hsumm_term : Summable (fun nm : ℤ × ℤ =>
      fourierCoeff2D W nm * eChar ((nm.1 : ℝ) * x + (nm.2 : ℝ) * y)) := by
    refine Summable.of_norm ?_
    simpa only [norm_mul, norm_eChar, mul_one] using hsumm_norm
  -- Prove `HasSum (fun nm => fourierCoeff2D W nm * eChar (nm.1 * x + nm.2 * y)) (W x y)`.
  have hhasSum : HasSum (fun nm : ℤ × ℤ =>
      fourierCoeff2D W nm * eChar ((nm.1 : ℝ) * x + (nm.2 : ℝ) * y)) (W x y) := by
    -- Step 1: 1D Fourier inversion in `x` at fixed `y`.
    let a : ℤ → ℝ → ℂ := fun n v => ∫ u in (0 : ℝ)..1, eChar (-(n : ℝ) * u) * W u v
    have hsumm_a : Summable (fun n : ℤ => a n y) := by
      refine Summable.of_norm ?_
      refine summable_of_sum_le (c := 5 * B) (fun _ => norm_nonneg _) (fun s => ?_)
      have hB := hW.nonneg_B
      set N := max (s.sup (fun n : ℤ => n.natAbs)) 1
      have hsub : s ⊆ Finset.Icc (-(N : ℤ)) N := by
        intro n hn
        have hle : n.natAbs ≤ N :=
          (Finset.le_sup (f := fun n : ℤ => n.natAbs) hn).trans (le_max_left _ _)
        rw [Finset.mem_Icc]; omega
      have ha_bd : ∀ n : ℤ, ‖a n y‖ ≤ if n = 0 then B else B / (n.natAbs : ℝ) ^ (3 : ℕ) :=
        fun n => norm_fourier_coeff_le_of_contDiff3 hB (fun u => hW.periodic_x u y)
          (hW.contDiff_x y) (fun k hk u => hW.bound_x k hk u y) n
      have hmaps : ∀ n ∈ Finset.Icc (-(N : ℤ)) N, n.natAbs ∈ Finset.Icc 0 N := by
        intro n hn; rw [Finset.mem_Icc] at hn ⊢; omega
      calc ∑ n ∈ s, ‖a n y‖ ≤ ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖a n y‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
        _ = ∑ k ∈ Finset.Icc 0 N,
              ∑ n ∈ (Finset.Icc (-(N : ℤ)) N).filter (fun n : ℤ => n.natAbs = k), ‖a n y‖ :=
            (Finset.sum_fiberwise_of_maps_to hmaps _).symm
        _ ≤ ∑ k ∈ Finset.Icc 0 N, (if k = 0 then B else 2 * B / (k : ℝ) ^ (2 : ℕ)) := by
            refine Finset.sum_le_sum (fun k _ => ?_)
            split_ifs with hk0
            · subst hk0
              have hf0 : (Finset.Icc (-(N : ℤ)) N).filter (fun n : ℤ => n.natAbs = 0) ⊆ {0} := by
                intro n hn; rw [Finset.mem_filter] at hn; simp [Int.natAbs_eq_zero.mp hn.2]
              calc _ ≤ ∑ n ∈ ({0} : Finset ℤ), ‖a n y‖ :=
                    Finset.sum_le_sum_of_subset_of_nonneg hf0 (fun _ _ _ => norm_nonneg _)
                _ = ‖a 0 y‖ := by simp
                _ ≤ B := by simpa using ha_bd 0
            · have hf2 : (Finset.Icc (-(N : ℤ)) N).filter (fun n : ℤ => n.natAbs = k) ⊆
                  {-(k : ℤ), (k : ℤ)} := by
                intro n hn; rw [Finset.mem_filter] at hn
                simp only [Finset.mem_insert, Finset.mem_singleton]
                rcases Int.natAbs_eq n with h | h <;> omega
              have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
              calc _ ≤ ∑ _n ∈ (Finset.Icc (-(N : ℤ)) N).filter (fun n : ℤ => n.natAbs = k),
                      (B / (k : ℝ) ^ (2 : ℕ)) := by
                    refine Finset.sum_le_sum (fun n hn => ?_)
                    have hnk := (Finset.mem_filter.mp hn).2
                    have hne : n ≠ 0 := fun h0 => hk0 (by rw [← hnk, h0]; rfl)
                    have h1 := ha_bd n
                    rw [if_neg hne, hnk] at h1
                    refine h1.trans (div_le_div_of_nonneg_left hB (by positivity) ?_)
                    have : (k : ℝ) ^ (2 : ℕ) * 1 ≤ (k : ℝ) ^ (2 : ℕ) * (k : ℝ) :=
                      mul_le_mul_of_nonneg_left hk1 (by positivity)
                    linarith [show (k : ℝ) ^ (3 : ℕ) = (k : ℝ) ^ (2 : ℕ) * (k : ℝ) by ring]
                _ = (((Finset.Icc (-(N : ℤ)) N).filter (fun n : ℤ => n.natAbs = k)).card : ℝ) *
                      (B / (k : ℝ) ^ (2 : ℕ)) := by simp
                _ ≤ 2 * (B / (k : ℝ) ^ (2 : ℕ)) := by
                    have hc : ((Finset.Icc (-(N : ℤ)) N).filter
                        (fun n : ℤ => n.natAbs = k)).card ≤ 2 :=
                      (Finset.card_le_card hf2).trans (Finset.card_le_two)
                    gcongr; exact_mod_cast hc
                _ = 2 * B / (k : ℝ) ^ (2 : ℕ) := by ring
        _ ≤ 5 * B := by
            have hN1 : 1 ≤ N := le_max_right _ _
            have hpart : Finset.Icc 0 N = insert 0 (insert 1 (Finset.Icc 2 N)) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hpart, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
            simp only [↓reduceIte, one_ne_zero, Nat.cast_one, one_pow, div_one]
            have htail : ∑ k ∈ Finset.Icc 2 N,
                (if k = 0 then B else 2 * B / (k : ℝ) ^ (2 : ℕ)) ≤ 2 * B := by
              have hrew : ∑ k ∈ Finset.Icc 2 N,
                  (if k = 0 then B else 2 * B / (k : ℝ) ^ (2 : ℕ)) =
                  2 * B * ∑ k ∈ Finset.Icc (1 + 1) N, (1 : ℝ) / (k : ℝ) ^ (2 : ℕ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun k hk => ?_)
                have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
                rw [if_neg hk0]; ring
              rw [hrew]
              have ht := sum_inv_sq_tail_le 1 N le_rfl
              simp only [Nat.cast_one, div_one] at ht
              exact mul_le_of_le_one_right (by positivity) ht
            linarith
    have hinv_x : HasSum (fun n : ℤ => a n y * eChar ((n : ℝ) * x)) (W x y) :=
      hasSum_fourier_of_periodic_continuous
        (hW.continuous_W.comp (continuous_id.prodMk continuous_const))
        (fun u => hW.periodic_x u y) hsumm_a x
    -- Step 2: 1D Fourier inversion in `y` for `v ↦ a n v` at each `n : ℤ`.
    have hinv_y : ∀ n : ℤ,
        HasSum (fun m : ℤ => fourierCoeff2D W (n, m) * eChar ((m : ℝ) * y)) (a n y) := by
      intro n
      have hcont_a : Continuous (fun v : ℝ => a n v) := by
        refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
        have hW_swap : Continuous (fun p : ℝ × ℝ => W p.2 p.1) :=
          hW.continuous_W.comp continuous_swap
        have he : Continuous (fun p : ℝ × ℝ => eChar (-(n : ℝ) * p.2)) :=
          continuous_eChar.comp (continuous_const.mul continuous_snd)
        exact he.mul hW_swap
      have hper_a : ∀ v : ℝ, a n (v + 1) = a n v := by
        intro v; simp only [a]
        exact intervalIntegral.integral_congr (fun u _ => by rw [hW.periodic_y])
      have hsumm_nm : Summable (fun m : ℤ => fourierCoeff2D W (n, m)) := by
        have h := hsumm_norm.comp_injective (i := fun m : ℤ => (n, m))
          (fun _ _ h => (Prod.mk.inj h).2)
        exact Summable.of_norm h
      exact hasSum_fourier_of_periodic_continuous hcont_a hper_a hsumm_nm y
    -- Step 3: combine via `Summable.tsum_prod'`.
    have htsum_eq : ∑' nm : ℤ × ℤ, fourierCoeff2D W nm * eChar ((nm.1 : ℝ) * x + (nm.2 : ℝ) * y) =
        W x y := by
      rw [Summable.tsum_prod' hsumm_term (fun n =>
        hsumm_term.comp_injective (i := fun m : ℤ => (n, m)) (fun _ _ h => (Prod.mk.inj h).2))]
      have hinner : ∀ n : ℤ,
          (∑' m : ℤ, fourierCoeff2D W (n, m) * eChar ((n : ℝ) * x + (m : ℝ) * y)) =
            a n y * eChar ((n : ℝ) * x) := by
        intro n
        have h1 := (hinv_y n).mul_right (eChar ((n : ℝ) * x))
        rw [← h1.tsum_eq]
        congr 1; ext m
        rw [eChar_add]; ring
      simp_rw [hinner]
      exact hinv_x.tsum_eq
    rw [← htsum_eq]
    exact hsumm_term.hasSum
  -- Bound the tail outside `S_L = [-L, L]^2`.
  set S_L : Finset (ℤ × ℤ) := Finset.Icc (-(L : ℤ)) L ×ˢ Finset.Icc (-(L : ℤ)) L
  let tailFun : ℤ × ℤ → ℂ := fun nm =>
    if nm ∈ S_L then 0 else fourierCoeff2D W nm * eChar ((nm.1 : ℝ) * x + (nm.2 : ℝ) * y)
  have hdiff_hasSum : HasSum tailFun
      (W x y - ∑ nm ∈ S_L, fourierCoeff2D W nm * eChar ((nm.1 : ℝ) * x + (nm.2 : ℝ) * y)) := by
    have hfin : HasSum (fun nm : ℤ × ℤ =>
        if nm ∈ S_L then fourierCoeff2D W nm * eChar ((nm.1 : ℝ) * x + (nm.2 : ℝ) * y) else 0)
        (∑ nm ∈ S_L, fourierCoeff2D W nm * eChar ((nm.1 : ℝ) * x + (nm.2 : ℝ) * y)) := by
      refine (hasSum_sum (s := S_L) (fun a _ =>
        hasSum_ite_eq a (fourierCoeff2D W a * eChar ((a.1 : ℝ) * x + (a.2 : ℝ) * y)))).congr_fun ?_
      intro nm
      simp [Finset.sum_ite_eq]
    have hsub := hhasSum.sub hfin
    refine hsub.congr_fun (fun nm => ?_)
    simp only [tailFun]
    split_ifs <;> simp
  have htail_norm_le : ∀ s : Finset (ℤ × ℤ), ∑ nm ∈ s, ‖tailFun nm‖ ≤ 12 * B / (L : ℝ) := by
    intro s
    have hfilt : ∑ nm ∈ s, ‖tailFun nm‖ =
        ∑ nm ∈ s.filter (fun nm => nm ∉ S_L), ‖fourierCoeff2D W nm‖ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun nm _ => ?_)
      simp only [tailFun]
      split_ifs with h1
      · simp
      · rw [norm_mul, norm_eChar, mul_one]
    rw [hfilt]
    exact htail_fin L hL _ (fun nm hnm => (Finset.mem_filter.mp hnm).2)
  have hsumm_tail_norm : Summable (fun nm : ℤ × ℤ => ‖tailFun nm‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) htail_norm_le
  have htsum_tail_le : ∑' nm : ℤ × ℤ, ‖tailFun nm‖ ≤ 12 * B / (L : ℝ) :=
    hsumm_tail_norm.tsum_le_of_sum_le htail_norm_le
  rw [← hdiff_hasSum.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsumm_tail_norm).trans htsum_tail_le

/-! ## Part 5: Deduction of Proposition 1.12(ii) from Proposition 1.12(i) -/

/-- **Proposition 1.12(ii)** (Smooth `ℤ²`-periodic equidistribution over primes),
deduced from **Proposition 1.12(i)** via 2D Fourier expansion. -/
theorem proposition1_12_ii (h1 : Proposition1_12_i) : Proposition1_12_ii := by
  intro ε A K hε hA hK
  set ε' : ℝ := min ε (1 / 4)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_le4 : ε' ≤ 1 / 4 := min_le_right _ _
  -- Apply Proposition 1.12(i) with `(ε' / 2, A, K)`.
  obtain ⟨C₁, hC₁_pos, hprop1⟩ := h1 (ε' / 2) A K (by positivity) hA hK
  -- Threshold `P₀` so `(log P)^(2*A) * exp((log P)^(3/2 - ε')) ≤ exp((log P)^(3/2 - ε'/2))`
  -- and `1 ≤ (log P)^(2*A)` and `1 ≤ (log P)^A`.
  obtain ⟨P₁, hP₁3, hP₁⟩ := exists_log_pow_le_exp_rpow (C := 1) (p := 2 * A)
    (q := (3 : ℝ) / 2 - ε' / 2) (c := 1 / 2) (by linarith) (by norm_num)
  -- Need `(log P)^(ε'/2) ≥ 2`, i.e., `log P ≥ 2 ^ (2 / ε')`.
  set U₀ : ℝ := max (2 ^ (2 / ε')) 3
  set P₀ : ℝ := max P₁ (Real.exp U₀)
  have hP₀3 : 3 ≤ P₀ := hP₁3.trans (le_max_left _ _)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_small : ℝ := (3 + 1 / Real.log 2) * (Real.log P₀) ^ A
  set C : ℝ := max (25 * C₁ + 150) C_small
  refine ⟨C, by positivity, fun P a b N M B j W hP2 hPa hab hb2P hj hN hM hW => ?_⟩
  have hP_pos : 0 < P := by linarith
  have hlogP_pos : 0 < Real.log P := Real.log_pos (by linarith)
  have hB : 0 ≤ B := hW.nonneg_B
  have hW_bound : ∀ x y : ℝ, ‖W x y‖ ≤ B := fun x y => by simpa using hW.bound_x 0 (by norm_num) x y
  -- Trivial bound for `2 ≤ P < P₀`.
  by_cases hP_small : P < P₀
  · have hsum_bd : ‖∑ p ∈ (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Nat.Prime,
        W (N / (p : ℝ)) (M / (p : ℝ) ^ j)‖ ≤ 3 * B * P := by
      have hcard : (((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ) ≤ 3 * P := by
        have h1 : ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Nat.Prime).card ≤ (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card :=
          Finset.card_filter_le _ _
        have h2 : ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) ≤ 3 * P := by
          by_cases hne : ⌈a⌉₊ ≤ ⌊b⌋₊
          · have hc : ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) = (⌊b⌋₊ : ℝ) - (⌈a⌉₊ : ℝ) + 1 := by
              rw [Nat.card_Icc]
              have : ⌊b⌋₊ + 1 - ⌈a⌉₊ = (⌊b⌋₊ - ⌈a⌉₊) + 1 := by omega
              rw [this, Nat.cast_add, Nat.cast_sub hne, Nat.cast_one]
            rw [hc]
            have hfl : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le (by linarith)
            have hcl : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
            linarith
          · rw [Finset.Icc_eq_empty hne, Finset.card_empty, Nat.cast_zero]; positivity
        exact (Nat.cast_le.mpr h1).trans h2
      calc _ ≤ ∑ p ∈ (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Nat.Prime, ‖W (N / (p : ℝ)) (M / (p : ℝ) ^ j)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _p ∈ (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Nat.Prime, B :=
            Finset.sum_le_sum (fun p _ => hW_bound _ _)
        _ = (((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ) * B := by simp
        _ ≤ (3 * P) * B := mul_le_mul_of_nonneg_right hcard hB
        _ = 3 * B * P := by ring
    have hint_bd : ‖∫ t in a..b, W (N / t) (M / t ^ j) / (Real.log t : ℂ)‖ ≤
        (1 / Real.log 2) * B * P := by
      calc ‖∫ t in a..b, W (N / t) (M / t ^ j) / (Real.log t : ℂ)‖
          ≤ (B / Real.log 2) * |b - a| := by
            refine norm_integral_le_of_norm_le_const (fun t ht => ?_)
            rw [Set.uIoc_of_le hab] at ht
            have ht2 : 2 ≤ t := by linarith [ht.1]
            have hlt : Real.log 2 ≤ Real.log t := Real.log_le_log two_pos ht2
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hlog2_pos.le.trans hlt)]
            exact div_le_div₀ hB (hW_bound _ _) hlog2_pos hlt
        _ = (B / Real.log 2) * (b - a) := by rw [abs_of_nonneg (sub_nonneg.mpr hab)]
        _ ≤ (B / Real.log 2) * P := by gcongr; linarith
        _ = (1 / Real.log 2) * B * P := by ring
    have hlog_le : (Real.log P) ^ A ≤ (Real.log P₀) ^ A :=
      Real.rpow_le_rpow hlogP_pos.le (Real.log_le_log hP_pos hP_small.le) hA.le
    calc ‖(∑ p ∈ (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Nat.Prime, W (N / (p : ℝ)) (M / (p : ℝ) ^ j)) -
            ∫ t in a..b, W (N / t) (M / t ^ j) / (Real.log t : ℂ)‖
        ≤ 3 * B * P + (1 / Real.log 2) * B * P :=
          (norm_sub_le _ _).trans (add_le_add hsum_bd hint_bd)
      _ = (3 + 1 / Real.log 2) * B * P := by ring
      _ ≤ (3 + 1 / Real.log 2) * B * P * ((Real.log P₀) ^ A / (Real.log P) ^ A) := by
          refine le_mul_of_one_le_right (by positivity) ?_
          exact (one_le_div (Real.rpow_pos_of_pos hlogP_pos A)).mpr hlog_le
      _ = C_small * B * P / (Real.log P) ^ A := by simp only [C_small]; ring
      _ ≤ C * B * P / (Real.log P) ^ A := by
          have : C_small ≤ C := le_max_right _ _
          gcongr
  -- Main case: `P₀ ≤ P`.
  push Not at hP_small
  have hP_ge1 : P₁ ≤ P := (le_max_left _ _).trans hP_small
  have hlogP_geU : U₀ ≤ Real.log P := by
    have h1 := Real.log_le_log (Real.exp_pos U₀) ((le_max_right _ _).trans hP_small)
    rwa [Real.log_exp] at h1
  have hlogP_ge3 : 3 ≤ Real.log P := (le_max_right _ _).trans hlogP_geU
  set L : ℕ := ⌊(Real.log P) ^ (2 * A)⌋₊
  have hlog2A_ge1 : 1 ≤ (Real.log P) ^ (2 * A) := Real.one_le_rpow (by linarith) (by positivity)
  have hL1 : 1 ≤ L := Nat.le_floor (by norm_cast : ((1 : ℕ) : ℝ) ≤ (Real.log P) ^ (2 * A))
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL_le : (L : ℝ) ≤ (Real.log P) ^ (2 * A) := Nat.floor_le (by positivity)
  have hL_ge : (Real.log P) ^ (2 * A) / 2 ≤ (L : ℝ) := by
    have h1 : (Real.log P) ^ (2 * A) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    linarith
  set S_L : Finset (ℤ × ℤ) := Finset.Icc (-(L : ℤ)) L ×ˢ Finset.Icc (-(L : ℤ)) L
  let W_L : ℝ → ℝ → ℂ := fun x y =>
    ∑ nm ∈ S_L, fourierCoeff2D W nm * eChar ((nm.1 : ℝ) * x + (nm.2 : ℝ) * y)
  have htrunc : ∀ x y : ℝ, ‖W x y - W_L x y‖ ≤ 24 * B / (Real.log P) ^ (2 * A) := by
    intro x y
    refine (norm_sub_fourierTrunc2D_le hW hL1 x y).trans ?_
    have h1 : 12 * B / (L : ℝ) ≤ 12 * B / ((Real.log P) ^ (2 * A) / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hL_ge
    linarith [show 12 * B / ((Real.log P) ^ (2 * A) / 2) = 24 * B / (Real.log P) ^ (2 * A) by ring]
  -- Continuity of `t ↦ W (N/t) (M/t^j) / log t` and `t ↦ W_L (N/t) (M/t^j) / log t` on `[a, b]`.
  have hcont_inv_log : ContinuousOn (fun t : ℝ => ((Real.log t : ℂ))⁻¹) (Set.Icc a b) := by
    refine (Complex.continuous_ofReal.comp_continuousOn
      (Real.continuousOn_log.mono (fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith [ht.1]))).inv₀ (fun t ht => ?_)
    exact Complex.ofReal_ne_zero.mpr (Real.log_pos (by linarith [ht.1])).ne'
  have hcont_phase : ContinuousOn (fun t : ℝ => (N / t, M / t ^ j)) (Set.Icc a b) := by
    refine ContinuousOn.prodMk ?_ ?_
    · exact continuousOn_const.div continuousOn_id (fun t ht => by linarith [ht.1])
    · exact continuousOn_const.div (continuousOn_id.pow j)
        (fun t ht => pow_ne_zero j (by linarith [ht.1]))
  have hint_W :
      IntervalIntegrable (fun t => W (N / t) (M / t ^ j) / (Real.log t : ℂ)) volume a b := by
    have h1 : ContinuousOn (fun t => W (N / t) (M / t ^ j) * ((Real.log t : ℂ))⁻¹) (Set.Icc a b) :=
      (hW.continuous_W.comp_continuousOn hcont_phase).mul hcont_inv_log
    exact (h1.congr (fun t _ => (div_eq_mul_inv _ _).symm)).intervalIntegrable_of_Icc hab
  have hcont_term : ∀ nm : ℤ × ℤ,
      ContinuousOn (fun t => eChar (((nm.1 : ℝ) * N) / t + ((nm.2 : ℝ) * M) / t ^ j) /
        (Real.log t : ℂ)) (Set.Icc a b) := by
    intro nm
    have h1 : ContinuousOn (fun t => eChar (((nm.1 : ℝ) * N) / t + ((nm.2 : ℝ) * M) / t ^ j) *
        ((Real.log t : ℂ))⁻¹) (Set.Icc a b) := by
      refine (continuous_eChar.comp_continuousOn ?_).mul hcont_inv_log
      exact (continuousOn_const.div continuousOn_id
          (fun t ht => by simp only [id_eq]; linarith [ht.1])).add
        (continuousOn_const.div (continuousOn_id.pow j)
          (fun t ht => pow_ne_zero j (by linarith [ht.1])))
    exact h1.congr (fun t _ => (div_eq_mul_inv _ _).symm)
  have hint_term : ∀ nm : ℤ × ℤ,
      IntervalIntegrable (fun t => eChar (((nm.1 : ℝ) * N) / t + ((nm.2 : ℝ) * M) / t ^ j) /
        (Real.log t : ℂ)) volume a b :=
    fun nm => (hcont_term nm).intervalIntegrable_of_Icc hab
  have hint_WL :
      IntervalIntegrable (fun t => W_L (N / t) (M / t ^ j) / (Real.log t : ℂ)) volume a b := by
    have heq : (fun t => W_L (N / t) (M / t ^ j) / (Real.log t : ℂ)) =
        fun t => ∑ nm ∈ S_L, fourierCoeff2D W nm *
          (eChar (((nm.1 : ℝ) * N) / t + ((nm.2 : ℝ) * M) / t ^ j) / (Real.log t : ℂ)) := by
      ext t
      simp only [W_L, Finset.sum_div]
      refine Finset.sum_congr rfl (fun nm _ => ?_)
      rw [mul_div_assoc]; congr 3; ring
    rw [heq]
    exact (continuousOn_finsetSum S_L
      (fun nm _ => continuousOn_const.mul (hcont_term nm))).intervalIntegrable_of_Icc hab
  -- Step A: Truncation error on the prime sum.
  set primes := (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Nat.Prime
  have hprimes_card : (primes.card : ℝ) ≤ 3 * P := by
    have h1 : primes.card ≤ (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card := Finset.card_filter_le _ _
    have h2 : ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) ≤ 3 * P := by
      by_cases hne : ⌈a⌉₊ ≤ ⌊b⌋₊
      · have hc : ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) = (⌊b⌋₊ : ℝ) - (⌈a⌉₊ : ℝ) + 1 := by
          rw [Nat.card_Icc]
          have : ⌊b⌋₊ + 1 - ⌈a⌉₊ = (⌊b⌋₊ - ⌈a⌉₊) + 1 := by omega
          rw [this, Nat.cast_add, Nat.cast_sub hne, Nat.cast_one]
        rw [hc]
        have hfl : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le (by linarith)
        have hcl : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
        linarith
      · rw [Finset.Icc_eq_empty hne, Finset.card_empty, Nat.cast_zero]; positivity
    exact (Nat.cast_le.mpr h1).trans h2
  have hlog2A_ge_A : (Real.log P) ^ A ≤ (Real.log P) ^ (2 * A) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have herr_sum : ‖(∑ p ∈ primes, W (N / (p : ℝ)) (M / (p : ℝ) ^ j)) -
        ∑ p ∈ primes, W_L (N / (p : ℝ)) (M / (p : ℝ) ^ j)‖ ≤ 72 * B * P / (Real.log P) ^ A := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ p ∈ primes,
            ‖W (N / (p : ℝ)) (M / (p : ℝ) ^ j) - W_L (N / (p : ℝ)) (M / (p : ℝ) ^ j)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _p ∈ primes, (24 * B / (Real.log P) ^ (2 * A)) :=
          Finset.sum_le_sum (fun p _ => htrunc _ _)
      _ = (primes.card : ℝ) * (24 * B / (Real.log P) ^ (2 * A)) := by simp
      _ ≤ (3 * P) * (24 * B / (Real.log P) ^ A) := by
          refine mul_le_mul hprimes_card ?_ (by positivity) (by positivity)
          exact div_le_div_of_nonneg_left (by positivity)
            (Real.rpow_pos_of_pos hlogP_pos A) hlog2A_ge_A
      _ = 72 * B * P / (Real.log P) ^ A := by ring
  -- Step B: Truncation error on the integral.
  have herr_int : ‖(∫ t in a..b, W (N / t) (M / t ^ j) / (Real.log t : ℂ)) -
        ∫ t in a..b, W_L (N / t) (M / t ^ j) / (Real.log t : ℂ)‖ ≤
      24 * B * P / (Real.log P) ^ A := by
    rw [← intervalIntegral.integral_sub hint_W hint_WL]
    calc ‖∫ t in a..b, (W (N / t) (M / t ^ j) / (Real.log t : ℂ) -
            W_L (N / t) (M / t ^ j) / (Real.log t : ℂ))‖
        ≤ (24 * B / (Real.log P) ^ (2 * A)) * |b - a| := by
          refine norm_integral_le_of_norm_le_const (fun t ht => ?_)
          rw [Set.uIoc_of_le hab] at ht
          rw [← sub_div, norm_div, Complex.norm_real]
          have hlt : 1 ≤ Real.log t := by
            have h1 : Real.log P ≤ Real.log t := Real.log_le_log hP_pos (hPa.trans ht.1.le)
            linarith
          rw [Real.norm_of_nonneg (by linarith)]
          exact (div_le_self (norm_nonneg _) hlt).trans (htrunc _ _)
      _ = (24 * B / (Real.log P) ^ (2 * A)) * (b - a) := by rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      _ ≤ (24 * B / (Real.log P) ^ A) * P := by
          refine mul_le_mul ?_ (by linarith) (sub_nonneg.mpr hab) (by positivity)
          exact div_le_div_of_nonneg_left (by positivity)
            (Real.rpow_pos_of_pos hlogP_pos A) hlog2A_ge_A
      _ = 24 * B * P / (Real.log P) ^ A := by ring
  -- Step C: Apply `Proposition1_12_i` to each frequency `nm ∈ S_L`.
  have hfreq_bound : ∀ (n : ℤ) (X : ℝ), |((n : ℝ))| ≤ (Real.log P) ^ (2 * A) →
      |X| ≤ K * Real.exp ((Real.log P) ^ ((3 : ℝ) / 2 - ε)) →
      |(n : ℝ) * X| ≤ K * Real.exp ((Real.log P) ^ ((3 : ℝ) / 2 - ε' / 2)) := by
    intro n X hn hX
    have hexp_le : Real.exp ((Real.log P) ^ ((3 : ℝ) / 2 - ε)) ≤
        Real.exp ((Real.log P) ^ ((3 : ℝ) / 2 - ε')) :=
      Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have hgap :
        (Real.log P) ^ ((3 : ℝ) / 2 - ε') + (1 / 2) * (Real.log P) ^ ((3 : ℝ) / 2 - ε' / 2) ≤
        (Real.log P) ^ ((3 : ℝ) / 2 - ε' / 2) := by
      have h2_le : (2 : ℝ) ≤ (Real.log P) ^ (ε' / 2) := by
        have hU : (2 : ℝ) ^ (2 / ε') ≤ Real.log P := (le_max_left _ _).trans hlogP_geU
        calc (2 : ℝ) = ((2 : ℝ) ^ (2 / ε')) ^ (ε' / 2) := by
              rw [← Real.rpow_mul (by norm_num)]
              have : (2 / ε') * (ε' / 2) = 1 := by field_simp [hε'_pos.ne']
              rw [this, Real.rpow_one]
          _ ≤ (Real.log P) ^ (ε' / 2) := Real.rpow_le_rpow (by positivity) hU (by positivity)
      have hratio :
          2 * (Real.log P) ^ ((3 : ℝ) / 2 - ε') ≤ (Real.log P) ^ ((3 : ℝ) / 2 - ε' / 2) := by
        calc 2 * (Real.log P) ^ ((3 : ℝ) / 2 - ε')
            ≤ (Real.log P) ^ (ε' / 2) * (Real.log P) ^ ((3 : ℝ) / 2 - ε') := by gcongr
          _ = (Real.log P) ^ ((3 : ℝ) / 2 - ε' / 2) := by
              rw [← Real.rpow_add hlogP_pos]; congr 1; ring
      linarith
    have hlog2A_exp : (Real.log P) ^ (2 * A) ≤
        Real.exp ((1 / 2) * (Real.log P) ^ ((3 : ℝ) / 2 - ε' / 2)) := by
      simpa using hP₁ P hP_ge1
    rw [abs_mul]
    calc |(n : ℝ)| * |X|
        ≤ (Real.log P) ^ (2 * A) * (K * Real.exp ((Real.log P) ^ ((3 : ℝ) / 2 - ε'))) :=
          mul_le_mul hn (hX.trans (mul_le_mul_of_nonneg_left hexp_le hK.le))
            (abs_nonneg _) (by positivity)
      _ ≤ Real.exp ((1 / 2) * (Real.log P) ^ ((3 : ℝ) / 2 - ε' / 2)) *
            (K * Real.exp ((Real.log P) ^ ((3 : ℝ) / 2 - ε'))) := by gcongr
      _ = K * Real.exp ((Real.log P) ^ ((3 : ℝ) / 2 - ε') +
            (1 / 2) * (Real.log P) ^ ((3 : ℝ) / 2 - ε' / 2)) := by
          rw [Real.exp_add]; ring
      _ ≤ K * Real.exp ((Real.log P) ^ ((3 : ℝ) / 2 - ε' / 2)) := by
          gcongr
  have hmain_WL : ‖(∑ p ∈ primes, W_L (N / (p : ℝ)) (M / (p : ℝ) ^ j)) -
        ∫ t in a..b, W_L (N / t) (M / t ^ j) / (Real.log t : ℂ)‖ ≤
      25 * C₁ * B * P / (Real.log P) ^ A := by
    have hsum_swap : ∑ p ∈ primes, W_L (N / (p : ℝ)) (M / (p : ℝ) ^ j) =
        ∑ nm ∈ S_L, fourierCoeff2D W nm *
          ∑ p ∈ primes, eChar (((nm.1 : ℝ) * N) / (p : ℝ) + ((nm.2 : ℝ) * M) / (p : ℝ) ^ j) := by
      simp only [W_L]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun nm _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p _ => by congr 2; ring)
    have hint_swap : ∫ t in a..b, W_L (N / t) (M / t ^ j) / (Real.log t : ℂ) =
        ∑ nm ∈ S_L, fourierCoeff2D W nm *
          ∫ t in a..b,
            eChar (((nm.1 : ℝ) * N) / t + ((nm.2 : ℝ) * M) / t ^ j) / (Real.log t : ℂ) := by
      have heq : (fun t => W_L (N / t) (M / t ^ j) / (Real.log t : ℂ)) =
          fun t => ∑ nm ∈ S_L, fourierCoeff2D W nm *
            (eChar (((nm.1 : ℝ) * N) / t + ((nm.2 : ℝ) * M) / t ^ j) / (Real.log t : ℂ)) := by
        ext t; simp only [W_L, Finset.sum_div]
        refine Finset.sum_congr rfl (fun nm _ => ?_)
        rw [mul_div_assoc]; congr 3; ring
      rw [heq, intervalIntegral.integral_finsetSum (fun nm _ => (hint_term nm).const_mul _)]
      refine Finset.sum_congr rfl (fun nm _ => intervalIntegral.integral_const_mul _ _)
    rw [hsum_swap, hint_swap, ← Finset.sum_sub_distrib]
    have hL1 := (summable_fourierCoeff2D hW).2.1 S_L
    calc ‖∑ nm ∈ S_L, (fourierCoeff2D W nm *
            ∑ p ∈ primes, eChar (((nm.1 : ℝ) * N) / (p : ℝ) + ((nm.2 : ℝ) * M) / (p : ℝ) ^ j) -
          fourierCoeff2D W nm *
            ∫ t in a..b,
              eChar (((nm.1 : ℝ) * N) / t + ((nm.2 : ℝ) * M) / t ^ j) / (Real.log t : ℂ))‖
        ≤ ∑ nm ∈ S_L, ‖fourierCoeff2D W nm‖ * (C₁ * P / (Real.log P) ^ A) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun nm hnm => ?_))
          rw [← mul_sub, norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hnm
          have hn_le : |(nm.1 : ℝ)| ≤ (Real.log P) ^ (2 * A) := by
            have h1 : |(nm.1 : ℝ)| ≤ (L : ℝ) := by
              rw [abs_le]; exact ⟨by exact_mod_cast hnm.1.1, by exact_mod_cast hnm.1.2⟩
            exact h1.trans hL_le
          have hm_le : |(nm.2 : ℝ)| ≤ (Real.log P) ^ (2 * A) := by
            have h1 : |(nm.2 : ℝ)| ≤ (L : ℝ) := by
              rw [abs_le]; exact ⟨by exact_mod_cast hnm.2.1, by exact_mod_cast hnm.2.2⟩
            exact h1.trans hL_le
          exact hprop1 P a b ((nm.1 : ℝ) * N) ((nm.2 : ℝ) * M) j hP2 hPa hab hb2P hj
            (hfreq_bound nm.1 N hn_le hN) (hfreq_bound nm.2 M hm_le hM)
      _ = (∑ nm ∈ S_L, ‖fourierCoeff2D W nm‖) * (C₁ * P / (Real.log P) ^ A) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (25 * B) * (C₁ * P / (Real.log P) ^ A) := by gcongr
      _ = 25 * C₁ * B * P / (Real.log P) ^ A := by ring
  -- Combine Steps A, B, C via triangle inequality.
  have hsplit : (∑ p ∈ primes, W (N / (p : ℝ)) (M / (p : ℝ) ^ j)) -
        ∫ t in a..b, W (N / t) (M / t ^ j) / (Real.log t : ℂ) =
      ((∑ p ∈ primes, W (N / (p : ℝ)) (M / (p : ℝ) ^ j)) -
        ∑ p ∈ primes, W_L (N / (p : ℝ)) (M / (p : ℝ) ^ j)) +
      ((∑ p ∈ primes, W_L (N / (p : ℝ)) (M / (p : ℝ) ^ j)) -
        ∫ t in a..b, W_L (N / t) (M / t ^ j) / (Real.log t : ℂ)) -
      ((∫ t in a..b, W (N / t) (M / t ^ j) / (Real.log t : ℂ)) -
        ∫ t in a..b, W_L (N / t) (M / t ^ j) / (Real.log t : ℂ)) := by ring
  have hC_ge : 25 * C₁ + 150 ≤ C := le_max_left _ _
  calc ‖(∑ p ∈ primes, W (N / (p : ℝ)) (M / (p : ℝ) ^ j)) -
          ∫ t in a..b, W (N / t) (M / t ^ j) / (Real.log t : ℂ)‖
      ≤ 72 * B * P / (Real.log P) ^ A + 25 * C₁ * B * P / (Real.log P) ^ A +
          24 * B * P / (Real.log P) ^ A := by
        rw [hsplit]
        calc _ ≤ ‖((∑ p ∈ primes, W (N / (p : ℝ)) (M / (p : ℝ) ^ j)) -
                  ∑ p ∈ primes, W_L (N / (p : ℝ)) (M / (p : ℝ) ^ j)) +
                ((∑ p ∈ primes, W_L (N / (p : ℝ)) (M / (p : ℝ) ^ j)) -
                  ∫ t in a..b, W_L (N / t) (M / t ^ j) / (Real.log t : ℂ))‖ +
              ‖(∫ t in a..b, W (N / t) (M / t ^ j) / (Real.log t : ℂ)) -
                ∫ t in a..b, W_L (N / t) (M / t ^ j) / (Real.log t : ℂ)‖ := norm_sub_le _ _
          _ ≤ ‖(∑ p ∈ primes, W (N / (p : ℝ)) (M / (p : ℝ) ^ j)) -
                ∑ p ∈ primes, W_L (N / (p : ℝ)) (M / (p : ℝ) ^ j)‖ +
              ‖(∑ p ∈ primes, W_L (N / (p : ℝ)) (M / (p : ℝ) ^ j)) -
                ∫ t in a..b, W_L (N / t) (M / t ^ j) / (Real.log t : ℂ)‖ +
              ‖(∫ t in a..b, W (N / t) (M / t ^ j) / (Real.log t : ℂ)) -
                ∫ t in a..b, W_L (N / t) (M / t ^ j) / (Real.log t : ℂ)‖ := by
              gcongr; exact norm_add_le _ _
          _ ≤ _ := by linarith
    _ = (25 * C₁ + 96) * B * P / (Real.log P) ^ A := by ring
    _ ≤ C * B * P / (Real.log P) ^ A := by
        have : 25 * C₁ + 96 ≤ C := by linarith
        gcongr

end SingmastersConjecture.Equidistribution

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

1D periodic integration-by-parts decay, 2D Fourier inversion and truncation bounds for
`SmoothPeriodic2D W B`, and deduction of `Proposition1_12_ii` from `Proposition1_12_i`.
-/

@[expose] public section

open Real Finset MeasureTheory intervalIntegral
open scoped BigOperators Topology

namespace SingmastersConjecture.Equidistribution

private lemma contDiff_iteratedDeriv_complex {m i : ℕ} {n : WithTop ℕ∞} {f : ℝ → ℂ}
    (hf : ContDiff ℝ n f) (hmn : (m : WithTop ℕ∞) + i ≤ n) :
    ContDiff ℝ m (iteratedDeriv i f) := by
  change ContDiff ℝ m
    ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin i) ℂ).symm ∘ iteratedFDeriv ℝ i f)
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin i) ℂ).symm.contDiff.comp
    (hf.iteratedFDeriv_right hmn)

lemma iteratedDeriv_periodic {f : ℝ → ℂ} (hper : ∀ x : ℝ, f (x + 1) = f x) :
    ∀ k : ℕ, ∀ x : ℝ, iteratedDeriv k f (x + 1) = iteratedDeriv k f x
  | 0, x => by simpa using hper x
  | k + 1, x => by
    rw [iteratedDeriv_succ, ← deriv_comp_add_const (iteratedDeriv k f) 1 x,
      show (fun t => iteratedDeriv k f (t + 1)) = iteratedDeriv k f from
        funext (iteratedDeriv_periodic hper k)]

lemma fourier_ibp_one {f : ℝ → ℂ} {n : ℤ} (hn : n ≠ 0)
    (hper : ∀ x : ℝ, f (x + 1) = f x) (hcd : ContDiff ℝ 1 f) :
    ∫ x in (0 : ℝ)..1, eChar (-(n : ℝ) * x) * f x =
      (1 / (2 * Real.pi * Complex.I * (n : ℂ))) *
        ∫ x in (0 : ℝ)..1, eChar (-(n : ℝ) * x) * deriv f x := by
  set c : ℂ := -2 * Real.pi * Complex.I * (n : ℂ)
  have hc_ne : c ≠ 0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero) (Int.cast_ne_zero.mpr hn)
  have hv_deriv (x) (_ : x ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ => eChar (-(n : ℝ) * t) / c) (eChar (-(n : ℝ) * x)) x := by
    refine ((hasDerivAt_eChar_comp
      (((hasDerivAt_id' x).const_mul (-(n : ℝ))).congr_deriv (mul_one _))).div_const c).congr_deriv
      ?_
    rw [show 2 * Real.pi * Complex.I * ((-(n : ℝ) : ℝ) : ℂ) = c by
      simp only [c, Complex.ofReal_neg, Complex.ofReal_intCast]; ring]
    field_simp [hc_ne]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := f) (u' := deriv f)
    (v := fun t : ℝ => eChar (-(n : ℝ) * t) / c) (v' := fun t : ℝ => eChar (-(n : ℝ) * t))
    (fun x _ => (hcd.differentiable (by norm_num) x).hasDerivAt) hv_deriv
    ((hcd.continuous_deriv le_rfl).intervalIntegrable 0 1)
    ((continuous_eChar.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
  have he1 : eChar (-(n : ℝ) * 1) = 1 := by
    rw [mul_one, show -(n : ℝ) = ((-n : ℤ) : ℝ) by push_cast; ring, eChar_int]
  rw [intervalIntegral.integral_congr fun x _ => mul_comm (eChar (-(n : ℝ) * x)) (f x), hibp,
    show f 1 = f 0 by simpa using hper 0, he1, show eChar (-(n : ℝ) * 0) = 1 by simp,
    sub_self, zero_sub, ← intervalIntegral.integral_neg,
    show (1 / (2 * Real.pi * Complex.I * (n : ℂ))) = -1 / c by simp only [c]; field_simp [hc_ne],
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ => by ring

lemma norm_fourier_coeff_le_of_contDiff3 {f : ℝ → ℂ} {B : ℝ}
    (_hB : 0 ≤ B) (hper : ∀ x : ℝ, f (x + 1) = f x) (hcd : ContDiff ℝ 3 f)
    (hbound : ∀ k ≤ 3, ∀ x : ℝ, ‖iteratedDeriv k f x‖ ≤ B) (n : ℤ) :
    ‖∫ x in (0 : ℝ)..1, eChar (-(n : ℝ) * x) * f x‖ ≤
      if n = 0 then B else B / (n.natAbs : ℝ) ^ (3 : ℕ) := by
  have h0_bd (k) (hk : k ≤ 3) :
      ‖∫ x in (0 : ℝ)..1, eChar (-(n : ℝ) * x) * iteratedDeriv k f x‖ ≤ B :=
    (norm_integral_le_of_norm_le_const (C := B) fun x _ => by
      rw [norm_mul, norm_eChar, one_mul]; exact hbound k hk x).trans_eq (by simp)
  split_ifs with hn
  · simpa using h0_bd 0 (by norm_num)
  · have h1 := fourier_ibp_one hn hper (hcd.of_le (by norm_num))
    have h2 := fourier_ibp_one hn (iteratedDeriv_periodic hper 1)
      (contDiff_iteratedDeriv_complex (m := 1) (i := 1) hcd (by norm_num))
    have h3 := fourier_ibp_one hn (iteratedDeriv_periodic hper 2)
      (contDiff_iteratedDeriv_complex (m := 1) (i := 2) hcd (by norm_num))
    rw [← iteratedDeriv_one] at h1
    rw [← iteratedDeriv_succ] at h2 h3
    rw [h1, h2, h3, norm_mul, norm_mul, norm_mul]
    set w : ℂ := 1 / (2 * Real.pi * Complex.I * (n : ℂ))
    have hw_norm : ‖w‖ ≤ 1 / (n.natAbs : ℝ) := by
      simp only [w, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast,
        show |(n : ℝ)| = (n.natAbs : ℝ) by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] ]
      have hn_pos : (0 : ℝ) < (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hn
      exact one_div_le_one_div_of_le hn_pos (by nlinarith [Real.pi_gt_three])
    have hint3 := h0_bd 3 le_rfl
    calc ‖w‖ * (‖w‖ * (‖w‖ * ‖∫ x in (0 : ℝ)..1, eChar (-(n : ℝ) * x) * iteratedDeriv 3 f x‖))
        ≤ (1 / (n.natAbs : ℝ)) * ((1 / (n.natAbs : ℝ)) * ((1 / (n.natAbs : ℝ)) * B)) := by gcongr
      _ = B / (n.natAbs : ℝ) ^ (3 : ℕ) := by ring

lemma hasSum_fourier_of_periodic_continuous {f : ℝ → ℂ}
    (hcont : Continuous f) (hper : ∀ x : ℝ, f (x + 1) = f x)
    (hsumm : Summable (fun n : ℤ => ∫ t in (0 : ℝ)..1, eChar (-(n : ℝ) * t) * f t))
    (x : ℝ) :
    HasSum (fun n : ℤ => (∫ t in (0 : ℝ)..1, eChar (-(n : ℝ) * t) * f t) * eChar ((n : ℝ) * x))
      (f x) := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hper' : Function.Periodic f 1 := hper
  let F : C(AddCircle (1 : ℝ), ℂ) := ⟨hper'.lift, continuous_coinduced_dom.mpr hcont⟩
  have hcoeff (n : ℤ) : fourierCoeff F n = ∫ t in (0 : ℝ)..1, eChar (-(n : ℝ) * t) * f t := by
    rw [fourierCoeff_eq_intervalIntegral F n 0]
    simp only [div_one, one_smul, zero_add, smul_eq_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [show F (t : AddCircle (1 : ℝ)) = f t from hper'.lift_coe t, fourier_coe_apply]
    congr 1; unfold eChar; push_cast; congr 1; ring
  have hsum_F : Summable (fourierCoeff F) := by
    change Summable fun n : ℤ => fourierCoeff F n; simp_rw [hcoeff]; exact hsumm
  have hinv := has_pointwise_sum_fourier_series_of_summable hsum_F (x : AddCircle (1 : ℝ))
  rw [show F (x : AddCircle (1 : ℝ)) = f x from hper'.lift_coe x] at hinv
  refine hinv.congr_fun fun n => ?_
  rw [hcoeff n, smul_eq_mul, fourier_coe_apply]
  congr 1; unfold eChar; push_cast; congr 1; ring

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
  have hn_est : ‖fourierCoeff2D W (n, m)‖ ≤
      if n = 0 then B else B / (n.natAbs : ℝ) ^ (3 : ℕ) := by
    refine (norm_integral_le_of_norm_le_const (C := if n = 0 then B else B / (n.natAbs : ℝ) ^ 3)
      fun y _ => ?_).trans_eq (by simp)
    rw [norm_mul, norm_eChar, one_mul]
    exact norm_fourier_coeff_le_of_contDiff3 hB (fun x => hW.periodic_x x y) (hW.contDiff_x y)
      (fun k hk x => hW.bound_x k hk x y) n
  have hswap : fourierCoeff2D W (n, m) =
      ∫ x in (0 : ℝ)..1, eChar (-(n : ℝ) * x) *
        (∫ y in (0 : ℝ)..1, eChar (-(m : ℝ) * y) * W x y) := by
    unfold fourierCoeff2D
    simp_rw [← intervalIntegral.integral_const_mul, show ∀ x : ℝ,
      ∫ y in (0 : ℝ)..1, eChar (-(n : ℝ) * x) * (eChar (-(m : ℝ) * y) * W x y) =
      ∫ y in (0 : ℝ)..1, eChar (-(m : ℝ) * y) * (eChar (-(n : ℝ) * x) * W x y) from
      fun x => intervalIntegral.integral_congr fun _ _ => by ring]
    refine MeasureTheory.intervalIntegral_intervalIntegral_swap ?_
    have hcont : Continuous (Function.uncurry
        fun y x : ℝ => eChar (-(m : ℝ) * y) * (eChar (-(n : ℝ) * x) * W x y)) :=
      (continuous_eChar.comp (continuous_const.mul continuous_fst)).mul
        ((continuous_eChar.comp (continuous_const.mul continuous_snd)).mul
          (hW.continuous_W.comp continuous_swap))
    exact (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono (by rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self)
        (by rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self))
  have hm_est : ‖fourierCoeff2D W (n, m)‖ ≤
      if m = 0 then B else B / (m.natAbs : ℝ) ^ (3 : ℕ) := by
    rw [hswap]
    refine (norm_integral_le_of_norm_le_const (C := if m = 0 then B else B / (m.natAbs : ℝ) ^ 3)
      fun x _ => ?_).trans_eq (by simp)
    rw [norm_mul, norm_eChar, one_mul]
    exact norm_fourier_coeff_le_of_contDiff3 hB (fun y => hW.periodic_y x y) (hW.contDiff_y x)
      (fun k hk y => hW.bound_y k hk x y) m
  dsimp only; split_ifs with hmax0
  · simpa [Int.natAbs_eq_zero.mp (by omega : n.natAbs = 0)] using hn_est
  · rcases le_total n.natAbs m.natAbs with hnm | hmn
    · have hm_ne : m ≠ 0 := fun h0 => hmax0 (by simp [h0] at hnm ⊢; omega)
      rw [max_eq_right (Nat.cast_le.mpr hnm)]; simpa [hm_ne] using hm_est
    · have hn_ne : n ≠ 0 := fun h0 => hmax0 (by simp [h0] at hmn ⊢; omega)
      rw [max_eq_left (Nat.cast_le.mpr hmn)]; simpa [hn_ne] using hn_est

private lemma card_layer_le (k : ℕ) (hk : 1 ≤ k) :
    (((Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k).filter
      (fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs = k)).card : ℝ) ≤ 12 * (k : ℝ) := by
  set S : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(k : ℤ)) k ×ˢ ({-(k : ℤ), (k : ℤ)} : Finset ℤ)) ∪
    (({-(k : ℤ), (k : ℤ)} : Finset ℤ) ×ˢ Finset.Icc (-(k : ℤ)) k)
  have hsub : (Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k).filter
      (fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs = k) ⊆ S := fun p hp => by
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    simp only [S, Finset.mem_union, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton]
    rcases le_total p.1.natAbs p.2.natAbs with h | h
    · have h2 : p.2.natAbs = k := by have := hp.2; rwa [max_eq_right h] at this
      exact Or.inl ⟨hp.1.1, by rcases Int.natAbs_eq p.2 with hp' | hn' <;> omega⟩
    · have h1 : p.1.natAbs = k := by have := hp.2; rwa [max_eq_left h] at this
      exact Or.inr ⟨by rcases Int.natAbs_eq p.1 with hp' | hn' <;> omega, hp.1.2⟩
  have hcard_Icc : (Finset.Icc (-(k : ℤ)) k).card = 2 * k + 1 := by rw [Int.card_Icc]; omega
  have hp2 : ({-(k : ℤ), (k : ℤ)} : Finset ℤ).card ≤ 2 := Finset.card_le_two
  have hle : ((Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k).filter
      (fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs = k)).card ≤ 12 * k := by
    have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_product, Finset.card_product, hcard_Icc] at hu
    have := Nat.mul_le_mul_left (2 * k + 1) hp2
    have := Nat.mul_le_mul_right (2 * k + 1) hp2
    omega
  exact_mod_cast hle

private lemma sum_inv_sq_tail_le (L N : ℕ) (hL : 1 ≤ L) :
    ∑ k ∈ Finset.Icc (L + 1) N, (1 : ℝ) / (k : ℝ) ^ (2 : ℕ) ≤ 1 / (L : ℝ) := by
  suffices h : ∑ k ∈ Finset.Icc (L + 1) N, (1 : ℝ) / (k : ℝ) ^ (2 : ℕ) ≤
      1 / (L : ℝ) - 1 / ((max L N : ℕ) : ℝ) by
    linarith [show (0 : ℝ) ≤ 1 / ((max L N : ℕ) : ℝ) by positivity]
  induction N with
  | zero => simp
  | succ N ih =>
    by_cases hLN : L + 1 ≤ N + 1
    · rw [Finset.sum_Icc_succ_top hLN, max_eq_right (by omega : L ≤ N + 1)]
      rw [max_eq_right (by omega : L ≤ N)] at ih
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ^ (2 : ℕ) ≤
          1 / (N : ℝ) - 1 / ((N + 1 : ℕ) : ℝ) := by
        rw [show 1 / (N : ℝ) - 1 / ((N + 1 : ℕ) : ℝ) = 1 / ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) by
          push_cast; field_simp [hN_pos.ne']; ring]
        exact one_div_le_one_div_of_le (mul_pos hN_pos hN1_pos) (by push_cast; nlinarith)
      linarith
    · rw [Finset.Icc_eq_empty hLN, Finset.sum_empty, max_eq_left (by omega : N + 1 ≤ L), sub_self]

/-- Uniform `L¹` bound and tail decay for the 2D Fourier coefficients of `SmoothPeriodic2D W B`. -/
lemma summable_fourierCoeff2D {W : ℝ → ℝ → ℂ} {B : ℝ} (hW : SmoothPeriodic2D W B) :
    Summable (fun nm : ℤ × ℤ => ‖fourierCoeff2D W nm‖) ∧
    (∀ s : Finset (ℤ × ℤ), ∑ nm ∈ s, ‖fourierCoeff2D W nm‖ ≤ 25 * B) ∧
    (∀ L : ℕ, 1 ≤ L →
      ∀ s : Finset (ℤ × ℤ),
        (∀ nm ∈ s, nm ∉ Finset.Icc (-(L : ℤ)) L ×ˢ Finset.Icc (-(L : ℤ)) L) →
        ∑ nm ∈ s, ‖fourierCoeff2D W nm‖ ≤ 12 * B / (L : ℝ)) := by
  have hB : 0 ≤ B := hW.nonneg_B
  have hlayer (k : ℕ) (hk : 1 ≤ k) :
      ∑ nm ∈ (Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k).filter
        (fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs = k), ‖fourierCoeff2D W nm‖ ≤
      12 * B / (k : ℝ) ^ (2 : ℕ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    calc _ ≤ ∑ _nm ∈ (Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k).filter
              (fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs = k), (B / (k : ℝ) ^ (3 : ℕ)) :=
            Finset.sum_le_sum fun nm hnm => by
              have hmax := (Finset.mem_filter.mp hnm).2
              have hbd := norm_fourierCoeff2D_le hW nm
              rwa [hmax, if_neg (by omega), ← Nat.cast_max, hmax] at hbd
      _ ≤ (12 * (k : ℝ)) * (B / (k : ℝ) ^ (3 : ℕ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; gcongr; exact card_layer_le k hk
      _ = 12 * B / (k : ℝ) ^ (2 : ℕ) := by field_simp [hk_pos.ne']
  have htail_box (L N : ℕ) (hL : 1 ≤ L) :
      ∑ nm ∈ (Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N) \
        (Finset.Icc (-(L : ℤ)) L ×ˢ Finset.Icc (-(L : ℤ)) L), ‖fourierCoeff2D W nm‖ ≤
      12 * B / (L : ℝ) := by
    have hmaps : ∀ nm ∈ (Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N) \
        (Finset.Icc (-(L : ℤ)) L ×ˢ Finset.Icc (-(L : ℤ)) L),
        max nm.1.natAbs nm.2.natAbs ∈ Finset.Icc (L + 1) N := fun nm hnm => by
      rw [Finset.mem_sdiff, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc,
        Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hnm
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine (Finset.sum_le_sum (g := fun k : ℕ => 12 * B / (k : ℝ) ^ (2 : ℕ)) fun k hk => ?_).trans
      ?_
    · refine (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
        fun _ _ _ => norm_nonneg _).trans (hlayer k (by have := (Finset.mem_Icc.mp hk).1; omega))
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, hp.2⟩
    · rw [show ∑ k ∈ Finset.Icc (L + 1) N, 12 * B / (k : ℝ) ^ (2 : ℕ) =
          12 * B * ∑ k ∈ Finset.Icc (L + 1) N, (1 : ℝ) / (k : ℝ) ^ (2 : ℕ) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
      exact (mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le L N hL) (by positivity)).trans_eq
        (by ring)
  have hfull_box (N : ℕ) :
      ∑ nm ∈ Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N,
        ‖fourierCoeff2D W nm‖ ≤ 25 * B := by
    set N' := max N 1
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Icc (-(N' : ℤ)) N' ×ˢ
        Finset.Icc (-(N' : ℤ)) N') (fun p hp => ?_) fun _ _ _ => norm_nonneg _).trans ?_
    · rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp ⊢
      have : N ≤ N' := le_max_left _ _; omega
    have hsub1 : Finset.Icc (-(1 : ℤ)) 1 ×ˢ Finset.Icc (-(1 : ℤ)) 1 ⊆
        Finset.Icc (-(N' : ℤ)) N' ×ˢ Finset.Icc (-(N' : ℤ)) N' := fun p hp => by
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp ⊢
      have : 1 ≤ N' := le_max_right _ _; omega
    rw [← Finset.sum_sdiff hsub1]
    have hbox1 : ∑ nm ∈ Finset.Icc (-(1 : ℤ)) 1 ×ˢ Finset.Icc (-(1 : ℤ)) 1,
        ‖fourierCoeff2D W nm‖ ≤ 9 * B := by
      refine (Finset.sum_le_sum (g := fun _ => B) fun nm _ => ?_).trans ?_
      · have hbd := norm_fourierCoeff2D_le hW nm
        split_ifs at hbd with h0
        · exact hbd
        · exact hbd.trans (div_le_self hB (one_le_pow₀ (by exact_mod_cast (by omega))))
      · rw [Finset.sum_const, nsmul_eq_mul,
          show (Finset.Icc (-(1 : ℤ)) 1 ×ˢ Finset.Icc (-(1 : ℤ)) 1).card = 9 by decide]
        norm_num
    linarith [show ∑ nm ∈ (Finset.Icc (-(N' : ℤ)) N' ×ˢ Finset.Icc (-(N' : ℤ)) N') \
      (Finset.Icc (-(1 : ℤ)) 1 ×ˢ Finset.Icc (-(1 : ℤ)) 1), ‖fourierCoeff2D W nm‖ ≤ 12 * B by
        simpa using htail_box 1 N' le_rfl]
  have hall_fin (s : Finset (ℤ × ℤ)) : ∑ nm ∈ s, ‖fourierCoeff2D W nm‖ ≤ 25 * B := by
    set N := s.sup fun p => max p.1.natAbs p.2.natAbs
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
      fun _ _ _ => norm_nonneg _).trans (hfull_box N)
    have := Finset.le_sup (f := fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs) hp
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]; omega
  refine ⟨summable_of_sum_le (fun _ => norm_nonneg _) hall_fin, hall_fin, fun L hL s hs => ?_⟩
  set N := s.sup fun p => max p.1.natAbs p.2.natAbs
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => Finset.mem_sdiff.mpr ⟨?_, hs p hp⟩)
    fun _ _ _ => norm_nonneg _).trans (htail_box L N hL)
  have := Finset.le_sup (f := fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs) hp
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]; omega

/-- Pointwise 2D Fourier inversion and uniform truncation error for `SmoothPeriodic2D W B`. -/
theorem norm_sub_fourierTrunc2D_le {W : ℝ → ℝ → ℂ} {B : ℝ} (hW : SmoothPeriodic2D W B)
    {L : ℕ} (hL : 1 ≤ L) (x y : ℝ) :
    ‖W x y - ∑ nm ∈ Finset.Icc (-(L : ℤ)) L ×ˢ Finset.Icc (-(L : ℤ)) L,
        fourierCoeff2D W nm * eChar ((nm.1 : ℝ) * x + (nm.2 : ℝ) * y)‖ ≤
      12 * B / (L : ℝ) := by
  obtain ⟨hsumm_norm, _, htail_fin⟩ := summable_fourierCoeff2D hW
  have hsumm_term : Summable (fun nm : ℤ × ℤ =>
      fourierCoeff2D W nm * eChar ((nm.1 : ℝ) * x + (nm.2 : ℝ) * y)) :=
    Summable.of_norm (by simpa only [norm_mul, norm_eChar, mul_one] using hsumm_norm)
  have hhasSum : HasSum (fun nm : ℤ × ℤ =>
      fourierCoeff2D W nm * eChar ((nm.1 : ℝ) * x + (nm.2 : ℝ) * y)) (W x y) := by
    let a : ℤ → ℝ → ℂ := fun n v => ∫ u in (0 : ℝ)..1, eChar (-(n : ℝ) * u) * W u v
    have hW₀ : SmoothPeriodic2D (fun u _ => W u y) B :=
      ⟨hW.nonneg_B, hW.continuous_W.comp (continuous_fst.prodMk continuous_const),
        fun u _ => hW.periodic_x u y, fun _ _ => rfl, fun _ => hW.contDiff_x y,
        fun _ => contDiff_const, fun k hk u _ => hW.bound_x k hk u y, fun k _ u _ => by
          rcases eq_or_ne k 0 with rfl | hk0
          · simpa using hW.bound_x 0 (by norm_num) u y
          · simp [iteratedDeriv_const, hk0, hW.nonneg_B]⟩
    have hsumm_a : Summable (fun n : ℤ => a n y) := by
      refine Summable.of_norm (((summable_fourierCoeff2D hW₀).1.comp_injective
        (i := fun n : ℤ => (n, (0 : ℤ))) fun _ _ h => (Prod.mk.inj h).1).congr fun n => ?_)
      simp [fourierCoeff2D, a]
    have hinv_x : HasSum (fun n : ℤ => a n y * eChar ((n : ℝ) * x)) (W x y) :=
      hasSum_fourier_of_periodic_continuous
        (hW.continuous_W.comp (continuous_id.prodMk continuous_const))
        (fun u => hW.periodic_x u y) hsumm_a x
    have hinv_y (n : ℤ) :
        HasSum (fun m : ℤ => fourierCoeff2D W (n, m) * eChar ((m : ℝ) * y)) (a n y) := by
      have hcont_a : Continuous (fun v : ℝ => a n v) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          ((continuous_eChar.comp (continuous_const.mul continuous_snd)).mul
            (hW.continuous_W.comp continuous_swap)) 0 1
      exact hasSum_fourier_of_periodic_continuous hcont_a
        (fun v => intervalIntegral.integral_congr fun u _ => by rw [hW.periodic_y])
        (Summable.of_norm
          (hsumm_norm.comp_injective (i := fun m : ℤ => (n, m)) fun _ _ h => (Prod.mk.inj h).2)) y
    have htsum_eq : ∑' nm : ℤ × ℤ, fourierCoeff2D W nm * eChar ((nm.1 : ℝ) * x + (nm.2 : ℝ) * y) =
        W x y := by
      rw [Summable.tsum_prod' hsumm_term fun n =>
        hsumm_term.comp_injective (i := fun m : ℤ => (n, m)) fun _ _ h => (Prod.mk.inj h).2]
      simp_rw [show ∀ n : ℤ,
          (∑' m : ℤ, fourierCoeff2D W (n, m) * eChar ((n : ℝ) * x + (m : ℝ) * y)) =
            a n y * eChar ((n : ℝ) * x) from fun n => by
        rw [← ((hinv_y n).mul_right (eChar ((n : ℝ) * x))).tsum_eq]
        congr 1; ext m; rw [eChar_add]; ring]
      exact hinv_x.tsum_eq
    rw [← htsum_eq]
    exact hsumm_term.hasSum
  set S_L : Finset (ℤ × ℤ) := Finset.Icc (-(L : ℤ)) L ×ˢ Finset.Icc (-(L : ℤ)) L
  let tailFun : ℤ × ℤ → ℂ := fun nm =>
    if nm ∈ S_L then 0 else fourierCoeff2D W nm * eChar ((nm.1 : ℝ) * x + (nm.2 : ℝ) * y)
  have hdiff_hasSum : HasSum tailFun
      (W x y - ∑ nm ∈ S_L, fourierCoeff2D W nm * eChar ((nm.1 : ℝ) * x + (nm.2 : ℝ) * y)) := by
    have hfin : HasSum (fun nm : ℤ × ℤ =>
        if nm ∈ S_L then fourierCoeff2D W nm * eChar ((nm.1 : ℝ) * x + (nm.2 : ℝ) * y) else 0)
        (∑ nm ∈ S_L, fourierCoeff2D W nm * eChar ((nm.1 : ℝ) * x + (nm.2 : ℝ) * y)) :=
      (hasSum_sum (s := S_L) fun a _ =>
        hasSum_ite_eq a (fourierCoeff2D W a * eChar ((a.1 : ℝ) * x + (a.2 : ℝ) * y))).congr_fun
        fun nm => by simp [Finset.sum_ite_eq]
    refine (hhasSum.sub hfin).congr_fun fun nm => ?_
    simp only [tailFun]; split_ifs <;> simp
  have htail_norm_le (s : Finset (ℤ × ℤ)) : ∑ nm ∈ s, ‖tailFun nm‖ ≤ 12 * B / (L : ℝ) := by
    rw [show ∑ nm ∈ s, ‖tailFun nm‖ =
        ∑ nm ∈ s.filter (· ∉ S_L), ‖fourierCoeff2D W nm‖ by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun nm _ => ?_
      simp only [tailFun]; split_ifs <;> simp [norm_eChar] ]
    exact htail_fin L hL _ fun _ hnm => (Finset.mem_filter.mp hnm).2
  have hsumm_tail_norm : Summable (fun nm : ℤ × ℤ => ‖tailFun nm‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) htail_norm_le
  rw [← hdiff_hasSum.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsumm_tail_norm).trans
    (hsumm_tail_norm.tsum_le_of_sum_le htail_norm_le)

/-- **Proposition 1.12(ii)** (Smooth `ℤ²`-periodic equidistribution over primes). -/
theorem proposition1_12_ii (h1 : Proposition1_12_i) : Proposition1_12_ii := by
  intro ε A K hε hA hK
  set ε' : ℝ := min ε (1 / 4)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_le4 : ε' ≤ 1 / 4 := min_le_right _ _
  obtain ⟨C₁, hC₁_pos, hprop1⟩ := h1 (ε' / 2) A K (by positivity) hA hK
  obtain ⟨P₁, hP₁3, hP₁⟩ := exists_log_pow_le_exp_rpow (C := 1) (p := 2 * A)
    (q := (3 : ℝ) / 2 - ε' / 2) (c := 1 / 2) (by linarith) (by norm_num)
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
  have hW_bound (x y : ℝ) : ‖W x y‖ ≤ B := by simpa using hW.bound_x 0 (by norm_num) x y
  set primes := (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Nat.Prime
  have hprimes_card : (primes.card : ℝ) ≤ 3 * P := by
    refine (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans ?_
    by_cases hne : ⌈a⌉₊ ≤ ⌊b⌋₊
    · rw [Nat.card_Icc, show ⌊b⌋₊ + 1 - ⌈a⌉₊ = (⌊b⌋₊ - ⌈a⌉₊) + 1 by omega,
        Nat.cast_add, Nat.cast_sub hne, Nat.cast_one]
      linarith [Nat.floor_le (by linarith : 0 ≤ b), Nat.le_ceil a]
    · rw [Finset.Icc_eq_empty hne, Finset.card_empty, Nat.cast_zero]; positivity
  by_cases hP_small : P < P₀
  · have hsum_bd : ‖∑ p ∈ primes, W (N / (p : ℝ)) (M / (p : ℝ) ^ j)‖ ≤ 3 * B * P :=
      (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun _ _ => hW_bound _ _).trans <| by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right hprimes_card hB).trans_eq (by ring)
    have hint_bd : ‖∫ t in a..b, W (N / t) (M / t ^ j) / (Real.log t : ℂ)‖ ≤
        (1 / Real.log 2) * B * P := by
      refine (norm_integral_le_of_norm_le_const (C := B / Real.log 2) fun t ht => ?_).trans ?_
      · rw [Set.uIoc_of_le hab] at ht
        have hlt : Real.log 2 ≤ Real.log t := Real.log_le_log two_pos (by linarith [ht.1])
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hlog2_pos.le.trans hlt)]
        exact div_le_div₀ hB (hW_bound _ _) hlog2_pos hlt
      · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
        exact (mul_le_mul_of_nonneg_left (by linarith : b - a ≤ P) (by positivity)).trans_eq
          (by ring)
    have hlog_le : (Real.log P) ^ A ≤ (Real.log P₀) ^ A :=
      Real.rpow_le_rpow hlogP_pos.le (Real.log_le_log hP_pos hP_small.le) hA.le
    calc ‖(∑ p ∈ primes, W (N / (p : ℝ)) (M / (p : ℝ) ^ j)) -
            ∫ t in a..b, W (N / t) (M / t ^ j) / (Real.log t : ℂ)‖
        ≤ (3 + 1 / Real.log 2) * B * P :=
          ((norm_sub_le _ _).trans (add_le_add hsum_bd hint_bd)).trans_eq (by ring)
      _ ≤ (3 + 1 / Real.log 2) * B * P * ((Real.log P₀) ^ A / (Real.log P) ^ A) :=
          le_mul_of_one_le_right (by positivity)
            ((one_le_div (Real.rpow_pos_of_pos hlogP_pos A)).mpr hlog_le)
      _ = C_small * B * P / (Real.log P) ^ A := by simp only [C_small]; ring
      _ ≤ C * B * P / (Real.log P) ^ A := by
          have := le_max_right (25 * C₁ + 150) C_small; gcongr
  push Not at hP_small
  have hP_ge1 : P₁ ≤ P := (le_max_left _ _).trans hP_small
  have hlogP_geU : U₀ ≤ Real.log P := by
    simpa using Real.log_le_log (Real.exp_pos U₀) ((le_max_right _ _).trans hP_small)
  have hlogP_ge3 : 3 ≤ Real.log P := (le_max_right _ _).trans hlogP_geU
  set L : ℕ := ⌊(Real.log P) ^ (2 * A)⌋₊
  have hlog2A_ge1 : 1 ≤ (Real.log P) ^ (2 * A) := Real.one_le_rpow (by linarith) (by positivity)
  have hL1 : 1 ≤ L := Nat.le_floor (by norm_cast)
  have hL_le : (L : ℝ) ≤ (Real.log P) ^ (2 * A) := Nat.floor_le (by positivity)
  have hL_ge : (Real.log P) ^ (2 * A) / 2 ≤ (L : ℝ) := by
    linarith [Nat.lt_floor_add_one ((Real.log P) ^ (2 * A)),
      show (1 : ℝ) ≤ (L : ℝ) by exact_mod_cast hL1]
  set S_L : Finset (ℤ × ℤ) := Finset.Icc (-(L : ℤ)) L ×ˢ Finset.Icc (-(L : ℤ)) L
  let W_L : ℝ → ℝ → ℂ := fun x y =>
    ∑ nm ∈ S_L, fourierCoeff2D W nm * eChar ((nm.1 : ℝ) * x + (nm.2 : ℝ) * y)
  have htrunc (x y : ℝ) : ‖W x y - W_L x y‖ ≤ 24 * B / (Real.log P) ^ (2 * A) :=
    (norm_sub_fourierTrunc2D_le hW hL1 x y).trans <|
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hL_ge).trans_eq (by ring)
  have hcont_inv_log : ContinuousOn (fun t : ℝ => ((Real.log t : ℂ))⁻¹) (Set.Icc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1])).inv₀ fun t ht =>
        Complex.ofReal_ne_zero.mpr (Real.log_pos (by linarith [ht.1])).ne'
  have hint_W :
      IntervalIntegrable (fun t => W (N / t) (M / t ^ j) / (Real.log t : ℂ)) volume a b := by
    have hph : ContinuousOn (fun t : ℝ => (N / t, M / t ^ j)) (Set.Icc a b) :=
      (continuousOn_const.div (continuousOn_id' _) fun t ht => by linarith [ht.1]).prodMk
        (continuousOn_const.div ((continuousOn_id' _).pow j) fun t ht =>
          pow_ne_zero j (by linarith [ht.1]))
    exact (((hW.continuous_W.comp_continuousOn hph).mul hcont_inv_log).congr
      fun _ _ => (div_eq_mul_inv _ _).symm).intervalIntegrable_of_Icc hab
  have hcont_term (nm : ℤ × ℤ) :
      ContinuousOn (fun t => eChar (((nm.1 : ℝ) * N) / t + ((nm.2 : ℝ) * M) / t ^ j) /
        (Real.log t : ℂ)) (Set.Icc a b) :=
    (((continuous_eChar.comp_continuousOn <|
        (continuousOn_const.div (continuousOn_id' _) fun t ht => by linarith [ht.1]).add
          (continuousOn_const.div ((continuousOn_id' _).pow j) fun t ht =>
            pow_ne_zero j (by linarith [ht.1]))).mul hcont_inv_log).congr
      fun _ _ => (div_eq_mul_inv _ _).symm)
  have heq_WL : (fun t => W_L (N / t) (M / t ^ j) / (Real.log t : ℂ)) =
      fun t => ∑ nm ∈ S_L, fourierCoeff2D W nm *
        (eChar (((nm.1 : ℝ) * N) / t + ((nm.2 : ℝ) * M) / t ^ j) / (Real.log t : ℂ)) := by
    ext t; simp only [W_L, Finset.sum_div]
    refine Finset.sum_congr rfl fun nm _ => ?_; rw [mul_div_assoc]; congr 3; ring
  have hint_WL :
      IntervalIntegrable (fun t => W_L (N / t) (M / t ^ j) / (Real.log t : ℂ)) volume a b := by
    rw [heq_WL]
    exact (continuousOn_finsetSum S_L fun nm _ =>
      continuousOn_const.mul (hcont_term nm)).intervalIntegrable_of_Icc hab
  set S_W : ℂ := ∑ p ∈ primes, W (N / (p : ℝ)) (M / (p : ℝ) ^ j)
  set S_WL : ℂ := ∑ p ∈ primes, W_L (N / (p : ℝ)) (M / (p : ℝ) ^ j)
  set I_W : ℂ := ∫ t in a..b, W (N / t) (M / t ^ j) / (Real.log t : ℂ)
  set I_WL : ℂ := ∫ t in a..b, W_L (N / t) (M / t ^ j) / (Real.log t : ℂ)
  have hlog2A_ge_A : (Real.log P) ^ A ≤ (Real.log P) ^ (2 * A) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have herr_sum : ‖S_W - S_WL‖ ≤ 72 * B * P / (Real.log P) ^ A := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun _ _ => htrunc _ _).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul hprimes_card (div_le_div_of_nonneg_left (by positivity)
      (Real.rpow_pos_of_pos hlogP_pos A) hlog2A_ge_A) (by positivity) (by positivity)).trans_eq
      (by ring)
  have herr_int : ‖I_W - I_WL‖ ≤ 24 * B * P / (Real.log P) ^ A := by
    rw [← intervalIntegral.integral_sub hint_W hint_WL]
    refine (norm_integral_le_of_norm_le_const (C := 24 * B / (Real.log P) ^ (2 * A))
      fun t ht => ?_).trans ?_
    · rw [Set.uIoc_of_le hab] at ht
      have hlt : 1 ≤ Real.log t := by linarith [Real.log_le_log hP_pos (hPa.trans ht.1.le)]
      rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact (div_le_self (norm_nonneg _) hlt).trans (htrunc _ _)
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      exact (mul_le_mul (div_le_div_of_nonneg_left (by positivity)
        (Real.rpow_pos_of_pos hlogP_pos A) hlog2A_ge_A) (by linarith : b - a ≤ P)
        (sub_nonneg.mpr hab) (by positivity)).trans_eq (by ring)
  have hfreq_bound (n : ℤ) (X : ℝ) (hn : |(n : ℝ)| ≤ (Real.log P) ^ (2 * A))
      (hX : |X| ≤ K * Real.exp ((Real.log P) ^ ((3 : ℝ) / 2 - ε))) :
      |(n : ℝ) * X| ≤ K * Real.exp ((Real.log P) ^ ((3 : ℝ) / 2 - ε' / 2)) := by
    have hexp_le : Real.exp ((Real.log P) ^ ((3 : ℝ) / 2 - ε)) ≤
        Real.exp ((Real.log P) ^ ((3 : ℝ) / 2 - ε')) :=
      Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have h2_le : (2 : ℝ) ≤ (Real.log P) ^ (ε' / 2) := by
      refine (le_of_eq ?_).trans
        (Real.rpow_le_rpow (by positivity) ((le_max_left _ _).trans hlogP_geU) (by positivity))
      rw [← Real.rpow_mul (by norm_num), show (2 / ε') * (ε' / 2) = 1 by field_simp [hε'_pos.ne'],
        Real.rpow_one]
    have hratio : 2 * (Real.log P) ^ ((3 : ℝ) / 2 - ε') ≤
        (Real.log P) ^ ((3 : ℝ) / 2 - ε' / 2) := by
      calc 2 * (Real.log P) ^ ((3 : ℝ) / 2 - ε')
          ≤ (Real.log P) ^ (ε' / 2) * (Real.log P) ^ ((3 : ℝ) / 2 - ε') := by gcongr
        _ = (Real.log P) ^ ((3 : ℝ) / 2 - ε' / 2) := by
            rw [← Real.rpow_add hlogP_pos]; congr 1; ring
    have hlog2A_exp : (Real.log P) ^ (2 * A) ≤
        Real.exp ((1 / 2) * (Real.log P) ^ ((3 : ℝ) / 2 - ε' / 2)) := by simpa using hP₁ P hP_ge1
    rw [abs_mul]
    calc |(n : ℝ)| * |X|
        ≤ Real.exp ((1 / 2) * (Real.log P) ^ ((3 : ℝ) / 2 - ε' / 2)) *
            (K * Real.exp ((Real.log P) ^ ((3 : ℝ) / 2 - ε'))) :=
          mul_le_mul (hn.trans hlog2A_exp) (hX.trans (mul_le_mul_of_nonneg_left hexp_le hK.le))
            (abs_nonneg _) (by positivity)
      _ = K * Real.exp ((Real.log P) ^ ((3 : ℝ) / 2 - ε') +
            (1 / 2) * (Real.log P) ^ ((3 : ℝ) / 2 - ε' / 2)) := by rw [Real.exp_add]; ring
      _ ≤ K * Real.exp ((Real.log P) ^ ((3 : ℝ) / 2 - ε' / 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hK.le
  have hmain_WL : ‖S_WL - I_WL‖ ≤ 25 * C₁ * B * P / (Real.log P) ^ A := by
    have hsum_swap : S_WL = ∑ nm ∈ S_L, fourierCoeff2D W nm *
        ∑ p ∈ primes, eChar (((nm.1 : ℝ) * N) / (p : ℝ) + ((nm.2 : ℝ) * M) / (p : ℝ) ^ j) := by
      simp only [S_WL, W_L]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun nm _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by congr 2; ring
    have hint_swap : I_WL = ∑ nm ∈ S_L, fourierCoeff2D W nm *
        ∫ t in a..b,
          eChar (((nm.1 : ℝ) * N) / t + ((nm.2 : ℝ) * M) / t ^ j) / (Real.log t : ℂ) := by
      dsimp only [I_WL]
      rw [heq_WL, intervalIntegral.integral_finsetSum fun nm _ =>
        ((hcont_term nm).intervalIntegrable_of_Icc hab).const_mul _]
      exact Finset.sum_congr rfl fun _ _ => intervalIntegral.integral_const_mul _ _
    rw [hsum_swap, hint_swap, ← Finset.sum_sub_distrib]
    have hL1_bd := (summable_fourierCoeff2D hW).2.1 S_L
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum
      (g := fun nm => ‖fourierCoeff2D W nm‖ * (C₁ * P / (Real.log P) ^ A)) fun nm hnm => ?_)).trans
      ?_
    · rw [← mul_sub, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hnm
      have hbd_int {z : ℤ} (hz : -(L : ℤ) ≤ z ∧ z ≤ L) : |(z : ℝ)| ≤ (Real.log P) ^ (2 * A) :=
        (abs_le.mpr ⟨by exact_mod_cast hz.1, by exact_mod_cast hz.2⟩).trans hL_le
      exact hprop1 P a b ((nm.1 : ℝ) * N) ((nm.2 : ℝ) * M) j hP2 hPa hab hb2P hj
        (hfreq_bound nm.1 N (hbd_int hnm.1) hN) (hfreq_bound nm.2 M (hbd_int hnm.2) hM)
    · rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right hL1_bd (by positivity)).trans_eq (by ring)
  rw [show S_W - I_W = (S_W - S_WL) + (S_WL - I_WL) - (I_W - I_WL) by ring]
  have htot : ‖(S_W - S_WL) + (S_WL - I_WL) - (I_W - I_WL)‖ ≤
      (25 * C₁ + 96) * B * P / (Real.log P) ^ A := by
    linarith [norm_sub_le ((S_W - S_WL) + (S_WL - I_WL)) (I_W - I_WL),
      norm_add_le (S_W - S_WL) (S_WL - I_WL), herr_sum, hmain_WL, herr_int,
      show 72 * B * P / (Real.log P) ^ A + 25 * C₁ * B * P / (Real.log P) ^ A +
        24 * B * P / (Real.log P) ^ A = (25 * C₁ + 96) * B * P / (Real.log P) ^ A by ring]
  have : 25 * C₁ + 96 ≤ C := by linarith [le_max_left (25 * C₁ + 150) C_small]
  exact htot.trans (by gcongr)

end SingmastersConjecture.Equidistribution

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

public import Mathlib
public import SingmastersConjecture.FourFive.Baker.Hecke.Defs

@[expose] public section

namespace SingmastersConjecture

theorem mellin_gamma_prod_integral (N : Type) [Field N] [NumberField N]
    (s : ℝ) (hs : 0 < s) (α : N) (hα : α ≠ 0) :
    heckeMellinIntegral N s α =
      ENNReal.ofReal
        (Real.pi ^ (-((Module.finrank ℚ N : ℝ) * s / 2)) *
          (2 : ℝ) ^ (-((NumberField.InfinitePlace.nrComplexPlaces N : ℝ) * s)) *
          Real.Gamma (s / 2) ^ (NumberField.InfinitePlace.nrRealPlaces N) *
          Real.Gamma s ^ (NumberField.InfinitePlace.nrComplexPlaces N) *
          |(Algebra.norm ℚ α : ℝ)| ^ (-s)) :=
by
  classical
  have h1d_int : ∀ {c β : ℝ}, 0 < c → 0 < β →
      MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-c * t) * t ^ (β - 1))
        (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
    intro c β hc hβ
    let g : ℝ → ℝ := fun x => Real.exp (-x) * x ^ (β - 1)
    have hg_int : MeasureTheory.IntegrableOn g (Set.Ioi (0 : ℝ)) MeasureTheory.volume :=
      Real.GammaIntegral_convergent hβ
    have hg_ind : MeasureTheory.Integrable ((Set.Ioi (0 : ℝ)).indicator g) MeasureTheory.volume :=
      (MeasureTheory.integrable_indicator_iff measurableSet_Ioi).mpr hg_int
    have hg_comp : MeasureTheory.Integrable
        (fun t : ℝ => (Set.Ioi (0 : ℝ)).indicator g (c * t)) MeasureTheory.volume :=
      hg_ind.comp_mul_left' hc.ne'
    have hind_eq : (fun t : ℝ => (Set.Ioi (0 : ℝ)).indicator g (c * t)) =
        (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ => g (c * t)) := by
      funext t
      by_cases ht : t ∈ Set.Ioi (0 : ℝ)
      · have hct : c * t ∈ Set.Ioi (0 : ℝ) := by
          rw [Set.mem_Ioi] at ht ⊢
          exact mul_pos hc ht
        rw [Set.indicator_of_mem hct, Set.indicator_of_mem ht]
      · have hct : c * t ∉ Set.Ioi (0 : ℝ) := by
          rw [Set.mem_Ioi, mul_pos_iff_of_pos_left hc]
          exact ht
        rw [Set.indicator_of_notMem hct, Set.indicator_of_notMem ht]
    rw [hind_eq] at hg_comp
    have hcomp_on : MeasureTheory.IntegrableOn (fun t : ℝ => g (c * t))
        (Set.Ioi (0 : ℝ)) MeasureTheory.volume :=
      (MeasureTheory.integrable_indicator_iff measurableSet_Ioi).mp hg_comp
    have hmul_on : MeasureTheory.IntegrableOn
        (fun t : ℝ => (c ^ (β - 1))⁻¹ * g (c * t))
        (Set.Ioi (0 : ℝ)) MeasureTheory.volume :=
      hcomp_on.const_mul (c ^ (β - 1))⁻¹
    have hc_rpow_ne : c ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos hc (β - 1)).ne'
    refine hmul_on.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht_pos : 0 < t := ht
    simp only [g, Real.mul_rpow hc.le ht_pos.le, neg_mul]
    calc (c ^ (β - 1))⁻¹ * (Real.exp (-(c * t)) * (c ^ (β - 1) * t ^ (β - 1)))
        = ((c ^ (β - 1))⁻¹ * c ^ (β - 1)) * (Real.exp (-(c * t)) * t ^ (β - 1)) := by ring
      _ = Real.exp (-(c * t)) * t ^ (β - 1) := by rw [inv_mul_cancel₀ hc_rpow_ne, one_mul]
  have h1d_val : ∀ {c β : ℝ}, 0 < c → 0 < β →
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t) * t ^ (β - 1) =
        c ^ (-β) * Real.Gamma β := by
    intro c β hc hβ
    let g : ℝ → ℝ := fun x => Real.exp (-x) * x ^ (β - 1)
    have hscale : ∫ t in Set.Ioi (0 : ℝ), g (c * t) = c⁻¹ * Real.Gamma β := by
      rw [MeasureTheory.integral_comp_mul_left_Ioi g (0 : ℝ) hc, mul_zero, smul_eq_mul]
      simp only [g, ← Real.Gamma_eq_integral hβ]
    have hlhs : ∫ t in Set.Ioi (0 : ℝ), g (c * t) =
        c ^ (β - 1) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t) * t ^ (β - 1) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht_pos : 0 < t := ht
      simp only [g, Real.mul_rpow hc.le ht_pos.le, neg_mul]
      ring
    rw [hlhs] at hscale
    have hc_rpow_ne : c ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos hc (β - 1)).ne'
    have hmul := congrArg (fun x => (c ^ (β - 1))⁻¹ * x) hscale
    rw [← mul_assoc, inv_mul_cancel₀ hc_rpow_ne, one_mul, ← mul_assoc] at hmul
    rw [hmul]
    congr 1
    rw [← Real.rpow_neg hc.le (β - 1), ← Real.rpow_neg_one c, ← Real.rpow_add hc]
    congr 1
    ring
  let d : NumberField.InfinitePlace N → ℝ := fun w => (w.mult : ℝ)
  let c : NumberField.InfinitePlace N → ℝ := fun w => Real.pi * d w * (w α) ^ 2
  let β : NumberField.InfinitePlace N → ℝ := fun w => d w * s / 2
  let f : NumberField.InfinitePlace N → ℝ → ℝ :=
    fun w t => Real.exp (-c w * t) * t ^ (β w - 1)
  have hd_pos : ∀ w : NumberField.InfinitePlace N, 0 < d w := fun w =>
    Nat.cast_pos.mpr w.mult_pos
  have hc_pos : ∀ w : NumberField.InfinitePlace N, 0 < c w := fun w => by
    have hw_pos : 0 < w α := NumberField.InfinitePlace.pos_iff.mpr hα
    exact mul_pos (mul_pos Real.pi_pos (hd_pos w)) (sq_pos_of_pos hw_pos)
  have hβ_pos : ∀ w : NumberField.InfinitePlace N, 0 < β w := fun w =>
    div_pos (mul_pos (hd_pos w) hs) two_pos
  have hfactor : ∀ y : NumberField.InfinitePlace N → ℝ,
      Real.exp (-Real.pi * ∑ w : NumberField.InfinitePlace N,
          (w.mult : ℝ) * y w * (w α) ^ 2) *
        ∏ w : NumberField.InfinitePlace N, (y w) ^ ((w.mult : ℝ) * s / 2 - 1) =
      ∏ w : NumberField.InfinitePlace N, f w (y w) := by
    intro y
    have hexp : Real.exp (-Real.pi * ∑ w : NumberField.InfinitePlace N,
          (w.mult : ℝ) * y w * (w α) ^ 2) =
        ∏ w : NumberField.InfinitePlace N, Real.exp (-c w * y w) := by
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ => ?_
      congr 1
      dsimp only [c, d]
      ring
    rw [hexp, ← Finset.prod_mul_distrib]
  let S : Set (NumberField.InfinitePlace N → ℝ) :=
    Set.univ.pi (fun _ : NumberField.InfinitePlace N => Set.Ioi (0 : ℝ))
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  have hvol_eq :
      (MeasureTheory.volume : MeasureTheory.Measure (NumberField.InfinitePlace N → ℝ)).restrict S =
      MeasureTheory.Measure.pi (fun _ : NumberField.InfinitePlace N =>
        (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ioi (0 : ℝ))) := by
    change (MeasureTheory.Measure.pi (fun _ : NumberField.InfinitePlace N =>
        (MeasureTheory.volume : MeasureTheory.Measure ℝ))).restrict S = _
    exact MeasureTheory.Measure.restrict_pi_pi
      (fun _ : NumberField.InfinitePlace N => (MeasureTheory.volume : MeasureTheory.Measure ℝ))
      (fun _ : NumberField.InfinitePlace N => Set.Ioi (0 : ℝ))
  have hint_prod : MeasureTheory.Integrable
      (fun y : NumberField.InfinitePlace N → ℝ => ∏ w : NumberField.InfinitePlace N, f w (y w))
      ((MeasureTheory.volume :
        MeasureTheory.Measure (NumberField.InfinitePlace N → ℝ)).restrict S) := by
    rw [hvol_eq]
    exact MeasureTheory.Integrable.fintype_prod fun w => h1d_int (hc_pos w) (hβ_pos w)
  have hnn_prod :
      0 ≤ᵐ[(MeasureTheory.volume :
        MeasureTheory.Measure (NumberField.InfinitePlace N → ℝ)).restrict S]
      (fun y : NumberField.InfinitePlace N → ℝ =>
        ∏ w : NumberField.InfinitePlace N, f w (y w)) := by
    refine MeasureTheory.ae_restrict_of_forall_mem hS_meas fun y hy => ?_
    refine Finset.prod_nonneg fun w _ => ?_
    have hyw : 0 < y w := hy w (Set.mem_univ w)
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hyw.le _)
  have hmellin_eq : heckeMellinIntegral N s α =
      ENNReal.ofReal (∏ w : NumberField.InfinitePlace N, c w ^ (-β w) * Real.Gamma (β w)) := by
    unfold heckeMellinIntegral
    simp_rw [hfactor]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_prod hnn_prod]
    congr 1
    rw [hvol_eq, MeasureTheory.integral_fintype_prod_eq_prod]
    refine Finset.prod_congr rfl fun w _ => h1d_val (hc_pos w) (hβ_pos w)
  rw [hmellin_eq]
  congr 1
  have hplace : ∀ w : NumberField.InfinitePlace N,
      c w ^ (-β w) * Real.Gamma (β w) =
        Real.pi ^ (-β w) * d w ^ (-β w) * Real.Gamma (β w) *
          ((w α) ^ w.mult) ^ (-s) := by
    intro w
    have hcw : c w ^ (-β w) =
        Real.pi ^ (-β w) * d w ^ (-β w) * ((w α) ^ (2 : ℕ)) ^ (-β w) := by
      dsimp only [c]
      rw [Real.mul_rpow (mul_nonneg Real.pi_pos.le (hd_pos w).le) (sq_nonneg _),
        Real.mul_rpow Real.pi_pos.le (hd_pos w).le]
    have hwa : ((w α) ^ (2 : ℕ)) ^ (-β w) = ((w α) ^ w.mult) ^ (-s) := by
      rw [← Real.rpow_natCast (w α) 2, ← Real.rpow_mul (apply_nonneg w α),
        ← Real.rpow_natCast (w α) w.mult, ← Real.rpow_mul (apply_nonneg w α)]
      congr 1
      dsimp only [β, d]
      push_cast
      ring
    rw [hcw, hwa]
    ring
  simp_rw [hplace]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hprod_pi : ∏ w : NumberField.InfinitePlace N, Real.pi ^ (-β w) =
      Real.pi ^ (-((Module.finrank ℚ N : ℝ) * s / 2)) := by
    rw [← Real.rpow_sum_of_pos Real.pi_pos]
    congr 1
    dsimp only [β, d]
    rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul]
    have hsm : (∑ w : NumberField.InfinitePlace N, (w.mult : ℝ)) =
        (Module.finrank ℚ N : ℝ) := by
      exact_mod_cast NumberField.InfinitePlace.sum_mult_eq (K := N)
    rw [hsm]
  have hprod_d : ∏ w : NumberField.InfinitePlace N, d w ^ (-β w) =
      (2 : ℝ) ^ (-((NumberField.InfinitePlace.nrComplexPlaces N : ℝ) * s)) := by
    rw [NumberField.InfinitePlace.prod_eq_prod_mul_prod]
    have hreal : (∏ w : {w : NumberField.InfinitePlace N // w.IsReal}, d w.1 ^ (-β w.1)) = 1 := by
      refine Finset.prod_eq_one fun w _ => ?_
      have hm : w.1.mult = 1 := NumberField.InfinitePlace.mult_isReal w
      simp only [d, hm, Nat.cast_one, Real.one_rpow]
    have hcplx : (∏ w : {w : NumberField.InfinitePlace N // w.IsComplex}, d w.1 ^ (-β w.1)) =
        (2 : ℝ) ^ (-((NumberField.InfinitePlace.nrComplexPlaces N : ℝ) * s)) := by
      have hterm : ∀ w : {w : NumberField.InfinitePlace N // w.IsComplex},
          d w.1 ^ (-β w.1) = (2 : ℝ) ^ (-s) := by
        intro w
        have hm : w.1.mult = 2 := NumberField.InfinitePlace.mult_isComplex w
        simp only [d, β, hm, Nat.cast_ofNat]
        congr 1
        ring
      simp_rw [hterm]
      rw [Finset.prod_const, Finset.card_univ]
      change ((2 : ℝ) ^ (-s)) ^ (NumberField.InfinitePlace.nrComplexPlaces N) = _
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-s)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    rw [hreal, hcplx, one_mul]
  have hprod_gamma : ∏ w : NumberField.InfinitePlace N, Real.Gamma (β w) =
      Real.Gamma (s / 2) ^ (NumberField.InfinitePlace.nrRealPlaces N) *
        Real.Gamma s ^ (NumberField.InfinitePlace.nrComplexPlaces N) := by
    rw [NumberField.InfinitePlace.prod_eq_prod_mul_prod]
    congr 1
    · have hterm : ∀ w : {w : NumberField.InfinitePlace N // w.IsReal},
          Real.Gamma (β w.1) = Real.Gamma (s / 2) := by
        intro w
        have hm : w.1.mult = 1 := NumberField.InfinitePlace.mult_isReal w
        simp only [β, d, hm, Nat.cast_one, one_mul]
      simp_rw [hterm]
      rw [Finset.prod_const, Finset.card_univ]
    · have hterm : ∀ w : {w : NumberField.InfinitePlace N // w.IsComplex},
          Real.Gamma (β w.1) = Real.Gamma s := by
        intro w
        have hm : w.1.mult = 2 := NumberField.InfinitePlace.mult_isComplex w
        simp only [β, d, hm, Nat.cast_ofNat]
        congr 1
        ring
      simp_rw [hterm]
      rw [Finset.prod_const, Finset.card_univ]
  have hprod_norm : ∏ w : NumberField.InfinitePlace N, ((w α) ^ w.mult) ^ (-s) =
      |(Algebra.norm ℚ α : ℝ)| ^ (-s) := by
    rw [Real.finsetProd_rpow Finset.univ (fun w : NumberField.InfinitePlace N => (w α) ^ w.mult)
        (fun w _ => pow_nonneg (apply_nonneg w α) w.mult),
      NumberField.InfinitePlace.prod_eq_abs_norm α, Rat.cast_abs]
  rw [hprod_pi, hprod_d, hprod_gamma, hprod_norm]
  ring

end SingmastersConjecture

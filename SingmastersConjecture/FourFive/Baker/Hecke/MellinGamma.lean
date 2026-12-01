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
section
open MeasureTheory Real Finset
open ENNReal (ofReal)
open NumberField (InfinitePlace)
open NumberField.InfinitePlace (mult_isReal mult_isComplex prod_eq_prod_mul_prod nrRealPlaces
 nrComplexPlaces sum_mult_eq prod_eq_abs_norm)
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
 let f1 (c β t : ℝ) := exp (-c * t) * t ^ (β - 1); let g (β x : ℝ) := f1 1 β x
 have hint {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) : IntegrableOn (f1 c β) (Set.Ioi 0) volume := by
  refine (integrable_indicator_iff measurableSet_Ioi).mp <| (((integrable_indicator_iff
    measurableSet_Ioi).mpr (GammaIntegral_convergent hβ)).comp_mul_left' hc.ne').const_mul
    (c ^ (β - 1))⁻¹ |>.congr (ae_of_all _ fun t => ?_)
  by_cases ht : 0 < t
  · dsimp only [f1]; rw [Set.indicator_of_mem (Set.mem_Ioi.2 (mul_pos hc ht)),
     Set.indicator_of_mem (Set.mem_Ioi.2 ht), mul_rpow hc.le ht.le, neg_mul]
    field_simp [(rpow_pos_of_pos hc _).ne']
  · simp [Set.indicator, ht, mul_pos_iff_of_pos_left hc]
 have hval {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
   ∫ t in Set.Ioi (0 : ℝ), f1 c β t = c ^ (-β) * Gamma β := by
  rw [← inv_mul_cancel_left₀ (rpow_pos_of_pos hc (β - 1)).ne' (∫ t in Set.Ioi 0, f1 c β t),
   ← integral_const_mul, ← setIntegral_congr_fun measurableSet_Ioi fun _ ht => show g β (c * _) =
    c ^ (β - 1) * f1 c β _ from (by dsimp [g, f1]; rw [mul_rpow hc.le ht.le]; ring),
   integral_comp_mul_left_Ioi (g β) 0 hc, mul_zero, smul_eq_mul, show ∫ x in Set.Ioi 0, g β x =
    Gamma β by simp [g, f1, neg_mul, Gamma_eq_integral hβ], ← mul_assoc, ← rpow_neg hc.le,
   ← rpow_neg_one c, ← rpow_add hc]; congr 2; ring
 let IP := InfinitePlace N; let d (w : IP) : ℝ := w.mult; let β (w) := d w * s / 2
 let c (w) := π * d w * (w α) ^ 2; let f (w) := f1 (c w) (β w)
 have hc (w) : 0 < c w := mul_pos (mul_pos pi_pos (Nat.cast_pos.2 w.mult_pos))
  (sq_pos_of_pos (InfinitePlace.pos_iff.2 hα))
 have hβ (w) : 0 < β w := div_pos (mul_pos (Nat.cast_pos.2 w.mult_pos) hs) two_pos
 rw [show heckeMellinIntegral N s α = ofReal (∏ w, c w ^ (-β w) * Gamma (β w)) by
   unfold heckeMellinIntegral; simp_rw [show ∀ y : InfinitePlace N → ℝ, exp (-π * ∑ w,
     (w.mult : ℝ) * y w * (w α) ^ 2) * ∏ w, (y w) ^ ((w.mult : ℝ) * s / 2 - 1) = ∏ w, f w (y w) by
     intro y; rw [mul_sum, exp_sum, ← prod_mul_distrib]
     exact prod_congr rfl fun _ _ => congrArg (· * _) (congrArg exp (by dsimp [c, d]; ring))]
   rw [← ofReal_integral_eq_lintegral_ofReal (by
     rw [volume_pi, Measure.restrict_pi_pi]
     exact Integrable.fintype_prod fun w => hint (hc w) (hβ w)) (ae_restrict_of_forall_mem
     (.univ_pi fun _ => measurableSet_Ioi) fun y hy => prod_nonneg fun w _ => mul_nonneg
     (exp_pos _).le (rpow_nonneg (hy w trivial).le _)), volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (f := f)]
   exact congrArg ofReal (prod_congr rfl fun w _ => hval (hc w) (hβ w))]; congr 1
 simp_rw [show ∀ w : IP, c w ^ (-β w) * Gamma (β w) = π ^ (-β w) * d w ^ (-β w) * Gamma (β w) *
    ((w α) ^ w.mult) ^ (-s) by
   intro w; dsimp [c]; rw [mul_rpow (mul_nonneg pi_pos.le (Nat.cast_nonneg _)) (sq_nonneg _),
    mul_rpow pi_pos.le (Nat.cast_nonneg _), show ((w α) ^ (2 : ℕ)) ^ (-β w) = ((w α) ^ w.mult) ^
     (-s) by
      rw [← rpow_natCast _ 2, ← rpow_mul (apply_nonneg w α), ← rpow_natCast _ w.mult, ← rpow_mul
       (apply_nonneg w α)]; exact congrArg ((w α) ^ ·) (by dsimp [β, d]; ring)]; ring,
  prod_mul_distrib]
 rw [show ∏ w, π ^ (-β w) = π ^ (-((Module.finrank ℚ N : ℝ) * s / 2)) by
   rw [← rpow_sum_of_pos pi_pos]; simp [β, d, sum_neg_distrib, ← sum_div, ← sum_mul, (by
    exact_mod_cast sum_mult_eq (K := N) : (∑ w : IP, (w.mult : ℝ)) = Module.finrank ℚ N)],
  show ∏ w, d w ^ (-β w) = (2 : ℝ) ^ (-((nrComplexPlaces N : ℝ) * s)) by
   rw [prod_eq_prod_mul_prod, prod_eq_one fun w _ => by simp [d, mult_isReal w], one_mul,
    prod_congr rfl fun w _ => (by
      simp [d, β, mult_isComplex w] : d w.1 ^ (-β w.1) = (2 : ℝ) ^ (-s)), prod_const, card_univ,
    ← rpow_natCast, ← rpow_mul (by norm_num)]; congr 1; dsimp [nrComplexPlaces]; ring,
  show ∏ w, Gamma (β w) = Gamma (s / 2) ^ nrRealPlaces N * Gamma s ^ nrComplexPlaces N by
   rw [prod_eq_prod_mul_prod]; simp [β, d, mult_isReal, mult_isComplex],
  show ∏ w : IP, ((w α) ^ w.mult) ^ (-s) = |(Algebra.norm ℚ α : ℝ)| ^ (-s) by
   rw [finsetProd_rpow univ (fun w : IP => (w α) ^ w.mult) (fun w _ => pow_nonneg
    (apply_nonneg w α) _), prod_eq_abs_norm α, Rat.cast_abs]]; ring
end
end SingmastersConjecture

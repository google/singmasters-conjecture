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
import SingmastersConjecture.FourFive.Baker.Hecke.Defs

@[expose] public section

namespace SingmastersConjecture
section
open MeasureTheory Real Finset
open ENNReal (ofReal ofReal_add ofReal_mul ofReal_ne_top ofReal_pos ofReal_le_ofReal)
local notation "O" => ofReal
theorem gaussian_lattice_sum_lower_bound (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.det ≠ 0) :
    ENNReal.ofReal (|B.det|⁻¹) ≤
      ∑' k : Fin n → ℤ,
        ENNReal.ofReal (Real.exp (-Real.pi * ∑ i : Fin n, (∑ j : Fin n, B i j * (k j : ℝ)) ^ 2)) :=
by
 let Q := heckeCube n; let Bv := B.mulVec; let coeZ (k : Fin n → ℤ) (j) : ℝ := k j
 let h (y : Fin n → ℝ) := exp (-(2 * π) * ∑ i, (y i) ^ 2)
 have hh_cont : Continuous h := by dsimp [h]; fun_prop
 have hgp {a : ℝ} (ha : 0 < a) (w : Fin n → ℝ) :
   ∫⁻ y : Fin n → ℝ, O (∏ i, exp (-a * (y i + w i) ^ 2)) = O (√(π / a) ^ n) := by
  rw [← ofReal_integral_eq_lintegral_ofReal ((volume_pi (α := fun _ : Fin n => ℝ)).symm ▸
     Integrable.fintype_prod fun i => (integrable_exp_neg_mul_sq ha).comp_add_right _)
    (ae_of_all volume fun _ => prod_nonneg fun _ _ => (exp_pos _).le), volume_pi,
   integral_fintype_prod_eq_prod (f := fun i t => exp (-a * (t + w i) ^ 2)), prod_congr rfl fun
   i _ => (integral_add_right_eq_self (fun t : ℝ => exp (-a * t ^ 2)) (w i)).trans
    (integral_gaussian a), prod_const, card_fin]
 have hh_conv (v : Fin n → ℝ) : ∫⁻ y : Fin n → ℝ, O (h y * h (y + v)) =
   O ((1 / 2 : ℝ) ^ n * exp (-π * ∑ i, (v i) ^ 2)) := by
  simp_rw [show ∀ y, h y * h (y + v) = exp (-π * ∑ i, (v i) ^ 2) * ∏ i, exp (-(4 * π) * (y i + v i
     / 2) ^ 2) by
    intro y; simp only [h, ← exp_sum, ← exp_add, mul_sum, ← sum_add_distrib]
    exact congrArg exp (sum_congr rfl fun _ _ => by simp; ring), ofReal_mul (exp_pos _).le]
  rw [lintegral_const_mul' _ _ ofReal_ne_top, hgp (by positivity : 0 < 4 * π) _, show √(π / (4 *
    π)) = 1 / 2 by rw [show π / (4 * π) = (1 / 2 : ℝ) ^ 2 by field_simp; norm_num, sqrt_sq
    (by norm_num)], ← ofReal_mul (exp_pos _).le, mul_comm]
 have hLc : Continuous (Matrix.toLin' B) := (Matrix.toLin' B).continuous_of_finiteDimensional
 have hB_cont : Continuous Bv := (funext fun x => (Matrix.toLin'_apply B x).symm : Bv = _) ▸ hLc
 have hB_chg (φ : (Fin n → ℝ) → ENNReal) (hφ : Measurable φ) :
   (∫⁻ x, φ (Bv x)) = O |B.det|⁻¹ * ∫⁻ y, φ y := by
  simp_rw [Bv, ← Matrix.toLin'_apply B]; rw [← lintegral_map hφ hLc.measurable,
   map_matrix_volume_pi_eq_smul_volume_pi hB, lintegral_smul_measure, smul_eq_mul, abs_inv]
 let F (u : Fin n → ℝ) := ∑' k : Fin n → ℤ, O (h (Bv (u + coeZ k)))
 let r := |B.det|⁻¹ * √(1 / 2) ^ n; let c := O r; have hr : 0 ≤ r := (by positivity)
 have hφ₁ : Measurable (fun y => O (h y)) := hh_cont.measurable.ennreal_ofReal
 have hF₁ : ∫⁻ u in Q, F u = c := by
  dsimp only [F]; rw [lintegral_tsum (f := fun k u => O (h (Bv (u + coeZ k)))) fun k =>
    (hφ₁.comp (hB_cont.comp (continuous_id.add continuous_const)).measurable).aemeasurable,
   ← lintegral_heckeCube_tiling n fun x => O (h (Bv x)), hB_chg _ hφ₁, show ∫⁻ y : Fin n → ℝ,
    O (h y) = O (√(1 / 2) ^ n) by
     simp_rw [show ∀ y, h y = ∏ i, exp (-(2 * π) * (y i + (0 : Fin n → ℝ) i) ^ 2) by
      intro y; simp only [h, mul_sum, exp_sum, Pi.zero_apply, add_zero]]
     rw [hgp (by positivity : 0 < 2 * π) 0, show π / (2 * π) = 1 / 2 by field_simp],
   ← ofReal_mul (by positivity)]
 have hφ₂ (v) : Measurable (fun y => O (h y * h (y + v))) :=
  (hh_cont.mul (hh_cont.comp (continuous_id.add continuous_const))).measurable.ennreal_ofReal
 have hF₂ : ∫⁻ u in Q, F u * F u = O (|B.det|⁻¹ * (1 / 2 : ℝ) ^ n) *
   ∑' d : Fin n → ℤ, O (exp (-π * ∑ i, (∑ j, B i j * (d j : ℝ)) ^ 2)) := by
  let P2 (d k : Fin n → ℤ) (u) := O (h (Bv (u + coeZ k)) * h (Bv (u + coeZ k) + Bv (coeZ d)))
  have htm (d k) : Measurable (P2 d k) :=
   (hφ₂ _).comp (hB_cont.comp (continuous_id.add continuous_const)).measurable
  simp_rw [fun u => show F u * F u = ∑' d : Fin n → ℤ, ∑' k : Fin n → ℤ, P2 d k u by
    simp only [F, ← ENNReal.tsum_mul_right]; simp_rw [fun k : Fin n → ℤ => show O (h (Bv (u +
      coeZ k))) * (∑' m, O (h (Bv (u + coeZ m)))) = ∑' d : Fin n → ℤ, P2 d k u by
     rw [← ENNReal.tsum_mul_left, ← Equiv.tsum_eq (Equiv.addLeft k)]; exact tsum_congr fun d => by
      rw [show (Equiv.addLeft k) d = k + d from rfl, show coeZ (k + d) = coeZ k + coeZ d from
       funext fun j => Int.cast_add _ _, ← add_assoc, ← ofReal_mul (exp_pos _).le,
       show Bv (u + coeZ k + coeZ d) = _ from Matrix.mulVec_add _ _ _]]
    exact ENNReal.tsum_comm, lintegral_tsum fun d => (Measurable.tsum (htm d)).aemeasurable,
   fun d => show (∫⁻ u in Q, ∑' k : Fin n → ℤ, P2 d k u) = O (|B.det|⁻¹ * (1 / 2 : ℝ) ^ n) *
     O (exp (-π * ∑ i, (∑ j, B i j * (d j : ℝ)) ^ 2)) by
    rw [lintegral_tsum fun k => (htm d k).aemeasurable]; dsimp only [P2, coeZ]
    rw [← lintegral_heckeCube_tiling n (fun x => O (h (Bv x) * h (Bv x + Bv (coeZ d)))),
     hB_chg _ (hφ₂ _), hh_conv _, ofReal_mul (by positivity), ← mul_assoc, ← ofReal_mul
      (by positivity)]; simp only [Bv, Matrix.mulVec, dotProduct, coeZ], ENNReal.tsum_mul_left]
 have hint := setLIntegral_mono' (μ := volume) (heckeCube_measurableSet n) fun u _ => show
   (c + c) * F u ≤ F u * F u + c * c by
  by_cases ha : F u = ⊤; · simp [ha]
  · set x := (F u).toReal; have hx : 0 ≤ x := ENNReal.toReal_nonneg; rw [← ENNReal.ofReal_toReal
     ha, show c = O r from rfl, ← ofReal_add hr hr, ← ofReal_mul (by positivity), ← ofReal_mul hx,
     ← ofReal_mul hr, ← ofReal_add (by positivity) (by positivity)]
    exact ofReal_le_ofReal (by nlinarith [sq_nonneg (x - r)])
 rw [lintegral_const_mul' _ _ (by simp [c, ← ofReal_add hr hr]), hF₁, add_mul,
  lintegral_add_right _ measurable_const, setLIntegral_const, volume_heckeCube n, mul_one] at hint
 have hcs := (ENNReal.add_le_add_iff_right (by simp [c, ← ofReal_mul hr])).1 hint
 rw [show c * c = O (|B.det|⁻¹ * (1 / 2 : ℝ) ^ n) * O |B.det|⁻¹ by
   rw [show c * c = O (r * r) from (ofReal_mul hr).symm, ← ofReal_mul (by positivity)]; congr 1
   dsimp only [r]; rw [show |B.det|⁻¹ * √(1 / 2) ^ n * (|B.det|⁻¹ * √(1 / 2) ^ n) = |B.det|⁻¹ *
    (√(1 / 2) * √(1 / 2)) ^ n * |B.det|⁻¹ by rw [mul_pow]; ring, mul_self_sqrt (by norm_num)],
  hF₂] at hcs; exact (ENNReal.mul_le_mul_iff_right (ofReal_pos.2 (by
   have := abs_pos.2 hB; positivity)).ne' ofReal_ne_top).1 hcs
end
end SingmastersConjecture

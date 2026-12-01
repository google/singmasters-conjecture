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
public import SingmastersConjecture.FourFive.Baker.Hecke.GaussianLattice
public import SingmastersConjecture.FourFive.Baker.Hecke.IdealLattice
public import SingmastersConjecture.FourFive.Baker.Hecke.MellinGamma
public import SingmastersConjecture.FourFive.Baker.Hecke.UnitOrbitUnfolding
public import SingmastersConjecture.FourFive.Baker.Hecke.DedekindZeta
@[expose] public section
namespace SingmastersConjecture
section
open MeasureTheory Real Finset
open ENNReal (ofReal ofReal_mul ofReal_add ofReal_one ofReal_natCast ofReal_le_ofReal_iff)
local notation "O" => ofReal
open NumberField (InfinitePlace discr)
open Ideal (absNorm absNorm_span_singleton absNorm_eq_zero_iff zero_eq_bot span_singleton_zero)
open NumberField.Units (regulator_pos torsionOrder_pos)
theorem hecke_regulator_upper_bound (N : Type) [Field N] [NumberField N]
    (hdeg : 2 ≤ Module.finrank ℚ N)
    (hplaces : 2 ≤ NumberField.InfinitePlace.nrRealPlaces N +
      NumberField.InfinitePlace.nrComplexPlaces N)
    (s : ℝ) (hs1 : 1 < s) (hs2 : s ≤ 2) :
    ((2 : ℝ) ^ (NumberField.InfinitePlace.nrRealPlaces N) *
      (NumberField.classNumber N : ℝ) * NumberField.Units.regulator N) /
      ((NumberField.Units.torsionOrder N : ℝ) * s * (s - 1)) ≤
    ((Real.sqrt |(NumberField.discr N : ℝ)|) /
      ((2 : ℝ) ^ (NumberField.InfinitePlace.nrComplexPlaces N) *
        Real.pi ^ ((Module.finrank ℚ N : ℝ) / 2))) ^ s *
      Real.Gamma (s / 2) ^ (NumberField.InfinitePlace.nrRealPlaces N) *
      Real.Gamma s ^ (NumberField.InfinitePlace.nrComplexPlaces N) *
      (s / (s - 1)) ^ (Module.finrank ℚ N) :=
by
 classical
 have _ := hs2; set D := Module.finrank ℚ N; set r₁ := InfinitePlace.nrRealPlaces N
 set r₂ := InfinitePlace.nrComplexPlaces N; set R := NumberField.Units.regulator N
 set wN := NumberField.Units.torsionOrder N; set hN := NumberField.classNumber N
 let R_N := NumberField.RingOfIntegers N; let NZI := nonZeroDivisors (Ideal R_N)
 let Q := heckeCube (NumberField.Units.rank N); let η := heckeUnitParam N; let IP :=
  InfinitePlace N; have hD : (0 : ℝ) < D := Nat.cast_pos.2 Module.finrank_pos
 have hs : 0 < s := (by linarith); have hs1p : 0 < s - 1 := (by linarith)
 have hwN : (0 : ℝ) < wN := Nat.cast_pos.2 (torsionOrder_pos N); have hsq : 0 < √|(discr N :
  ℝ)| := sqrt_pos.2 <| abs_pos.2 <| Int.cast_ne_zero.2 (NumberField.discr_ne_zero N)
 set A_N : ℝ := √|(discr N : ℝ)| / ((2 : ℝ) ^ r₂ * π ^ ((D : ℝ) / 2)); set G_N : ℝ :=
  Gamma (s / 2) ^ r₁ * Gamma s ^ r₂; let K_N : ℝ := π ^ (-((D : ℝ) * s / 2)) * (2 : ℝ) ^
  (-((r₂ : ℝ) * s)) * G_N; have hAN_rpow : A_N ^ s * G_N = (√|(discr N : ℝ)|) ^ s * K_N := by
  dsimp [A_N, K_N]; rw [div_rpow hsq.le (by positivity), mul_rpow (by positivity)
   (by positivity), ← rpow_natCast (2 : ℝ) r₂, ← rpow_mul (by norm_num), ← rpow_mul pi_pos.le,
   rpow_neg pi_pos.le, rpow_neg (by norm_num), div_eq_mul_inv, mul_inv, div_mul_eq_mul_div]; ring
 let fN (I : Ideal R_N) := (absNorm I : ℝ) ^ (-s); let LHS := ((2 : ℝ) ^ r₁ * R) / ((wN : ℝ) *
  s * (s - 1)); have hper_class (C : ClassGroup R_N) : O LHS ≤ O (A_N ^ s * G_N) *
   ∑' I : {I : NZI // ClassGroup.mk0 I = C}, O (fN I.1) := by
  rcases ClassGroup.mk0_surjective C⁻¹ with ⟨a, ha_mk⟩; let Ia : Ideal R_N := a
  let Na : ℝ := absNorm Ia; have ha0 : Ia ≠ ⊥ := by simpa using nonZeroDivisors.ne_zero a.2
  have hNa : 0 < Na := Nat.cast_pos.2 <| Nat.pos_of_ne_zero (by rwa [ne_eq, absNorm_eq_zero_iff])
  let ℐa := {I : NZI // ClassGroup.mk0 I = (ClassGroup.mk0 a)⁻¹}; have hex (I : ℐa) : ∃ x : R_N,
    Ia * (I.1 : Ideal R_N) = Ideal.span {x} := ((ClassGroup.mk0_eq_one_iff (a * I.1).2).1 (by
     rw [map_mul, I.2, mul_inv_cancel])).principal.imp fun _ hx => (by simpa using hx)
  let α I := Classical.choose (hex I); let αN (I : ℐa) : N := α I
  have hα I : Ia * (I.1 : Ideal R_N) = Ideal.span {α I} := Classical.choose_spec (hex I)
  have hα_ne I : αN I ≠ 0 := fun h0 => nonZeroDivisors.ne_zero (a * I.1).2 <| by
   simpa [show α I = 0 from Subtype.ext h0] using hα I
  have hα_norm I : |(Algebra.norm ℚ (αN I) : ℝ)| = Na * (absNorm (I.1 : Ideal R_N) : ℝ) := by
   rw [show |(Algebra.norm ℚ (αN I) : ℝ)| = (((Algebra.norm ℤ (α I)).natAbs : ℕ) : ℝ) by
     simpa [Rat.cast_intCast, Nat.cast_natAbs, Int.cast_abs] using congrArg (fun q : ℚ =>
      |(q : ℝ)|) (Algebra.norm_localization ℤ (nonZeroDivisors ℤ) (Rₘ := ℚ) (Sₘ := N) (α I)),
    ← absNorm_span_singleton (α I), ← hα I, map_mul, Nat.cast_mul]
  have hlhs_eq : O (wN : ℝ) * ∑' I : ℐa, heckeMellinIntegral N s (αN I) = O ((wN : ℝ) * K_N *
    Na ^ (-s)) * ∑' I : ℐa, O (fN I.1) := by
   simp_rw [fun I : ℐa => show heckeMellinIntegral N s (αN I) = O (K_N * Na ^ (-s)) * O (fN I.1) by
     rw [mellin_gamma_prod_integral N s hs _ (hα_ne I), hα_norm I, mul_rpow hNa.le
      (Nat.cast_nonneg _), ← ofReal_mul (by positivity)]
     exact congrArg O (by dsimp [D, r₁, r₂, G_N, K_N, Na, fN]; ring)]
   rw [ENNReal.tsum_mul_left, ← mul_assoc, ← ofReal_mul hwN.le, ← mul_assoc]
  set Ma : ℝ := Na * √|(discr N : ℝ)|; set t₀ : ℝ := -(2 / (D : ℝ)) * log Ma
  have hMa : 0 < Ma := mul_pos hNa hsq; have hexp_t0 : exp (-((D : ℝ) / 2) * t₀) = Ma := by
   rw [show -((D : ℝ) / 2) * t₀ = log Ma by dsimp [t₀]; field_simp [hD.ne'], exp_log hMa]
  let Sa := {x : R_N // x ∈ Ia ∧ x ≠ 0}; let E0 (t : ℝ) := exp (-((D : ℝ) / 2) * (t - t₀))
  let E (t) (z') (x : R_N) := O (exp (-π * ∑ w : IP, (w.mult : ℝ) * η t z' w * (w (x : N)) ^ 2))
  have hinner_lb (t) (ht : t ≤ t₀) (z') : O (E0 t - 1) ≤ ∑' β : Sa, E t z' β.1 := by
   rcases ideal_lattice_weighted_basis N Ia ha0 (η t z') (fun _ => exp_pos _) with ⟨B, ψ, hdetB,
    hquadB⟩; have hdet_eq : |B.det| = exp ((D : ℝ) / 2 * (t - t₀)) := by
    rw [hdetB, show ∏ w : IP, (η t z' w) ^ ((w.mult : ℝ) / 2) = exp ((D : ℝ) * t / 2) by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using heckeUnitParam_prod_rpow N
       (1 / 2) t z']; change Ma * exp ((D : ℝ) * t / 2) = _; rw [← hexp_t0, ← exp_add]
    exact congrArg exp (by ring)
   have hgauss := gaussian_lattice_sum_lower_bound D B fun h0 => (exp_pos _).ne (by
     rwa [h0, abs_zero] at hdet_eq); rw [show |B.det|⁻¹ = E0 t from (by
     rw [hdet_eq, ← exp_neg]; exact congrArg exp (by ring))] at hgauss
   simp_rw [show ∀ k : Fin D → ℤ, ∑ i : Fin D, (∑ j : Fin D, B i j * (k j : ℝ)) ^ 2 =
     ∑ w : IP, (w.mult : ℝ) * η t z' w * (w ((ψ k : R_N) : N)) ^ 2 from hquadB] at hgauss
   rw [Equiv.tsum_eq ψ (fun β : Ia => E t z' β.1)] at hgauss
   have hsplit0 : (∑' β : Ia, E t z' β.1) = 1 + ∑' β : Sa, E t z' β.1 := by
    let z0 : Ia := ⟨0, Ia.zero_mem⟩; let e₀ : Sa ≃ {β : Ia // β ≠ z0} := ⟨fun x => ⟨⟨x.1, x.2.1⟩,
      fun h => x.2.2 (congrArg Subtype.val h)⟩, fun β => ⟨β.1.1, β.1.2, fun h => β.2 (Subtype.ext
      h)⟩, fun _ => rfl, fun _ => rfl⟩; rw [ENNReal.tsum_eq_add_tsum_ite z0, show E t z' z0.1 = 1
      by simp [E, z0]]; congr 1; symm; rw [← Equiv.tsum_eq e₀.symm fun x => E t z' x.1, tsum_congr
      fun c => show E t z' (e₀.symm c).1 = if c.1 = z0 then 0 else E t z' c.1.1 by simp [e₀, c.2]]
    exact (tsum_subtype_eq_of_support_subset (f := fun β : Ia => if β = z0 then 0 else E t z' β.1)
     (s := {β : Ia | β ≠ z0}) fun _ hβ h0 => hβ (by simp [h0])).trans (tsum_congr fun β => by
     by_cases hβ : β = z0 <;> simp [hβ])
   rw [hsplit0, show O (E0 t) = O (E0 t - 1) + 1 from ofReal_one ▸ (congrArg O (by ring)).trans
     (ofReal_add (sub_nonneg.2 <| one_le_exp (by nlinarith)) zero_le_one), add_comm 1] at hgauss
   exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 hgauss
  let φ (t : ℝ) := (E0 t - 1) * exp ((D : ℝ) * s * t / 2); have hlint_lb : ∫⁻ t in Set.Iic t₀,
    O (φ t) ≤ ∫⁻ t : ℝ, (∫⁻ z' in Q, ∑' β : Sa, E t z' β.1) * O (exp ((D : ℝ) * s * t / 2)) := by
   refine (setLIntegral_mono' measurableSet_Iic fun t ht => ?_).trans (setLIntegral_le_lintegral _
    _); rw [ofReal_mul (sub_nonneg.2 (one_le_exp (by nlinarith [show t ≤ t₀ from ht])))]
   exact mul_le_mul_left ((show O (E0 t - 1) = ∫⁻ _ in Q, O (E0 t - 1) by rw [setLIntegral_const,
     volume_heckeCube, mul_one]).trans_le (setLIntegral_mono' (heckeCube_measurableSet _)
     fun z' _ => hinner_lb t ht z')) _
  set c₁ : ℝ := (D : ℝ) * (s - 1) / 2; set c₂ : ℝ := (D : ℝ) * s / 2; have hc₁ : 0 < c₁ := (by
   dsimp [c₁]; positivity); have hc₂ : 0 < c₂ := (by dsimp [c₂]; positivity)
  have hint_eq (t : ℝ) : φ t = exp ((D : ℝ) / 2 * t₀) * exp (c₁ * t) - exp (c₂ * t) := by
   dsimp [φ, E0]; rw [sub_mul, one_mul, ← exp_add, ← exp_add]; exact congrArg₂ (· - ·) (congrArg
    exp (by dsimp [c₁]; ring)) (congrArg exp (by dsimp [c₂]; ring))
  have hint_val : ∫ t in Set.Iic t₀, φ t = Ma ^ (-s) * (2 / ((D : ℝ) * s * (s - 1))) := by
   simp_rw [hint_eq]; rw [integral_sub ((integrableOn_exp_mul_Iic hc₁ t₀).const_mul _)
     (integrableOn_exp_mul_Iic hc₂ t₀), integral_const_mul, integral_exp_mul_Iic hc₁ t₀,
    integral_exp_mul_Iic hc₂ t₀, mul_div_assoc', ← exp_add, show (D : ℝ) / 2 * t₀ + c₁ * t₀ = c₂ *
     t₀ by dsimp [c₁, c₂]; ring, div_eq_mul_inv, div_eq_mul_inv, ← mul_sub, show exp (c₂ * t₀) =
     Ma ^ (-s) by rw [rpow_def_of_pos hMa]; congr 1; dsimp [c₂, t₀]; field_simp [hD.ne']]
   congr 1; dsimp [c₁, c₂]; field_simp [hD.ne', hs.ne', hs1p.ne']; ring
  have hcomb : O (((D : ℝ) * (2 : ℝ) ^ r₁ * R) / 2) * O (Ma ^ (-s) * (2 / ((D : ℝ) * s *
    (s - 1)))) ≤ O ((wN : ℝ) * K_N * Na ^ (-s)) * ∑' I : ℐa, O (fN I.1) := by
   rw [← hlhs_eq, ideal_class_unit_orbit_unfolding N hplaces s hs a α hα, ← hint_val,
    ofReal_integral_eq_lintegral_ofReal ((((integrableOn_exp_mul_Iic hc₁ t₀).const_mul _).sub
      (integrableOn_exp_mul_Iic hc₂ t₀)).congr <| ae_of_all _ fun t => (hint_eq t).symm)
     (ae_restrict_of_forall_mem measurableSet_Iic fun t ht => mul_nonneg (sub_nonneg.2 (one_le_exp
      (by nlinarith [show t ≤ t₀ from ht]))) (exp_pos _).le)]; exact mul_le_mul_right hlint_lb _
  have hsc : 0 < Ma ^ s / (wN : ℝ) := div_pos (rpow_pos_of_pos hMa s) hwN
  have hscaled := mul_le_mul_right hcomb (O (Ma ^ s / (wN : ℝ))); rw [← ofReal_mul (by
    have := regulator_pos N; positivity), ← ofReal_mul hsc.le, show Ma ^ s / (wN : ℝ) * (((D : ℝ) *
    (2 : ℝ) ^ r₁ * R) / 2 * (Ma ^ (-s) * (2 / ((D : ℝ) * s * (s - 1))))) = LHS by
    rw [rpow_neg hMa.le]; dsimp [LHS]; field_simp [hD.ne', hwN.ne', hs.ne', hs1p.ne',
     (rpow_pos_of_pos hMa s).ne'], ← mul_assoc, ← ofReal_mul hsc.le, show (Ma ^ s / (wN : ℝ)) *
    ((wN : ℝ) * K_N * Na ^ (-s)) = A_N ^ s * G_N by
    rw [mul_rpow hNa.le hsq.le, hAN_rpow, rpow_neg hNa.le]; field_simp [hwN.ne',
     (rpow_pos_of_pos hNa s).ne']] at hscaled
  exact hscaled.trans_eq <| congrArg (O (A_N ^ s * G_N) * ·) <| Equiv.tsum_eq
   (Equiv.subtypeEquivRight (p := fun I : NZI => ClassGroup.mk0 I = (ClassGroup.mk0 a)⁻¹) fun I =>
    by rw [ha_mk, inv_inv]) fun I : {I : NZI // ClassGroup.mk0 I = C} => O (fN I.1)
 have hsum := sum_le_sum (s := (univ : Finset (ClassGroup R_N))) fun C _ => hper_class C
 rw [show ∑ _C : ClassGroup R_N, O LHS = O (((2 : ℝ) ^ r₁ * (hN : ℝ) * R) / ((wN : ℝ) * s *
    (s - 1))) from (by
    rw [sum_const, card_univ, nsmul_eq_mul, show Fintype.card (ClassGroup R_N) = hN from rfl,
     ← ofReal_natCast, ← ofReal_mul (Nat.cast_nonneg hN)]; exact congrArg O (by
     dsimp [LHS]; ring)), show (∑ C : ClassGroup R_N, O (A_N ^ s * G_N) * ∑' I : {I : NZI //
    ClassGroup.mk0 I = C}, O (fN I.1)) = O (A_N ^ s * G_N) * ∑' I : NZI, O (fN I.1) by
   rw [← mul_sum]; congr 1; rw [← tsum_fintype (L := SummationFilter.unconditional _)
     (fun C : ClassGroup R_N => ∑' I : {I : NZI // ClassGroup.mk0 I = C}, O (fN I.1)),
    ← ENNReal.tsum_sigma' (fun p : (C : ClassGroup R_N) × {I : NZI // ClassGroup.mk0 I = C} =>
     O (fN p.2.1))]
   exact Equiv.tsum_eq (Equiv.sigmaFiberEquiv (ClassGroup.mk0 (R := R_N)))
    fun I : NZI => O (fN I.1)] at hsum
 simpa only [D, r₁, r₂, R, wN, hN] using (ofReal_le_ofReal_iff (by positivity)).1 <| (hsum.trans <|
   mul_le_mul_right (dedekind_zeta_tsum_le N s hs1) _).trans_eq <| by
   rw [← ofReal_mul (mul_nonneg (rpow_nonneg (div_nonneg hsq.le (by positivity)) _) (mul_pos
    (pow_pos (Gamma_pos_of_pos (by linarith)) r₁) (pow_pos (Gamma_pos_of_pos hs) r₂)).le)]
   simp only [A_N, D, r₁, r₂, mul_assoc]
end
end SingmastersConjecture

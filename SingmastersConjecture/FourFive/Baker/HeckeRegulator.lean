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
  have _ := hs2
  set D : ℕ := Module.finrank ℚ N
  set r₁ : ℕ := NumberField.InfinitePlace.nrRealPlaces N
  set r₂ : ℕ := NumberField.InfinitePlace.nrComplexPlaces N
  set R : ℝ := NumberField.Units.regulator N
  set wN : ℕ := NumberField.Units.torsionOrder N
  set hN : ℕ := NumberField.classNumber N
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hs_pos : 0 < s := by linarith
  have hs1_pos : 0 < s - 1 := by linarith
  have hR_pos : 0 < R := NumberField.Units.regulator_pos N
  have hwN_pos : (0 : ℝ) < (wN : ℝ) := Nat.cast_pos.mpr (NumberField.Units.torsionOrder_pos N)
  have hdiscr_pos : (0 : ℝ) < |(NumberField.discr N : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero N))
  have hsqrt_pos : 0 < Real.sqrt |(NumberField.discr N : ℝ)| := Real.sqrt_pos.mpr hdiscr_pos
  have hG1_pos : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG2_pos : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs_pos
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  set A_N : ℝ := Real.sqrt |(NumberField.discr N : ℝ)| /
    ((2 : ℝ) ^ r₂ * Real.pi ^ ((D : ℝ) / 2))
  set G_N : ℝ := Real.Gamma (s / 2) ^ r₁ * Real.Gamma s ^ r₂
  have hAN_pos : 0 < A_N := by
    dsimp only [A_N]
    exact div_pos hsqrt_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hpi_pos _))
  have hGN_pos : 0 < G_N := by
    dsimp only [G_N]
    exact mul_pos (pow_pos hG1_pos r₁) (pow_pos hG2_pos r₂)
  have hAN_rpow : A_N ^ s =
      (Real.sqrt |(NumberField.discr N : ℝ)|) ^ s *
        (2 : ℝ) ^ (-((r₂ : ℝ) * s)) *
        Real.pi ^ (-((D : ℝ) * s / 2)) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ r₂ := by positivity
    have hpipow_pos : (0 : ℝ) < Real.pi ^ ((D : ℝ) / 2) := Real.rpow_pos_of_pos hpi_pos _
    dsimp only [A_N]
    rw [Real.div_rpow hsqrt_pos.le (mul_nonneg h2pos.le hpipow_pos.le),
      Real.mul_rpow h2pos.le hpipow_pos.le,
      ← Real.rpow_natCast (2 : ℝ) r₂,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul hpi_pos.le,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_neg hpi_pos.le]
    have hexp : (D : ℝ) / 2 * s = (D : ℝ) * s / 2 := by ring
    rw [hexp, div_eq_mul_inv, mul_inv]
    ring
  have hparam_pos : ∀ (t : ℝ) (z' : Fin (NumberField.Units.rank N) → ℝ)
      (w : NumberField.InfinitePlace N), 0 < heckeUnitParam N t z' w :=
    fun t z' w => Real.exp_pos _
  have hparam_prod : ∀ (t : ℝ) (z' : Fin (NumberField.Units.rank N) → ℝ),
      ∏ w : NumberField.InfinitePlace N,
        (heckeUnitParam N t z' w) ^ ((w.mult : ℝ) / 2) =
      Real.exp ((D : ℝ) * t / 2) := by
    intro t z'
    have hterm : ∀ w : NumberField.InfinitePlace N,
        (heckeUnitParam N t z' w) ^ ((w.mult : ℝ) / 2) =
        Real.exp ((w.mult : ℝ) * t / 2 +
          ∑ j : Fin (NumberField.Units.rank N),
            z' j * ((w.mult : ℝ) * Real.log (w ((NumberField.Units.fundSystem N j :
              NumberField.RingOfIntegers N) : N)))) := by
      intro w
      simp only [heckeUnitParam, ← Real.exp_mul]
      congr 1
      rw [add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        ring
    rw [Finset.prod_congr rfl fun w _ => hterm w, ← Real.exp_sum]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    have hsum_mult : ∑ w : NumberField.InfinitePlace N, (w.mult : ℝ) * t / 2 =
        (D : ℝ) * t / 2 := by
      rw [← Finset.sum_div, ← Finset.sum_mul]
      have hsm : (∑ w : NumberField.InfinitePlace N, (w.mult : ℝ)) = (D : ℝ) := by
        exact_mod_cast NumberField.InfinitePlace.sum_mult_eq (K := N)
      rw [hsm]
    have hsum_log : ∑ j : Fin (NumberField.Units.rank N),
        ∑ w : NumberField.InfinitePlace N,
          z' j * ((w.mult : ℝ) * Real.log (w ((NumberField.Units.fundSystem N j :
            NumberField.RingOfIntegers N) : N))) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.mul_sum]
      have hlog0 := NumberField.Units.sum_mult_mul_log (K := N) (NumberField.Units.fundSystem N j)
      simp only [← NumberField.RingOfIntegers.coe_eq_algebraMap] at hlog0
      rw [hlog0, mul_zero]
    rw [hsum_mult, hsum_log, add_zero]
  let Q : Set (Fin (NumberField.Units.rank N) → ℝ) :=
    Set.univ.pi (fun _ : Fin (NumberField.Units.rank N) => Set.Ico (0 : ℝ) 1)
  have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi (fun _ => measurableSet_Ico)
  have hvolQ : MeasureTheory.volume Q = 1 := by
    simp only [Q, MeasureTheory.volume_pi_pi, Real.volume_Ico, sub_zero, ENNReal.ofReal_one,
      Finset.prod_const_one]
  have hper_class : ∀ C : ClassGroup (NumberField.RingOfIntegers N),
      ENNReal.ofReal (((2 : ℝ) ^ r₁ * R) / ((wN : ℝ) * s * (s - 1))) ≤
      ENNReal.ofReal (A_N ^ s * G_N) *
        ∑' I : {I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers N)) //
            ClassGroup.mk0 I = C},
          ENNReal.ofReal
            (((Ideal.absNorm (I.1 : Ideal (NumberField.RingOfIntegers N)) : ℝ)) ^ (-s)) := by
    intro C
    rcases ClassGroup.mk0_surjective C⁻¹ with ⟨a, ha_mk⟩
    have ha_inv : (ClassGroup.mk0 a)⁻¹ = C := by rw [ha_mk, inv_inv]
    have ha_ne_bot : (a : Ideal (NumberField.RingOfIntegers N)) ≠ ⊥ := by
      simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero a.2
    have hNa_pos : (0 : ℝ) < (Ideal.absNorm (a : Ideal (NumberField.RingOfIntegers N)) : ℝ) := by
      have hne : Ideal.absNorm (a : Ideal (NumberField.RingOfIntegers N)) ≠ 0 := by
        rwa [ne_eq, Ideal.absNorm_eq_zero_iff]
      exact_mod_cast Nat.pos_of_ne_zero hne
    have hex_gen : ∀ I : {I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers N)) //
        ClassGroup.mk0 I = (ClassGroup.mk0 a)⁻¹},
        ∃ x : NumberField.RingOfIntegers N,
          (a : Ideal (NumberField.RingOfIntegers N)) *
            (I.1 : Ideal (NumberField.RingOfIntegers N)) = Ideal.span {x} := by
      intro I
      have hmk1 : ClassGroup.mk0 (a * I.1) = 1 := by
        rw [map_mul, I.2, mul_inv_cancel]
      have hpr : Submodule.IsPrincipal
        ((a * I.1 : nonZeroDivisors (Ideal (NumberField.RingOfIntegers N))) :
          Ideal (NumberField.RingOfIntegers N)) :=
        (ClassGroup.mk0_eq_one_iff (a * I.1).2).mp hmk1
      rcases hpr.principal with ⟨x, hx⟩
      exact ⟨x, by simpa using hx⟩
    let α : {I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers N)) //
        ClassGroup.mk0 I = (ClassGroup.mk0 a)⁻¹} → NumberField.RingOfIntegers N :=
      fun I => Classical.choose (hex_gen I)
    have hα : ∀ I, (a : Ideal (NumberField.RingOfIntegers N)) *
        (I.1 : Ideal (NumberField.RingOfIntegers N)) = Ideal.span {α I} :=
      fun I => Classical.choose_spec (hex_gen I)
    have hα_ne : ∀ I, ((α I : NumberField.RingOfIntegers N) : N) ≠ 0 := by
      intro I h0
      have hα0 : α I = 0 := Subtype.ext h0
      have hbot : (a : Ideal (NumberField.RingOfIntegers N)) *
          (I.1 : Ideal (NumberField.RingOfIntegers N)) = ⊥ := by
        rw [hα I, hα0, Ideal.span_singleton_zero]
      have hne0 : (a : Ideal (NumberField.RingOfIntegers N)) *
          (I.1 : Ideal (NumberField.RingOfIntegers N)) ≠ ⊥ := by
        simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero (a * I.1).2
      exact hne0 hbot
    have hα_norm : ∀ I,
        |(Algebra.norm ℚ ((α I : NumberField.RingOfIntegers N) : N) : ℝ)| =
          (Ideal.absNorm (a : Ideal (NumberField.RingOfIntegers N)) : ℝ) *
          (Ideal.absNorm (I.1 : Ideal (NumberField.RingOfIntegers N)) : ℝ) := by
      intro I
      have hloc := Algebra.norm_localization ℤ (nonZeroDivisors ℤ) (Rₘ := ℚ) (Sₘ := N) (α I)
      have hnormQ : Algebra.norm ℚ ((α I : NumberField.RingOfIntegers N) : N) =
          ((Algebra.norm ℤ (α I) : ℤ) : ℚ) := by simpa using hloc
      have habs : |(Algebra.norm ℚ ((α I : NumberField.RingOfIntegers N) : N) : ℝ)| =
          (((Algebra.norm ℤ (α I)).natAbs : ℕ) : ℝ) := by
        rw [hnormQ, Rat.cast_intCast, Nat.cast_natAbs, Int.cast_abs]
      rw [habs, ← Ideal.absNorm_span_singleton (α I), ← hα I, map_mul, Nat.cast_mul]
    have hunfold := ideal_class_unit_orbit_unfolding N hplaces s hs_pos a α hα
    have hlhs_eq :
        ENNReal.ofReal (wN : ℝ) *
          ∑' I : {I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers N)) //
              ClassGroup.mk0 I = (ClassGroup.mk0 a)⁻¹},
            heckeMellinIntegral N s ((α I : NumberField.RingOfIntegers N) : N) =
        ENNReal.ofReal ((wN : ℝ) * Real.pi ^ (-((D : ℝ) * s / 2)) *
            (2 : ℝ) ^ (-((r₂ : ℝ) * s)) * G_N *
            (Ideal.absNorm (a : Ideal (NumberField.RingOfIntegers N)) : ℝ) ^ (-s)) *
          ∑' I : {I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers N)) //
              ClassGroup.mk0 I = (ClassGroup.mk0 a)⁻¹},
            ENNReal.ofReal
              (((Ideal.absNorm (I.1 : Ideal (NumberField.RingOfIntegers N)) : ℝ)) ^ (-s)) := by
      have hterm_mellin : ∀ I : {I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers N)) //
          ClassGroup.mk0 I = (ClassGroup.mk0 a)⁻¹},
          heckeMellinIntegral N s ((α I : NumberField.RingOfIntegers N) : N) =
          ENNReal.ofReal (Real.pi ^ (-((D : ℝ) * s / 2)) *
              (2 : ℝ) ^ (-((r₂ : ℝ) * s)) * G_N *
              (Ideal.absNorm (a : Ideal (NumberField.RingOfIntegers N)) : ℝ) ^ (-s)) *
            ENNReal.ofReal
              (((Ideal.absNorm (I.1 : Ideal (NumberField.RingOfIntegers N)) : ℝ)) ^ (-s)) := by
        intro I
        rw [mellin_gamma_prod_integral N s hs_pos _ (hα_ne I), hα_norm I]
        have hNI_nn : (0 : ℝ) ≤
            (Ideal.absNorm (I.1 : Ideal (NumberField.RingOfIntegers N)) : ℝ) :=
          Nat.cast_nonneg _
        rw [Real.mul_rpow hNa_pos.le hNI_nn]
        have hcoeff_nn : 0 ≤ Real.pi ^ (-((D : ℝ) * s / 2)) *
            (2 : ℝ) ^ (-((r₂ : ℝ) * s)) * G_N *
            (Ideal.absNorm (a : Ideal (NumberField.RingOfIntegers N)) : ℝ) ^ (-s) := by
          positivity
        rw [← ENNReal.ofReal_mul hcoeff_nn]
        congr 1
        dsimp only [D, r₁, r₂, G_N]
        ring
      simp_rw [hterm_mellin]
      rw [ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul hwN_pos.le]
      congr 2
      ring
    set Ma : ℝ := (Ideal.absNorm (a : Ideal (NumberField.RingOfIntegers N)) : ℝ) *
      Real.sqrt |(NumberField.discr N : ℝ)|
    have hMa_pos : 0 < Ma := mul_pos hNa_pos hsqrt_pos
    set t₀ : ℝ := -(2 / (D : ℝ)) * Real.log Ma
    have hexp_t0 : Real.exp (-((D : ℝ) / 2) * t₀) = Ma := by
      have h1 : -((D : ℝ) / 2) * t₀ = Real.log Ma := by
        dsimp only [t₀]
        field_simp [hD_pos.ne']
      rw [h1, Real.exp_log hMa_pos]
    have hinner_lb : ∀ t : ℝ, t ≤ t₀ → ∀ z' : Fin (NumberField.Units.rank N) → ℝ,
        ENNReal.ofReal (Real.exp (-((D : ℝ) / 2) * (t - t₀)) - 1) ≤
        ∑' β : {x : NumberField.RingOfIntegers N //
            x ∈ (a : Ideal (NumberField.RingOfIntegers N)) ∧ x ≠ 0},
          ENNReal.ofReal (Real.exp (-Real.pi * ∑ w : NumberField.InfinitePlace N,
            (w.mult : ℝ) * heckeUnitParam N t z' w *
              (w ((β.1 : NumberField.RingOfIntegers N) : N)) ^ 2)) := by
      intro t ht z'
      rcases ideal_lattice_weighted_basis N (a : Ideal (NumberField.RingOfIntegers N))
          ha_ne_bot (heckeUnitParam N t z') (hparam_pos t z') with
        ⟨B, ψ, hdetB, hquadB⟩
      have hdet_eq : |B.det| = Real.exp ((D : ℝ) / 2 * (t - t₀)) := by
        rw [hdetB, hparam_prod t z']
        change Ma * Real.exp ((D : ℝ) * t / 2) = _
        rw [← hexp_t0, ← Real.exp_add]
        congr 1
        ring
      have hB_ne : B.det ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at hdet_eq
        exact (Real.exp_pos _).ne hdet_eq
      have hdet_inv : |B.det|⁻¹ = Real.exp (-((D : ℝ) / 2) * (t - t₀)) := by
        rw [hdet_eq, ← Real.exp_neg]
        congr 1
        ring
      have hgauss := gaussian_lattice_sum_lower_bound D B hB_ne
      rw [hdet_inv] at hgauss
      have hquadB' : ∀ k : Fin D → ℤ,
          ∑ i : Fin D, (∑ j : Fin D, B i j * (k j : ℝ)) ^ 2 =
            ∑ w : NumberField.InfinitePlace N,
              (w.mult : ℝ) * heckeUnitParam N t z' w *
                (w ((ψ k : NumberField.RingOfIntegers N) : N)) ^ 2 := hquadB
      simp_rw [hquadB'] at hgauss
      have hreindex :
          (∑' k : Fin D → ℤ,
            ENNReal.ofReal (Real.exp (-Real.pi * ∑ w : NumberField.InfinitePlace N,
              (w.mult : ℝ) * heckeUnitParam N t z' w *
                (w ((ψ k : NumberField.RingOfIntegers N) : N)) ^ 2))) =
          ∑' β : (a : Ideal (NumberField.RingOfIntegers N)),
            ENNReal.ofReal (Real.exp (-Real.pi * ∑ w : NumberField.InfinitePlace N,
              (w.mult : ℝ) * heckeUnitParam N t z' w *
                (w ((β.1 : NumberField.RingOfIntegers N) : N)) ^ 2)) :=
        Equiv.tsum_eq ψ (fun β : (a : Ideal (NumberField.RingOfIntegers N)) =>
          ENNReal.ofReal (Real.exp (-Real.pi * ∑ w : NumberField.InfinitePlace N,
            (w.mult : ℝ) * heckeUnitParam N t z' w *
              (w ((β.1 : NumberField.RingOfIntegers N) : N)) ^ 2)))
      rw [hreindex] at hgauss
      have hsplit0 :
          (∑' β : (a : Ideal (NumberField.RingOfIntegers N)),
            ENNReal.ofReal (Real.exp (-Real.pi * ∑ w : NumberField.InfinitePlace N,
              (w.mult : ℝ) * heckeUnitParam N t z' w *
                (w ((β.1 : NumberField.RingOfIntegers N) : N)) ^ 2))) =
          1 +
          ∑' β : {x : NumberField.RingOfIntegers N //
              x ∈ (a : Ideal (NumberField.RingOfIntegers N)) ∧ x ≠ 0},
            ENNReal.ofReal (Real.exp (-Real.pi * ∑ w : NumberField.InfinitePlace N,
              (w.mult : ℝ) * heckeUnitParam N t z' w *
                (w ((β.1 : NumberField.RingOfIntegers N) : N)) ^ 2)) := by
        let f : NumberField.RingOfIntegers N → ENNReal := fun x =>
          ENNReal.ofReal (Real.exp (-Real.pi * ∑ w : NumberField.InfinitePlace N,
            (w.mult : ℝ) * heckeUnitParam N t z' w * (w (x : N)) ^ 2))
        change ∑' β : (a : Ideal (NumberField.RingOfIntegers N)), f β.1 =
          1 + ∑' β : {x : NumberField.RingOfIntegers N //
              x ∈ (a : Ideal (NumberField.RingOfIntegers N)) ∧ x ≠ 0}, f β.1
        rw [ENNReal.tsum_eq_add_tsum_ite
          (⟨0, (a : Ideal (NumberField.RingOfIntegers N)).zero_mem⟩ :
            (a : Ideal (NumberField.RingOfIntegers N)))]
        congr 1
        · simp [f]
        · let e₀ : {x : NumberField.RingOfIntegers N //
              x ∈ (a : Ideal (NumberField.RingOfIntegers N)) ∧ x ≠ 0} ≃
              {β : (a : Ideal (NumberField.RingOfIntegers N)) //
                β ≠ ⟨0, (a : Ideal (NumberField.RingOfIntegers N)).zero_mem⟩} :=
            { toFun := fun x => ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩
              invFun := fun β => ⟨β.1.1, β.1.2, fun h => β.2 (Subtype.ext h)⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          symm
          rw [← Equiv.tsum_eq e₀.symm (fun x => f x.1)]
          have hsub := tsum_subtype_eq_of_support_subset
            (f := fun β : (a : Ideal (NumberField.RingOfIntegers N)) =>
              if β = ⟨0, (a : Ideal (NumberField.RingOfIntegers N)).zero_mem⟩ then 0 else f β.1)
            (s := {β : (a : Ideal (NumberField.RingOfIntegers N)) |
              β ≠ ⟨0, (a : Ideal (NumberField.RingOfIntegers N)).zero_mem⟩})
            (fun β hβ => by
              simp only [Function.mem_support, Set.mem_ofPred_eq] at hβ ⊢
              intro h0
              exact hβ (by simp [h0]))
          have hstep1 :
              (∑' c : {β : (a : Ideal (NumberField.RingOfIntegers N)) //
                  β ≠ ⟨0, (a : Ideal (NumberField.RingOfIntegers N)).zero_mem⟩}, f (e₀.symm c).1) =
              ∑' c : {β : (a : Ideal (NumberField.RingOfIntegers N)) //
                  β ≠ ⟨0, (a : Ideal (NumberField.RingOfIntegers N)).zero_mem⟩},
                if c.1 = ⟨0, (a : Ideal (NumberField.RingOfIntegers N)).zero_mem⟩ then 0
                  else f c.1.1 :=
            tsum_congr fun c => by simp [e₀, c.2]
          rw [hstep1]
          refine hsub.trans (tsum_congr fun β => ?_)
          by_cases hβ : β = ⟨0, (a : Ideal (NumberField.RingOfIntegers N)).zero_mem⟩ <;> simp [hβ]
      rw [hsplit0] at hgauss
      have hge1 : 1 ≤ Real.exp (-((D : ℝ) / 2) * (t - t₀)) := by
        rw [Real.one_le_exp_iff]
        nlinarith
      have hofReal_split :
          ENNReal.ofReal (Real.exp (-((D : ℝ) / 2) * (t - t₀))) =
            ENNReal.ofReal (Real.exp (-((D : ℝ) / 2) * (t - t₀)) - 1) + 1 := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by linarith) zero_le_one]
        congr 1
        ring
      rw [hofReal_split, add_comm (1 : ENNReal)] at hgauss
      exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp hgauss
    have hlint_lb :
        ∫⁻ t in Set.Iic t₀,
          ENNReal.ofReal ((Real.exp (-((D : ℝ) / 2) * (t - t₀)) - 1) *
            Real.exp ((D : ℝ) * s * t / 2)) ≤
        ∫⁻ t : ℝ,
          (∫⁻ z' in Q,
            ∑' β : {x : NumberField.RingOfIntegers N //
                x ∈ (a : Ideal (NumberField.RingOfIntegers N)) ∧ x ≠ 0},
              ENNReal.ofReal (Real.exp (-Real.pi * ∑ w : NumberField.InfinitePlace N,
                (w.mult : ℝ) * heckeUnitParam N t z' w *
                  (w ((β.1 : NumberField.RingOfIntegers N) : N)) ^ 2))) *
          ENNReal.ofReal (Real.exp ((D : ℝ) * s * t / 2)) := by
      refine le_trans ?_ (MeasureTheory.setLIntegral_le_lintegral (Set.Iic t₀) _)
      refine MeasureTheory.setLIntegral_mono' measurableSet_Iic fun t ht => ?_
      have ht_le : t ≤ t₀ := ht
      have hge0 : 0 ≤ Real.exp (-((D : ℝ) / 2) * (t - t₀)) - 1 := by
        have : 1 ≤ Real.exp (-((D : ℝ) / 2) * (t - t₀)) := by
          rw [Real.one_le_exp_iff]
          nlinarith
        linarith
      rw [ENNReal.ofReal_mul hge0]
      refine mul_le_mul_left ?_ _
      have hQ_lb :
          ENNReal.ofReal (Real.exp (-((D : ℝ) / 2) * (t - t₀)) - 1) =
          ∫⁻ _z' in Q, ENNReal.ofReal (Real.exp (-((D : ℝ) / 2) * (t - t₀)) - 1) := by
        rw [MeasureTheory.setLIntegral_const, hvolQ, mul_one]
      rw [hQ_lb]
      exact MeasureTheory.setLIntegral_mono' hQ_meas fun z' _ => hinner_lb t ht_le z'
    set c₁ : ℝ := (D : ℝ) * (s - 1) / 2
    set c₂ : ℝ := (D : ℝ) * s / 2
    have hc₁ : 0 < c₁ := by dsimp only [c₁]; positivity
    have hc₂ : 0 < c₂ := by dsimp only [c₂]; positivity
    have hint_eq : ∀ t : ℝ,
        (Real.exp (-((D : ℝ) / 2) * (t - t₀)) - 1) * Real.exp ((D : ℝ) * s * t / 2) =
        Real.exp ((D : ℝ) / 2 * t₀) * Real.exp (c₁ * t) - Real.exp (c₂ * t) := by
      intro t
      rw [sub_mul, one_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      · congr 1
        dsimp only [c₁]
        ring
      · congr 1
        dsimp only [c₂]
        ring
    have hint_int : MeasureTheory.IntegrableOn
        (fun t : ℝ => (Real.exp (-((D : ℝ) / 2) * (t - t₀)) - 1) *
          Real.exp ((D : ℝ) * s * t / 2)) (Set.Iic t₀) := by
      simp_rw [hint_eq]
      exact ((integrableOn_exp_mul_Iic hc₁ t₀).const_mul (Real.exp ((D : ℝ) / 2 * t₀))).sub
        (integrableOn_exp_mul_Iic hc₂ t₀)
    have hint_nn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Iic t₀)]
        (fun t : ℝ => (Real.exp (-((D : ℝ) / 2) * (t - t₀)) - 1) *
          Real.exp ((D : ℝ) * s * t / 2)) := by
      refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Iic fun t ht => ?_
      have ht_le : t ≤ t₀ := ht
      have h1 : 1 ≤ Real.exp (-((D : ℝ) / 2) * (t - t₀)) := by
        rw [Real.one_le_exp_iff]
        nlinarith
      exact mul_nonneg (by linarith) (Real.exp_pos _).le
    have hint_val :
        ∫ t in Set.Iic t₀,
          (Real.exp (-((D : ℝ) / 2) * (t - t₀)) - 1) * Real.exp ((D : ℝ) * s * t / 2) =
        Ma ^ (-s) * (2 / ((D : ℝ) * s * (s - 1))) := by
      simp_rw [hint_eq]
      rw [MeasureTheory.integral_sub
          ((integrableOn_exp_mul_Iic hc₁ t₀).const_mul (Real.exp ((D : ℝ) / 2 * t₀)))
          (integrableOn_exp_mul_Iic hc₂ t₀),
        MeasureTheory.integral_const_mul,
        integral_exp_mul_Iic hc₁ t₀, integral_exp_mul_Iic hc₂ t₀]
      have hexp_combine : Real.exp ((D : ℝ) / 2 * t₀) * Real.exp (c₁ * t₀) =
          Real.exp (c₂ * t₀) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [c₁, c₂]
        ring
      have hexp_c2 : Real.exp (c₂ * t₀) = Ma ^ (-s) := by
        rw [Real.rpow_def_of_pos hMa_pos]
        congr 1
        dsimp only [c₂, t₀]
        field_simp [hD_pos.ne']
      calc Real.exp ((D : ℝ) / 2 * t₀) * (Real.exp (c₁ * t₀) / c₁) - Real.exp (c₂ * t₀) / c₂
          = (Real.exp ((D : ℝ) / 2 * t₀) * Real.exp (c₁ * t₀)) / c₁ - Real.exp (c₂ * t₀) / c₂ := by
            rw [mul_div_assoc]
        _ = Real.exp (c₂ * t₀) / c₁ - Real.exp (c₂ * t₀) / c₂ := by rw [hexp_combine]
        _ = Real.exp (c₂ * t₀) * (1 / c₁ - 1 / c₂) := by ring
        _ = Ma ^ (-s) * (2 / ((D : ℝ) * s * (s - 1))) := by
            rw [hexp_c2]
            congr 1
            dsimp only [c₁, c₂]
            field_simp [hD_pos.ne', hs_pos.ne', hs1_pos.ne']
            ring
    have hlint_eval :
        ENNReal.ofReal (Ma ^ (-s) * (2 / ((D : ℝ) * s * (s - 1)))) =
        ∫⁻ t in Set.Iic t₀,
          ENNReal.ofReal ((Real.exp (-((D : ℝ) / 2) * (t - t₀)) - 1) *
            Real.exp ((D : ℝ) * s * t / 2)) := by
      rw [← hint_val]
      exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_int hint_nn
    have hcomb :
        ENNReal.ofReal (((D : ℝ) * (2 : ℝ) ^ r₁ * R) / 2) *
          ENNReal.ofReal (Ma ^ (-s) * (2 / ((D : ℝ) * s * (s - 1)))) ≤
        ENNReal.ofReal ((wN : ℝ) * Real.pi ^ (-((D : ℝ) * s / 2)) *
            (2 : ℝ) ^ (-((r₂ : ℝ) * s)) * G_N *
            (Ideal.absNorm (a : Ideal (NumberField.RingOfIntegers N)) : ℝ) ^ (-s)) *
          ∑' I : {I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers N)) //
              ClassGroup.mk0 I = (ClassGroup.mk0 a)⁻¹},
            ENNReal.ofReal
              (((Ideal.absNorm (I.1 : Ideal (NumberField.RingOfIntegers N)) : ℝ)) ^ (-s)) := by
      rw [← hlhs_eq, hunfold, hlint_eval]
      exact mul_le_mul_right hlint_lb _
    have hscale_pos : 0 < Ma ^ s / (wN : ℝ) := div_pos (Real.rpow_pos_of_pos hMa_pos s) hwN_pos
    have hscaled := mul_le_mul_right hcomb (ENNReal.ofReal (Ma ^ s / (wN : ℝ)))
    have hlhs_simp :
        ENNReal.ofReal (Ma ^ s / (wN : ℝ)) *
          (ENNReal.ofReal (((D : ℝ) * (2 : ℝ) ^ r₁ * R) / 2) *
            ENNReal.ofReal (Ma ^ (-s) * (2 / ((D : ℝ) * s * (s - 1))))) =
        ENNReal.ofReal (((2 : ℝ) ^ r₁ * R) / ((wN : ℝ) * s * (s - 1))) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hscale_pos.le]
      congr 1
      have hMa_cancel : Ma ^ s * Ma ^ (-s) = 1 := by
        rw [← Real.rpow_add hMa_pos, add_neg_cancel, Real.rpow_zero]
      calc Ma ^ s / (wN : ℝ) * (((D : ℝ) * (2 : ℝ) ^ r₁ * R) / 2 *
            (Ma ^ (-s) * (2 / ((D : ℝ) * s * (s - 1)))))
          = (Ma ^ s * Ma ^ (-s)) *
            (((D : ℝ) * (2 : ℝ) ^ r₁ * R) / 2 * (2 / ((D : ℝ) * s * (s - 1))) / (wN : ℝ)) := by
            ring
        _ = ((2 : ℝ) ^ r₁ * R) / ((wN : ℝ) * s * (s - 1)) := by
            rw [hMa_cancel, one_mul]
            field_simp [hD_pos.ne', hwN_pos.ne', hs_pos.ne', hs1_pos.ne']
    have hrhs_simp :
        ENNReal.ofReal (Ma ^ s / (wN : ℝ)) *
          (ENNReal.ofReal ((wN : ℝ) * Real.pi ^ (-((D : ℝ) * s / 2)) *
              (2 : ℝ) ^ (-((r₂ : ℝ) * s)) * G_N *
              (Ideal.absNorm (a : Ideal (NumberField.RingOfIntegers N)) : ℝ) ^ (-s)) *
            ∑' I : {I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers N)) //
                ClassGroup.mk0 I = (ClassGroup.mk0 a)⁻¹},
              ENNReal.ofReal
                (((Ideal.absNorm (I.1 : Ideal (NumberField.RingOfIntegers N)) : ℝ)) ^ (-s))) =
        ENNReal.ofReal (A_N ^ s * G_N) *
          ∑' I : {I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers N)) //
              ClassGroup.mk0 I = C},
            ENNReal.ofReal
              (((Ideal.absNorm (I.1 : Ideal (NumberField.RingOfIntegers N)) : ℝ)) ^ (-s)) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hscale_pos.le]
      congr 1
      · congr 1
        have hMa_split : Ma ^ s =
            (Ideal.absNorm (a : Ideal (NumberField.RingOfIntegers N)) : ℝ) ^ s *
            (Real.sqrt |(NumberField.discr N : ℝ)|) ^ s :=
          Real.mul_rpow hNa_pos.le hsqrt_pos.le
        have hNa_cancel :
            (Ideal.absNorm (a : Ideal (NumberField.RingOfIntegers N)) : ℝ) ^ s *
            (Ideal.absNorm (a : Ideal (NumberField.RingOfIntegers N)) : ℝ) ^ (-s) = 1 := by
          rw [← Real.rpow_add hNa_pos, add_neg_cancel, Real.rpow_zero]
        rw [hMa_split, hAN_rpow]
        calc (Ideal.absNorm (a : Ideal (NumberField.RingOfIntegers N)) : ℝ) ^ s *
              (Real.sqrt |(NumberField.discr N : ℝ)|) ^ s / (wN : ℝ) *
              ((wN : ℝ) * Real.pi ^ (-((D : ℝ) * s / 2)) * (2 : ℝ) ^ (-((r₂ : ℝ) * s)) * G_N *
                (Ideal.absNorm (a : Ideal (NumberField.RingOfIntegers N)) : ℝ) ^ (-s))
            = ((Ideal.absNorm (a : Ideal (NumberField.RingOfIntegers N)) : ℝ) ^ s *
                (Ideal.absNorm (a : Ideal (NumberField.RingOfIntegers N)) : ℝ) ^ (-s)) *
              ((wN : ℝ) / (wN : ℝ)) *
              ((Real.sqrt |(NumberField.discr N : ℝ)|) ^ s * (2 : ℝ) ^ (-((r₂ : ℝ) * s)) *
                Real.pi ^ (-((D : ℝ) * s / 2)) * G_N) := by ring
          _ = (Real.sqrt |(NumberField.discr N : ℝ)|) ^ s * (2 : ℝ) ^ (-((r₂ : ℝ) * s)) *
                Real.pi ^ (-((D : ℝ) * s / 2)) * G_N := by
              rw [hNa_cancel, div_self hwN_pos.ne', one_mul, one_mul]
      · let eC : {I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers N)) //
            ClassGroup.mk0 I = (ClassGroup.mk0 a)⁻¹} ≃
            {I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers N)) //
              ClassGroup.mk0 I = C} :=
          Equiv.subtypeEquivRight fun I => by rw [ha_inv]
        exact Equiv.tsum_eq eC (fun I =>
          ENNReal.ofReal
            (((Ideal.absNorm (I.1 : Ideal (NumberField.RingOfIntegers N)) : ℝ)) ^ (-s)))
    rwa [hlhs_simp, hrhs_simp] at hscaled
  have hsum_classes :=
    Finset.sum_le_sum (s := (Finset.univ : Finset (ClassGroup (NumberField.RingOfIntegers N))))
    fun C _ => hper_class C
  have hlhs_sum :
      ∑ _C : ClassGroup (NumberField.RingOfIntegers N),
        ENNReal.ofReal (((2 : ℝ) ^ r₁ * R) / ((wN : ℝ) * s * (s - 1))) =
      ENNReal.ofReal (((2 : ℝ) ^ r₁ * (hN : ℝ) * R) / ((wN : ℝ) * s * (s - 1))) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : Fintype.card (ClassGroup (NumberField.RingOfIntegers N)) = hN := rfl
    rw [hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg hN)]
    congr 1
    ring
  have hrhs_sum :
      (∑ C : ClassGroup (NumberField.RingOfIntegers N),
        ENNReal.ofReal (A_N ^ s * G_N) *
          ∑' I : {I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers N)) //
              ClassGroup.mk0 I = C},
            ENNReal.ofReal
              (((Ideal.absNorm (I.1 : Ideal (NumberField.RingOfIntegers N)) : ℝ)) ^ (-s))) =
      ENNReal.ofReal (A_N ^ s * G_N) *
        ∑' I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers N)),
          ENNReal.ofReal
            (((Ideal.absNorm (I : Ideal (NumberField.RingOfIntegers N)) : ℝ)) ^ (-s)) := by
    rw [← Finset.mul_sum]
    congr 1
    have hfin_tsum :
        (∑ C : ClassGroup (NumberField.RingOfIntegers N),
          ∑' I : {I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers N)) //
              ClassGroup.mk0 I = C},
            ENNReal.ofReal
              (((Ideal.absNorm (I.1 : Ideal (NumberField.RingOfIntegers N)) : ℝ)) ^ (-s))) =
        ∑' C : ClassGroup (NumberField.RingOfIntegers N),
          ∑' I : {I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers N)) //
              ClassGroup.mk0 I = C},
            ENNReal.ofReal
              (((Ideal.absNorm (I.1 : Ideal (NumberField.RingOfIntegers N)) : ℝ)) ^ (-s)) :=
      (tsum_fintype (L := SummationFilter.unconditional _) _).symm
    rw [hfin_tsum]
    rw [← ENNReal.tsum_sigma' (fun p : (C : ClassGroup (NumberField.RingOfIntegers N)) ×
        {I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers N)) // ClassGroup.mk0 I = C} =>
      ENNReal.ofReal
        (((Ideal.absNorm (p.2.1 : Ideal (NumberField.RingOfIntegers N)) : ℝ)) ^ (-s)))]
    exact Equiv.tsum_eq
      (Equiv.sigmaFiberEquiv (ClassGroup.mk0 (R := NumberField.RingOfIntegers N)))
      (fun I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers N)) =>
        ENNReal.ofReal
          (((Ideal.absNorm (I : Ideal (NumberField.RingOfIntegers N)) : ℝ)) ^ (-s)))
  rw [hlhs_sum, hrhs_sum] at hsum_classes
  have hfinal_ennreal :
      ENNReal.ofReal (((2 : ℝ) ^ r₁ * (hN : ℝ) * R) / ((wN : ℝ) * s * (s - 1))) ≤
      ENNReal.ofReal (A_N ^ s * G_N * (s / (s - 1)) ^ D) := by
    refine hsum_classes.trans ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_pos_of_pos hAN_pos s).le hGN_pos.le)]
    exact mul_le_mul_right (dedekind_zeta_tsum_le N s hs1) _
  have hfinal_real := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfinal_ennreal
  simpa only [D, r₁, r₂, R, wN, hN, A_N, G_N, mul_assoc] using hfinal_real

end SingmastersConjecture

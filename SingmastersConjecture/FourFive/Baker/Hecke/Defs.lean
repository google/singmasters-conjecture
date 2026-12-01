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

@[expose] public section

namespace SingmastersConjecture

noncomputable def heckeMellinIntegral (N : Type) [Field N] [NumberField N]
    (s : ℝ) (α : N) : ENNReal :=
  ∫⁻ y in Set.univ.pi (fun _ : NumberField.InfinitePlace N => Set.Ioi (0 : ℝ)),
    ENNReal.ofReal
      (Real.exp (-Real.pi * ∑ w : NumberField.InfinitePlace N,
          (w.mult : ℝ) * y w * (w α) ^ 2) *
        ∏ w : NumberField.InfinitePlace N, (y w) ^ ((w.mult : ℝ) * s / 2 - 1))

noncomputable def heckeUnitParam (N : Type) [Field N] [NumberField N]
    (t : ℝ) (z' : Fin (NumberField.Units.rank N) → ℝ)
    (w : NumberField.InfinitePlace N) : ℝ :=
  Real.exp (t + 2 * ∑ j : Fin (NumberField.Units.rank N),
    z' j * Real.log (w ((NumberField.Units.fundSystem N j :
      NumberField.RingOfIntegers N) : N)))

section
open MeasureTheory Real Finset
open NumberField (InfinitePlace RingOfIntegers)
lemma heckeUnitParam_prod_rpow (N : Type) [Field N] [NumberField N] (c t : ℝ)
    (z' : Fin (NumberField.Units.rank N) → ℝ) : ∏ w : InfinitePlace N,
    (heckeUnitParam N t z' w) ^ ((w.mult : ℝ) * c) = exp ((Module.finrank ℚ N : ℝ) * c * t) := by
 simp_rw [heckeUnitParam, ← exp_mul, add_mul, mul_sum, sum_mul]; rw [← exp_sum, sum_add_distrib,
  show (∑ w : InfinitePlace N, t * ((w.mult : ℝ) * c)) = (Module.finrank ℚ N : ℝ) * c * t by
    rw [← mul_sum, ← sum_mul, show (∑ w : InfinitePlace N, (w.mult : ℝ)) = Module.finrank ℚ N by
      exact_mod_cast InfinitePlace.sum_mult_eq (K := N)]; ring, sum_comm]
 set fs := NumberField.Units.fundSystem N
 refine congrArg exp <| add_eq_left.2 <| sum_eq_zero fun j _ => ?_; simp_rw [show ∀ w :
   InfinitePlace N, 2 * (z' j * log (w ((fs j : RingOfIntegers N) : N))) * ((w.mult : ℝ) * c) =
   2 * c * z' j * ((w.mult : ℝ) * log (w ((fs j : RingOfIntegers N) : N))) by intro; ring,
  ← mul_sum]; rw [show ∑ w : InfinitePlace N, (w.mult : ℝ) * log (w ((fs j : RingOfIntegers N) :
   N)) = 0 from (by
    simpa [fs, ← RingOfIntegers.coe_eq_algebraMap] using NumberField.Units.sum_mult_mul_log
     (K := N) (fs j)), mul_zero]
def heckeCube (n : ℕ) : Set (Fin n → ℝ) := Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1
lemma heckeCube_measurableSet (n : ℕ) : MeasurableSet (heckeCube n) :=
 MeasurableSet.univ_pi fun _ => measurableSet_Ico
lemma volume_heckeCube (n : ℕ) : volume (heckeCube n) = 1 := by simp [heckeCube, volume_pi_pi]
lemma lintegral_heckeCube_tiling (n : ℕ) (Φ : (Fin n → ℝ) → ENNReal) : ∫⁻ x : Fin n → ℝ, Φ x =
    ∑' k : Fin n → ℤ, ∫⁻ u in heckeCube n, Φ (u + fun j => (k j : ℝ)) := by
 let T (k : Fin n → ℤ) := Set.univ.pi fun j => Set.Ico (k j : ℝ) ((k j : ℝ) + 1)
 have hT (k) : MeasurableSet (T k) := MeasurableSet.univ_pi fun _ => measurableSet_Ico
 rw [← setLIntegral_univ, ← (Set.eq_univ_iff_forall.mpr fun z => Set.mem_iUnion.mpr ⟨fun j =>
   ⌊z j⌋, fun j _ => ⟨Int.floor_le _, Int.lt_floor_add_one _⟩⟩ : (⋃ k, T k) = _),
  lintegral_iUnion hT fun _ _ hne => Set.disjoint_left.mpr fun z h₁ h₂ => hne <| funext fun j =>
   (Int.floor_eq_iff.mpr (h₁ j trivial)).symm.trans (Int.floor_eq_iff.mpr (h₂ j trivial))]
 refine tsum_congr fun k => ?_; rw [← lintegral_indicator (hT k), ← lintegral_add_right_eq_self
   ((T k).indicator Φ) (fun j => (k j : ℝ)), ← lintegral_indicator (heckeCube_measurableSet n)]
 congr 1; ext u; have hm : u + (fun j => (k j : ℝ)) ∈ T k ↔ u ∈ heckeCube n := forall₂_congr
  fun _ _ => (by dsimp; constructor <;> rintro ⟨_, _⟩ <;> exact ⟨by linarith, by linarith⟩)
 by_cases hu : u ∈ heckeCube n <;> simp [Set.indicator, hu, hm]
end

end SingmastersConjecture

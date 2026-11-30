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
public import SingmastersConjecture.FourFive.Defs
public import SingmastersConjecture.FourFive.Jacobian.Defs

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 1000000 in
-- Ported proof from LEMMA proof graph.
theorem int_matrix_range_index_eq_abs_det (U : Matrix (Fin 4) (Fin 4) ℤ) (hU : U.det ≠ 0) :
    (((Matrix.toLin' U).toAddMonoidHom.range).index : ℝ) = |(U.det : ℝ)| :=
by
  have hinj : Function.Injective (Matrix.toLin' U) := by
    intro x y hxy
    have hsub : Matrix.toLin' U (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hmul : U.adjugate.mulVec (U.mulVec (x - y)) = 0 := by
      change U.adjugate.mulVec (Matrix.toLin' U (x - y)) = 0
      rw [hsub, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    have h0 : x - y = 0 := by
      ext i
      have hi := congrFun hmul i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left hU
    exact sub_eq_zero.mp h0
  let N : AddSubgroup (Fin 4 → ℤ) := (Matrix.toLin' U).toAddMonoidHom.range
  let eN : (Fin 4 → ℤ) ≃ₗ[ℤ] N :=
    { toFun := fun v => ⟨Matrix.toLin' U v, ⟨v, rfl⟩⟩
      invFun := fun y => Classical.choose y.2
      left_inv := fun v => hinj (Classical.choose_spec (⟨v, rfl⟩ : Matrix.toLin' U v ∈ N))
      right_inv := fun y => Subtype.ext (Classical.choose_spec y.2)
      map_add' := fun v w => Subtype.ext (map_add (Matrix.toLin' U) v w)
      map_smul' := fun c v => Subtype.ext (map_smul (Matrix.toLin' U) c v) }
  let bE : Module.Basis (Fin 4) ℤ (Fin 4 → ℤ) := Pi.basisFun ℤ (Fin 4)
  let bN : Module.Basis (Fin 4) ℤ N := bE.map eN
  have hidx : N.index = (bE.det (fun j => (bN j).val)).natAbs :=
    AddSubgroup.index_eq_natAbs_det bE N bN
  have hdet_eq : bE.det (fun j => (bN j).val) = U.det := by
    rw [Module.Basis.det_apply]
    have hmat : bE.toMatrix (fun j => (bN j).val) = U := by
      ext i j
      simp only [bE, bN, eN, Module.Basis.toMatrix_apply, Module.Basis.map_apply,
        Pi.basisFun_repr, Pi.basisFun_apply, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.toLin'_apply]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hmat]
  change (N.index : ℝ) = |(U.det : ℝ)|
  rw [hidx, hdet_eq, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

end SingmastersConjecture

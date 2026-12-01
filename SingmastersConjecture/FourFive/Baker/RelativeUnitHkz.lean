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
public import SingmastersConjecture.FourFive.Matveev
public import SingmastersConjecture.FourFive.Baker.RelativeUnitHkz.RelativeUnitBasis
public import SingmastersConjecture.FourFive.Baker.RelativeUnitHkz.HkzUnimodular
public import SingmastersConjecture.FourFive.Baker.RelativeUnitHkz.MatrixInvRowSum
public import SingmastersConjecture.FourFive.Baker.RelativeUnitHkz.DeltaReduction

@[expose] public section

namespace SingmastersConjecture
open Finset Matrix NumberField.Units in
theorem relative_unit_hkz_basis_and_reduction (F N : Type)
    [Field F] [NumberField F] [Field N] [NumberField N]
    [Algebra F N] [IsScalarTower ℚ F N]
    (hdegF : Module.finrank ℚ F = 10)
    (hr1F : NumberField.InfinitePlace.nrRealPlaces F = 2)
    (hr2F : NumberField.InfinitePlace.nrComplexPlaces F = 4)
    (hwF : NumberField.Units.torsionOrder F = 2)
    (hdegN : Module.finrank ℚ N = 20)
    (hr1N : NumberField.InfinitePlace.nrRealPlaces N = 4)
    (hr2N : NumberField.InfinitePlace.nrComplexPlaces N = 8)
    (hwN : NumberField.Units.torsionOrder N = 2)
    (ι : N ≃ₐ[F] N)
    (hι_inv : ∀ x, ι (ι x) = x)
    (hι_norm : ∀ x, algebraMap F N (Algebra.norm F x) = x * ι x)
    (vPlus : Fin 6 → NumberField.InfinitePlace N)
    (hv_bij : Function.Bijective (Sum.elim vPlus (fun i => (vPlus i).comap ι.toRingHom)))
    (hv_mult : ∀ i, ((vPlus i).comap (algebraMap F N)).mult = (vPlus i).mult)
    (hv_Fbij : Function.Bijective (fun i => (vPlus i).comap (algebraMap F N)))
    (v₀ : ℝ) (hv₀_pos : 0 < v₀)
    (hv₀ : ∀ μ : (NumberField.RingOfIntegers N)ˣ,
      Algebra.norm F ((μ : NumberField.RingOfIntegers N) : N) = 1 →
      μ ∉ NumberField.Units.torsion N →
      v₀ ≤ absLogHeight ((μ : NumberField.RingOfIntegers N) : N)) :
    ∃ μ : Fin 6 → (NumberField.RingOfIntegers N)ˣ,
      (∀ k, Algebra.norm F ((μ k : NumberField.RingOfIntegers N) : N) = 1) ∧
      (∀ k, μ k ∉ NumberField.Units.torsion N) ∧
      (∏ k : Fin 6, absLogHeight ((μ k : NumberField.RingOfIntegers N) : N) ≤
        (6 ^ 3 * ((4 : ℝ) / 3) ^ ((15 : ℝ) / 2) / 20 ^ 6) *
          (2 * NumberField.Units.regulator N / NumberField.Units.regulator F)) ∧
      (∀ (lam : NumberField.RingOfIntegers N), lam ≠ 0 →
        ∀ (M : ℝ), 0 < M →
        (∀ σ : N →+* ℂ, |Real.log ‖σ (lam : N)‖| ≤ M) →
        ∃ (δ : N) (b : Fin 6 → ℤ),
          δ ≠ 0 ∧
          (lam : N) / ι (lam : N) =
            δ * ∏ k : Fin 6, ((μ k : NumberField.RingOfIntegers N) : N) ^ (b k) ∧
          (∀ k : Fin 6, |(b k : ℝ)| ≤
            4 * (6 * Real.sqrt 6 * ((4 : ℝ) / 3) ^ ((15 : ℝ) / 2) / (20 * v₀)) * M + 1) ∧
          absLogHeight δ ≤
            (1 / 2 : ℝ) * (∑ k : Fin 6, absLogHeight ((μ k : NumberField.RingOfIntegers N) : N)) +
            (1 / 20 : ℝ) * Real.log (|Algebra.norm ℚ (lam : N)| : ℝ)) := by
  have _ := hdegF; have _ := hr1F; have _ := hr2F; have _ := hr1N; have _ := hr2N
  obtain ⟨μ₀, hμ₀_norm, hW₀_pos, hW₀_le⟩ := relative_unit_basis_and_regulator_bound
    F N hwF hwN ι hι_inv hι_norm vPlus hv_bij hv_mult hv_Fbij
  let W₀ := of fun j k => ((vPlus j).mult : ℝ) * Real.log (vPlus j ((μ₀ k : _) : N)); obtain ⟨T,
    hT_det, hUp_raw⟩ := exists_hkz_unimodular_basis 6 (by norm_num) W₀ (abs_pos.mp hW₀_pos)
  let U := W₀ * T.map (Int.cast : ℤ → ℝ); let C := ((4 : ℝ) / 3) ^ ((15 : ℝ) / 2)
  have hUp : ∏ k : Fin 6, Real.sqrt (∑ j : Fin 6, U j k ^ 2) ≤ C * |U.det| := (by
    convert hUp_raw using 2; dsimp [C]; norm_num); have hUd : |U.det| = |W₀.det| := (by
    simp [U, det_mul, abs_mul, show (T.map (Int.cast : ℤ → ℝ)).det = (T.det : ℝ) from (
      RingHom.map_det (Int.castRingHom ℝ) T).symm, ← Int.cast_abs, hT_det]); let μ := (
    fun k : Fin 6 => ∏ m, μ₀ m ^ T m k)
  have hμc (k) : ((μ k : _) : N) = ∏ m, ((μ₀ m : _) : N) ^ T m k := (by
    change ((Units.map (algebraMap _ N).toMonoidHom (μ k) : Nˣ) : N) = _; simp only [μ, map_prod,
      ← Units.coeHom_apply]; exact prod_congr rfl fun m _ => by
      rw [Units.coeHom_apply, map_zpow, Units.val_zpow_eq_zpow_val]; rfl)
  have hμn (k) : Algebra.norm F ((μ k : _) : N) = 1 := (by
    rw [hμc, map_prod]; exact prod_eq_one fun m _ => (algebraMap F N).injective <| by
      rw [hι_norm, map_zpow₀, ← mul_zpow, ← hι_norm, hμ₀_norm, map_one, _root_.one_zpow])
  have hUe : U = of fun j k => ((vPlus j).mult : ℝ) * Real.log (vPlus j ((μ k : _) : N)) := (by
    ext j k; rw [of_apply, show U j k = ∑ m, W₀ j m * (T m k : ℝ) from mul_apply .., hμc,
      map_prod]; simp_rw [map_zpow₀]; rw [Real.log_prod]; exacts
      [(by simp only [W₀, of_apply, Real.log_zpow, mul_sum]; congr 1; ext; ring), fun m _ =>
        zpow_ne_zero _ ((vPlus j).pos_iff.mpr fun h0 => (μ₀ m).ne_zero (Subtype.ext h0)).ne'])
  have hU_det : U.det ≠ 0 := abs_pos.mp (hUd ▸ hW₀_pos); have hμ_nt (k) : μ k ∉ torsion N :=
    fun htor => hU_det (det_eq_zero_of_column_eq_zero k fun j => by
      rw [hUe, of_apply, (mem_torsion N).mp htor (vPlus j), Real.log_one, mul_zero])
  obtain ⟨h1, h2⟩ := relative_norm_one_height_and_delta_reduction F N hdegN ι hι_inv hι_norm
    vPlus hv_bij
  have hcs (k) : 20 * absLogHeight ((μ k : _) : N) ≤ Real.sqrt 6 * Real.sqrt (∑ j, U j k ^ 2) := by
    rw [show 20 * absLogHeight ((μ k : _) : N) = ∑ j, |U j k| by
        rw [h1 _ (hμn k), ← mul_assoc]; norm_num; simp [hUe, abs_mul],
      ← Real.sqrt_sq (sum_nonneg fun _ _ => abs_nonneg _), ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by
      simpa [sq_abs] using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun j => |U j k|))
  have hprod : (∏ k : Fin 6, absLogHeight ((μ k : _) : N) ≤ (6 ^ 3 * C / 20 ^ 6) * (
      2 * regulator N / regulator F)) := (by
    refine (prod_le_prod (g := fun k => Real.sqrt 6 / 20 * Real.sqrt (∑ j, U j k ^ 2)) (
      fun k _ => hv₀_pos.le.trans (hv₀ _ (hμn k) (hμ_nt k)))
      fun k _ => by linarith [hcs k]).trans ?_
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, div_pow,
      show (Real.sqrt 6) ^ 6 = ((Real.sqrt 6) ^ 2) ^ 3 by ring, Real.sq_sqrt (by norm_num)]
    exact (mul_le_mul_of_nonneg_left (hUp.trans (mul_le_mul_of_nonneg_left (hUd.le.trans hW₀_le)
      (by positivity))) (by positivity)).trans_eq (by ring)); refine ⟨μ, hμn, hμ_nt, hprod,
    h2 μ hμn (hUe ▸ hU_det) (6 * Real.sqrt 6 * C / (20 * v₀)) (by positivity) fun k => (by
      rw [← hUe]; refine (matrix_inv_row_sum_bound_of_col_prod 6 (by norm_num) U hU_det C
        (20 * v₀ / Real.sqrt 6) (by positivity) (by positivity) hUp
        (fun k => (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr
          (by linarith [hv₀ _ (hμn k) (hμ_nt k), hcs k])) k).trans_eq ?_
      norm_num; field_simp [show Real.sqrt 6 ≠ 0 from by positivity, hv₀_pos.ne'])⟩
end SingmastersConjecture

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
            (1 / 20 : ℝ) * Real.log (|Algebra.norm ℚ (lam : N)| : ℝ)) :=
by
  have _ := hdegF; have _ := hr1F; have _ := hr2F; have _ := hr1N; have _ := hr2N
  rcases relative_unit_basis_and_regulator_bound F N hwF hwN ι hι_inv hι_norm vPlus
      hv_bij hv_mult hv_Fbij with ⟨μ₀, hμ₀_norm, hW₀_pos, hW₀_le⟩
  let W₀ : Matrix (Fin 6) (Fin 6) ℝ :=
    Matrix.of fun j k =>
      ((vPlus j).mult : ℝ) * Real.log (vPlus j ((μ₀ k : NumberField.RingOfIntegers N) : N))
  have hW₀_ne : W₀.det ≠ 0 := abs_pos.mp hW₀_pos
  rcases exists_hkz_unimodular_basis 6 (by norm_num) W₀ hW₀_ne with ⟨T, hT_det, hU_prod_raw⟩
  let U : Matrix (Fin 6) (Fin 6) ℝ := W₀ * T.map (Int.cast : ℤ → ℝ)
  have hexp : (((6 * (6 - 1) : ℕ) : ℝ) / 4) = (15 : ℝ) / 2 := by norm_num
  have hU_prod :
      ∏ k : Fin 6, Real.sqrt (∑ j : Fin 6, U j k ^ 2) ≤
        ((4 : ℝ) / 3) ^ ((15 : ℝ) / 2) * |U.det| := by
    simpa only [U, hexp] using hU_prod_raw
  have hU_det_abs : |U.det| = |W₀.det| := by
    have hmap : T.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix T := rfl
    have hdetT : (T.map (Int.cast : ℤ → ℝ)).det = (T.det : ℝ) := by
      rw [hmap, ← RingHom.map_det (Int.castRingHom ℝ) T]
      rfl
    have hT_abs : |(T.det : ℝ)| = 1 := by
      rw [← Int.cast_abs, hT_det, Int.cast_one]
    simp only [U, Matrix.det_mul, hdetT, abs_mul, hT_abs, mul_one]
  have hU_det_pos : 0 < |U.det| := by rw [hU_det_abs]; exact hW₀_pos
  have hU_det_ne : U.det ≠ 0 := abs_pos.mp hU_det_pos
  have hU_det_le : |U.det| ≤ 2 * NumberField.Units.regulator N / NumberField.Units.regulator F := by
    rw [hU_det_abs]; exact hW₀_le
  let μ : Fin 6 → (NumberField.RingOfIntegers N)ˣ :=
    fun k => ∏ m : Fin 6, (μ₀ m) ^ (T m k)
  let coeUnitN : (NumberField.RingOfIntegers N)ˣ →* Nˣ :=
    Units.map (algebraMap (NumberField.RingOfIntegers N) N).toMonoidHom
  have hμ_coe : ∀ k : Fin 6,
      ((μ k : NumberField.RingOfIntegers N) : N) =
        ∏ m : Fin 6, ((μ₀ m : NumberField.RingOfIntegers N) : N) ^ (T m k) := by
    intro k
    have h1 : ((μ k : NumberField.RingOfIntegers N) : N) = ((coeUnitN (μ k) : Nˣ) : N) := rfl
    rw [h1]
    simp only [μ, map_prod, map_zpow]
    rw [← Units.coeHom_apply, map_prod]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [Units.coeHom_apply, Units.val_zpow_eq_zpow_val]
    rfl
  have hμ_norm : ∀ k : Fin 6, Algebra.norm F ((μ k : NumberField.RingOfIntegers N) : N) = 1 := by
    intro k
    rw [hμ_coe k, map_prod]
    have hterm : ∀ m : Fin 6,
        Algebra.norm F (((μ₀ m : NumberField.RingOfIntegers N) : N) ^ (T m k)) = 1 := by
      intro m
      apply (algebraMap F N).injective
      rw [hι_norm, map_zpow₀, ← mul_zpow, ← hι_norm, hμ₀_norm m, map_one, one_zpow]
    simp only [hterm, Finset.prod_const_one]
  have hU_eq : U = Matrix.of fun j k =>
      ((vPlus j).mult : ℝ) * Real.log (vPlus j ((μ k : NumberField.RingOfIntegers N) : N)) := by
    ext j k
    simp only [U, W₀, Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply]
    rw [hμ_coe k, map_prod]
    have hv_ne : ∀ m ∈ (Finset.univ : Finset (Fin 6)),
        vPlus j (((μ₀ m : NumberField.RingOfIntegers N) : N) ^ (T m k)) ≠ 0 := by
      intro m _
      have hne : ((μ₀ m : NumberField.RingOfIntegers N) : N) ≠ 0 := by
        intro h0
        exact (μ₀ m).ne_zero (Subtype.ext h0)
      exact (NumberField.InfinitePlace.pos_iff.mpr (zpow_ne_zero (T m k) hne)).ne'
    rw [Real.log_prod hv_ne, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_zpow₀, Real.log_zpow]
    ring
  have hμ_nt : ∀ k : Fin 6, μ k ∉ NumberField.Units.torsion N := by
    intro k htor
    have hcol_zero : ∀ j : Fin 6, U j k = 0 := by
      intro j
      rw [hU_eq, Matrix.of_apply]
      have hv1 : vPlus j ((μ k : NumberField.RingOfIntegers N) : N) = 1 :=
        (NumberField.Units.mem_torsion N).mp htor (vPlus j)
      rw [hv1, Real.log_one, mul_zero]
    exact hU_det_ne (Matrix.det_eq_zero_of_column_eq_zero k hcol_zero)
  rcases relative_norm_one_height_and_delta_reduction F N hdegN ι hι_inv hι_norm vPlus hv_bij with
    ⟨h_part1, h_part2⟩
  have h_l1 : ∀ k : Fin 6,
      20 * absLogHeight ((μ k : NumberField.RingOfIntegers N) : N) =
        ∑ j : Fin 6, |U j k| := by
    intro k
    have hp1 := h_part1 (μ k) (hμ_norm k)
    have hsum_eq : ∑ j : Fin 6, ((vPlus j).mult : ℝ) *
          |Real.log (vPlus j ((μ k : NumberField.RingOfIntegers N) : N))| =
        ∑ j : Fin 6, |U j k| := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hU_eq, Matrix.of_apply, abs_mul, abs_of_nonneg (a := ((vPlus j).mult : ℝ))
        (Nat.cast_nonneg _)]
    rw [hp1, hsum_eq]
    ring
  have h_cs : ∀ k : Fin 6,
      20 * absLogHeight ((μ k : NumberField.RingOfIntegers N) : N) ≤
        Real.sqrt 6 * Real.sqrt (∑ j : Fin 6, U j k ^ 2) := by
    intro k
    rw [h_l1 k]
    have hsq : (∑ j : Fin 6, |U j k|) ^ 2 ≤ 6 * ∑ j : Fin 6, U j k ^ 2 := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 6)))
        (f := fun j => |U j k|)
      simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at h1
      simpa only [Nat.cast_ofNat] using h1
    have hsum_nn : 0 ≤ ∑ j : Fin 6, |U j k| := Finset.sum_nonneg fun j _ => abs_nonneg _
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq hsum_nn, Real.sqrt_mul (by norm_num)] at hsqrt
    exact hsqrt
  have hμ_ge : ∀ k : Fin 6, v₀ ≤ absLogHeight ((μ k : NumberField.RingOfIntegers N) : N) :=
    fun k => hv₀ (μ k) (hμ_norm k) (hμ_nt k)
  have hμ_nn : ∀ k : Fin 6, 0 ≤ absLogHeight ((μ k : NumberField.RingOfIntegers N) : N) :=
    fun k => le_trans hv₀_pos.le (hμ_ge k)
  have hprod_bound :
      ∏ k : Fin 6, absLogHeight ((μ k : NumberField.RingOfIntegers N) : N) ≤
        (6 ^ 3 * ((4 : ℝ) / 3) ^ ((15 : ℝ) / 2) / 20 ^ 6) *
          (2 * NumberField.Units.regulator N / NumberField.Units.regulator F) := by
    have hterm : ∀ k : Fin 6,
        absLogHeight ((μ k : NumberField.RingOfIntegers N) : N) ≤
          (Real.sqrt 6 / 20) * Real.sqrt (∑ j : Fin 6, U j k ^ 2) := by
      intro k
      have hk := h_cs k
      linarith
    have h1 : ∏ k : Fin 6, absLogHeight ((μ k : NumberField.RingOfIntegers N) : N) ≤
        ∏ k : Fin 6, ((Real.sqrt 6 / 20) * Real.sqrt (∑ j : Fin 6, U j k ^ 2)) :=
      Finset.prod_le_prod (fun k _ => hμ_nn k) (fun k _ => hterm k)
    have h2 : ∏ k : Fin 6, ((Real.sqrt 6 / 20) * Real.sqrt (∑ j : Fin 6, U j k ^ 2)) =
        (6 ^ 3 / 20 ^ 6 : ℝ) * ∏ k : Fin 6, Real.sqrt (∑ j : Fin 6, U j k ^ 2) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      rw [div_pow]
      have hsq6 : (Real.sqrt 6) ^ 6 = 6 ^ 3 := by
        calc (Real.sqrt 6) ^ 6 = ((Real.sqrt 6) ^ 2) ^ 3 := by ring
          _ = 6 ^ 3 := by rw [Real.sq_sqrt (by norm_num)]
      rw [hsq6]
    have h3 : (6 ^ 3 / 20 ^ 6 : ℝ) * ∏ k : Fin 6, Real.sqrt (∑ j : Fin 6, U j k ^ 2) ≤
        (6 ^ 3 / 20 ^ 6 : ℝ) * (((4 : ℝ) / 3) ^ ((15 : ℝ) / 2) * |U.det|) :=
      mul_le_mul_of_nonneg_left hU_prod (by positivity)
    have h4 : (6 ^ 3 / 20 ^ 6 : ℝ) * (((4 : ℝ) / 3) ^ ((15 : ℝ) / 2) * |U.det|) ≤
        (6 ^ 3 * ((4 : ℝ) / 3) ^ ((15 : ℝ) / 2) / 20 ^ 6) *
          (2 * NumberField.Units.regulator N / NumberField.Units.regulator F) := by
      have hrearr : (6 ^ 3 / 20 ^ 6 : ℝ) * (((4 : ℝ) / 3) ^ ((15 : ℝ) / 2) * |U.det|) =
          (6 ^ 3 * ((4 : ℝ) / 3) ^ ((15 : ℝ) / 2) / 20 ^ 6) * |U.det| := by ring
      rw [hrearr]
      exact mul_le_mul_of_nonneg_left hU_det_le (by positivity)
    exact h1.trans (h2.le.trans (h3.trans h4))
  let C : ℝ := ((4 : ℝ) / 3) ^ ((15 : ℝ) / 2)
  let c : ℝ := 20 * v₀ / Real.sqrt 6
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hcol_lb : ∀ k : Fin 6, c ≤ Real.sqrt (∑ j : Fin 6, U j k ^ 2) := by
    intro k
    dsimp only [c]
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have h1 : 20 * v₀ ≤ 20 * absLogHeight ((μ k : NumberField.RingOfIntegers N) : N) := by
      linarith [hμ_ge k]
    linarith [h_cs k]
  have hinv_raw := matrix_inv_row_sum_bound_of_col_prod 6 (by norm_num) U hU_det_ne
    C c hC_pos hc_pos hU_prod hcol_lb
  let K : ℝ := 6 * Real.sqrt 6 * ((4 : ℝ) / 3) ^ ((15 : ℝ) / 2) / (20 * v₀)
  have hK_eq : ((6 : ℕ) : ℝ) * C / c = K := by
    dsimp only [C, c, K]
    have hsq6_ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hv₀_ne : v₀ ≠ 0 := hv₀_pos.ne'
    norm_num
    field_simp [hsq6_ne, hv₀_ne]
  have hinv_K : ∀ k : Fin 6, ∑ j : Fin 6, |U⁻¹ k j| ≤ K := by
    intro k
    rw [← hK_eq]
    exact hinv_raw k
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  have hred := h_part2 μ hμ_norm (by rw [← hU_eq]; exact hU_det_ne) K hK_nn
    (by intro k; rw [← hU_eq]; exact hinv_K k)
  exact ⟨μ, hμ_norm, hμ_nt, hprod_bound, hred⟩

end SingmastersConjecture

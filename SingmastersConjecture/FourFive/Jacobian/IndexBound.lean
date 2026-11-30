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
public import SingmastersConjecture.FourFive.Jacobian.IndexBound.TateHeight
public import SingmastersConjecture.FourFive.Jacobian.IndexBound.DescentFreeRank4
public import SingmastersConjecture.FourFive.Jacobian.IndexBound.IntMatrixIndex
public import SingmastersConjecture.FourFive.Jacobian.IndexBound.MinkowskiDetBound

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 1000000 in
-- Ported proof from LEMMA proof graph.
theorem abstract_mordell_weil_index_bound {A : Type*} [AddCommGroup A]
    (P : Fin 4 → A) (h : A → ℝ)
    (C_minus C_plus C_B lam1 D_max : ℝ)
    (hCm : 0 ≤ C_minus) (hCp : 0 ≤ C_plus) (hCB : 0 ≤ C_B)
    (hlam : 0 < lam1) (hDmax : 0 < D_max)
    (hh_nonneg : ∀ x : A, 0 ≤ h x)
    (h_cover : ∀ x : A, ∃ (m : Fin 4 → ℤ) (y : A), x = linComb4 P m + (2 : ℤ) • y)
    (h_indep : ∀ m : Fin 4 → ℤ, (∃ y : A, linComb4 P m = (2 : ℤ) • y) →
      ∀ i : Fin 4, (2 : ℤ) ∣ m i)
    (h_fin : ∀ B : ℝ, {x : A | h x ≤ B}.Finite)
    (h_dup : ∀ x : A, 4 * h x - C_minus ≤ h ((2 : ℕ) • x) ∧
      h ((2 : ℕ) • x) ≤ 4 * h x + C_plus)
    (h_para : ∀ x y : A, h (x + y) + h (x - y) ≤ 2 * h x + 2 * h y + C_B)
    (h_min : ∀ x : A, x ≠ 0 → lam1 ≤ tateHeight h x)
    (h_det : (tateHeightMatrix h P).det ≤ D_max) :
    (∀ (n : ℕ) (x : A), 0 < n → n • x = 0 → x = 0) ∧
    Function.Injective (linComb4 P) ∧
    1 ≤ (linComb4 P).range.index ∧
    ¬ (2 ∣ (linComb4 P).range.index) ∧
    ((linComb4 P).range.index : ℝ) ≤
      32 * Real.sqrt D_max / (Real.pi ^ 2 * lam1 ^ 2) :=
by
  have _ := hDmax
  obtain ⟨hhat_nonneg, hhat_zero, hhat_bounds, hhat_neg, hhat_nsmul, hhat_tri,
      _hB_add, hB_lin, hhat_quad⟩ :=
    tate_height_quadratic_form h C_minus C_plus C_B hCm hCp hCB hh_nonneg h_dup h_para
  obtain ⟨htors, hinj, e, U, hU_det, hU_eq⟩ :=
    mordell_weil_descent_free_rank_four P h (tateHeight h) (C_minus / 3) lam1 hlam
      h_cover h_indep h_fin hhat_nonneg hhat_zero hhat_neg hhat_nsmul hhat_tri
      (fun x => (hhat_bounds x).1) h_min
  set G : AddSubgroup A := (linComb4 P).range
  have hmap_range : AddSubgroup.map e.toAddMonoidHom G =
      (Matrix.toLin' U).toAddMonoidHom.range := by
    ext y
    simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range, G, AddEquiv.coe_toAddMonoidHom]
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      refine ⟨m, ?_⟩
      change Matrix.toLin' U m = e (linComb4 P m)
      rw [Matrix.toLin'_apply]
      exact (hU_eq m).symm
    · rintro ⟨m, hm⟩
      refine ⟨linComb4 P m, ⟨m, rfl⟩, ?_⟩
      rw [hU_eq m]
      exact hm
  have hidx_eq : G.index = ((Matrix.toLin' U).toAddMonoidHom.range).index := by
    rw [← hmap_range]
    exact (AddSubgroup.index_map_of_bijective (f := e.toAddMonoidHom) e.bijective G).symm
  have hidx_real : (G.index : ℝ) = |(U.det : ℝ)| := by
    rw [hidx_eq]
    exact int_matrix_range_index_eq_abs_det U hU_det
  have hU_det_real_ne : (U.det : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hU_det
  have hidx_pos_real : (0 : ℝ) < (G.index : ℝ) := by
    rw [hidx_real]
    exact abs_pos.mpr hU_det_real_ne
  have hidx_ge1 : 1 ≤ G.index := by
    have hne : G.index ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero] at hidx_pos_real
      exact lt_irrefl 0 hidx_pos_real
    omega
  have hodd : ¬ (2 ∣ G.index) := by
    intro h2dvd
    have hfinQ : Finite (A ⧸ G) := AddSubgroup.index_ne_zero_iff_finite.mp (by omega)
    let : Fintype (A ⧸ G) := Fintype.ofFinite (A ⧸ G)
    have hcard : Fintype.card (A ⧸ G) = G.index := by
      rw [← Nat.card_eq_fintype_card, AddSubgroup.index_eq_card]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [← hcard] at h2dvd
    rcases exists_prime_addOrderOf_dvd_card 2 h2dvd with ⟨q, hq_ord⟩
    rcases QuotientAddGroup.mk_surjective q with ⟨x, rfl⟩
    have hq_ne : (x : A ⧸ G) ≠ 0 := by
      intro h0
      rw [h0, addOrderOf_zero] at hq_ord
      omega
    have h2q : (2 : ℕ) • (x : A ⧸ G) = 0 := by
      rw [← hq_ord]
      exact addOrderOf_nsmul_eq_zero _
    have h2x_mem : (2 : ℤ) • x ∈ G := by
      have h2x_nat : (2 : ℕ) • x ∈ G := by
        rw [← QuotientAddGroup.eq_zero_iff]
        simpa using h2q
      rwa [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, natCast_zsmul]
    rcases h2x_mem with ⟨m, hm⟩
    have hdvd2 := h_indep m ⟨x, hm⟩
    let m' : Fin 4 → ℤ := fun i => m i / 2
    have hm_eq : m = (2 : ℤ) • m' := by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, m']
      exact (Int.mul_ediv_cancel' (hdvd2 i)).symm
    have h2sub : (2 : ℕ) • (x - linComb4 P m') = 0 := by
      have h2z : (2 : ℤ) • (x - linComb4 P m') = 0 := by
        rw [smul_sub, ← hm, hm_eq, map_zsmul, sub_self]
      rwa [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, natCast_zsmul] at h2z
    have hx_eq : x = linComb4 P m' :=
      sub_eq_zero.mp (htors 2 (x - linComb4 P m') (by norm_num) h2sub)
    have hx_mem : x ∈ G := ⟨m', hx_eq.symm⟩
    exact hq_ne ((QuotientAddGroup.eq_zero_iff x).mpr hx_mem)
  let v : Fin 4 → A := fun i => e.symm (Pi.single i (1 : ℤ))
  let M_A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j =>
    (tateHeight h (v i + v j) - tateHeight h (v i) - tateHeight h (v j)) / 2
  have hMA_symm : M_A.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, M_A]
    rw [add_comm (v j) (v i)]
    ring
  have hsum_v : ∀ m : Fin 4 → ℤ, (∑ i : Fin 4, m i • v i) = e.symm m := by
    intro m
    apply e.injective
    rw [e.apply_symm_apply, map_sum]
    ext k
    simp only [Finset.sum_apply, map_zsmul, Pi.smul_apply, v, e.apply_symm_apply,
      Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp [Finset.sum_ite_eq]
  have hMA_min : ∀ m : Fin 4 → ℤ, m ≠ 0 →
      lam1 ≤ ∑ i : Fin 4, ∑ j : Fin 4, (m i : ℝ) * (m j : ℝ) * M_A i j := by
    intro m hm
    have hne : (∑ i : Fin 4, m i • v i) ≠ 0 := by
      rw [hsum_v m]
      intro h0
      apply hm
      have := congrArg e h0
      simpa using this
    simp only [M_A, Matrix.of_apply]
    rw [← hhat_quad v m]
    exact h_min _ hne
  obtain ⟨hMA_det_pos, hMA_sqrt⟩ :=
    real_symm_posdef_minkowski_det_bound M_A lam1 hMA_symm hlam hMA_min
  let U_R : Matrix (Fin 4) (Fin 4) ℝ := U.map (Int.cast : ℤ → ℝ)
  have hPj : ∀ j : Fin 4, P j = ∑ i : Fin 4, U i j • v i := by
    intro j
    rw [hsum_v (fun i => U i j)]
    apply e.injective
    rw [e.apply_symm_apply]
    have h1 : linComb4 P (Pi.single j (1 : ℤ)) = P j := by
      simp [linComb4, Pi.single_apply]
    rw [← h1, hU_eq]
    ext i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hMG_eq : tateHeightMatrix h P = Matrix.transpose U_R * M_A * U_R := by
    ext j k
    simp only [tateHeightMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      U_R, Matrix.map_apply, M_A]
    have hlin := hB_lin v (fun i => U i j) (fun i => U i k)
    rw [← hPj j, ← hPj k] at hlin
    rw [hlin]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hUR_det : U_R.det = (U.det : ℝ) := by
    change ((Int.castRingHom ℝ).mapMatrix U).det = Int.castRingHom ℝ U.det
    exact (RingHom.map_det (Int.castRingHom ℝ) U).symm
  have hMG_det : (tateHeightMatrix h P).det = (G.index : ℝ) ^ 2 * M_A.det := by
    rw [hMG_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hUR_det]
    have habs : (U.det : ℝ) ^ 2 = (|(U.det : ℝ)|) ^ 2 := (sq_abs _).symm
    rw [← hidx_real] at habs
    linear_combination M_A.det * habs
  have hbound : (G.index : ℝ) ≤ 32 * Real.sqrt D_max / (Real.pi ^ 2 * lam1 ^ 2) := by
    have hden_pos : (0 : ℝ) < Real.pi ^ 2 * lam1 ^ 2 := by positivity
    have hprod_le : (G.index : ℝ) * (Real.pi ^ 2 * lam1 ^ 2 / 32) ≤ Real.sqrt D_max := by
      calc (G.index : ℝ) * (Real.pi ^ 2 * lam1 ^ 2 / 32)
          ≤ (G.index : ℝ) * Real.sqrt M_A.det :=
            mul_le_mul_of_nonneg_left hMA_sqrt (le_of_lt hidx_pos_real)
        _ = Real.sqrt ((G.index : ℝ) ^ 2) * Real.sqrt M_A.det := by
            rw [Real.sqrt_sq (le_of_lt hidx_pos_real)]
        _ = Real.sqrt ((G.index : ℝ) ^ 2 * M_A.det) :=
            (Real.sqrt_mul (sq_nonneg _) M_A.det).symm
        _ = Real.sqrt (tateHeightMatrix h P).det := by rw [← hMG_det]
        _ ≤ Real.sqrt D_max := Real.sqrt_le_sqrt h_det
    rw [le_div_iff₀ hden_pos]
    linarith only [hprod_le]
  exact ⟨htors, hinj, hidx_ge1, hodd, hbound⟩

end SingmastersConjecture

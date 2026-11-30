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
public import SingmastersConjecture.FourFive.Baker.FieldPairN.Defs

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported monolithic proof from LEMMA proof graph.
theorem f45_integral_basis_and_discr [Fact (Irreducible (polyGs45 ℚ))] :
    IsIntegral ℤ s45 ∧
    IsIntegral ℤ p45 ∧
    |NumberField.discr F45| = 29 ^ 6 * 1009 ^ 3 ∧
    (∀ z : NumberField.RingOfIntegers F45,
      ∃ P : Polynomial ℤ, (25 : F45) * (z : F45) = Polynomial.aeval s45 P) ∧
    Algebra.norm ℚ delta45 = 848569 ∧
    (∀ r : ℤ, r ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) → Irreducible (quadPoly45 r)) :=
by
  let simplicialBasis45 : Fin 10 → F45 := fun i =>
    match i.val with
    | 0 => 1
    | 1 => s45
    | 2 => s45 ^ 2
    | 3 => s45 ^ 3
    | 4 => p45
    | 5 => s45 * p45
    | 6 => s45 ^ 2 * p45
    | 7 => p45 ^ 2
    | 8 => s45 * p45 ^ 2
    | _ => p45 ^ 3
  let mulMatS45 : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 3 => -4 | 0, 6 => 5
    | 1, 0 => 1  | 1, 8 => 5
    | 2, 1 => 1  | 2, 3 => 5 | 2, 9 => 5
    | 3, 2 => 1
    | 4, 3 => -5 | 4, 8 => 4 | 4, 9 => -5
    | 5, 4 => 1  | 5, 6 => 5 | 5, 9 => 4
    | 6, 3 => 3  | 6, 5 => 1
    | 7, 3 => -1 | 7, 8 => 5
    | 8, 6 => 2  | 8, 7 => 1
    | 9, 8 => 1
    | _, _ => 0
  let mulMatP45 : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 3 => 5
    | 1, 6 => 5
    | 2, 8 => 5
    | 3, 9 => 5
    | 4, 0 => 1 | 4, 6 => 4 | 4, 8 => -5
    | 5, 1 => 1 | 5, 3 => 5 | 5, 8 => 4 | 5, 9 => -10
    | 6, 2 => 1 | 6, 9 => 4
    | 7, 4 => 1 | 7, 6 => 5 | 7, 9 => -4
    | 8, 3 => 2 | 8, 5 => 1
    | 9, 6 => 1 | 9, 7 => 1 | 9, 9 => -5
    | _, _ => 0
  have h_gs : s45 ^ 10 - 15 * s45 ^ 8 + 63 * s45 ^ 6 - 55 * s45 ^ 5 - 85 * s45 ^ 4 +
      100 * s45 ^ 3 + 36 * s45 ^ 2 - 45 * s45 - 25 = 0 := by
    have h0 : Polynomial.eval₂ (algebraMap ℚ F45) s45
        (Polynomial.X ^ 10 - 15 * Polynomial.X ^ 8 + 63 * Polynomial.X ^ 6 -
          55 * Polynomial.X ^ 5 - 85 * Polynomial.X ^ 4 + 100 * Polynomial.X ^ 3 +
          36 * Polynomial.X ^ 2 - 45 * Polynomial.X - 25) = 0 :=
      AdjoinRoot.eval₂_root (polyGs45 ℚ)
    simpa only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat] using h0
  have h_p25 : (25 : F45) * p45 =
      -s45 ^ 7 + 14 * s45 ^ 5 - 49 * s45 ^ 3 + 65 * s45 ^ 2 + 36 * s45 - 85 := by
    have hp_def : p45 = (-1 / 25 : F45) * s45 ^ 7 + (14 / 25 : F45) * s45 ^ 5 -
        (49 / 25 : F45) * s45 ^ 3 + (13 / 5 : F45) * s45 ^ 2 +
        (36 / 25 : F45) * s45 - (17 / 5 : F45) := by
      simp only [p45, p45Poly, map_sub, map_add, map_smul, map_pow, Polynomial.aeval_X,
        Polynomial.aeval_C]
      simp only [Algebra.smul_def, map_div₀, map_neg, map_one, map_ofNat]
    rw [hp_def]
    ring
  have h_A : p45 ^ 2 + (5 - 3 * s45 ^ 2) * p45 + (s45 ^ 4 - 5 * s45 ^ 2 + 4) = 0 := by
    have h625 : (625 : F45) * (p45 ^ 2 + (5 - 3 * s45 ^ 2) * p45 + (s45 ^ 4 - 5 * s45 ^ 2 + 4)) =
      0 := by
      have h1 : (625 : F45) * (p45 ^ 2 + (5 - 3 * s45 ^ 2) * p45 + (s45 ^ 4 - 5 * s45 ^ 2 + 4)) =
          (25 * p45) ^ 2 + 25 * (5 - 3 * s45 ^ 2) * (25 * p45) +
          625 * (s45 ^ 4 - 5 * s45 ^ 2 + 4) := by ring
      rw [h1, h_p25]
      linear_combination (s45 ^ 4 - 13 * s45 ^ 2 + 36) * h_gs
    exact (mul_eq_zero.mp h625).resolve_left (by norm_num)
  have h_B : 2 * s45 * p45 ^ 2 + (5 * s45 - s45 ^ 3) * p45 + 5 = 0 := by
    have h625 : (625 : F45) * (2 * s45 * p45 ^ 2 + (5 * s45 - s45 ^ 3) * p45 + 5) = 0 := by
      have h1 : (625 : F45) * (2 * s45 * p45 ^ 2 + (5 * s45 - s45 ^ 3) * p45 + 5) =
          2 * s45 * (25 * p45) ^ 2 + 25 * (5 * s45 - s45 ^ 3) * (25 * p45) + 3125 := by ring
      rw [h1, h_p25]
      linear_combination (2 * s45 ^ 5 - 26 * s45 ^ 3 + 72 * s45 - 125) * h_gs
    exact (mul_eq_zero.mp h625).resolve_left (by norm_num)
  have h_R1 : s45 ^ 4 = -4 + 5 * s45 ^ 2 - 5 * p45 + 3 * s45 ^ 2 * p45 - p45 ^ 2 := by
    linear_combination h_A
  have h_R2 : s45 ^ 3 * p45 = 5 + 5 * s45 * p45 + 2 * s45 * p45 ^ 2 := by
    linear_combination -h_B
  have h_R3 : s45 ^ 2 * p45 ^ 2 = 5 * s45 + 4 * p45 + 5 * p45 ^ 2 + p45 ^ 3 := by
    linear_combination -p45 * h_A - s45 * h_B
  have h_R4 : s45 * p45 ^ 3 = 5 * s45 ^ 2 - 5 * p45 + 4 * s45 * p45 := by
    linear_combination s45 * h_R3 - p45 * h_R2
  have h_R5 : p45 ^ 4 = 5 * s45 ^ 3 - 10 * s45 * p45 + 4 * s45 ^ 2 * p45 - 4 * p45 ^ 2 -
    5 * p45 ^ 3 := by
    linear_combination s45 * h_R4 - p45 * h_R3
  have hsum10 : ∀ (f : Fin 10 → F45),
      ∑ i : Fin 10, f i = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ +
        f ⟨3, by decide⟩ + f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ +
        f ⟨7, by decide⟩ + f ⟨8, by decide⟩ + f ⟨9, by decide⟩ := by
    intro f
    have huniv : (Finset.univ : Finset (Fin 10)) =
        Finset.cons (⟨0, by decide⟩ : Fin 10)
        (Finset.cons (⟨1, by decide⟩ : Fin 10)
        (Finset.cons (⟨2, by decide⟩ : Fin 10)
        (Finset.cons (⟨3, by decide⟩ : Fin 10)
        (Finset.cons (⟨4, by decide⟩ : Fin 10)
        (Finset.cons (⟨5, by decide⟩ : Fin 10)
        (Finset.cons (⟨6, by decide⟩ : Fin 10)
        (Finset.cons (⟨7, by decide⟩ : Fin 10)
        (Finset.cons (⟨8, by decide⟩ : Fin 10)
        ({(⟨9, by decide⟩ : Fin 10)} : Finset (Fin 10))
        (by decide)) (by decide)) (by decide)) (by decide)) (by decide))
        (by decide)) (by decide)) (by decide)) (by decide) := by decide
    rw [huniv]
    simp only [Finset.sum_cons, Finset.sum_singleton]
    ring
  have hcol_s : ∀ j : Fin 10, s45 * simplicialBasis45 j =
      ∑ i : Fin 10, ((mulMatS45 i j : ℤ) : ℚ) • simplicialBasis45 i := by
    intro j
    rw [hsum10]
    fin_cases j <;>
      (dsimp only [simplicialBasis45, mulMatS45, Matrix.of_apply]
       simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
         Algebra.smul_def, map_zero, map_one, map_neg, map_ofNat])
    · ring
    · ring
    · ring
    · linear_combination h_R1
    · ring
    · ring
    · linear_combination h_R2
    · ring
    · linear_combination h_R3
    · linear_combination h_R4
  have hcol_p : ∀ j : Fin 10, p45 * simplicialBasis45 j =
      ∑ i : Fin 10, ((mulMatP45 i j : ℤ) : ℚ) • simplicialBasis45 i := by
    intro j
    rw [hsum10]
    fin_cases j <;>
      (dsimp only [simplicialBasis45, mulMatP45, Matrix.of_apply]
       simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
         Algebra.smul_def, map_zero, map_one, map_neg, map_ofNat])
    · ring
    · ring
    · ring
    · linear_combination h_R2
    · ring
    · ring
    · linear_combination h_R3
    · ring
    · linear_combination h_R4
    · linear_combination h_R5
  let M_O : Submodule ℤ F45 := Submodule.span ℤ (Set.range simplicialBasis45)
  have hB_mem_M : ∀ i : Fin 10, simplicialBasis45 i ∈ M_O := fun i =>
    Submodule.subset_span ⟨i, rfl⟩
  have h1_mem_M : (1 : F45) ∈ M_O := hB_mem_M 0
  have hs_mul_M : ∀ x ∈ M_O, s45 * x ∈ M_O := by
    intro x hx
    rcases (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx with ⟨c, rfl⟩
    rw [Finset.mul_sum]
    refine Submodule.sum_mem M_O fun j _ => ?_
    rw [mul_smul_comm]
    refine Submodule.smul_mem M_O (c j) ?_
    rw [hcol_s j]
    refine Submodule.sum_mem M_O fun i _ => ?_
    rw [Int.cast_smul_eq_zsmul ℚ]
    exact Submodule.smul_mem M_O (mulMatS45 i j) (hB_mem_M i)
  have hp_mul_M : ∀ x ∈ M_O, p45 * x ∈ M_O := by
    intro x hx
    rcases (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx with ⟨c, rfl⟩
    rw [Finset.mul_sum]
    refine Submodule.sum_mem M_O fun j _ => ?_
    rw [mul_smul_comm]
    refine Submodule.smul_mem M_O (c j) ?_
    rw [hcol_p j]
    refine Submodule.sum_mem M_O fun i _ => ?_
    rw [Int.cast_smul_eq_zsmul ℚ]
    exact Submodule.smul_mem M_O (mulMatP45 i j) (hB_mem_M i)
  have hB_mul_M : ∀ j : Fin 10, ∀ x ∈ M_O, simplicialBasis45 j * x ∈ M_O := by
    intro j x hx
    fin_cases j <;> simp only [simplicialBasis45, one_mul, pow_succ, pow_zero, mul_assoc]
    · exact hx
    · exact hs_mul_M x hx
    · exact hs_mul_M _ (hs_mul_M x hx)
    · exact hs_mul_M _ (hs_mul_M _ (hs_mul_M x hx))
    · exact hp_mul_M x hx
    · exact hs_mul_M _ (hp_mul_M x hx)
    · exact hs_mul_M _ (hs_mul_M _ (hp_mul_M x hx))
    · exact hp_mul_M _ (hp_mul_M x hx)
    · exact hs_mul_M _ (hp_mul_M _ (hp_mul_M x hx))
    · exact hp_mul_M _ (hp_mul_M _ (hp_mul_M x hx))
  have hM_mul : ∀ x ∈ M_O, ∀ y ∈ M_O, x * y ∈ M_O := by
    intro x hx y hy
    rcases (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx with ⟨c, rfl⟩
    rw [Finset.sum_mul]
    refine Submodule.sum_mem M_O fun j _ => ?_
    rw [smul_mul_assoc]
    exact Submodule.smul_mem M_O (c j) (hB_mul_M j y hy)
  let S_O : Subalgebra ℤ F45 :=
    { carrier := M_O
      mul_mem' := fun hx hy => hM_mul _ hx _ hy
      one_mem' := h1_mem_M
      add_mem' := fun hx hy => M_O.add_mem hx hy
      zero_mem' := M_O.zero_mem
      algebraMap_mem' := fun n => by
        have h : algebraMap ℤ F45 n = n • (1 : F45) := by
          rw [zsmul_eq_mul, mul_one]; rfl
        rw [h]
        exact M_O.smul_mem n h1_mem_M }
  have hS_fg : (Subalgebra.toSubmodule S_O).FG :=
    Submodule.fg_span (Set.finite_range simplicialBasis45)
  have hB_int : ∀ i : Fin 10, IsIntegral ℤ (simplicialBasis45 i) := fun i =>
    IsIntegral.of_mem_of_fg S_O hS_fg (simplicialBasis45 i) (hB_mem_M i)
  have hs_int : IsIntegral ℤ s45 := hB_int 1
  have hp_int : IsIntegral ℤ p45 := hB_int 4
  have h_aeval_mem_S : ∀ P : Polynomial ℤ, Polynomial.aeval s45 P ∈ S_O := by
    intro P
    refine Polynomial.induction_on' P ?_ ?_
    · intro p q hp hq; rw [map_add]; exact S_O.add_mem hp hq
    · intro n a
      rw [Polynomial.aeval_monomial]
      exact S_O.mul_mem (S_O.algebraMap_mem a) (S_O.pow_mem (hB_mem_M 1) n)
  have h_span_s : ∀ P : Polynomial ℤ, ∃ c : Fin 10 → ℤ,
      Polynomial.aeval s45 P = ∑ i : Fin 10, (c i : F45) * simplicialBasis45 i := by
    intro P
    rcases (Submodule.mem_span_range_iff_exists_fun ℤ).mp (h_aeval_mem_S P) with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul]
  have h_aeval_int : ∀ P : Polynomial ℤ, IsIntegral ℤ (Polynomial.aeval s45 P) := fun P =>
    IsIntegral.of_mem_of_fg S_O hS_fg _ (h_aeval_mem_S P)
  have hdegGs : (polyGs45 ℚ).natDegree = 10 := by
    simp only [polyGs45]; compute_degree!
  have hGs_ne : polyGs45 ℚ ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdegGs; omega
  let pb := AdjoinRoot.powerBasis hGs_ne
  have hfinrank : Module.finrank ℚ F45 = 10 := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hdegGs]
  have hsp_Q : (⊤ : Submodule ℚ F45) ≤ Submodule.span ℚ (Set.range simplicialBasis45) := by
    intro x _
    rw [← pb.basis.sum_repr x]
    refine Submodule.sum_mem _ fun k _ => ?_
    refine Submodule.smul_mem _ _ ?_
    rw [pb.basis_eq_pow, AdjoinRoot.powerBasis_gen]
    change s45 ^ (k : ℕ) ∈ Submodule.span ℚ (Set.range simplicialBasis45)
    have hmem : s45 ^ (k : ℕ) = Polynomial.aeval s45 (Polynomial.X ^ (k : ℕ) : Polynomial ℤ) := by
      simp [map_pow]
    rw [hmem]
    rcases h_span_s (Polynomial.X ^ (k : ℕ)) with ⟨c, hc⟩
    rw [hc]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hsmul : (c i : F45) * simplicialBasis45 i = ((c i : ℤ) : ℚ) • simplicialBasis45 i := by
      rw [Algebra.smul_def, map_intCast]
    rw [hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b : Module.Basis (Fin 10) ℚ F45 :=
    basisOfTopLeSpanOfCardEqFinrank simplicialBasis45 hsp_Q (by rw [Fintype.card_fin, hfinrank])
  have hb : ∀ i : Fin 10, b i = simplicialBasis45 i := fun i =>
    congrFun (coe_basisOfTopLeSpanOfCardEqFinrank simplicialBasis45 hsp_Q
      (by rw [Fintype.card_fin, hfinrank])) i
  have hMs : Algebra.leftMulMatrix b s45 = (Int.castRingHom ℚ).mapMatrix mulMatS45 := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, hb j, hcol_s j, RingHom.mapMatrix_apply,
      Matrix.map_apply, eq_intCast]
    have hrew : (∑ r : Fin 10, ((mulMatS45 r j : ℤ) : ℚ) • simplicialBasis45 r) =
        ∑ r : Fin 10, ((mulMatS45 r j : ℤ) : ℚ) • b r :=
      Finset.sum_congr rfl fun r _ => by rw [hb r]
    rw [hrew, b.repr_sum_self]
  have hMp : Algebra.leftMulMatrix b p45 = (Int.castRingHom ℚ).mapMatrix mulMatP45 := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, hb j, hcol_p j, RingHom.mapMatrix_apply,
      Matrix.map_apply, eq_intCast]
    have hrew : (∑ r : Fin 10, ((mulMatP45 r j : ℤ) : ℚ) • simplicialBasis45 r) =
        ∑ r : Fin 10, ((mulMatP45 r j : ℤ) : ℚ) • b r :=
      Finset.sum_congr rfl fun r _ => by rw [hb r]
    rw [hrew, b.repr_sum_self]
  let P0 : Polynomial ℤ :=
    -Polynomial.X ^ 7 + 14 * Polynomial.X ^ 5 - 49 * Polynomial.X ^ 3 +
    65 * Polynomial.X ^ 2 + 36 * Polynomial.X - 85
  let Pp2 : Polynomial ℤ :=
    25 * (-Polynomial.X ^ 4 + 5 * Polynomial.X ^ 2 - 4) + (3 * Polynomial.X ^ 2 - 5) * P0
  let Pp3 : Polynomial ℤ :=
    (Polynomial.X ^ 2 - 5) * Pp2 - 4 * P0 - 125 * Polynomial.X
  have hP0 : Polynomial.aeval s45 P0 = (25 : F45) * p45 := by
    simp only [P0, map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat, Polynomial.aeval_X]
    exact h_p25.symm
  have hPp2 : Polynomial.aeval s45 Pp2 = (25 : F45) * p45 ^ 2 := by
    simp only [Pp2, map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat, Polynomial.aeval_X, hP0]
    linear_combination -25 * h_A
  have hPp3 : Polynomial.aeval s45 Pp3 = (25 : F45) * p45 ^ 3 := by
    simp only [Pp3, map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_X, hP0, hPp2]
    linear_combination 25 * h_R3
  let P_basis : Fin 10 → Polynomial ℤ := fun i =>
    match i.val with
    | 0 => 25
    | 1 => 25 * Polynomial.X
    | 2 => 25 * Polynomial.X ^ 2
    | 3 => 25 * Polynomial.X ^ 3
    | 4 => P0
    | 5 => Polynomial.X * P0
    | 6 => Polynomial.X ^ 2 * P0
    | 7 => Pp2
    | 8 => Polynomial.X * Pp2
    | _ => Pp3
  have hP_basis : ∀ i : Fin 10, (25 : F45) * simplicialBasis45 i =
    Polynomial.aeval s45 (P_basis i) := by
    intro i
    fin_cases i <;>
      (dsimp only [simplicialBasis45, P_basis]
       simp only [map_mul, map_pow, map_ofNat, Polynomial.aeval_X, hP0, hPp2, hPp3]
       try ring)
  have h_discr_b : Algebra.discr ℚ simplicialBasis45 = 29 ^ 6 * 1009 ^ 3 := by
    let M_S2 : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of fun i j =>
      match i.val, j.val with
      | 0, 2 => -4 | 0, 3 => 15 | 0, 5 => 5 | 1, 3 => -4 | 1, 6 => 15 | 1, 7 => 5 | 2, 0 => 1
      | 2, 2 => 5 | 2, 8 => 10 | 3, 1 => 1 | 3, 3 => 5 | 3, 9 => 5 | 4, 2 => -5 | 4, 6 => 8
      | 4, 7 => 4 | 4, 8 => -5 | 5, 3 => 10 | 5, 5 => 5 | 5, 8 => 8 | 5, 9 => -5 | 6, 2 => 3
      | 6, 4 => 1 | 6, 6 => 5 | 6, 9 => 4 | 7, 2 => -1 | 7, 6 => 10 | 7, 7 => 5 | 8, 3 => 5
      | 8, 5 => 2 | 8, 8 => 5 | 9, 6 => 2 | 9, 7 => 1
      | _, _ => 0
    have hM_S2 : mulMatS45 * mulMatS45 = M_S2 := by decide
    let M_S3 : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of fun i j =>
      match i.val, j.val with
      | 0, 1 => -4 | 0, 2 => 15 | 0, 3 => -20 | 0, 4 => 5 | 0, 6 => 25 | 1, 2 => -4 | 1, 3 => 40
      | 1, 5 => 15 | 1, 8 => 25 | 2, 1 => 5 | 2, 3 => 21 | 2, 6 => 25 | 2, 7 => 10 | 2, 9 => 25
      | 3, 0 => 1 | 3, 2 => 5 | 3, 8 => 10 | 4, 1 => -5 | 4, 3 => -5 | 4, 5 => 8 | 4, 6 => -10
      | 4, 7 => -5 | 4, 8 => 20 | 4, 9 => -25 | 5, 2 => 10 | 5, 4 => 5 | 5, 6 => 41 | 5, 7 => 8
      | 5, 8 => -5 | 5, 9 => 20 | 6, 1 => 3 | 6, 3 => 25 | 6, 5 => 5 | 6, 8 => 8 | 6, 9 => 10
      | 7, 1 => -1 | 7, 3 => 20 | 7, 5 => 10 | 7, 8 => 25 | 7, 9 => -5 | 8, 2 => 5 | 8, 4 => 2
      | 8, 6 => 20 | 8, 7 => 5 | 8, 9 => 8 | 9, 3 => 5 | 9, 5 => 2 | 9, 8 => 5
      | _, _ => 0
    have hM_S3 : mulMatS45 * M_S2 = M_S3 := by decide
    let M_SP : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of fun i j =>
      match i.val, j.val with
      | 0, 2 => 5 | 1, 3 => 15 | 1, 5 => 5 | 2, 6 => 10 | 2, 7 => 5 | 3, 8 => 5 | 4, 3 => 8
      | 4, 5 => 4 | 4, 6 => -5 | 4, 7 => -5 | 5, 0 => 1 | 5, 2 => 5 | 5, 6 => 8 | 5, 7 => 4
      | 5, 8 => -5 | 6, 1 => 1 | 6, 3 => 5 | 6, 8 => 4 | 6, 9 => 5 | 7, 3 => 10 | 7, 5 => 5
      | 7, 9 => -5 | 8, 2 => 2 | 8, 4 => 1 | 8, 6 => 5 | 8, 9 => 4 | 9, 3 => 2 | 9, 5 => 1
      | _, _ => 0
    have hM_SP : mulMatS45 * mulMatP45 = M_SP := by decide
    let M_S2P : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of fun i j =>
      match i.val, j.val with
      | 0, 1 => 5 | 0, 3 => 25 | 0, 9 => 25 | 1, 2 => 15 | 1, 4 => 5 | 1, 6 => 25 | 1, 9 => 20
      | 2, 3 => 25 | 2, 5 => 10 | 2, 8 => 25 | 3, 6 => 10 | 3, 7 => 5 | 4, 2 => 8 | 4, 3 => -10
      | 4, 4 => 4 | 4, 5 => -5 | 4, 6 => 20 | 4, 8 => -25 | 4, 9 => 16 | 5, 1 => 5 | 5, 3 => 41
      | 5, 5 => 8 | 5, 6 => -5 | 5, 7 => -5 | 5, 8 => 20 | 5, 9 => 25 | 6, 0 => 1 | 6, 2 => 5
      | 6, 6 => 8 | 6, 7 => 4 | 6, 8 => 10 | 7, 2 => 10 | 7, 4 => 5 | 7, 6 => 25 | 7, 8 => -5
      | 7, 9 => 20 | 8, 1 => 2 | 8, 3 => 20 | 8, 5 => 5 | 8, 8 => 8 | 8, 9 => 5 | 9, 2 => 2
      | 9, 4 => 1 | 9, 6 => 5 | 9, 9 => 4
      | _, _ => 0
    have hM_S2P : mulMatS45 * M_SP = M_S2P := by decide
    let M_P2 : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of fun i j =>
      match i.val, j.val with
      | 0, 9 => 25 | 1, 2 => 5 | 1, 9 => 20 | 2, 3 => 10 | 2, 5 => 5 | 3, 6 => 5 | 3, 7 => 5
      | 3, 9 => -25 | 4, 2 => 4 | 4, 3 => -5 | 4, 5 => -5 | 4, 9 => 16 | 5, 3 => 8 | 5, 5 => 4
      | 5, 6 => -5 | 5, 7 => -10 | 5, 9 => 75 | 6, 6 => 4 | 6, 7 => 4 | 6, 8 => 5 | 6, 9 => -20
      | 7, 0 => 1 | 7, 2 => 5 | 7, 7 => -4 | 7, 8 => -5 | 7, 9 => 40 | 8, 1 => 1 | 8, 3 => 5
      | 8, 8 => 4 | 9, 2 => 1 | 9, 4 => 1 | 9, 7 => -5 | 9, 9 => 25
      | _, _ => 0
    have hM_P2 : mulMatP45 * mulMatP45 = M_P2 := by decide
    let M_SP2 : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of fun i j =>
      match i.val, j.val with
      | 0, 8 => 25 | 1, 1 => 5 | 1, 3 => 25 | 1, 8 => 20 | 1, 9 => 25 | 2, 2 => 10 | 2, 4 => 5
      | 2, 6 => 25 | 2, 9 => 20 | 3, 3 => 10 | 3, 5 => 5 | 4, 1 => 4 | 4, 2 => -5 | 4, 3 => 20
      | 4, 4 => -5 | 4, 6 => -25 | 4, 8 => 16 | 5, 2 => 8 | 5, 3 => -5 | 5, 4 => 4 | 5, 5 => -5
      | 5, 6 => 20 | 5, 8 => 25 | 5, 9 => 16 | 6, 3 => 8 | 6, 5 => 4 | 6, 6 => 10 | 6, 7 => 5
      | 7, 1 => 5 | 7, 3 => 25 | 7, 6 => -5 | 7, 7 => -5 | 7, 8 => 20 | 7, 9 => 25 | 8, 0 => 1
      | 8, 2 => 5 | 8, 6 => 8 | 8, 7 => 4 | 8, 8 => 5 | 9, 1 => 1 | 9, 3 => 5 | 9, 8 => 4
      | _, _ => 0
    have hM_SP2 : mulMatS45 * M_P2 = M_SP2 := by decide
    let M_P3 : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of fun i j =>
      match i.val, j.val with
      | 0, 6 => 25 | 0, 7 => 25 | 0, 9 => -125 | 1, 6 => 20 | 1, 7 => 20 | 1, 8 => 25
      | 1, 9 => -100 | 2, 1 => 5 | 2, 3 => 25 | 2, 8 => 20 | 3, 2 => 5 | 3, 4 => 5 | 3, 7 => -25
      | 3, 9 => 125 | 4, 1 => -5 | 4, 3 => -25 | 4, 6 => 16 | 4, 7 => 16 | 4, 9 => -55
      | 5, 1 => 4 | 5, 2 => -5 | 5, 3 => 20 | 5, 4 => -10 | 5, 6 => 25 | 5, 7 => 75 | 5, 8 => 16
      | 5, 9 => -355 | 6, 2 => 4 | 6, 3 => 10 | 6, 4 => 4 | 6, 5 => 5 | 6, 7 => -20 | 6, 9 => 100
      | 7, 3 => -5 | 7, 4 => -4 | 7, 5 => -5 | 7, 6 => 20 | 7, 7 => 40 | 7, 8 => 25
      | 7, 9 => -184 | 8, 3 => 8 | 8, 5 => 4 | 8, 6 => 5 | 8, 9 => 25 | 9, 0 => 1 | 9, 4 => -5
      | 9, 6 => 4 | 9, 7 => 25 | 9, 9 => -105
      | _, _ => 0
    have hM_P3 : mulMatP45 * M_P2 = M_P3 := by decide
    let M_B : Fin 10 → Matrix (Fin 10) (Fin 10) ℤ := fun i =>
      match i.val with
      | 0 => 1
      | 1 => mulMatS45
      | 2 => M_S2
      | 3 => M_S3
      | 4 => mulMatP45
      | 5 => M_SP
      | 6 => M_S2P
      | 7 => M_P2
      | 8 => M_SP2
      | _ => M_P3
    have hMB_eq : ∀ i : Fin 10,
        Algebra.leftMulMatrix b (simplicialBasis45 i) = (Int.castRingHom ℚ).mapMatrix (M_B i) := by
      intro i
      fin_cases i <;>
        (dsimp only [simplicialBasis45, M_B]
         rw [← hM_S3, ← hM_S2P, ← hM_SP2, ← hM_P3, ← hM_S2, ← hM_SP, ← hM_P2]
         simp only [pow_succ, pow_zero, one_mul, map_one, map_mul, hMs, hMp, mul_assoc])
    let T_exp : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of fun i j =>
      match i.val, j.val with
      | 0, 0 => 10  | 0, 1 => 0   | 0, 2 => 30  | 0, 3 => 0    | 0, 4 => -5  | 0, 5 =>
        0   | 0, 6 => 32   | 0, 7 => 33   | 0, 8 => 25   | 0, 9 => -65
      | 1, 0 => 0   | 1, 1 => 30  | 1, 2 => 0   | 1, 3 => 198  | 1, 4 => 0   | 1, 5 =>
        32  | 1, 6 => 100  | 1, 7 => 25   | 1, 8 => 80   | 1, 9 => 175
      | 2, 0 => 30  | 2, 1 => 0   | 2, 2 => 198 | 2, 3 => 275  | 2, 4 => 32  | 2, 5 =>
        100 | 2, 6 => 320  | 2, 7 => 80   | 2, 8 => 450  | 2, 9 => 128
      | 3, 0 => 0   | 3, 1 => 198 | 3, 2 => 275 | 3, 3 => 1590 | 3, 4 => 100 | 3, 5 =>
        320 | 3, 6 => 1550 | 3, 7 => 450  | 3, 8 => 656  | 3, 9 => 1230
      | 4, 0 => -5  | 4, 1 => 0   | 4, 2 => 32  | 4, 3 => 100  | 4, 4 => 33  | 4, 5 =>
        25  | 4, 6 => 80   | 4, 7 => -65  | 4, 8 => 175  | 4, 9 => 321
      | 5, 0 => 0   | 5, 1 => 32  | 5, 2 => 100 | 5, 3 => 320  | 5, 4 => 25  | 5, 5 =>
        80  | 5, 6 => 450  | 5, 7 => 175  | 5, 8 => 128  | 5, 9 => 95
      | 6, 0 => 32  | 6, 1 => 100 | 6, 2 => 320 | 6, 3 => 1550 | 6, 4 => 80  | 6, 5 =>
        450 | 6, 6 => 656  | 6, 7 => 128  | 6, 8 => 1230 | 6, 9 => 695
      | 7, 0 => 33  | 7, 1 => 25  | 7, 2 => 80  | 7, 3 => 450  | 7, 4 => -65 | 7, 5 =>
        175 | 7, 6 => 128  | 7, 7 => 321  | 7, 8 => 95   | 7, 9 => -775
      | 8, 0 => 25  | 8, 1 => 80  | 8, 2 => 450 | 8, 3 => 656  | 8, 4 => 175 | 8, 5 =>
        128 | 8, 6 => 1230 | 8, 7 => 95   | 8, 8 => 695  | 8, 9 => 1425
      | 9, 0 => -65 | 9, 1 => 175 | 9, 2 => 128 | 9, 3 => 1230 | 9, 4 => 321 | 9, 5 =>
        95  | 9, 6 => 695  | 9, 7 => -775 | 9, 8 => 1425 | 9, 9 => 3603
      | _, _ => 0
    let L_int : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of fun i j =>
      match i.val, j.val with
      | 0, 0 => 1
      | 1, 1 => 1
      | 2, 0 => -3     | 2, 2 => 1
      | 3, 0 => 4125   | 3, 1 => -3564   | 3, 2 => -1375   | 3, 3 => 540
      | 4, 0 => 650885 | 4, 1 => 140250  | 4, 2 => -141896 | 4, 3 => -21250 | 4, 4 => 450394
      | 5, 0 => 55875  | 5, 1 => 53570   | 5, 2 => -12600  | 5, 3 => -13626 | 5, 4 =>
        36150  | 5, 5 => 34089
      | 6, 0 => 58821  | 6, 1 => -31500  | 6, 2 => -22790  | 6, 3 => 1750   | 6, 4 =>
        11270  | 6, 5 => 3875  | 6, 6 => 4745
      | 7, 0 => 310386 | 7, 1 => -173625 | 7, 2 => -120434 | 7, 3 => 11800  | 7, 4 =>
        66686  | 7, 5 => 15050 | 7, 6 => 23132 | 7, 7 => 3102
      | 8, 0 => 27550  | 8, 1 => 22980   | 8, 2 => -14950  | 8, 3 => -6692  | 8, 4 =>
        37550  | 8, 5 => 10038 | 8, 6 => -2625 | 8, 7 => 10500 | 8, 8 => 3930
      | 9, 0 => 1190   | 9, 1 => 1700    | 9, 2 => -726    | 9, 3 => -500   | 9, 4 =>
        2494   | 9, 5 => 750   | 9, 6 => -345  | 9, 7 => 980   | 9, 8 => 250  | 9, 9 => 80
      | _, _ => 0
    let U_int : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of fun i j =>
      match i.val, j.val with
      | 0, 0 => 10 | 0, 2 => 30  | 0, 4 => -5      | 0, 6 => 32       | 0, 7 => 33        | 0,
        8 => 25        | 0, 9 => -65
      | 1, 1 => 30 | 1, 3 => 198 | 1, 5 => 32      | 1, 6 => 100      | 1, 7 => 25        | 1,
        8 => 80        | 1, 9 => 175
      | 2, 2 => 108 | 2, 3 => 275 | 2, 4 => 47     | 2, 5 => 100      | 2, 6 => 224       | 2,
        7 => -19       | 2, 8 => 375       | 2, 9 => 323
      | 3, 3 => -225197 | 3, 4 => -10625 | 3, 5 => -78748 | 3, 6 => 172600 | 3, 7 =>
        180025 | 3, 8 => -446505 | 3, 9 => -403625
      | 4, 4 => 4942905 | 4, 5 => -5241750 | 4, 6 => -7459380 | 4, 7 => -25204335 | 4,
        8 => 28517875 | 4, 9 => 82512511
      | 5, 5 => -275210 | 5, 6 => 224750 | 5, 7 => -340750 | 5, 8 => 1763461 | 5, 9 => 2212700
      | 6, 6 => -89958 | 6, 7 => 670828 | 6, 8 => -1852375 | 6, 9 => -2816915
      | 7, 7 => 3833191 | 7, 8 => -10241350 | 7, 9 => -14952371
      | 8, 8 => -234088 | 8, 9 => 731525
      | 9, 9 => 29261
      | _, _ => 0
    have h_trace_mat_eq :
        (Matrix.of fun i j : Fin 10 => (M_B i * M_B j).trace) = T_exp := by decide
    have h_trace_eq : ∀ i j : Fin 10, (M_B i * M_B j).trace = T_exp i j := fun i j =>
      congrFun (congrFun h_trace_mat_eq i) j
    have h_trace_mat : Algebra.traceMatrix ℚ simplicialBasis45 =
        (Int.castRingHom ℚ).mapMatrix T_exp := by
      ext i j
      simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, RingHom.mapMatrix_apply,
        Matrix.map_apply, eq_intCast]
      rw [Algebra.trace_eq_matrix_trace b, map_mul, hMB_eq i, hMB_eq j, ← map_mul]
      simp only [Matrix.trace, Matrix.diag_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        eq_intCast, ← Int.cast_sum]
      exact congrArg Int.cast (h_trace_eq i j)
    have hLT : L_int * T_exp = U_int := by decide
    have hL_tri : L_int.BlockTriangular OrderDual.toDual := by
      have h0 : (Matrix.of fun i j : Fin 10 => if i < j then L_int i j else 0) = 0 := by decide
      intro i j hij
      have h := congrFun (congrFun h0 i) j
      simpa [show i < j from hij] using h
    have hU_tri : U_int.BlockTriangular id := by
      have h0 : (Matrix.of fun i j : Fin 10 => if j < i then U_int i j else 0) = 0 := by decide
      intro i j hij
      have h := congrFun (congrFun h0 i) j
      simpa [show j < i from hij] using h
    have hL_det_ne : (∏ i : Fin 10, L_int i i) ≠ 0 := by decide
    have hU_det_eq : (∏ i : Fin 10, U_int i i) = (∏ i : Fin 10, L_int i i) *
      (29 ^ 6 * 1009 ^ 3) := by
      decide
    have hdet_T : T_exp.det = 29 ^ 6 * 1009 ^ 3 := by
      have hdm := congrArg Matrix.det hLT
      rw [Matrix.det_mul, Matrix.det_of_isLowerTriangular L_int hL_tri,
        Matrix.det_of_isUpperTriangular hU_tri] at hdm
      exact mul_left_cancel₀ hL_det_ne (hdm.trans hU_det_eq)
    rw [Algebra.discr_def, h_trace_mat, ← RingHom.map_det, hdet_T]
    norm_num
  have h_delta_norm : Algebra.norm ℚ delta45 = 848569 := by
    let M_delta_exp : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of fun i j =>
      match i.val, j.val with
      | 0, 2 => -4 | 0, 3 => -5 | 0, 5 => 5
      | 1, 3 => -4 | 1, 6 => -5 | 1, 7 => 5
      | 2, 0 => 1  | 2, 2 => 5  | 2, 8 => -10
      | 3, 1 => 1  | 3, 3 => 5  | 3, 9 => -15
      | 4, 0 => -4 | 4, 2 => -5 | 4, 6 => -8  | 4, 7 => 4 | 4, 8 => 15
      | 5, 1 => -4 | 5, 3 => -10 | 5, 5 => 5  | 5, 8 => -8 | 5, 9 => 35
      | 6, 2 => -1 | 6, 4 => 1  | 6, 6 => 5   | 6, 9 => -12
      | 7, 2 => -1 | 7, 4 => -4 | 7, 6 => -10 | 7, 7 => 5 | 7, 9 => 16
      | 8, 3 => -3 | 8, 5 => -2 | 8, 8 => 5
      | 9, 6 => -2 | 9, 7 => -3 | 9, 9 => 20
      | _, _ => 0
    have hM_delta_eq : mulMatS45 * mulMatS45 - 4 • mulMatP45 = M_delta_exp := by decide
    have hM_delta_left : Algebra.leftMulMatrix b delta45 =
        (Int.castRingHom ℚ).mapMatrix M_delta_exp := by
      rw [← hM_delta_eq]
      simp only [delta45, map_sub, map_mul, map_ofNat, sq, hMs, hMp]
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.map_apply, eq_intCast, Matrix.ofNat_apply]
      simp [Finset.sum_ite_eq]
    let σ : Equiv.Perm (Fin 10) := Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 4 6
    have hσ_sign : Equiv.Perm.sign σ = -1 := by
      simp only [σ, map_mul,
        Equiv.Perm.sign_swap (show (0 : Fin 10) ≠ 2 by decide),
        Equiv.Perm.sign_swap (show (1 : Fin 10) ≠ 3 by decide),
        Equiv.Perm.sign_swap (show (4 : Fin 10) ≠ 6 by decide)]
      decide
    let Ld_int : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of fun i j =>
      match i.val, j.val with
      | 0, 0 => 1
      | 1, 1 => 1
      | 2, 2 => 1
      | 3, 3 => 1
      | 4, 2 => -4   | 4, 3 => 5     | 4, 4 => 16
      | 5, 1 => 8    | 5, 3 => 5     | 5, 5 => 2
      | 6, 0 => 64   | 6, 1 => -240  | 6, 2 => 60   | 6, 3 => -225 | 6, 5 => -60  | 6, 6 => 16
      | 7, 0 => 860  | 7, 1 => 1760  | 7, 2 => -440 | 7, 3 => 1650 | 7, 4 => 3988 | 7,
        5 => 440  | 7, 6 => 215 | 7, 7 => 997
      | 8, 0 => 1200 | 8, 1 => 18452 | 8, 2 => 1025 | 8, 3 => -320 | 8, 4 => 320  | 8,
        5 => 4613 | 8, 6 => 300 | 8, 7 => 80   | 8, 8 => 14095
      | 9, 0 => 2620 | 9, 1 => 10500 | 9, 2 => 365  | 9, 3 => 500  | 9, 4 => 6692 | 9,
        5 => 2625 | 9, 6 => 655 | 9, 7 => 1673 | 9, 8 => 7475 | 9, 9 => 4495
      | _, _ => 0
    let Ud_int : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of fun i j =>
      match i.val, j.val with
      | 0, 0 => 1  | 0, 2 => 5  | 0, 8 => -10
      | 1, 1 => 1  | 1, 3 => 5  | 1, 9 => -15
      | 2, 2 => -4 | 2, 3 => -5 | 2, 5 => 5
      | 3, 3 => -4 | 3, 6 => -5 | 3, 7 => 5
      | 4, 4 => 16 | 4, 5 => -20 | 4, 6 => 55  | 4, 7 => 25    | 4, 9 => -192
      | 5, 5 => 10 | 5, 6 => -25 | 5, 7 => 25  | 5, 8 => -16   | 5, 9 => -50
      | 6, 6 => 997 | 6, 7 => -1061 | 6, 8 => 80 | 6, 9 => 1500
      | 7, 7 => 14095 | 7, 8 => -8895 | 7, 9 => -42904
      | 8, 8 => 26071 | 8, 9 => -117885
      | 9, 9 => -29261
      | _, _ => 0
    have hLd_mul : Ld_int * (M_delta_exp.submatrix σ id) = Ud_int := by decide
    have hLd_tri : Ld_int.BlockTriangular OrderDual.toDual := by
      have h0 : (Matrix.of fun i j : Fin 10 => if i < j then Ld_int i j else 0) = 0 := by decide
      intro i j hij
      have h := congrFun (congrFun h0 i) j
      simpa [show i < j from hij] using h
    have hUd_tri : Ud_int.BlockTriangular id := by
      have h0 : (Matrix.of fun i j : Fin 10 => if j < i then Ud_int i j else 0) = 0 := by decide
      intro i j hij
      have h := congrFun (congrFun h0 i) j
      simpa [show j < i from hij] using h
    have hLd_det_ne : (∏ i : Fin 10, Ld_int i i) ≠ 0 := by decide
    have hUd_det_eq : (∏ i : Fin 10, Ud_int i i) = (∏ i : Fin 10, Ld_int i i) * (-848569) :=
      by decide
    have hdet_delta : M_delta_exp.det = 848569 := by
      have hdm := congrArg Matrix.det hLd_mul
      rw [Matrix.det_mul, Matrix.det_of_isLowerTriangular Ld_int hLd_tri,
        Matrix.det_of_isUpperTriangular hUd_tri, Matrix.det_permute σ M_delta_exp, hσ_sign] at hdm
      have h1 : (∏ i : Fin 10, Ld_int i i) * (-M_delta_exp.det) =
          (∏ i : Fin 10, Ld_int i i) * (-848569) := by
        simpa using hdm.trans hUd_det_eq
      have h2 : -M_delta_exp.det = -848569 := mul_left_cancel₀ hLd_det_ne h1
      omega
    rw [Algebra.norm_eq_matrix_det b delta45, hM_delta_left, ← RingHom.map_det, hdet_delta]
    norm_num
  clear hMs hMp hcol_s hcol_p hsum10 h_R1 h_R2 h_R3 h_R4 h_R5 h_A h_B h_p25 h_gs
    hs_mul_M hp_mul_M hB_mul_M hM_mul hS_fg h_aeval_mem_S h1_mem_M hB_mem_M S_O M_O
    hPp2 hPp3 mulMatS45 mulMatP45
  have hgsZ_monic : (polyGs45 ℤ).Monic := by
    have heq : polyGs45 ℤ = Polynomial.X ^ 10 +
        (-(15 : Polynomial ℤ) * Polynomial.X ^ 8 + 63 * Polynomial.X ^ 6 -
         55 * Polynomial.X ^ 5 - 85 * Polynomial.X ^ 4 + 100 * Polynomial.X ^ 3 +
         36 * Polynomial.X ^ 2 - 45 * Polynomial.X - 25) := by
      simp only [polyGs45]; ring
    rw [heq]
    refine (Polynomial.monic_X_pow 10).add_of_left ?_
    calc (-(15 : Polynomial ℤ) * Polynomial.X ^ 8 + 63 * Polynomial.X ^ 6 -
          55 * Polynomial.X ^ 5 - 85 * Polynomial.X ^ 4 + 100 * Polynomial.X ^ 3 +
          36 * Polynomial.X ^ 2 - 45 * Polynomial.X - 25).degree
        ≤ 8 := by compute_degree!
      _ < (Polynomial.X ^ 10 : Polynomial ℤ).degree := by
          rw [Polynomial.degree_X_pow]; norm_num
  have hgsZ_deg : (polyGs45 ℤ).natDegree = 10 := by simp only [polyGs45]; compute_degree!
  have hgsZ_map_Q : (polyGs45 ℤ).map (Int.castRingHom ℚ) = polyGs45 ℚ := by
    simp only [polyGs45, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
  have hgsZ_aeval : Polynomial.aeval s45 (polyGs45 ℤ) = 0 := by
    have h := Polynomial.aeval_map_algebraMap ℚ s45 (polyGs45 ℤ)
    change Polynomial.aeval s45 ((polyGs45 ℤ).map (Int.castRingHom ℚ)) =
      Polynomial.aeval s45 (polyGs45 ℤ) at h
    rw [← h, hgsZ_map_Q, Polynomial.aeval_def]
    exact AdjoinRoot.eval₂_root (polyGs45 ℚ)
  have h_dvd_of_aeval_zero : ∀ P : Polynomial ℤ, Polynomial.aeval s45 P = 0 → polyGs45 ℤ ∣ P := by
    intro P hP
    have hdiv := Polynomial.modByMonic_add_div P (polyGs45 ℤ)
    set R := P %ₘ polyGs45 ℤ
    set Q := P /ₘ polyGs45 ℤ
    have hR0 : Polynomial.aeval s45 R = 0 := by
      have := congrArg (Polynomial.aeval s45) hdiv
      rw [map_add, map_mul, hgsZ_aeval, zero_mul, add_zero, hP] at this
      exact this
    let RQ := R.map (Int.castRingHom ℚ)
    have hRQ0 : Polynomial.aeval s45 RQ = 0 := by
      have h := Polynomial.aeval_map_algebraMap ℚ s45 R
      change Polynomial.aeval s45 RQ = Polynomial.aeval s45 R at h
      rw [h, hR0]
    have hdvdQ : polyGs45 ℚ ∣ RQ := by
      rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
      exact hRQ0
    have hRQ_zero : RQ = 0 := by
      by_contra hne
      have hR_ne : R ≠ 0 := fun h0 => hne (by simp [RQ, h0])
      have hle : (polyGs45 ℚ).natDegree ≤ RQ.natDegree := Polynomial.natDegree_le_of_dvd hdvdQ hne
      have hdeg_eq : RQ.natDegree = R.natDegree :=
        Polynomial.natDegree_map_eq_of_injective Int.cast_injective R
      have hlt : R.degree < (polyGs45 ℤ).degree := Polynomial.degree_modByMonic_lt P hgsZ_monic
      rw [Polynomial.degree_eq_natDegree hR_ne,
        Polynomial.degree_eq_natDegree hgsZ_monic.ne_zero] at hlt
      have hlt_nat : R.natDegree < (polyGs45 ℤ).natDegree := WithBot.coe_lt_coe.mp hlt
      omega
    have hR_zero : R = 0 := by
      apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      simpa [RQ] using hRQ_zero
    rw [hR_zero, zero_add] at hdiv
    exact ⟨Q, hdiv.symm⟩
  have h_lift_mod : ∀ (p : ℕ) [Fact p.Prime] (Q : Polynomial (ZMod p)),
      ∃ P : Polynomial ℤ, P.map (Int.castRingHom (ZMod p)) = Q := by
    intro p _ Q
    refine ⟨∑ n ∈ Q.support, Polynomial.monomial n ((Q.coeff n).val : ℤ), ?_⟩
    ext n
    rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
    split_ifs with h
    · simp
    · push Not at h; simp [h]
  have h_dvd_of_map_zero : ∀ (p : ℕ) (D : Polynomial ℤ),
      D.map (Int.castRingHom (ZMod p)) = 0 → ∃ T : Polynomial ℤ, D = Polynomial.C (p : ℤ) * T := by
    intro p D hD
    refine ⟨∑ n ∈ D.support, Polynomial.monomial n (D.coeff n / (p : ℤ)), ?_⟩
    ext n
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
    split_ifs with h
    · have hdvd : (p : ℤ) ∣ D.coeff n := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have := congrArg (fun f => f.coeff n) hD
        simpa [Polynomial.coeff_map] using this
      exact (Int.mul_ediv_cancel' hdvd).symm
    · push Not at h; simp [h]
  have h_dedekind : ∀ (p : ℕ), p.Prime → ∀ (m : ℕ)
      (g : Fin m → Polynomial ℤ) (e : Fin m → ℕ) (h : Polynomial ℤ),
      polyGs45 ℤ = (∏ j : Fin m, g j ^ e j) + Polynomial.C (p : ℤ) * h →
      (∀ j : Fin m, (g j).Monic) →
      (∀ j : Fin m, 1 ≤ e j) →
      (∀ j : Fin m, Irreducible ((g j).map (Int.castRingHom (ZMod p)))) →
      (∀ i j : Fin m, i ≠ j →
        (g i).map (Int.castRingHom (ZMod p)) ≠ (g j).map (Int.castRingHom (ZMod p))) →
      (∀ j : Fin m, 2 ≤ e j →
        ¬ (((g j).map (Int.castRingHom (ZMod p))) ∣ h.map (Int.castRingHom (ZMod p)))) →
      ∀ a : Polynomial ℤ, IsIntegral ℤ (Polynomial.aeval s45 a / (p : F45)) →
        polyGs45 (ZMod p) ∣ a.map (Int.castRingHom (ZMod p)) := by
    intro p hp m g e h hfac hmon he hirr hdist hndvd a ha_int
    have : Fact p.Prime := ⟨hp⟩
    classical
    let π := Int.castRingHom (ZMod p)
    let gbar : Fin m → Polynomial (ZMod p) := fun j => (g j).map π
    let gsbar : Polynomial (ZMod p) := polyGs45 (ZMod p)
    let abar : Polynomial (ZMod p) := a.map π
    let hbar : Polynomial (ZMod p) := h.map π
    have hgs_map : (polyGs45 ℤ).map π = gsbar := by
      simp only [polyGs45, gsbar, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
    have hfac_bar : gsbar = ∏ j : Fin m, gbar j ^ e j := by
      have := congrArg (Polynomial.map π) hfac
      rw [hgs_map, Polynomial.map_add, Polynomial.map_prod, Polynomial.map_mul,
        Polynomial.map_C] at this
      have hp0 : π (p : ℤ) = 0 := by simp [π]
      rw [hp0, map_zero, zero_mul, add_zero] at this
      simpa [gbar, Polynomial.map_pow] using this
    have hmon_bar : ∀ j : Fin m, (gbar j).Monic := fun j => (hmon j).map π
    have hcop_pair : ∀ i j : Fin m, i ≠ j → IsCoprime (gbar i) (gbar j) := by
      intro i j hij
      rcases EuclideanDomain.dvd_or_coprime (gbar i) (gbar j) (hirr i) with hdvd | hcop
      · exfalso
        rcases hdvd with ⟨w, hw⟩
        have hwu : IsUnit w := ((hirr j).isUnit_or_isUnit hw).resolve_left (hirr i).not_isUnit
        rcases Polynomial.isUnit_iff.mp hwu with ⟨c, _, rfl⟩
        have hlc := congrArg Polynomial.leadingCoeff hw
        rw [(hmon_bar j).leadingCoeff, Polynomial.leadingCoeff_mul, (hmon_bar i).leadingCoeff,
          Polynomial.leadingCoeff_C, one_mul] at hlc
        rw [← hlc, map_one, mul_one] at hw
        exact hdist i j hij hw.symm
      · exact hcop
    by_contra hnot
    let dbar := EuclideanDomain.gcd abar gsbar
    have hd_not : ¬ (gsbar ∣ dbar) := fun hd =>
      hnot (hd.trans (EuclideanDomain.gcd_dvd_left abar gsbar))
    have hex_i : ∃ i : Fin m, ¬ (gbar i ^ e i ∣ dbar) := by
      by_contra hall
      push Not at hall
      have hprod_dvd : ∀ S : Finset (Fin m), ∏ j ∈ S, gbar j ^ e j ∣ dbar := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert k S hk ih =>
          rw [Finset.prod_insert hk]
          have hcop : IsCoprime (gbar k ^ e k) (∏ j ∈ S, gbar j ^ e j) :=
            IsCoprime.prod_right fun j hj =>
              ((hcop_pair k j (fun hkj => hk (hkj ▸ hj))).pow_left).pow_right
          exact hcop.mul_dvd (hall k) ih
      exact hd_not (hfac_bar ▸ hprod_dvd Finset.univ)
    rcases hex_i with ⟨i, hni⟩
    let W : Polynomial ℤ := ∏ j ∈ Finset.univ.erase i, g j ^ e j
    let u : Polynomial ℤ := g i ^ (e i - 1) * W
    have hgi_u : g i * u = ∏ j : Fin m, g j ^ e j := by
      have hpow : g i * g i ^ (e i - 1) = g i ^ e i := by
        rw [← pow_succ', Nat.sub_add_cancel (he i)]
      calc g i * u = (g i * g i ^ (e i - 1)) * W := by simp only [u, mul_assoc]
        _ = g i ^ e i * ∏ j ∈ Finset.univ.erase i, g j ^ e j := by rw [hpow]
        _ = ∏ j : Fin m, g j ^ e j := Finset.mul_prod_erase Finset.univ (fun j => g j ^ e j)
          (Finset.mem_univ i)
    have hgi_u_bar : gbar i * u.map π = gsbar := by
      have := congrArg (Polynomial.map π) hgi_u
      rw [Polynomial.map_mul, Polynomial.map_prod] at this
      simpa only [gbar, hfac_bar, Polynomial.map_pow] using this
    rcases EuclideanDomain.gcd_dvd_right abar gsbar with ⟨qbar, hqbar⟩
    have hgi_dvd_q : gbar i ∣ qbar := by
      rcases EuclideanDomain.dvd_or_coprime (gbar i) qbar (hirr i) with hdvd | hcop
      · exact hdvd
      · exfalso
        have hdvd_gs : gbar i ^ e i ∣ gsbar := by
          rw [hfac_bar, ← Finset.mul_prod_erase Finset.univ (fun j => gbar j ^ e j)
            (Finset.mem_univ i)]
          exact dvd_mul_right _ _
        rw [hqbar] at hdvd_gs
        exact hni (hcop.pow_left.dvd_of_dvd_mul_right hdvd_gs)
    rcases hgi_dvd_q with ⟨qbar', hqbar'⟩
    have hu_eq_dq : u.map π = dbar * qbar' := by
      apply mul_left_cancel₀ (hmon_bar i).ne_zero
      rw [hgi_u_bar, hqbar, hqbar']
      ring
    have hu_bezout : u.map π = abar * (EuclideanDomain.gcdA abar gsbar * qbar') +
        gsbar * (EuclideanDomain.gcdB abar gsbar * qbar') := by
      rw [hu_eq_dq]
      dsimp only [dbar]
      rw [EuclideanDomain.gcd_eq_gcd_ab abar gsbar]
      ring
    rcases h_lift_mod p (EuclideanDomain.gcdA abar gsbar * qbar') with ⟨R, hR⟩
    rcases h_lift_mod p (EuclideanDomain.gcdB abar gsbar * qbar') with ⟨K, hK⟩
    have hD_map : (u - a * R - polyGs45 ℤ * K).map π = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_sub,
          Polynomial.map_mul (p := a) (q := R),
          Polynomial.map_mul (p := polyGs45 ℤ) (q := K)]
      change u.map π - abar * R.map (Int.castRingHom (ZMod p)) -
        (polyGs45 ℤ).map π * K.map (Int.castRingHom (ZMod p)) = 0
      rw [hR, hK, hgs_map, hu_bezout]; ring
    rcases h_dvd_of_map_zero p _ hD_map with ⟨T, hT⟩
    have hu_int_eq : u = a * R + polyGs45 ℤ * K + Polynomial.C (p : ℤ) * T := by
      linear_combination hT
    have hpF_ne : (p : F45) ≠ 0 := by exact_mod_cast hp.ne_zero
    let z : F45 := Polynomial.aeval s45 u / (p : F45)
    have hz_eq : z = (Polynomial.aeval s45 a / (p : F45)) * Polynomial.aeval s45 R +
        Polynomial.aeval s45 T := by
      have hev := congrArg (Polynomial.aeval s45) hu_int_eq
      simp only [map_add, map_mul, hgsZ_aeval, zero_mul, add_zero, Polynomial.aeval_C] at hev
      simp only [eq_intCast, Int.cast_natCast] at hev
      dsimp only [z]
      rw [hev]
      field_simp [hpF_ne]
    have hz_int : IsIntegral ℤ z := by
      rw [hz_eq]
      exact (ha_int.mul (h_aeval_int R)).add (h_aeval_int T)
    let γ : F45 := Polynomial.aeval s45 (g i)
    let η : F45 := Polynomial.aeval s45 h
    let ω : F45 := Polynomial.aeval s45 W
    have hγ_rel : γ ^ e i * ω = -(p : F45) * η := by
      have h1 : g i ^ e i * W + Polynomial.C (p : ℤ) * h = polyGs45 ℤ := by
        rw [hfac, Finset.mul_prod_erase Finset.univ (fun j => g j ^ e j) (Finset.mem_univ i)]
      have hev := congrArg (Polynomial.aeval s45) h1
      simp only [map_add, map_mul, map_pow, hgsZ_aeval, Polynomial.aeval_C] at hev
      simp only [eq_intCast, Int.cast_natCast] at hev
      linear_combination hev
    have hz_form : z = γ ^ (e i - 1) * ω / (p : F45) := by
      dsimp only [z, u, γ, ω]
      simp only [map_mul, map_pow]
    have hz_pow : ∀ k : ℕ, 1 ≤ k → k ≤ e i →
        z ^ k = (-1 : F45) ^ (k - 1) * (η ^ (k - 1) * γ ^ (e i - k) * ω) / (p : F45) := by
      intro k
      induction k with
      | zero => intro hk; omega
      | succ k ih =>
        intro _ hle
        by_cases hk0 : k = 0
        · subst hk0; simp [hz_form]
        · have hk1 : 1 ≤ k := by omega
          have hih := ih hk1 (by omega)
          have hsub1 : e i - k = (e i - (k + 1)) + 1 := by omega
          have hsub2 : (e i - 1) + 1 = e i := by omega
          have hsub3 : k - 1 + 1 = k := by omega
          rw [pow_succ, hih, hz_form]
          have hγ_comb : γ ^ (e i - k) * γ ^ (e i - 1) = γ ^ (e i - (k + 1)) * γ ^ e i := by
            rw [hsub1, pow_succ, mul_assoc, ← pow_succ', hsub2]
          have hnum : ((-1 : F45) ^ (k - 1) * (η ^ (k - 1) * γ ^ (e i - k) * ω)) *
              (γ ^ (e i - 1) * ω) =
              -(p : F45) * ((-1 : F45) ^ (k - 1) * (η ^ k * γ ^ (e i - (k + 1)) * ω)) := by
            calc ((-1 : F45) ^ (k - 1) * (η ^ (k - 1) * γ ^ (e i - k) * ω)) * (γ ^ (e i - 1) * ω)
                = (-1 : F45) ^ (k - 1) *
                  (η ^ (k - 1) * (γ ^ (e i - k) * γ ^ (e i - 1)) * ω * ω) := by ring
              _ = (-1 : F45) ^ (k - 1) *
                (η ^ (k - 1) * (γ ^ (e i - (k + 1)) * γ ^ e i) * ω * ω) := by rw [hγ_comb]
              _ = (-1 : F45) ^ (k - 1) *
                (η ^ (k - 1) * γ ^ (e i - (k + 1)) * (γ ^ e i * ω) * ω) := by ring
              _ = (-1 : F45) ^ (k - 1) *
                (η ^ (k - 1) * γ ^ (e i - (k + 1)) * (-(p : F45) * η) * ω) := by rw [hγ_rel]
              _ = -(p : F45) *
                ((-1 : F45) ^ (k - 1) * ((η ^ (k - 1) * η) * γ ^ (e i - (k + 1)) * ω)) := by ring
              _ = -(p : F45) * ((-1 : F45) ^ (k - 1) * (η ^ k * γ ^ (e i - (k + 1)) * ω)) := by
                rw [← pow_succ, hsub3]
          rw [div_mul_div_comm, hnum]
          have hsign : (-1 : F45) ^ (k + 1 - 1) = -(-1 : F45) ^ (k - 1) := by
            have : k + 1 - 1 = (k - 1) + 1 := by omega
            rw [this, pow_succ]; ring
          rw [hsign, show k + 1 - 1 = k by omega]
          field_simp [hpF_ne]
    let A : Polynomial ℤ := h ^ (e i - 1) * W
    let y0 : F45 := Polynomial.aeval s45 A / (p : F45)
    have hy0_eq : y0 = (-1 : F45) ^ (e i - 1) * z ^ e i := by
      have hz_ei := hz_pow (e i) (he i) le_rfl
      rw [Nat.sub_self, pow_zero, mul_one] at hz_ei
      rw [hz_ei]
      have hsq1 : (-1 : F45) ^ (e i - 1) * (-1 : F45) ^ (e i - 1) = 1 := by
        rw [← mul_pow]; simp
      dsimp only [y0, A, η, ω]
      simp only [map_mul, map_pow]
      calc Polynomial.aeval s45 h ^ (e i - 1) * Polynomial.aeval s45 W / (p : F45)
          = 1 * (Polynomial.aeval s45 h ^ (e i - 1) * Polynomial.aeval s45 W) / (p : F45) := by ring
        _ = ((-1 : F45) ^ (e i - 1) * (-1 : F45) ^ (e i - 1)) *
              (Polynomial.aeval s45 h ^ (e i - 1) * Polynomial.aeval s45 W) / (p : F45) :=
                by rw [hsq1]
        _ = (-1 : F45) ^ (e i - 1) *
              ((-1 : F45) ^ (e i - 1) *
                (Polynomial.aeval s45 h ^ (e i - 1) * Polynomial.aeval s45 W) / (p : F45)) :=
                  by ring
    have hy0_int : IsIntegral ℤ y0 := by
      rw [hy0_eq]
      simpa using (isIntegral_algebraMap (x := (-1 : ℤ) ^ (e i - 1))).mul (hz_int.pow (e i))
    rcases hy0_int with ⟨Q, hQ_mon, hQ_eval⟩
    set N := Q.natDegree
    have hN_pos : 1 ≤ N := by
      by_contra hN0
      have hN_eq : Q.natDegree = 0 := by omega
      have hQ1 : Q = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hN_eq]
        have := hQ_mon.coeff_natDegree
        rw [hN_eq] at this
        rw [this, map_one]
      rw [hQ1, Polynomial.eval₂_one] at hQ_eval
      exact one_ne_zero hQ_eval
    let B : Polynomial ℤ :=
      A ^ N + Polynomial.C (p : ℤ) *
        ∑ l ∈ Finset.range N, Polynomial.C ((p : ℤ) ^ (N - 1 - l) * Q.coeff l) * A ^ l
    have hB_aeval : Polynomial.aeval s45 B = 0 := by
      have hA_eq : Polynomial.aeval s45 A = (p : F45) * y0 := by
        dsimp only [y0]; field_simp [hpF_ne]
      have hQ_sum : (0 : F45) = y0 ^ N + ∑ l ∈ Finset.range N, (Q.coeff l : F45) * y0 ^ l := by
        have h1 : Polynomial.aeval y0 Q = 0 := hQ_eval
        rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hQ_mon.coeff_natDegree,
          one_smul] at h1
        rw [← h1, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [zsmul_eq_mul]
      simp only [B, map_add, map_mul, map_pow, map_sum, Polynomial.aeval_C, hA_eq]
      simp only [eq_intCast, Int.cast_natCast]
      have hterm : (p : F45) * ∑ l ∈ Finset.range N,
            (p : F45) ^ (N - 1 - l) * (Q.coeff l : F45) * ((p : F45) * y0) ^ l =
          (p : F45) ^ N * ∑ l ∈ Finset.range N, (Q.coeff l : F45) * y0 ^ l := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hl_lt : l < N := Finset.mem_range.mp hl
        have hexp : 1 + (N - 1 - l) + l = N := by omega
        rw [mul_pow]
        calc (p : F45) * ((p : F45) ^ (N - 1 - l) * (Q.coeff l : F45) * ((p : F45) ^ l * y0 ^ l))
            = ((p : F45) ^ 1 * (p : F45) ^ (N - 1 - l) * (p : F45) ^ l) *
              ((Q.coeff l : F45) * y0 ^ l) := by ring
          _ = (p : F45) ^ (1 + (N - 1 - l) + l) * ((Q.coeff l : F45) * y0 ^ l) :=
            by rw [← pow_add, ← pow_add]
          _ = (p : F45) ^ N * ((Q.coeff l : F45) * y0 ^ l) := by rw [hexp]
      rw [hterm, mul_pow, ← mul_add, ← hQ_sum, mul_zero]
    have hgs_dvd_B : polyGs45 ℤ ∣ B := h_dvd_of_aeval_zero B hB_aeval
    have hgsbar_dvd_AN : gsbar ∣ (A.map π) ^ N := by
      rcases hgs_dvd_B with ⟨K', hK'⟩
      have hm := congrArg (Polynomial.map π) hK'
      rw [Polynomial.map_mul, hgs_map] at hm
      have hB_map : B.map π = (A.map π) ^ N := by
        simp only [B, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_C]
        have hp0 : π (p : ℤ) = 0 := by simp [π]
        rw [hp0, map_zero, zero_mul, add_zero]
      rw [hB_map] at hm
      exact ⟨K'.map π, hm⟩
    have hgi_dvd_gs : gbar i ∣ gsbar := by
      rw [hfac_bar, ← Finset.mul_prod_erase Finset.univ (fun j => gbar j ^ e j) (Finset.mem_univ i)]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (by have := he i; omega)) _
    have hgi_dvd_A : gbar i ∣ hbar ^ (e i - 1) * W.map π := by
      have h1 : gbar i ∣ (A.map π) ^ N := hgi_dvd_gs.trans hgsbar_dvd_AN
      have h2 : gbar i ∣ A.map π := (hirr i).prime.dvd_of_dvd_pow h1
      simpa only [A, hbar, Polynomial.map_mul, Polynomial.map_pow] using h2
    have hgi_cop_W : IsCoprime (gbar i) (W.map π) := by
      have hW_map : W.map π = ∏ j ∈ Finset.univ.erase i, gbar j ^ e j := by
        simp only [W, gbar, Polynomial.map_prod, Polynomial.map_pow]
      rw [hW_map]
      exact IsCoprime.prod_right fun j hj =>
        (hcop_pair i j (Finset.ne_of_mem_erase hj).symm).pow_right
    have hgi_dvd_hpow : gbar i ∣ hbar ^ (e i - 1) :=
      hgi_cop_W.dvd_of_dvd_mul_right hgi_dvd_A
    by_cases hei1 : e i = 1
    · rw [hei1, Nat.sub_self, pow_zero] at hgi_dvd_hpow
      exact (hirr i).not_isUnit (isUnit_of_dvd_one hgi_dvd_hpow)
    · have hei2 : 2 ≤ e i := by have := he i; omega
      exact hndvd i hei2 ((hirr i).prime.dvd_of_dvd_pow hgi_dvd_hpow)
  have h_euler_quad_irred : ∀ (p : ℕ), p.Prime → ∀ (b c : ZMod p),
      2 * ((p - 1) / 2) = p - 1 → 1 ≤ (p - 1) / 2 → (1 : ZMod p) ≠ -1 →
      (b ^ 2 - 4 * c) ^ ((p - 1) / 2) = -1 →
      Irreducible (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) := by
    intro p hp b c h2k hk1 h1m1 hD
    have : Fact p.Prime := ⟨hp⟩
    let q : Polynomial (ZMod p) :=
      Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
    have hdeg : q.natDegree = 2 := by dsimp only [q]; compute_degree!
    have hne : q ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
    change Irreducible q
    rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
      Multiset.eq_zero_iff_forall_notMem]
    intro x hx
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def] at hx
    have hval : x ^ 2 + b * x + c = 0 := by
      simpa only [q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C] using hx
    have hsq : (2 * x + b) ^ 2 = b ^ 2 - 4 * c := by linear_combination 4 * hval
    by_cases hw : 2 * x + b = 0
    · rw [hw, zero_pow (by norm_num)] at hsq
      rw [← hsq, zero_pow (by omega)] at hD
      have h10 : (1 : ZMod p) = 0 := by linear_combination hD
      exact one_ne_zero h10
    · have hf := ZMod.pow_card_sub_one_eq_one hw
      rw [← h2k, pow_mul, hsq, hD] at hf
      exact h1m1 hf.symm
  have h_ded29 : ∀ a : Polynomial ℤ,
      IsIntegral ℤ (Polynomial.aeval s45 a / (29 : F45)) →
      polyGs45 (ZMod 29) ∣ a.map (Int.castRingHom (ZMod 29)) := by
    have hp29 : Nat.Prime 29 := by norm_num
    let g29 : Fin 3 → Polynomial ℤ := fun j =>
      match j.val with
      | 0 => Polynomial.X + 12
      | 1 => Polynomial.X - 8
      | _ => Polynomial.X ^ 2 + 4 * Polynomial.X + 1
    let e29 : Fin 3 → ℕ := fun j =>
      match j.val with | 0 => 1 | 1 => 3 | _ => 3
    let h29 : Polynomial ℤ :=
      6 * Polynomial.X ^ 8 - 4 * Polynomial.X ^ 7 - 324 * Polynomial.X ^ 6 -
      299 * Polynomial.X ^ 5 + 5538 * Polynomial.X ^ 4 + 15536 * Polynomial.X ^ 3 +
      10068 * Polynomial.X ^ 2 + 2479 * Polynomial.X + 211
    refine h_dedekind 29 hp29 3 g29 e29 h29 ?_ ?_ ?_ ?_ ?_ ?_
    · rw [Fin.prod_univ_three]
      dsimp [g29, e29, h29, polyGs45]; simp only [map_ofNat]; ring
    · intro j; fin_cases j
      · simpa [g29] using Polynomial.monic_X_add_C (12 : ℤ)
      · simpa [g29] using Polynomial.monic_X_sub_C (8 : ℤ)
      · change (g29 2).Monic
        have heq : g29 2 = Polynomial.X ^ 2 + (4 * Polynomial.X + 1) := by
          change Polynomial.X ^ 2 + 4 * Polynomial.X + 1 = _; ring
        rw [heq]; refine (Polynomial.monic_X_pow 2).add_of_left ?_
        calc (4 * Polynomial.X + 1 : Polynomial ℤ).degree ≤ 1 := by compute_degree!
          _ < (Polynomial.X ^ 2 : Polynomial ℤ).degree := by rw [Polynomial.degree_X_pow]; norm_num
    · intro j; fin_cases j <;> decide
    · intro j
      fin_cases j
      · have : Fact (Nat.Prime 29) := ⟨hp29⟩
        apply Polynomial.irreducible_of_degree_eq_one
        change ((Polynomial.X + 12 : Polynomial ℤ).map (Int.castRingHom (ZMod 29))).degree = 1
        simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_ofNat]; compute_degree!
      · have : Fact (Nat.Prime 29) := ⟨hp29⟩
        apply Polynomial.irreducible_of_degree_eq_one
        change ((Polynomial.X - 8 : Polynomial ℤ).map (Int.castRingHom (ZMod 29))).degree = 1
        simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_ofNat]; compute_degree!
      · have hrew : (g29 2).map (Int.castRingHom (ZMod 29)) =
            Polynomial.X ^ 2 + Polynomial.C (4 : ZMod 29) * Polynomial.X +
              Polynomial.C (1 : ZMod 29) := by
          dsimp [g29]
          simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.map_one, Polynomial.map_ofNat, map_one, map_ofNat]
        change Irreducible ((g29 2).map (Int.castRingHom (ZMod 29)))
        rw [hrew]
        exact h_euler_quad_irred 29 hp29 4 1 (by decide) (by decide) (by decide) (by decide)
    · intro i j hij heq
      have hev0 := congrArg (fun f : Polynomial (ZMod 29) => f.eval 0) heq
      fin_cases i <;> fin_cases j <;> try (exact hij rfl)
      all_goals
        dsimp [g29] at hev0
        simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat, Polynomial.eval_add,
          Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one, Polynomial.eval_ofNat] at hev0
        exact absurd hev0 (by decide)
    · intro j hj; fin_cases j
      · exfalso; revert hj; decide
      · intro hdvd
        have hrew : (g29 1).map (Int.castRingHom (ZMod 29)) = Polynomial.X -
          Polynomial.C (8 : ZMod 29) := by
          dsimp [g29]
          simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_ofNat, map_ofNat]
        change (g29 1).map (Int.castRingHom (ZMod 29)) ∣
          h29.map (Int.castRingHom (ZMod 29)) at hdvd
        rw [hrew, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def] at hdvd
        have hev : (h29.map (Int.castRingHom (ZMod 29))).eval 8 = (25 : ZMod 29) := by
          simp only [h29, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
            Polynomial.map_pow,
            Polynomial.map_X, Polynomial.map_ofNat, Polynomial.eval_add, Polynomial.eval_sub,
            Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
              Polynomial.eval_ofNat]; decide
        rw [hev] at hdvd; exact absurd hdvd (by decide)
      · intro hdvd
        let q29 : Polynomial ℤ := 6 * Polynomial.X ^ 6 + Polynomial.X ^ 5 + 14 * Polynomial.X ^ 4 -
          8 * Polynomial.X ^ 3 - 12 * Polynomial.X ^ 2 - 10 * Polynomial.X - 1
        let r29 : Polynomial ℤ := 9 - Polynomial.X
        have hdiff_29 : (h29 - g29 2 * q29 - r29).map (Int.castRingHom (ZMod 29)) = 0 := by
          have hexp : h29 - g29 2 * q29 - r29 =
              Polynomial.C 29 * (-Polynomial.X ^ 7 - 12 * Polynomial.X ^ 6 -
                12 * Polynomial.X ^ 5 + 192 * Polynomial.X ^ 4 + 538 * Polynomial.X ^ 3 +
                349 * Polynomial.X ^ 2 + 86 * Polynomial.X + 7) := by
            dsimp [h29, g29, q29, r29]; simp only [map_ofNat]; ring
          rw [hexp, Polynomial.map_mul, Polynomial.map_C,
            show (Int.castRingHom (ZMod 29)) 29 = 0 by decide, map_zero, zero_mul]
        have hdiv : h29.map (Int.castRingHom (ZMod 29)) =
            (g29 2).map (Int.castRingHom (ZMod 29)) * q29.map (Int.castRingHom (ZMod 29)) +
            r29.map (Int.castRingHom (ZMod 29)) := by
          rw [← sub_eq_zero]; simpa only
            [Polynomial.map_sub, Polynomial.map_mul, sub_add_eq_sub_sub] using hdiff_29
        have hdvd_r : (g29 2).map (Int.castRingHom (ZMod 29))
          ∣ r29.map (Int.castRingHom (ZMod 29)) := by
          change (g29 2).map (Int.castRingHom (ZMod 29)) ∣
            h29.map (Int.castRingHom (ZMod 29)) at hdvd
          rw [hdiv] at hdvd
          simpa only [add_sub_cancel_left] using
            dvd_sub hdvd (dvd_mul_right ((g29 2).map (Int.castRingHom (ZMod 29)))
              (q29.map (Int.castRingHom (ZMod 29))))
        have hr_ne : r29.map (Int.castRingHom (ZMod 29)) ≠ 0 := by
          intro h0; have hc := congrArg (fun f : Polynomial (ZMod 29) => f.eval 0) h0
          simp only [r29, Polynomial.map_sub, Polynomial.map_ofNat, Polynomial.map_X,
            Polynomial.eval_sub, Polynomial.eval_ofNat, Polynomial.eval_X,
              Polynomial.eval_zero] at hc
          exact absurd hc (by decide)
        have : Fact (Nat.Prime 29) := ⟨hp29⟩
        have hle := Polynomial.natDegree_le_of_dvd hdvd_r hr_ne
        have hdg : ((g29 2).map (Int.castRingHom (ZMod 29))).natDegree = 2 := by
          dsimp [g29]; simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
            Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]
          compute_degree!
        have hdr : (r29.map (Int.castRingHom (ZMod 29))).natDegree ≤ 1 := by
          simp only [r29, Polynomial.map_sub, Polynomial.map_ofNat, Polynomial.map_X];
            compute_degree!
        omega
  have h_ded1009 : ∀ a : Polynomial ℤ,
      IsIntegral ℤ (Polynomial.aeval s45 a / (1009 : F45)) →
      polyGs45 (ZMod 1009) ∣ a.map (Int.castRingHom (ZMod 1009)) := by
    have hp1009 : Nat.Prime 1009 := by norm_num
    have h182_pow : (182 : ZMod 1009) ^ ((1009 - 1) / 2) = -1 := by
      rw [show (1009 - 1) / 2 = 8 * 7 * 9 by rfl, pow_mul, pow_mul]; decide
    let g1009 : Fin 5 → Polynomial ℤ := fun j =>
      match j.val with
      | 0 => Polynomial.X + 259
      | 1 => Polynomial.X + 358
      | 2 => Polynomial.X - 438
      | 3 => Polynomial.X ^ 2 - 278 * Polynomial.X - 400
      | _ => Polynomial.X ^ 2 - 80 * Polynomial.X + 41
    let e1009 : Fin 5 → ℕ := fun j =>
      match j.val with | 0 => 2 | 1 => 1 | 2 => 1 | 3 => 1 | _ => 2
    let h1009 : Polynomial ℤ :=
      270 * Polynomial.X ^ 8 + 8662 * Polynomial.X ^ 7 - 19833024 * Polynomial.X ^ 6 -
      453328819 * Polynomial.X ^ 5 + 377280003602 * Polynomial.X ^ 4 -
      18252133774934 * Polynomial.X ^ 3 - 7815360967704 * Polynomial.X ^ 2 +
      22425158512747 * Polynomial.X - 7009599483625
    refine h_dedekind 1009 hp1009 5 g1009 e1009 h1009 ?_ ?_ ?_ ?_ ?_ ?_
    · rw [Fin.prod_univ_five]
      dsimp [g1009, e1009, h1009, polyGs45]; simp only [map_ofNat]; ring
    · intro j; fin_cases j
      · simpa [g1009] using Polynomial.monic_X_add_C (259 : ℤ)
      · simpa [g1009] using Polynomial.monic_X_add_C (358 : ℤ)
      · simpa [g1009] using Polynomial.monic_X_sub_C (438 : ℤ)
      · change (g1009 3).Monic
        have heq : g1009 3 = Polynomial.X ^ 2 + (-278 * Polynomial.X - 400) := by
          change Polynomial.X ^ 2 - 278 * Polynomial.X - 400 = _; ring
        rw [heq]; refine (Polynomial.monic_X_pow 2).add_of_left ?_
        calc (-278 * Polynomial.X - 400 : Polynomial ℤ).degree ≤ 1 := by compute_degree!
          _ < (Polynomial.X ^ 2 : Polynomial ℤ).degree := by rw [Polynomial.degree_X_pow]; norm_num
      · change (g1009 4).Monic
        have heq : g1009 4 = Polynomial.X ^ 2 + (-80 * Polynomial.X + 41) := by
          change Polynomial.X ^ 2 - 80 * Polynomial.X + 41 = _; ring
        rw [heq]; refine (Polynomial.monic_X_pow 2).add_of_left ?_
        calc (-80 * Polynomial.X + 41 : Polynomial ℤ).degree ≤ 1 := by compute_degree!
          _ < (Polynomial.X ^ 2 : Polynomial ℤ).degree := by rw [Polynomial.degree_X_pow]; norm_num
    · intro j; fin_cases j <;> decide
    · intro j
      fin_cases j
      · have : Fact (Nat.Prime 1009) := ⟨hp1009⟩
        apply Polynomial.irreducible_of_degree_eq_one
        change ((Polynomial.X + 259 : Polynomial ℤ).map (Int.castRingHom (ZMod 1009))).degree = 1
        simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_ofNat]; compute_degree!
      · have : Fact (Nat.Prime 1009) := ⟨hp1009⟩
        apply Polynomial.irreducible_of_degree_eq_one
        change ((Polynomial.X + 358 : Polynomial ℤ).map (Int.castRingHom (ZMod 1009))).degree = 1
        simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_ofNat]; compute_degree!
      · have : Fact (Nat.Prime 1009) := ⟨hp1009⟩
        apply Polynomial.irreducible_of_degree_eq_one
        change ((Polynomial.X - 438 : Polynomial ℤ).map (Int.castRingHom (ZMod 1009))).degree = 1
        simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_ofNat]; compute_degree!
      · have hrew : (g1009 3).map (Int.castRingHom (ZMod 1009)) =
            Polynomial.X ^ 2 + Polynomial.C (-278 : ZMod 1009) * Polynomial.X +
              Polynomial.C (-400 : ZMod 1009) := by
          dsimp [g1009]; simp only
            [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
              Polynomial.map_ofNat, map_neg, map_ofNat]; ring
        change Irreducible ((g1009 3).map (Int.castRingHom (ZMod 1009)))
        rw [hrew]; refine h_euler_quad_irred 1009 hp1009 (-278) (-400) (by decide)
          (by decide) (by decide) ?_
        rw [show (-278 : ZMod 1009) ^ 2 - 4 * (-400) = 182 by decide]; exact h182_pow
      · have hrew : (g1009 4).map (Int.castRingHom (ZMod 1009)) =
            Polynomial.X ^ 2 + Polynomial.C (-80 : ZMod 1009) * Polynomial.X +
              Polynomial.C (41 : ZMod 1009) := by
          dsimp [g1009]; simp only
            [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
              Polynomial.map_X, Polynomial.map_ofNat, map_neg, map_ofNat]; ring
        change Irreducible ((g1009 4).map (Int.castRingHom (ZMod 1009)))
        rw [hrew]; refine h_euler_quad_irred 1009 hp1009 (-80) 41 (by decide) (by decide)
          (by decide) ?_
        rw [show (-80 : ZMod 1009) ^ 2 - 4 * 41 = 182 by decide]; exact h182_pow
    · intro i j hij heq
      have hev0 := congrArg (fun f : Polynomial (ZMod 1009) => f.eval 0) heq
      fin_cases i <;> fin_cases j <;> try (exact hij rfl)
      all_goals
        dsimp [g1009] at hev0
        simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_ofNat, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_ofNat] at hev0
        exact absurd hev0 (by decide)
    · intro j hj; fin_cases j
      · intro hdvd
        have hrew : (g1009 0).map (Int.castRingHom (ZMod 1009)) = Polynomial.X -
          Polynomial.C (-259 : ZMod 1009) := by
          dsimp [g1009]; simp only
            [Polynomial.map_add, Polynomial.map_X, Polynomial.map_ofNat, map_neg, map_ofNat]; ring
        change (g1009 0).map (Int.castRingHom (ZMod 1009)) ∣
          h1009.map (Int.castRingHom (ZMod 1009)) at hdvd
        rw [hrew, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def] at hdvd
        have hev : (h1009.map (Int.castRingHom (ZMod 1009))).eval (-259) = (996 : ZMod 1009) := by
          simp only [h1009, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
            Polynomial.map_pow,
            Polynomial.map_X, Polynomial.map_ofNat, Polynomial.eval_add, Polynomial.eval_sub,
            Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
              Polynomial.eval_ofNat]; decide
        rw [hev] at hdvd; exact absurd hdvd (by decide)
      · exfalso; revert hj; decide
      · exfalso; revert hj; decide
      · exfalso; revert hj; decide
      · intro hdvd
        change Polynomial.map (Int.castRingHom (ZMod 1009)) (g1009 4) ∣
          Polynomial.map (Int.castRingHom (ZMod 1009)) h1009 at hdvd
        let q1009 : Polynomial ℤ := 270 * Polynomial.X ^ 6 - 8 * Polynomial.X ^ 5 + 278 *
          Polynomial.X ^ 4 +
          116 * Polynomial.X ^ 3 - 437 * Polynomial.X ^ 2 - 36 * Polynomial.X + 251
        let r1009 : Polynomial ℤ := 216 * Polynomial.X + 392
        have hdiff_1009 : (h1009 - g1009 4 * q1009 - r1009).map (Int.castRingHom (ZMod 1009)) =
          0 := by
          have hexp : h1009 - g1009 4 * q1009 - r1009 =
              Polynomial.C 1009 * (30 * Polynomial.X ^ 7 - 19668 * Polynomial.X ^ 6 -
                449263 * Polynomial.X ^ 5 + 373914769 * Polynomial.X ^ 4 -
                18089329846 * Polynomial.X ^ 3 - 7745650102 * Polynomial.X ^ 2 +
                22225132343 * Polynomial.X - 6947075812) := by
            dsimp [h1009, g1009, q1009, r1009]; simp only [map_ofNat]; ring
          rw [hexp, Polynomial.map_mul, Polynomial.map_C,
            show (Int.castRingHom (ZMod 1009)) 1009 = 0 by decide, map_zero, zero_mul]
        have hdiv : h1009.map (Int.castRingHom (ZMod 1009)) =
            (g1009 4).map (Int.castRingHom (ZMod 1009)) * q1009.map (Int.castRingHom (ZMod 1009)) +
            r1009.map (Int.castRingHom (ZMod 1009)) := by
          rw [← sub_eq_zero]; simpa only
            [Polynomial.map_sub, Polynomial.map_mul, sub_add_eq_sub_sub] using hdiff_1009
        have hdvd_r : (g1009 4).map (Int.castRingHom (ZMod 1009)) ∣ r1009.map
          (Int.castRingHom (ZMod 1009)) := by
          rw [hdiv] at hdvd
          simpa only [add_sub_cancel_left] using
            dvd_sub hdvd (dvd_mul_right ((g1009 4).map (Int.castRingHom (ZMod 1009)))
              (q1009.map (Int.castRingHom (ZMod 1009))))
        have hr_ne : r1009.map (Int.castRingHom (ZMod 1009)) ≠ 0 := by
          intro h0; have hc := congrArg (fun f : Polynomial (ZMod 1009) => f.eval 0) h0
          simp only [r1009, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat,
            Polynomial.map_X,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
              Polynomial.eval_zero] at hc
          exact absurd hc (by decide)
        have : Fact (Nat.Prime 1009) := ⟨hp1009⟩
        have hle := Polynomial.natDegree_le_of_dvd hdvd_r hr_ne
        have hdg : ((g1009 4).map (Int.castRingHom (ZMod 1009))).natDegree = 2 := by
          dsimp [g1009]; simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
            Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]; compute_degree!
        have hdr : (r1009.map (Int.castRingHom (ZMod 1009))).natDegree ≤ 1 := by
          simp only [r1009, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat,
            Polynomial.map_X]; compute_degree!
        omega
  have h_no_prime_denom : ∀ (p : ℕ), p.Prime → ∀ (a : Fin 10 → ℤ),
      (∃ k : Fin 10, ¬ ((p : ℤ) ∣ a k)) →
      ¬ IsIntegral ℤ (∑ i : Fin 10, ((a i : ℚ) / (p : ℚ)) • b i) := by
    intro p hp a ⟨k, hk⟩ hy
    set y : F45 := ∑ i : Fin 10, ((a i : ℚ) / (p : ℚ)) • b i
    let P : Matrix (Fin 10) (Fin 10) ℚ :=
      (1 : Matrix (Fin 10) (Fin 10) ℚ).updateRow k (fun j => (a j : ℚ) / (p : ℚ))
    have hP_det : P.det = (a k : ℚ) / (p : ℚ) := by
      have hrow : (fun j : Fin 10 => (a j : ℚ) / (p : ℚ)) =
          ∑ r : Fin 10, ((a r : ℚ) / (p : ℚ)) • (1 : Matrix (Fin 10) (Fin 10) ℚ) r := by
        ext j; simp [Matrix.one_apply]
      dsimp only [P]
      rw [hrow, Matrix.det_updateRow_sum, Matrix.det_one, smul_eq_mul, mul_one]
    let b' : Fin 10 → F45 := (P.map (algebraMap ℚ F45)).mulVec simplicialBasis45
    have hb'_int : ∀ i : Fin 10, IsIntegral ℤ (b' i) := by
      intro i
      by_cases hik : i = k
      · subst hik
        have hb'k : b' i = y := by
          simp only [b', P, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.updateRow_self, y]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hb j, Algebra.smul_def]
        rw [hb'k]; exact hy
      · have hb'i : b' i = simplicialBasis45 i := by
          simp only [b', P, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.updateRow_ne hik,
            Matrix.one_apply]
          simp
        rw [hb'i]; exact hB_int i
    have htr_int : ∀ i j : Fin 10, ∃ m : ℤ, (m : ℚ) = Algebra.traceMatrix ℚ b' i j := by
      intro i j
      rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
      have hint := Algebra.isIntegral_trace (R := ℤ) (L := ℚ) (F := F45)
        ((hb'_int i).mul (hb'_int j))
      exact (IsIntegrallyClosed.isIntegral_iff).mp hint
    choose M_tr hM_tr using htr_int
    have hdiscr_int : Algebra.discr ℚ b' = (Matrix.of M_tr).det := by
      rw [Algebra.discr_def]
      have hmat : Algebra.traceMatrix ℚ b' = (Int.castRingHom ℚ).mapMatrix (Matrix.of M_tr) := by
        ext i j; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, eq_intCast]
        exact (hM_tr i j).symm
      rw [hmat, ← RingHom.map_det, eq_intCast]
    have hdiscr_mul := Algebra.discr_of_matrix_mulVec simplicialBasis45 P
    change Algebra.discr ℚ b' = P.det ^ 2 * Algebra.discr ℚ simplicialBasis45 at hdiscr_mul
    rw [hdiscr_int, hP_det, h_discr_b] at hdiscr_mul
    have hpQ_ne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hZ_eq : ((p : ℤ) ^ 2 * (Matrix.of M_tr).det : ℤ) = (a k) ^ 2 * (29 ^ 6 * 1009 ^ 3) := by
      apply Int.cast_injective (α := ℚ)
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
      have hclear := congrArg (fun t : ℚ => (p : ℚ) ^ 2 * t) hdiscr_mul
      field_simp [hpQ_ne] at hclear
      linear_combination hclear
    have hp_dvd_prod : p ∣ 29 ^ 6 * 1009 ^ 3 := by
      have hdvdZ : (p : ℤ) ∣ (a k) ^ 2 * (29 ^ 6 * 1009 ^ 3) :=
        ⟨(p : ℤ) * (Matrix.of M_tr).det, by linarith⟩
      rcases Int.Prime.dvd_mul' hp hdvdZ with hak2 | hrem
      · exfalso; rw [sq] at hak2
        rcases Int.Prime.dvd_mul' hp hak2 with h1 | h1 <;> exact hk h1
      · exact_mod_cast hrem
    have hp_cases : p = 29 ∨ p = 1009 := by
      rcases hp.dvd_mul.mp hp_dvd_prod with h29 | h1009
      · left; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h29)
      · right; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h1009)
    let A : Polynomial ℤ := ∑ i : Fin 10, Polynomial.C (a i) * P_basis i
    have hpy_eq : (p : F45) * y = ∑ i : Fin 10, (a i : F45) * simplicialBasis45 i := by
      dsimp only [y]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [hb i, Algebra.smul_def, map_div₀, map_intCast, map_natCast]
      have hpF_ne : (p : F45) ≠ 0 := by exact_mod_cast hp.ne_zero
      field_simp [hpF_ne]
    have hA_eval : Polynomial.aeval s45 A = (25 : F45) * ((p : F45) * y) := by
      rw [hpy_eq, Finset.mul_sum]
      simp only [A, map_sum, map_mul, Polynomial.aeval_C]
      simp only [eq_intCast]
      refine Finset.sum_congr rfl fun i _ => ?_; rw [← hP_basis i]; ring
    have hA_div_eq : Polynomial.aeval s45 A / (p : F45) = (25 : F45) * y := by
      have hpF_ne : (p : F45) ≠ 0 := by exact_mod_cast hp.ne_zero
      rw [hA_eval]; field_simp [hpF_ne]
    have hA_int : IsIntegral ℤ (Polynomial.aeval s45 A / (p : F45)) := by
      rw [hA_div_eq]; exact (isIntegral_algebraMap (x := (25 : ℤ))).mul hy
    have hgs_dvd_A : polyGs45 (ZMod p) ∣ A.map (Int.castRingHom (ZMod p)) := by
      rcases hp_cases with rfl | rfl
      · exact h_ded29 A hA_int
      · exact h_ded1009 A hA_int
    have : Fact p.Prime := ⟨hp⟩
    rcases hgs_dvd_A with ⟨Qbar, hQbar⟩
    rcases h_lift_mod p Qbar with ⟨Q, hQ⟩
    have hAQ_zero : (A - polyGs45 ℤ * Q).map (Int.castRingHom (ZMod p)) = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_mul, hQ]
      have hgs_m : (polyGs45 ℤ).map (Int.castRingHom (ZMod p)) = polyGs45 (ZMod p) := by
        simp only [polyGs45, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
      rw [hgs_m, hQbar, sub_self]
    rcases h_dvd_of_map_zero p _ hAQ_zero with ⟨R, hR⟩
    have h25y_eq : (25 : F45) * y = Polynomial.aeval s45 R := by
      have hev := congrArg (Polynomial.aeval s45) hR
      simp only [map_sub, map_mul, hgsZ_aeval, zero_mul, sub_zero, Polynomial.aeval_C,
        hA_eval] at hev
      simp only [eq_intCast, Int.cast_natCast] at hev
      have hpF_ne : (p : F45) ≠ 0 := by exact_mod_cast hp.ne_zero
      apply mul_left_cancel₀ hpF_ne; linear_combination hev
    rcases h_span_s R with ⟨c, hc⟩
    rw [hc] at h25y_eq
    have hbez : ∃ u v : ℤ, u * 25 + v * (p : ℤ) = 1 := by
      rcases hp_cases with rfl | rfl
      · exact ⟨7, -6, by norm_num⟩
      · exact ⟨444, -11, by norm_num⟩
    rcases hbez with ⟨u, v, huv⟩
    have hy_Z : y = ∑ i : Fin 10, ((u * c i + v * a i : ℤ) : ℚ) • b i := by
      have huvF : (u : F45) * 25 + (v : F45) * (p : F45) = 1 := by exact_mod_cast huv
      calc y = ((u : F45) * 25 + (v : F45) * (p : F45)) * y := by rw [huvF, one_mul]
        _ = (u : F45) * ((25 : F45) * y) + (v : F45) * ((p : F45) * y) := by ring
        _ = (u : F45) * (∑ i : Fin 10, (c i : F45) * simplicialBasis45 i) +
            (v : F45) * (∑ i : Fin 10, (a i : F45) * simplicialBasis45 i) := by rw [h25y_eq, hpy_eq]
        _ = ∑ i : Fin 10, ((u * c i + v * a i : ℤ) : ℚ) • b i := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hb i, Algebra.smul_def, map_intCast]; push_cast; ring
    have hrepr := congrArg (fun w => b.repr w k) hy_Z
    dsimp only [y] at hrepr
    rw [b.repr_sum_self, b.repr_sum_self] at hrepr
    have hdivZ : a k = (p : ℤ) * (u * c k + v * a k) := by
      apply Int.cast_injective (α := ℚ)
      have := congrArg (fun t : ℚ => (p : ℚ) * t) hrepr
      field_simp [hpQ_ne] at this
      push_cast at this ⊢; linarith
    exact hk ⟨u * c k + v * a k, hdivZ⟩
  have h_int_coords : ∀ z : NumberField.RingOfIntegers F45,
      ∃ c : Fin 10 → ℤ, (z : F45) = ∑ i : Fin 10, (c i : F45) * simplicialBasis45 i := by
    intro z
    let c : Fin 10 → ℚ := fun i => b.repr (z : F45) i
    let d : ℕ := Finset.univ.lcm (fun i : Fin 10 => (c i).den)
    have hd_ne0 : d ≠ 0 := by
      intro h0; rcases (Finset.lcm_eq_zero_iff).mp h0 with ⟨i, _, hi⟩
      exact (Rat.den_pos (c i)).ne' hi
    have hd_eq1 : d = 1 := by
      by_contra hd1
      rcases Nat.exists_prime_and_dvd hd1 with ⟨p, hp, hpd⟩
      let m : ℕ := d / p
      have hpm : p * m = d := Nat.mul_div_cancel' hpd
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd_ne0) hpd) hp.pos
      let q : Fin 10 → ℕ := fun i => d / (c i).den
      have hq_mul : ∀ i : Fin 10, (c i).den * q i = d := fun i =>
        Nat.mul_div_cancel' (Finset.dvd_lcm (Finset.mem_univ i))
      let a : Fin 10 → ℤ := fun i => (c i).num * (q i : ℤ)
      have hy_eq : (m : ℤ) • (z : F45) = ∑ i : Fin 10, ((a i : ℚ) / (p : ℚ)) • b i := by
        have hz_repr := (b.sum_repr (z : F45)).symm
        calc (m : ℤ) • (z : F45)
            = ((m : ℤ) : ℚ) • (∑ i : Fin 10, c i • b i) :=
              by rw [Int.cast_smul_eq_zsmul ℚ, ← hz_repr]
          _ = ∑ i : Fin 10, (((m : ℤ) : ℚ) * c i) • b i := by
              rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => smul_smul _ _ _
          _ = ∑ i : Fin 10, ((a i : ℚ) / (p : ℚ)) • b i := by
              refine Finset.sum_congr rfl fun i _ => ?_; congr 1
              have hpQ_ne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
              have hden_ne : ((c i).den : ℚ) ≠ 0 := by exact_mod_cast (Rat.den_pos (c i)).ne'
              have hpmQ : (p : ℚ) * (m : ℚ) = (d : ℚ) := by exact_mod_cast hpm
              have hqQ : ((c i).den : ℚ) * (q i : ℚ) = (d : ℚ) := by exact_mod_cast hq_mul i
              have hnum := Rat.mul_den_eq_num (c i)
              dsimp only [a]; push_cast; field_simp [hpQ_ne]
              apply mul_right_cancel₀ hden_ne
              calc (m : ℚ) * c i * (p : ℚ) * ((c i).den : ℚ)
                  = ((p : ℚ) * (m : ℚ)) * (c i * ((c i).den : ℚ)) := by ring
                _ = (d : ℚ) * ((c i).num : ℚ) := by rw [hpmQ, hnum]
                _ = (((c i).den : ℚ) * (q i : ℚ)) * ((c i).num : ℚ) := by rw [hqQ]
                _ = ((c i).num : ℚ) * (q i : ℚ) * ((c i).den : ℚ) := by ring
      have hex_k : ∃ k : Fin 10, ¬ ((p : ℤ) ∣ a k) := by
        by_contra hall; push Not at hall
        have hdvd_m : ∀ i ∈ (Finset.univ : Finset (Fin 10)), (c i).den ∣ m := by
          intro i _
          rcases Int.Prime.dvd_mul' hp (hall i) with hnum | hq
          · have hcop : Nat.Coprime (c i).den p := by
              have hred : Nat.Coprime (c i).num.natAbs (c i).den := (c i).reduced
              have hp_dvd_abs : p ∣ (c i).num.natAbs := Int.ofNat_dvd_left.mp hnum
              exact (hred.coprime_dvd_left hp_dvd_abs).symm
            have hpm_eq : (c i).den ∣ p * m := by rw [hpm]; exact Finset.dvd_lcm (Finset.mem_univ i)
            exact hcop.dvd_of_dvd_mul_left hpm_eq
          · have hpq : p ∣ q i := Int.natCast_dvd_natCast.mp hq
            rcases hpq with ⟨r, hr⟩; refine ⟨r, ?_⟩
            have h1 : p * m = p * ((c i).den * r) := by
              calc p * m = d := hpm
                _ = (c i).den * q i := (hq_mul i).symm
                _ = (c i).den * (p * r) := by rw [hr]
                _ = p * ((c i).den * r) := by ring
            exact Nat.eq_of_mul_eq_mul_left hp.pos h1
        have hdm : d ∣ m := Finset.lcm_dvd hdvd_m
        have hle : d ≤ m := Nat.le_of_dvd hm_pos hdm
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith [hpm, hle, hp2, hm_pos]
      have hy_int : IsIntegral ℤ (∑ i : Fin 10, ((a i : ℚ) / (p : ℚ)) • b i) := by
        rw [← hy_eq, zsmul_eq_mul]; exact (isIntegral_algebraMap (x := (m : ℤ))).mul z.2
      exact h_no_prime_denom p hp a hex_k hy_int
    refine ⟨fun i => (c i).num, ?_⟩
    have hc_int : ∀ i : Fin 10, c i = ((c i).num : ℚ) := by
      intro i
      have hden1 : (c i).den = 1 :=
        Nat.eq_one_of_dvd_one (hd_eq1 ▸ Finset.dvd_lcm (Finset.mem_univ i))
      have h := Rat.mul_den_eq_num (c i); rw [hden1, Nat.cast_one, mul_one] at h; exact h
    conv_lhs => rw [← b.sum_repr (z : F45)]
    refine Finset.sum_congr rfl fun i _ => ?_
    change c i • b i = ((c i).num : F45) * simplicialBasis45 i
    conv_lhs => rw [hc_int i]
    rw [hb i, Algebra.smul_def, map_intCast]
  have h_25 : ∀ z : NumberField.RingOfIntegers F45,
      ∃ P : Polynomial ℤ, (25 : F45) * (z : F45) = Polynomial.aeval s45 P := by
    intro z; rcases h_int_coords z with ⟨c, hc⟩
    refine ⟨∑ i : Fin 10, Polynomial.C (c i) * P_basis i, ?_⟩
    rw [hc, Finset.mul_sum]; simp only [map_sum, map_mul, Polynomial.aeval_C]
    simp only [eq_intCast]
    refine Finset.sum_congr rfl fun i _ => ?_; rw [← hP_basis i]; ring
  have h_discrF : |NumberField.discr F45| = 29 ^ 6 * 1009 ^ 3 := by
    let v : Fin 10 → NumberField.RingOfIntegers F45 := fun i => ⟨simplicialBasis45 i, hB_int i⟩
    have hli : LinearIndependent ℤ v := by
      have hliQ : LinearIndependent ℚ simplicialBasis45 := by
        convert b.linearIndependent using 1; ext i; exact (hb i).symm
      exact LinearIndependent.of_comp (integralClosure ℤ F45).val.toLinearMap
        (hliQ.restrict_scalars' ℤ)
    have hsp : (⊤ : Submodule ℤ (NumberField.RingOfIntegers F45)) ≤
      Submodule.span ℤ (Set.range v) := by
      intro z _; rcases h_int_coords z with ⟨c, hc⟩
      rw [Submodule.mem_span_range_iff_exists_fun ℤ]; refine ⟨c, ?_⟩
      apply NumberField.RingOfIntegers.ext; rw [hc]
      push_cast; refine Finset.sum_congr rfl fun i _ => ?_; rw [zsmul_eq_mul]; rfl
    let b_int : Module.Basis (Fin 10) ℤ (NumberField.RingOfIntegers F45) := Module.Basis.mk hli hsp
    have hb_int_coe : ∀ i : Fin 10, ((b_int i : NumberField.RingOfIntegers F45) : F45) =
        simplicialBasis45 i := fun i => by
      change ((Module.Basis.mk hli hsp i : NumberField.RingOfIntegers F45) : F45) =
        simplicialBasis45 i
      rw [Module.Basis.mk_apply]
      rfl
    have hdiscr_eq := NumberField.discr_eq_discr F45 b_int
    have hdiscr_Q : ((NumberField.discr F45 : ℤ) : ℚ) = 29 ^ 6 * 1009 ^ 3 := by
      rw [← hdiscr_eq, Algebra.discr_def, ← eq_intCast (Int.castRingHom ℚ), RingHom.map_det]
      have hmat : (Int.castRingHom ℚ).mapMatrix (Algebra.traceMatrix ℤ b_int) =
          Algebra.traceMatrix ℚ simplicialBasis45 := by
        ext i j; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
          Algebra.traceForm_apply, eq_intCast]
        rw [Algebra.coe_trace_int]
        change Algebra.trace ℚ F45 (((b_int i : NumberField.RingOfIntegers F45) : F45) *
          ((b_int j : NumberField.RingOfIntegers F45) : F45)) = _
        rw [hb_int_coe i, hb_int_coe j]
      rw [hmat, ← Algebra.discr_def, h_discr_b]
    have hdiscr_Z : NumberField.discr F45 = 29 ^ 6 * 1009 ^ 3 := by
      apply Int.cast_injective (α := ℚ)
      simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hdiscr_Q
    rw [hdiscr_Z]; norm_num
  have h_quad_witness : ∀ (r : ℤ) (q : ℕ), q.Prime → ∀ (s₀ p₀ α₀ : ZMod q),
      (25 : ZMod q) ≠ 0 → 2 * ((q - 1) / 2) = q - 1 → 1 ≤ (q - 1) / 2 → (1 : ZMod q) ≠ -1 →
      (polyGs45 (ZMod q)).eval s₀ = 0 →
      (25 : ZMod q) * p₀ = (P0.map (Int.castRingHom (ZMod q))).eval s₀ →
      α₀ = (r : ZMod q) ^ 2 - (r : ZMod q) * s₀ + p₀ →
      α₀ ^ ((q - 1) / 2) = -1 →
      Irreducible (quadPoly45 r) := by
    intro r q hq s₀ p₀ α₀ h25ne h2k hk1 h1m1 hgs_s0 hp0_eq hα0_eq hα0_nsq
    have : Fact q.Prime := ⟨hq⟩
    have hdegQ : (quadPoly45 r).natDegree = 2 := by simp only [quadPoly45]; compute_degree!
    have hQne : quadPoly45 r ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hdegQ; omega
    rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
      Multiset.eq_zero_iff_forall_notMem]
    intro z hz; rw [Polynomial.mem_roots hQne, Polynomial.IsRoot.def] at hz
    have hz2 : z ^ 2 = alpha45 r := by
      simp only [quadPoly45, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C] at hz
      linear_combination hz
    have hα_int : IsIntegral ℤ (alpha45 r) := by
      dsimp only [alpha45]
      exact (((isIntegral_algebraMap (x := r)).pow 2).sub
        ((isIntegral_algebraMap (x := r)).mul hs_int)).add hp_int
    have hz_int : IsIntegral ℤ z := IsIntegral.of_pow (by norm_num : 0 < 2) (hz2.symm ▸ hα_int)
    rcases h_25 ⟨z, hz_int⟩ with ⟨Pz, hPz⟩
    change (25 : F45) * z = Polynomial.aeval s45 Pz at hPz
    let D : Polynomial ℤ :=
      Pz ^ 2 - (625 * Polynomial.C (r ^ 2) - 625 * Polynomial.C r * Polynomial.X + 25 * P0)
    have hD_aeval : Polynomial.aeval s45 D = 0 := by
      simp only [D, map_sub, map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_C,
        Polynomial.aeval_X, ← hPz, hP0]
      simp only [eq_intCast]
      have hα_def : alpha45 r = (r : F45) ^ 2 - (r : F45) * s45 + p45 := rfl
      linear_combination 625 * hz2 + 625 * hα_def
    rcases h_dvd_of_aeval_zero D hD_aeval with ⟨Q, hQ⟩
    let πq := Int.castRingHom (ZMod q)
    have hev_D := congrArg (fun f => (f.map πq).eval s₀) hQ
    have hgs_mq : (polyGs45 ℤ).map πq = polyGs45 (ZMod q) := by
      simp only [polyGs45, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
    simp only [Polynomial.map_mul, Polynomial.eval_mul, hgs_mq, hgs_s0, zero_mul] at hev_D
    have hPz_sq : ((Pz.map πq).eval s₀) ^ 2 = (25 : ZMod q) ^ 2 * α₀ := by
      simp only [D, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_ofNat, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_sub,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat,
        Polynomial.eval_C, Polynomial.eval_X, ← hp0_eq, πq] at hev_D
      simp only [eq_intCast, Int.cast_pow] at hev_D
      rw [hα0_eq]; linear_combination hev_D
    let w : ZMod q := (25 : ZMod q)⁻¹ * (Pz.map πq).eval s₀
    have hw2 : w ^ 2 = α₀ := by
      dsimp only [w]; rw [mul_pow, hPz_sq, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h25ne,
        one_pow, one_mul]
    by_cases hw0 : w = 0
    · rw [hw0, zero_pow (by norm_num)] at hw2
      rw [← hw2, zero_pow (by omega)] at hα0_nsq
      have h10 : (1 : ZMod q) = 0 := by linear_combination hα0_nsq
      exact one_ne_zero h10
    · have hf := ZMod.pow_card_sub_one_eq_one hw0
      rw [← h2k, pow_mul, hw2, hα0_nsq] at hf; exact h1m1 hf.symm
  have h_quad : ∀ r : ℤ, r ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) → Irreducible (quadPoly45 r) := by
    intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · refine h_quad_witness (-2) 19 (by norm_num) 13 10 2 (by decide) (by decide) (by decide)
          (by decide) ?_ ?_ (by decide) (by decide)
      · simp only [polyGs45, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]; decide
      · dsimp only [P0]; simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_neg,
          Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat,
          Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]; decide
    · refine h_quad_witness (-1) 23 (by norm_num) 5 22 5 (by decide) (by decide) (by decide)
          (by decide) ?_ ?_ (by decide) (by decide)
      · simp only [polyGs45, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]; decide
      · dsimp only [P0]; simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_neg,
          Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat,
          Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]; decide
    · refine h_quad_witness 0 19 (by norm_num) 13 10 10 (by decide) (by decide) (by decide)
          (by decide) ?_ ?_ (by decide) (by decide)
      · simp only [polyGs45, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]; decide
      · dsimp only [P0]; simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_neg,
          Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat,
          Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]; decide
    · refine h_quad_witness 1 23 (by norm_num) 7 13 7 (by decide) (by decide) (by decide)
          (by decide) ?_ ?_ (by decide) (by decide)
      · simp only [polyGs45, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]; decide
      · dsimp only [P0]; simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_neg,
          Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat,
          Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]; decide
    · refine h_quad_witness 2 29 (by norm_num) 17 4 3 (by decide) (by decide) (by decide)
          (by decide) ?_ ?_ (by decide) (by decide)
      · simp only [polyGs45, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]; decide
      · dsimp only [P0]; simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_neg,
          Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat,
          Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]; decide
  exact ⟨hs_int, hp_int, h_discrF, h_25, h_delta_norm, h_quad⟩

end SingmastersConjecture

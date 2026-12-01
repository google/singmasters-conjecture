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
-- Ported 10x10 integer matrix decidability proof requires >200k heartbeats
theorem f45_integral_basis_and_discr [Fact (Irreducible (polyGs45 ℚ))] :
    IsIntegral ℤ s45 ∧
    IsIntegral ℤ p45 ∧
    |NumberField.discr F45| = 29 ^ 6 * 1009 ^ 3 ∧
    (∀ z : NumberField.RingOfIntegers F45,
      ∃ P : Polynomial ℤ, (25 : F45) * (z : F45) = Polynomial.aeval s45 P) ∧
    Algebra.norm ℚ delta45 = 848569 ∧
    (∀ r : ℤ, r ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) → Irreducible (quadPoly45 r)) :=
by
  let simplicialBasis45 : Fin 10 → F45 := fun i => match i.val with
    | 0 => 1 | 1 => s45 | 2 => s45 ^ 2 | 3 => s45 ^ 3 | 4 => p45 | 5 => s45 * p45
    | 6 => s45 ^ 2 * p45 | 7 => p45 ^ 2 | 8 => s45 * p45 ^ 2 | _ => p45 ^ 3
  let mulMatS45 : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of fun i j => match i.val, j.val with
    | 0, 3 => -4 | 0, 6 => 5 | 1, 0 => 1 | 1, 8 => 5 | 2, 1 => 1 | 2, 3 => 5 | 2, 9 => 5
    | 3, 2 => 1 | 4, 3 => -5 | 4, 8 => 4 | 4, 9 => -5 | 5, 4 => 1 | 5, 6 => 5 | 5, 9 => 4
    | 6, 3 => 3 | 6, 5 => 1 | 7, 3 => -1 | 7, 8 => 5 | 8, 6 => 2 | 8, 7 => 1 | 9, 8 => 1
    | _, _ => 0
  let mulMatP45 : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of fun i j => match i.val, j.val with
    | 0, 3 => 5 | 1, 6 => 5 | 2, 8 => 5 | 3, 9 => 5 | 4, 0 => 1 | 4, 6 => 4 | 4, 8 => -5
    | 5, 1 => 1 | 5, 3 => 5 | 5, 8 => 4 | 5, 9 => -10 | 6, 2 => 1 | 6, 9 => 4 | 7, 4 => 1
    | 7, 6 => 5 | 7, 9 => -4 | 8, 3 => 2 | 8, 5 => 1 | 9, 6 => 1 | 9, 7 => 1 | 9, 9 => -5
    | _, _ => 0
  have h_gs : s45 ^ 10 - 15 * s45 ^ 8 + 63 * s45 ^ 6 - 55 * s45 ^ 5 - 85 * s45 ^ 4 +
      100 * s45 ^ 3 + 36 * s45 ^ 2 - 45 * s45 - 25 = 0 := by
    have h0 : Polynomial.aeval s45 (polyGs45 ℚ) = 0 := AdjoinRoot.eval₂_root (polyGs45 ℚ)
    simp only [polyGs45, map_sub, map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X] at h0
    exact h0
  have h_p25 : (25 : F45) * p45 =
      -s45 ^ 7 + 14 * s45 ^ 5 - 49 * s45 ^ 3 + 65 * s45 ^ 2 + 36 * s45 - 85 := by
    rw [show p45 = (-1 / 25 : F45) * s45 ^ 7 + (14 / 25 : F45) * s45 ^ 5 - (49 / 25 : F45) *
      s45 ^ 3 + (13 / 5 : F45) * s45 ^ 2 + (36 / 25 : F45) * s45 - 17 / 5 by
      simp [p45, p45Poly, Algebra.smul_def]]; ring
  have h_A : p45 ^ 2 + (5 - 3 * s45 ^ 2) * p45 + (s45 ^ 4 - 5 * s45 ^ 2 + 4) = 0 :=
    (mul_eq_zero.mp (by
      rw [show (625 : F45) * (p45 ^ 2 + (5 - 3 * s45 ^ 2) * p45 + (s45 ^ 4 - 5 * s45 ^ 2 + 4)) =
        (25 * p45) ^ 2 + 25 * (5 - 3 * s45 ^ 2) * (25 * p45) + 625 * (s45 ^ 4 - 5 * s45 ^ 2 + 4)
        by ring, h_p25]
      linear_combination (s45 ^ 4 - 13 * s45 ^ 2 + 36) * h_gs)).resolve_left (by norm_num)
  have h_B : 2 * s45 * p45 ^ 2 + (5 * s45 - s45 ^ 3) * p45 + 5 = 0 :=
    (mul_eq_zero.mp (by
      rw [show (625 : F45) * (2 * s45 * p45 ^ 2 + (5 * s45 - s45 ^ 3) * p45 + 5) =
        2 * s45 * (25 * p45) ^ 2 + 25 * (5 * s45 - s45 ^ 3) * (25 * p45) + 3125 by ring, h_p25]
      linear_combination (2 * s45 ^ 5 - 26 * s45 ^ 3 + 72 * s45 - 125) * h_gs)).resolve_left
      (by norm_num)
  have h_R1 : s45 ^ 4 = -4 + 5 * s45 ^ 2 - 5 * p45 + 3 * s45 ^ 2 * p45 - p45 ^ 2 := by
    linear_combination h_A
  have h_R2 : s45 ^ 3 * p45 = 5 + 5 * s45 * p45 + 2 * s45 * p45 ^ 2 := by linear_combination -h_B
  have h_R3 : s45 ^ 2 * p45 ^ 2 = 5 * s45 + 4 * p45 + 5 * p45 ^ 2 + p45 ^ 3 := by
    linear_combination -p45 * h_A - s45 * h_B
  have h_R4 : s45 * p45 ^ 3 = 5 * s45 ^ 2 - 5 * p45 + 4 * s45 * p45 := by
    linear_combination s45 * h_R3 - p45 * h_R2
  have h_R5 : p45 ^ 4 = 5 * s45 ^ 3 - 10 * s45 * p45 + 4 * s45 ^ 2 * p45 - 4 * p45 ^ 2 -
      5 * p45 ^ 3 := by linear_combination s45 * h_R4 - p45 * h_R3
  have hsum10 (f : Fin 10 → F45) : ∑ i : Fin 10, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
    rw [show (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} by decide]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true]; ring
  have hcol_s (j : Fin 10) : s45 * simplicialBasis45 j =
      ∑ i : Fin 10, ((mulMatS45 i j : ℤ) : ℚ) • simplicialBasis45 i := by
    rw [hsum10]; fin_cases j <;> dsimp [simplicialBasis45, mulMatS45] <;>
      simp only [Algebra.smul_def, map_intCast] <;> norm_num <;>
      first | linear_combination h_R1 | linear_combination h_R2 |
        linear_combination h_R3 | linear_combination h_R4 | ring
  have hcol_p (j : Fin 10) : p45 * simplicialBasis45 j =
      ∑ i : Fin 10, ((mulMatP45 i j : ℤ) : ℚ) • simplicialBasis45 i := by
    rw [hsum10]; fin_cases j <;> dsimp [simplicialBasis45, mulMatP45] <;>
      simp only [Algebra.smul_def, map_intCast] <;> norm_num <;>
      first | linear_combination h_R2 | linear_combination h_R3 |
        linear_combination h_R4 | linear_combination h_R5 | ring
  let M_O : Submodule ℤ F45 := Submodule.span ℤ (Set.range simplicialBasis45)
  have hB_mem (i : Fin 10) : simplicialBasis45 i ∈ M_O := Submodule.subset_span ⟨i, rfl⟩
  have hmul_step (t : F45) (M : Matrix (Fin 10) (Fin 10) ℤ)
      (hcol : ∀ j, t * simplicialBasis45 j = ∑ i, ((M i j : ℤ) : ℚ) • simplicialBasis45 i)
      (x : F45) (hx : x ∈ M_O) : t * x ∈ M_O := by
    rcases (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx with ⟨c, rfl⟩
    rw [Finset.mul_sum]; refine Submodule.sum_mem M_O fun j _ => ?_
    rw [mul_smul_comm]; refine Submodule.smul_mem M_O (c j) ?_
    rw [hcol j]; refine Submodule.sum_mem M_O fun i _ => ?_
    rw [Int.cast_smul_eq_zsmul ℚ]; exact Submodule.smul_mem M_O _ (hB_mem i)
  have hs_mul := hmul_step s45 mulMatS45 hcol_s; have hp_mul := hmul_step p45 mulMatP45 hcol_p
  have hB_mul (j : Fin 10) (x : F45) (hx : x ∈ M_O) : simplicialBasis45 j * x ∈ M_O := by
    fin_cases j <;> dsimp [simplicialBasis45]
    · simpa using hx
    · exact hs_mul x hx
    · simpa [sq, mul_assoc] using hs_mul _ (hs_mul x hx)
    · simpa [pow_succ, mul_assoc] using hs_mul _ (hs_mul _ (hs_mul x hx))
    · exact hp_mul x hx
    · simpa [mul_assoc] using hs_mul _ (hp_mul x hx)
    · simpa [sq, mul_assoc] using hs_mul _ (hs_mul _ (hp_mul x hx))
    · simpa [sq, mul_assoc] using hp_mul _ (hp_mul x hx)
    · simpa [sq, mul_assoc] using hs_mul _ (hp_mul _ (hp_mul x hx))
    · simpa [pow_succ, mul_assoc] using hp_mul _ (hp_mul _ (hp_mul x hx))
  let S_O : Subalgebra ℤ F45 :=
    { carrier := M_O, one_mem' := hB_mem 0, zero_mem' := M_O.zero_mem
      add_mem' := fun hx hy => M_O.add_mem hx hy
      mul_mem' := fun hx hy => by
        rcases (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx with ⟨c, rfl⟩
        rw [Finset.sum_mul]; exact Submodule.sum_mem M_O fun j _ => by
          rw [smul_mul_assoc]; exact Submodule.smul_mem M_O _ (hB_mul j _ hy)
      algebraMap_mem' := fun n => by
        rw [show algebraMap ℤ F45 n = n • (1 : F45) by rw [zsmul_eq_mul, mul_one]; rfl]
        exact M_O.smul_mem n (hB_mem 0) }
  have hS_fg : (Subalgebra.toSubmodule S_O).FG := Submodule.fg_span (Set.finite_range _)
  have hB_int (i : Fin 10) : IsIntegral ℤ (simplicialBasis45 i) :=
    IsIntegral.of_mem_of_fg S_O hS_fg _ (hB_mem i)
  have hs_int : IsIntegral ℤ s45 := hB_int 1; have hp_int : IsIntegral ℤ p45 := hB_int 4
  have h_aeval_mem_S (P : Polynomial ℤ) : Polynomial.aeval s45 P ∈ S_O :=
    Polynomial.induction_on' P (fun _ _ hp hq => by rw [map_add]; exact S_O.add_mem hp hq)
      fun n a => by
        rw [Polynomial.aeval_monomial]; exact S_O.mul_mem (S_O.algebraMap_mem a)
          (S_O.pow_mem (hB_mem 1) n)
  have h_span_s (P : Polynomial ℤ) : ∃ c : Fin 10 → ℤ,
      Polynomial.aeval s45 P = ∑ i : Fin 10, (c i : F45) * simplicialBasis45 i := by
    rcases (Submodule.mem_span_range_iff_exists_fun ℤ).mp (h_aeval_mem_S P) with ⟨c, hc⟩
    exact ⟨c, hc.symm.trans (Finset.sum_congr rfl fun _ _ => zsmul_eq_mul _ _)⟩
  have h_aeval_int (P : Polynomial ℤ) : IsIntegral ℤ (Polynomial.aeval s45 P) :=
    IsIntegral.of_mem_of_fg S_O hS_fg _ (h_aeval_mem_S P)
  have hfinrank := finrank_F45; let pb := AdjoinRoot.powerBasis (polyGs45_monic ℚ).ne_zero
  have hsp_Q : (⊤ : Submodule ℚ F45) ≤ Submodule.span ℚ (Set.range simplicialBasis45) := by
    intro x _; rw [← pb.basis.sum_repr x]; refine Submodule.sum_mem _ fun k _ => ?_
    refine Submodule.smul_mem _ _ ?_; rw [pb.basis_eq_pow, AdjoinRoot.powerBasis_gen]
    rcases h_span_s (Polynomial.X ^ (k : ℕ)) with ⟨c, hc⟩; change s45 ^ (k : ℕ) ∈ _
    rw [show s45 ^ (k : ℕ) = Polynomial.aeval s45 (Polynomial.X ^ (k : ℕ) : Polynomial ℤ) by simp,
      hc]
    exact Submodule.sum_mem _ fun i _ => by
      rw [show (c i : F45) * simplicialBasis45 i = ((c i : ℤ) : ℚ) • simplicialBasis45 i by
        rw [Algebra.smul_def, map_intCast]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b : Module.Basis (Fin 10) ℚ F45 :=
    basisOfTopLeSpanOfCardEqFinrank simplicialBasis45 hsp_Q (by rw [Fintype.card_fin, hfinrank])
  have hb (i : Fin 10) : b i = simplicialBasis45 i :=
    congrFun (coe_basisOfTopLeSpanOfCardEqFinrank simplicialBasis45 hsp_Q
      (by rw [Fintype.card_fin, hfinrank])) i
  have hleft_mat (t : F45) (M : Matrix (Fin 10) (Fin 10) ℤ)
      (hcol : ∀ j, t * simplicialBasis45 j = ∑ i, ((M i j : ℤ) : ℚ) • simplicialBasis45 i) :
      Algebra.leftMulMatrix b t = (Int.castRingHom ℚ).mapMatrix M := by
    ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul, hb j, hcol j, RingHom.mapMatrix_apply,
      Matrix.map_apply, eq_intCast, show (∑ r, ((M r j : ℤ) : ℚ) • simplicialBasis45 r) =
        ∑ r, ((M r j : ℤ) : ℚ) • b r from Finset.sum_congr rfl fun r _ => by rw [hb r],
      b.repr_sum_self]
  have hMs := hleft_mat s45 mulMatS45 hcol_s; have hMp := hleft_mat p45 mulMatP45 hcol_p
  let P0 : Polynomial ℤ := -Polynomial.X ^ 7 + 14 * Polynomial.X ^ 5 - 49 * Polynomial.X ^ 3 +
    65 * Polynomial.X ^ 2 + 36 * Polynomial.X - 85
  let Pp2 : Polynomial ℤ :=
    25 * (-Polynomial.X ^ 4 + 5 * Polynomial.X ^ 2 - 4) + (3 * Polynomial.X ^ 2 - 5) * P0
  let Pp3 : Polynomial ℤ := (Polynomial.X ^ 2 - 5) * Pp2 - 4 * P0 - 125 * Polynomial.X
  have hP0 : Polynomial.aeval s45 P0 = (25 : F45) * p45 := by
    simp only [P0, map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat, Polynomial.aeval_X]
    exact h_p25.symm
  have hPp2 : Polynomial.aeval s45 Pp2 = (25 : F45) * p45 ^ 2 := by
    simp only [Pp2, map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat, Polynomial.aeval_X, hP0]
    linear_combination -25 * h_A
  have hPp3 : Polynomial.aeval s45 Pp3 = (25 : F45) * p45 ^ 3 := by
    simp only [Pp3, map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_X, hP0, hPp2]
    linear_combination 25 * h_R3
  let P_basis : Fin 10 → Polynomial ℤ := fun i => match i.val with
    | 0 => 25 | 1 => 25 * Polynomial.X | 2 => 25 * Polynomial.X ^ 2 | 3 => 25 * Polynomial.X ^ 3
    | 4 => P0 | 5 => Polynomial.X * P0 | 6 => Polynomial.X ^ 2 * P0 | 7 => Pp2
    | 8 => Polynomial.X * Pp2 | _ => Pp3
  have hP_basis (i : Fin 10) : (25 : F45) * simplicialBasis45 i =
      Polynomial.aeval s45 (P_basis i) := by
    fin_cases i <;> dsimp [simplicialBasis45, P_basis] <;>
      simp only [map_mul, map_pow, map_ofNat, Polynomial.aeval_X, hP0, hPp2, hPp3] <;> try ring
  have tri_lo (L : Matrix (Fin 10) (Fin 10) ℤ)
      (h0 : (Matrix.of fun i j : Fin 10 => if i < j then L i j else 0) = 0) :
      L.BlockTriangular OrderDual.toDual := fun i j hij => by
    simpa [show i < j from hij] using congrFun (congrFun h0 i) j
  have tri_hi (U : Matrix (Fin 10) (Fin 10) ℤ)
      (h0 : (Matrix.of fun i j : Fin 10 => if j < i then U i j else 0) = 0) :
      U.BlockTriangular id := fun i j hij => by
    simpa [show j < i from hij] using congrFun (congrFun h0 i) j
  have h_discr_b : Algebra.discr ℚ simplicialBasis45 = 29 ^ 6 * 1009 ^ 3 := by
    let M_B : Fin 10 → Matrix (Fin 10) (Fin 10) ℤ := fun i => match i.val with
      | 0 => 1 | 1 => mulMatS45 | 2 => mulMatS45 ^ 2 | 3 => mulMatS45 ^ 3 | 4 => mulMatP45
      | 5 => mulMatS45 * mulMatP45 | 6 => mulMatS45 ^ 2 * mulMatP45 | 7 => mulMatP45 ^ 2
      | 8 => mulMatS45 * mulMatP45 ^ 2 | _ => mulMatP45 ^ 3
    have hMB_eq : ∀ i, Algebra.leftMulMatrix b (simplicialBasis45 i) =
        (Int.castRingHom ℚ).mapMatrix (M_B i) := fun i => by
      fin_cases i <;> dsimp only [simplicialBasis45, M_B] <;>
        simp only [map_one, map_mul, map_pow, hMs, hMp]
    let T_exp : Matrix (Fin 10) (Fin 10) ℤ := !![
      10,0,30,0,-5,0,32,33,25,-65; 0,30,0,198,0,32,100,25,80,175;
      30,0,198,275,32,100,320,80,450,128; 0,198,275,1590,100,320,1550,450,656,1230;
      -5,0,32,100,33,25,80,-65,175,321; 0,32,100,320,25,80,450,175,128,95;
      32,100,320,1550,80,450,656,128,1230,695; 33,25,80,450,-65,175,128,321,95,-775;
      25,80,450,656,175,128,1230,95,695,1425; -65,175,128,1230,321,95,695,-775,1425,3603]
    let L_int : Matrix (Fin 10) (Fin 10) ℤ := !![
      1,0,0,0,0,0,0,0,0,0; 0,1,0,0,0,0,0,0,0,0; -3,0,1,0,0,0,0,0,0,0;
      4125,-3564,-1375,540,0,0,0,0,0,0; 650885,140250,-141896,-21250,450394,0,0,0,0,0;
      55875,53570,-12600,-13626,36150,34089,0,0,0,0;
      58821,-31500,-22790,1750,11270,3875,4745,0,0,0;
      310386,-173625,-120434,11800,66686,15050,23132,3102,0,0;
      27550,22980,-14950,-6692,37550,10038,-2625,10500,3930,0;
      1190,1700,-726,-500,2494,750,-345,980,250,80]
    let U_int : Matrix (Fin 10) (Fin 10) ℤ := !![
      10,0,30,0,-5,0,32,33,25,-65; 0,30,0,198,0,32,100,25,80,175;
      0,0,108,275,47,100,224,-19,375,323;
      0,0,0,-225197,-10625,-78748,172600,180025,-446505,-403625;
      0,0,0,0,4942905,-5241750,-7459380,-25204335,28517875,82512511;
      0,0,0,0,0,-275210,224750,-340750,1763461,2212700;
      0,0,0,0,0,0,-89958,670828,-1852375,-2816915; 0,0,0,0,0,0,0,3833191,-10241350,-14952371;
      0,0,0,0,0,0,0,0,-234088,731525; 0,0,0,0,0,0,0,0,0,29261]
    have h_tr_eq : (Matrix.of fun i j : Fin 10 => (M_B i * M_B j).trace) = T_exp := by decide
    have h_tr_mat : Algebra.traceMatrix ℚ simplicialBasis45 =
        (Int.castRingHom ℚ).mapMatrix T_exp := by
      ext i j; simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
        RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
      rw [Algebra.trace_eq_matrix_trace b, map_mul, hMB_eq i, hMB_eq j, ← map_mul]
      simp only [Matrix.trace, Matrix.diag_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        eq_intCast, ← Int.cast_sum]
      exact congrArg Int.cast (congrFun (congrFun h_tr_eq i) j)
    have hLT : L_int * T_exp = U_int := by decide
    have hdet_T : T_exp.det = 29 ^ 6 * 1009 ^ 3 := by
      have hdm := congrArg Matrix.det hLT
      rw [Matrix.det_mul, Matrix.det_of_isLowerTriangular L_int (tri_lo L_int (by decide)),
        Matrix.det_of_isUpperTriangular (tri_hi U_int (by decide))] at hdm
      exact mul_left_cancel₀ (by decide) (hdm.trans (by decide))
    rw [Algebra.discr_def, h_tr_mat, ← RingHom.map_det, hdet_T]; norm_num
  have h_delta_norm : Algebra.norm ℚ delta45 = 848569 := by
    let M_delta_exp : Matrix (Fin 10) (Fin 10) ℤ := !![
      0,0,-4,-5,0,5,0,0,0,0; 0,0,0,-4,0,0,-5,5,0,0; 1,0,5,0,0,0,0,0,-10,0; 0,1,0,5,0,0,0,0,0,-15;
      -4,0,-5,0,0,0,-8,4,15,0; 0,-4,0,-10,0,5,0,0,-8,35; 0,0,-1,0,1,0,5,0,0,-12;
      0,0,-1,0,-4,0,-10,5,0,16; 0,0,0,-3,0,-2,0,0,5,0; 0,0,0,0,0,0,-2,-3,0,20]
    have hMd : mulMatS45 * mulMatS45 - 4 • mulMatP45 = M_delta_exp := by decide
    have hMd_left : Algebra.leftMulMatrix b delta45 =
        (Int.castRingHom ℚ).mapMatrix M_delta_exp := by
      rw [← hMd]; simp only [delta45, map_sub, map_mul, map_ofNat, sq, hMs, hMp]; ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.map_apply, eq_intCast, Matrix.ofNat_apply]; simp
    let σ : Equiv.Perm (Fin 10) := Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 4 6
    have hσ : Equiv.Perm.sign σ = -1 := by
      simp [σ, Equiv.Perm.sign_swap (show (0 : Fin 10) ≠ 2 by decide),
        Equiv.Perm.sign_swap (show (1 : Fin 10) ≠ 3 by decide),
        Equiv.Perm.sign_swap (show (4 : Fin 10) ≠ 6 by decide)]
    let Ld_int : Matrix (Fin 10) (Fin 10) ℤ := !![
      1,0,0,0,0,0,0,0,0,0; 0,1,0,0,0,0,0,0,0,0; 0,0,1,0,0,0,0,0,0,0; 0,0,0,1,0,0,0,0,0,0;
      0,0,-4,5,16,0,0,0,0,0; 0,8,0,5,0,2,0,0,0,0; 64,-240,60,-225,0,-60,16,0,0,0;
      860,1760,-440,1650,3988,440,215,997,0,0; 1200,18452,1025,-320,320,4613,300,80,14095,0;
      2620,10500,365,500,6692,2625,655,1673,7475,4495]
    let Ud_int : Matrix (Fin 10) (Fin 10) ℤ := !![
      1,0,5,0,0,0,0,0,-10,0; 0,1,0,5,0,0,0,0,0,-15; 0,0,-4,-5,0,5,0,0,0,0; 0,0,0,-4,0,0,-5,5,0,0;
      0,0,0,0,16,-20,55,25,0,-192; 0,0,0,0,0,10,-25,25,-16,-50; 0,0,0,0,0,0,997,-1061,80,1500;
      0,0,0,0,0,0,0,14095,-8895,-42904; 0,0,0,0,0,0,0,0,26071,-117885; 0,0,0,0,0,0,0,0,0,-29261]
    have hLd_mul : Ld_int * (M_delta_exp.submatrix σ id) = Ud_int := by decide
    have hdet_d : M_delta_exp.det = 848569 := by
      have hdm := congrArg Matrix.det hLd_mul
      rw [Matrix.det_mul, Matrix.det_of_isLowerTriangular Ld_int (tri_lo Ld_int (by decide)),
        Matrix.det_of_isUpperTriangular (tri_hi Ud_int (by decide)),
        Matrix.det_permute σ M_delta_exp, hσ] at hdm
      have h2 := mul_left_cancel₀ (by decide : (∏ i : Fin 10, Ld_int i i) ≠ 0)
        (by simpa using hdm.trans (by decide :
          (∏ i : Fin 10, Ud_int i i) = (∏ i : Fin 10, Ld_int i i) * (-848569)))
      omega
    rw [Algebra.norm_eq_matrix_det b delta45, hMd_left, ← RingHom.map_det, hdet_d]; norm_num
  clear hMs hMp hcol_s hcol_p hsum10 h_R1 h_R2 h_R3 h_R4 h_R5 h_A h_B h_p25 h_gs hs_mul hp_mul
    hB_mul hmul_step hS_fg h_aeval_mem_S hB_mem S_O M_O hPp2 hPp3 mulMatS45 mulMatP45 tri_lo tri_hi
  have hgsZ_aeval : Polynomial.aeval s45 (polyGs45 ℤ) = (0 : F45) := by
    rw [← Polynomial.aeval_map_algebraMap ℚ s45 (polyGs45 ℤ)]
    change Polynomial.aeval s45 ((polyGs45 ℤ).map (Int.castRingHom ℚ)) = 0
    rw [polyGs45_map, Polynomial.aeval_def]; exact AdjoinRoot.eval₂_root (polyGs45 ℚ)
  have h_lift_mod : ∀ (p : ℕ) [Fact p.Prime] (Q : Polynomial (ZMod p)),
      ∃ P : Polynomial ℤ, P.map (Int.castRingHom (ZMod p)) = Q := fun p _ Q =>
    ⟨∑ n ∈ Q.support, Polynomial.monomial n ((Q.coeff n).val : ℤ), by
      ext n; rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
      split_ifs with h <;> simp_all⟩
  have h_dvd_of_map_zero : ∀ (p : ℕ) (D : Polynomial ℤ), D.map (Int.castRingHom (ZMod p)) = 0 →
      ∃ T : Polynomial ℤ, D = Polynomial.C (p : ℤ) * T := fun p D hD =>
    ⟨∑ n ∈ D.support, Polynomial.monomial n (D.coeff n / (p : ℤ)), by
      ext n; rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
      split_ifs with h
      · exact (Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by
          simpa [Polynomial.coeff_map] using congrArg (fun f => f.coeff n) hD))).symm
      · push Not at h; simp [h]⟩
  have h_dedekind : ∀ (p : ℕ), p.Prime → ∀ (m : ℕ) (g : Fin m → Polynomial ℤ) (e : Fin m → ℕ)
      (h : Polynomial ℤ), polyGs45 ℤ = (∏ j : Fin m, g j ^ e j) + Polynomial.C (p : ℤ) * h →
      (∀ j, (g j).Monic) → (∀ j, 1 ≤ e j) →
      (∀ j, Irreducible ((g j).map (Int.castRingHom (ZMod p)))) →
      (∀ i j, i ≠ j → (g i).map (Int.castRingHom (ZMod p)) ≠ (g j).map (Int.castRingHom (ZMod p))) →
      (∀ j, 2 ≤ e j →
        ¬ (((g j).map (Int.castRingHom (ZMod p))) ∣ h.map (Int.castRingHom (ZMod p)))) →
      ∀ a : Polynomial ℤ, IsIntegral ℤ (Polynomial.aeval s45 a / (p : F45)) →
        polyGs45 (ZMod p) ∣ a.map (Int.castRingHom (ZMod p)) := by
    intro p hp m g e h hfac hmon he hirr hdist hndvd a ha_int
    have : Fact p.Prime := ⟨hp⟩; classical
    let π := Int.castRingHom (ZMod p)
    let gbar : Fin m → Polynomial (ZMod p) := fun j => (g j).map π
    let gsbar : Polynomial (ZMod p) := polyGs45 (ZMod p); let abar := a.map π
    have hfac_bar : gsbar = ∏ j : Fin m, gbar j ^ e j := by
      have hm := congrArg (Polynomial.map π) hfac
      rw [polyGs45_map, Polynomial.map_add, Polynomial.map_prod, Polynomial.map_mul,
        Polynomial.map_C] at hm
      simpa [gbar, gsbar, show π (p : ℤ) = 0 by simp [π], Polynomial.map_pow] using hm
    have hcop_pair : ∀ i j, i ≠ j → IsCoprime (gbar i) (gbar j) := fun i j hij =>
      (EuclideanDomain.dvd_or_coprime (gbar i) (gbar j) (hirr i)).elim (fun ⟨w, hw⟩ => by
        rcases Polynomial.isUnit_iff.mp
          (((hirr j).isUnit_or_isUnit hw).resolve_left (hirr i).not_isUnit) with ⟨c, _, rfl⟩
        have hlc := congrArg Polynomial.leadingCoeff hw
        rw [(hmon j |>.map π).leadingCoeff, Polynomial.leadingCoeff_mul,
          (hmon i |>.map π).leadingCoeff, Polynomial.leadingCoeff_C, one_mul] at hlc
        exact absurd (by rw [← hlc, map_one, mul_one] at hw; exact hw.symm) (hdist i j hij)) id
    by_contra hnot; let dbar := EuclideanDomain.gcd abar gsbar
    have hex_i : ∃ i, ¬ (gbar i ^ e i ∣ dbar) := by_contra fun hall => by
      push Not at hall
      have hprod : ∀ S : Finset (Fin m), ∏ j ∈ S, gbar j ^ e j ∣ dbar := fun S => by
        induction S using Finset.induction_on with
        | empty => simp
        | insert k S hk ih =>
          rw [Finset.prod_insert hk]
          exact (IsCoprime.prod_right fun j hj =>
            ((hcop_pair k j (fun hkj => hk (hkj ▸ hj))).pow_left).pow_right).mul_dvd
            (hall k) ih
      exact hnot ((hfac_bar ▸ hprod Finset.univ).trans (EuclideanDomain.gcd_dvd_left _ _))
    rcases hex_i with ⟨i, hni⟩
    let W := ∏ j ∈ Finset.univ.erase i, g j ^ e j; let u := g i ^ (e i - 1) * W
    have hgi_u : g i * u = ∏ j, g j ^ e j := by
      rw [show g i * u = (g i * g i ^ (e i - 1)) * W from by dsimp [u]; ring, ← pow_succ',
        Nat.sub_add_cancel (he i)]
      exact Finset.mul_prod_erase Finset.univ (fun j => g j ^ e j) (Finset.mem_univ i)
    rcases EuclideanDomain.gcd_dvd_right abar gsbar with ⟨qbar, hqbar⟩
    rcases (EuclideanDomain.dvd_or_coprime (gbar i) qbar (hirr i)).elim id fun hcop =>
        absurd (hcop.pow_left.dvd_of_dvd_mul_right (hqbar ▸ hfac_bar ▸
          (Finset.mul_prod_erase Finset.univ (fun j => gbar j ^ e j)
            (Finset.mem_univ i)) ▸ dvd_mul_right _ _)) hni with ⟨qbar', hqbar'⟩
    have hu_eq : u.map π = dbar * qbar' := mul_left_cancel₀ (hmon i |>.map π).ne_zero <| by
      have hm := congrArg (Polynomial.map π) hgi_u
      rw [Polynomial.map_mul, Polynomial.map_prod] at hm
      simp only [gbar, ← hfac_bar, Polynomial.map_pow] at hm; rw [hm, hqbar, hqbar']; ring
    have hu_bez : u.map π = abar * (EuclideanDomain.gcdA abar gsbar * qbar') +
        gsbar * (EuclideanDomain.gcdB abar gsbar * qbar') := by
      rw [hu_eq]; dsimp [dbar]; rw [EuclideanDomain.gcd_eq_gcd_ab abar gsbar]; ring
    rcases h_lift_mod p (EuclideanDomain.gcdA abar gsbar * qbar') with ⟨R, hR⟩
    rcases h_lift_mod p (EuclideanDomain.gcdB abar gsbar * qbar') with ⟨K, hK⟩
    rcases h_dvd_of_map_zero p (u - a * R - polyGs45 ℤ * K) (by
      simp only [Polynomial.map_sub, Polynomial.map_mul]
      change u.map π - abar * R.map π - (polyGs45 ℤ).map π * K.map π = 0
      rw [hR, hK, polyGs45_map, hu_bez]; ring) with ⟨T, hT⟩
    have hpF : (p : F45) ≠ 0 := by exact_mod_cast hp.ne_zero
    let z : F45 := Polynomial.aeval s45 u / (p : F45)
    have hz_int : IsIntegral ℤ z := by
      have hev := congrArg (Polynomial.aeval s45)
        (show u = a * R + polyGs45 ℤ * K + Polynomial.C (p : ℤ) * T by linear_combination hT)
      simp only [map_add, map_mul, hgsZ_aeval, zero_mul, add_zero, Polynomial.aeval_C] at hev
      simp only [eq_intCast, Int.cast_natCast] at hev
      rw [show z = (Polynomial.aeval s45 a / (p : F45)) * Polynomial.aeval s45 R +
        Polynomial.aeval s45 T by dsimp [z]; rw [hev]; field_simp [hpF]]
      exact (ha_int.mul (h_aeval_int R)).add (h_aeval_int T)
    let γ := Polynomial.aeval s45 (g i); let η := Polynomial.aeval s45 h
    let ω := Polynomial.aeval s45 W
    have hγ_rel : γ ^ e i * ω = -(p : F45) * η := by
      have hev := congrArg (Polynomial.aeval s45) (show g i ^ e i * W + Polynomial.C (p : ℤ) * h =
        polyGs45 ℤ by
          dsimp [W]; rw [hfac, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)])
      simp only [map_add, map_mul, map_pow, hgsZ_aeval, Polynomial.aeval_C] at hev
      simp only [eq_intCast, Int.cast_natCast] at hev; linear_combination hev
    have hz_form : z = γ ^ (e i - 1) * ω / (p : F45) := by simp [z, u, γ, ω]
    have hz_pow (k : ℕ) (hk : 1 ≤ k) (hle : k ≤ e i) :
        z ^ k = (-1 : F45) ^ (k - 1) * (η ^ (k - 1) * γ ^ (e i - k) * ω) / (p : F45) := by
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; simp [hz_form]
        · have hγc : γ ^ (e i - k) * γ ^ (e i - 1) = γ ^ (e i - (k + 1)) * γ ^ e i := by
            rw [show e i - k = (e i - (k + 1)) + 1 by omega, pow_succ, mul_assoc, ← pow_succ',
              show (e i - 1) + 1 = e i by omega]
          rw [pow_succ, ih (by omega) (by omega), hz_form, div_mul_div_comm]
          have hpow1 : (-1 : F45) ^ k = -(-1 : F45) ^ (k - 1) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
            ring
          have hpowη : η ^ k = η ^ (k - 1) * η := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          rw [show (-1 : F45) ^ (k - 1) * (η ^ (k - 1) * γ ^ (e i - k) * ω) *
              (γ ^ (e i - 1) * ω) = -(p : F45) * ((-1 : F45) ^ (k - 1) *
              (η ^ k * γ ^ (e i - (k + 1)) * ω)) by
              linear_combination (-1 : F45) ^ (k - 1) * η ^ (k - 1) * ω * ω * hγc +
                (-1 : F45) ^ (k - 1) * η ^ (k - 1) * γ ^ (e i - (k + 1)) * ω * hγ_rel +
                (p : F45) * (-1 : F45) ^ (k - 1) * γ ^ (e i - (k + 1)) * ω * hpowη,
            show k + 1 - 1 = k by omega, hpow1]; field_simp [hpF]
    let A : Polynomial ℤ := h ^ (e i - 1) * W; let y0 : F45 := Polynomial.aeval s45 A / (p : F45)
    have hy0_eq : y0 = (-1 : F45) ^ (e i - 1) * z ^ e i := by
      rw [hz_pow (e i) (he i) le_rfl, Nat.sub_self, pow_zero, mul_one, mul_div_assoc',
        ← mul_assoc, ← mul_pow, show (-1 : F45) * (-1) = 1 by norm_num, one_pow, one_mul]
      dsimp [y0, A, η, ω]; simp [map_mul, map_pow]
    rcases (hy0_eq ▸ (isIntegral_one.neg.pow _).mul (hz_int.pow _) : IsIntegral ℤ y0)
      with ⟨Q, hQ_mon, hQ_eval⟩
    set N := Q.natDegree
    have hN_pos : 1 ≤ N := by_contra fun h0 => one_ne_zero <| by
      have h0' : Q.natDegree = 0 := by omega
      have hc := hQ_mon.coeff_natDegree; rw [h0'] at hc
      rwa [Polynomial.eq_C_of_natDegree_eq_zero h0', hc, map_one, Polynomial.eval₂_one] at hQ_eval
    let B : Polynomial ℤ := A ^ N + Polynomial.C (p : ℤ) *
      ∑ l ∈ Finset.range N, Polynomial.C ((p : ℤ) ^ (N - 1 - l) * Q.coeff l) * A ^ l
    have hB_aeval : Polynomial.aeval s45 B = 0 := by
      have hA_eq : Polynomial.aeval s45 A = (p : F45) * y0 := by dsimp [y0]; field_simp [hpF]
      have hQ_sum : (0 : F45) = y0 ^ N + ∑ l ∈ Finset.range N, (Q.coeff l : F45) * y0 ^ l := by
        have h1 : Polynomial.aeval y0 Q = 0 := hQ_eval
        rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hQ_mon.coeff_natDegree,
          one_smul] at h1
        simp only [zsmul_eq_mul] at h1; exact h1.symm.trans (add_comm _ _)
      simp only [B, map_add, map_mul, map_pow, map_sum, Polynomial.aeval_C, hA_eq]
      simp only [eq_intCast, Int.cast_natCast]
      rw [show (p : F45) * ∑ l ∈ Finset.range N,
            (p : F45) ^ (N - 1 - l) * (Q.coeff l : F45) * ((p : F45) * y0) ^ l =
          (p : F45) ^ N * ∑ l ∈ Finset.range N, (Q.coeff l : F45) * y0 ^ l by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl => ?_
          have hlt := Finset.mem_range.mp hl
          rw [mul_pow, show (p : F45) * ((p : F45) ^ (N - 1 - l) * (Q.coeff l : F45) *
              ((p : F45) ^ l * y0 ^ l)) = ((p : F45) ^ 1 * (p : F45) ^ (N - 1 - l) *
              (p : F45) ^ l) * ((Q.coeff l : F45) * y0 ^ l) by ring,
            ← pow_add, ← pow_add, show 1 + (N - 1 - l) + l = N by omega],
        mul_pow, ← mul_add, ← hQ_sum, mul_zero]
    rcases polyGs45_Z_dvd_of_aeval_zero hB_aeval with ⟨K', hK'⟩
    have hgs_dvd_AN : gsbar ∣ (A.map π) ^ N := ⟨K'.map π, by
      have hm := congrArg (Polynomial.map π) hK'
      rwa [Polynomial.map_mul, polyGs45_map, show B.map π = (A.map π) ^ N by simp [B]] at hm⟩
    have hgi_dvd_gs : gbar i ∣ gsbar := by
      rw [hfac_bar, ← Finset.mul_prod_erase Finset.univ (fun j => gbar j ^ e j) (Finset.mem_univ i)]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (by have := he i; omega)) _
    have hgi_dvd_h := (show IsCoprime (gbar i) (W.map π) by
      rw [show W.map π = ∏ j ∈ Finset.univ.erase i, gbar j ^ e j from by
        simp [W, gbar, Polynomial.map_prod, Polynomial.map_pow]]
      exact IsCoprime.prod_right fun j hj =>
        (hcop_pair i j (Finset.ne_of_mem_erase hj).symm).pow_right).dvd_of_dvd_mul_right
      (by simpa [A, Polynomial.map_mul, Polynomial.map_pow] using
        (hirr i).prime.dvd_of_dvd_pow (hgi_dvd_gs.trans hgs_dvd_AN))
    by_cases hei1 : e i = 1
    · rw [hei1, Nat.sub_self, pow_zero] at hgi_dvd_h
      exact (hirr i).not_isUnit (isUnit_of_dvd_one hgi_dvd_h)
    · exact hndvd i (by have := he i; omega) ((hirr i).prime.dvd_of_dvd_pow hgi_dvd_h)
  have irred_quad_Z (p : ℕ) (hp : p.Prime) (g : Polynomial ℤ) (b c : ZMod p) (hp2 : 2 < p)
      (hmap : g.map (Int.castRingHom (ZMod p)) =
        Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c)
      (hD : (b ^ 2 - 4 * c) ^ ((p - 1) / 2) = -1) :
      Irreducible (g.map (Int.castRingHom (ZMod p))) := by
    rw [hmap]; have : Fact p.Prime := ⟨hp⟩
    let q := Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
    have hdeg : q.natDegree = 2 := by dsimp [q]; compute_degree!
    have hne : q ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
    rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three
      (by change 2 ≤ q.natDegree; omega) (by change q.natDegree ≤ 3; omega),
      Multiset.eq_zero_iff_forall_notMem]
    intro x hx; rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def] at hx
    have hsq : (2 * x + b) ^ 2 = b ^ 2 - 4 * c := by
      have hv : x ^ 2 + b * x + c = 0 := by simpa [q] using hx
      linear_combination 4 * hv
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have h2k : 2 * ((p - 1) / 2) = p - 1 := by omega
    by_cases hw : 2 * x + b = 0
    · rw [hw, zero_pow (by norm_num)] at hsq; rw [← hsq, zero_pow (by omega)] at hD
      exact one_ne_zero (by linear_combination hD : (1 : ZMod p) = 0)
    · have hf := ZMod.pow_card_sub_one_eq_one hw; rw [← h2k, pow_mul, hsq, hD] at hf
      exact ((ZMod.natCast_eq_zero_iff 2 p).not.mpr fun hd => by
        have := Nat.le_of_dvd (by norm_num) hd; omega)
        (by linear_combination hf.symm : (2 : ZMod p) = 0)
  have not_dvd_of_rem (p : ℕ) (hp : p.Prime) (g h q r T : Polynomial ℤ) (c₀ : ZMod p)
      (hT : h - g * q - r = Polynomial.C (p : ℤ) * T)
      (hr0 : (r.map (Int.castRingHom (ZMod p))).eval 0 = c₀) (hc0 : c₀ ≠ 0)
      (hdr : (r.map (Int.castRingHom (ZMod p))).natDegree ≤ 1)
      (hdg : (g.map (Int.castRingHom (ZMod p))).natDegree = 2) :
      ¬ (g.map (Int.castRingHom (ZMod p)) ∣ h.map (Int.castRingHom (ZMod p))) := fun hdvd => by
    have : Fact p.Prime := ⟨hp⟩; let π := Int.castRingHom (ZMod p)
    have hdiff : (h - g * q - r).map π = 0 := by
      rw [hT, Polynomial.map_mul, Polynomial.map_C, show π (p : ℤ) = 0 by simp [π],
        map_zero, zero_mul]
    have hdiv : h.map π = g.map π * q.map π + r.map π := by
      rw [← sub_eq_zero]
      simpa only [π, Polynomial.map_sub, Polynomial.map_mul, sub_add_eq_sub_sub] using hdiff
    have hr_ne : r.map π ≠ 0 := fun h0 => hc0 (by rw [← hr0, h0, Polynomial.eval_zero])
    have hdvd_r : g.map π ∣ r.map π := by
      rw [hdiv] at hdvd
      have h1 := dvd_sub hdvd (dvd_mul_right (g.map π) (q.map π))
      rwa [add_sub_cancel_left] at h1
    have hle := Polynomial.natDegree_le_of_dvd hdvd_r hr_ne; dsimp [π] at hle; omega
  have irred_deg1 (p : ℕ) (hp : p.Prime) (c : ℤ) :
      Irreducible ((Polynomial.X + Polynomial.C c).map (Int.castRingHom (ZMod p))) :=
    have : Fact p.Prime := ⟨hp⟩; Polynomial.irreducible_of_degree_eq_one
      (by simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]; compute_degree!)
  have not_dvd_lin (p : ℕ) (g h : Polynomial ℤ) (r₀ : ZMod p)
      (hg : g.map (Int.castRingHom (ZMod p)) = Polynomial.X - Polynomial.C r₀)
      (hnz : (h.map (Int.castRingHom (ZMod p))).eval r₀ ≠ 0) :
      ¬ (g.map (Int.castRingHom (ZMod p)) ∣ h.map (Int.castRingHom (ZMod p))) := fun hdvd =>
    hnz (Polynomial.IsRoot.def.mp (Polynomial.dvd_iff_isRoot.mp (hg ▸ hdvd)))
  have h_ded29 (a : Polynomial ℤ) (ha : IsIntegral ℤ (Polynomial.aeval s45 a / (29 : F45))) :
      polyGs45 (ZMod 29) ∣ a.map (Int.castRingHom (ZMod 29)) := by
    have hp29 : Nat.Prime 29 := by norm_num
    let g29 : Fin 3 → Polynomial ℤ := fun j => match j.val with
      | 0 => Polynomial.X + 12 | 1 => Polynomial.X - 8
      | _ => Polynomial.X ^ 2 + 4 * Polynomial.X + 1
    let e29 : Fin 3 → ℕ := fun j => match j.val with | 0 => 1 | _ => 3
    let h29 : Polynomial ℤ := 6 * Polynomial.X ^ 8 - 4 * Polynomial.X ^ 7 -
      324 * Polynomial.X ^ 6 - 299 * Polynomial.X ^ 5 + 5538 * Polynomial.X ^ 4 +
      15536 * Polynomial.X ^ 3 + 10068 * Polynomial.X ^ 2 + 2479 * Polynomial.X + 211
    refine h_dedekind 29 hp29 3 g29 e29 h29 ?_ ?_ ?_ ?_ ?_ ?_ a ha
    · rw [Fin.prod_univ_three]; dsimp [g29, e29, h29, polyGs45]; simp only [map_ofNat]; ring
    · intro j; fin_cases j <;>
        first
        | simpa [g29] using Polynomial.monic_X_add_C (12 : ℤ)
        | simpa [g29] using Polynomial.monic_X_sub_C (8 : ℤ)
        | (dsimp [g29]; rw [add_assoc]; exact Polynomial.monic_X_pow_add (by compute_degree!))
    · intro j; fin_cases j <;> dsimp [e29] <;> decide
    · intro j; fin_cases j
      · simpa [g29] using irred_deg1 29 hp29 12
      · simpa [g29, sub_eq_add_neg] using irred_deg1 29 hp29 (-8)
      · exact irred_quad_Z 29 hp29 (g29 2) 4 1 (by omega) (by dsimp [g29]; simp only
          [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
            Polynomial.map_ofNat, Polynomial.map_one, map_one, map_ofNat]) (by decide)
    · intro i j hij heq
      have hev (k : Fin 3) : ((g29 k).map (Int.castRingHom (ZMod 29))).eval 0 =
          (match k.val with | 0 => (12 : ZMod 29) | 1 => -8 | _ => 1) := by
        fin_cases k <;> simp [g29]
      have h0 := congrArg (fun f : Polynomial (ZMod 29) => f.eval 0) heq
      rw [hev i, hev j] at h0; revert hij h0; fin_cases i <;> fin_cases j <;> decide
    · intro j hj; fin_cases j
      · exfalso; dsimp [e29] at hj; revert hj; decide
      · refine not_dvd_lin 29 (g29 1) h29 8 (by dsimp [g29]; simp [map_ofNat]) (by
          dsimp [h29]; simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
            Polynomial.map_ofNat, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_add,
            Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
            Polynomial.eval_X]; clear * -; decide)
      · let q29 : Polynomial ℤ := 6 * Polynomial.X ^ 6 + Polynomial.X ^ 5 + 14 * Polynomial.X ^ 4 -
          8 * Polynomial.X ^ 3 - 12 * Polynomial.X ^ 2 - 10 * Polynomial.X - 1
        refine not_dvd_of_rem 29 hp29 (g29 2) h29 q29 (9 - Polynomial.X)
          (-Polynomial.X ^ 7 - 12 * Polynomial.X ^ 6 - 12 * Polynomial.X ^ 5 +
            192 * Polynomial.X ^ 4 + 538 * Polynomial.X ^ 3 + 349 * Polynomial.X ^ 2 +
            86 * Polynomial.X + 7) 9 (by dsimp [h29, g29, q29]; simp only [map_ofNat]; ring)
          (by simp) (by decide)
          (by simp only [Polynomial.map_sub, Polynomial.map_ofNat, Polynomial.map_X]
              compute_degree!)
          (by dsimp [g29]; simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_one]; compute_degree!)
  have h_ded1009 (a : Polynomial ℤ)
      (ha : IsIntegral ℤ (Polynomial.aeval s45 a / (1009 : F45))) :
      polyGs45 (ZMod 1009) ∣ a.map (Int.castRingHom (ZMod 1009)) := by
    have hp1009 : Nat.Prime 1009 := by norm_num
    have h182 : (182 : ZMod 1009) ^ ((1009 - 1) / 2) = -1 := by
      rw [show (1009 - 1) / 2 = 8 * 7 * 9 by rfl, pow_mul, pow_mul]; decide
    let g1009 : Fin 5 → Polynomial ℤ := fun j => match j.val with
      | 0 => Polynomial.X + 259 | 1 => Polynomial.X + 358 | 2 => Polynomial.X - 438
      | 3 => Polynomial.X ^ 2 - 278 * Polynomial.X - 400
      | _ => Polynomial.X ^ 2 - 80 * Polynomial.X + 41
    let e1009 : Fin 5 → ℕ := fun j => match j.val with | 0 => 2 | 4 => 2 | _ => 1
    let h1009 : Polynomial ℤ := 270 * Polynomial.X ^ 8 + 8662 * Polynomial.X ^ 7 -
      19833024 * Polynomial.X ^ 6 - 453328819 * Polynomial.X ^ 5 +
      377280003602 * Polynomial.X ^ 4 - 18252133774934 * Polynomial.X ^ 3 -
      7815360967704 * Polynomial.X ^ 2 + 22425158512747 * Polynomial.X - 7009599483625
    refine h_dedekind 1009 hp1009 5 g1009 e1009 h1009 ?_ ?_ ?_ ?_ ?_ ?_ a ha
    · rw [Fin.prod_univ_five]; dsimp [g1009, e1009, h1009, polyGs45]; simp only [map_ofNat]; ring
    · intro j; fin_cases j <;>
        first
        | simpa [g1009] using Polynomial.monic_X_add_C (259 : ℤ)
        | simpa [g1009] using Polynomial.monic_X_add_C (358 : ℤ)
        | simpa [g1009] using Polynomial.monic_X_sub_C (438 : ℤ)
        | (dsimp [g1009]; simp only [sub_eq_add_neg, add_assoc]
           exact Polynomial.monic_X_pow_add (by compute_degree!))
    · intro j; fin_cases j <;> dsimp [e1009] <;> decide
    · intro j; fin_cases j
      · simpa [g1009] using irred_deg1 1009 hp1009 259
      · simpa [g1009] using irred_deg1 1009 hp1009 358
      · simpa [g1009, sub_eq_add_neg] using irred_deg1 1009 hp1009 (-438)
      · exact irred_quad_Z 1009 hp1009 (g1009 3) (-278) (-400) (by omega)
          (by dsimp [g1009]; simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
                Polynomial.map_mul, Polynomial.map_ofNat, map_neg, map_ofNat]; ring)
          (by rw [show (-278 : ZMod 1009) ^ 2 - 4 * (-400) = 182 by decide]; exact h182)
      · exact irred_quad_Z 1009 hp1009 (g1009 4) (-80) 41 (by omega)
          (by dsimp [g1009]; simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
                Polynomial.map_X, Polynomial.map_mul, Polynomial.map_ofNat, map_neg, map_ofNat]
              ring)
          (by rw [show (-80 : ZMod 1009) ^ 2 - 4 * 41 = 182 by decide]; exact h182)
    · intro i j hij heq
      have hev (k : Fin 5) : ((g1009 k).map (Int.castRingHom (ZMod 1009))).eval 0 =
          (match k.val with
          | 0 => (259 : ZMod 1009) | 1 => 358 | 2 => -438 | 3 => -400 | _ => 41) := by
        fin_cases k <;> simp [g1009]
      have h0 := congrArg (fun f : Polynomial (ZMod 1009) => f.eval 0) heq
      rw [hev i, hev j] at h0; revert hij h0; fin_cases i <;> fin_cases j <;> decide
    · intro j hj; fin_cases j
      · refine not_dvd_lin 1009 (g1009 0) h1009 (-259) (by dsimp [g1009]; simp [map_neg, map_ofNat])
          (by dsimp [h1009]; simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
            Polynomial.map_ofNat, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_sub,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
            Polynomial.eval_X, even_two, Even.neg_pow, mul_neg]; clear * -; decide)
      all_goals try (exfalso; dsimp [e1009] at hj; revert hj; decide)
      · let q1009 : Polynomial ℤ := 270 * Polynomial.X ^ 6 - 8 * Polynomial.X ^ 5 +
          278 * Polynomial.X ^ 4 + 116 * Polynomial.X ^ 3 - 437 * Polynomial.X ^ 2 -
          36 * Polynomial.X + 251
        refine not_dvd_of_rem 1009 hp1009 (g1009 4) h1009 q1009 (216 * Polynomial.X + 392)
          (30 * Polynomial.X ^ 7 - 19668 * Polynomial.X ^ 6 - 449263 * Polynomial.X ^ 5 +
            373914769 * Polynomial.X ^ 4 - 18089329846 * Polynomial.X ^ 3 -
            7745650102 * Polynomial.X ^ 2 + 22225132343 * Polynomial.X - 6947075812) 392
          (by dsimp [h1009, g1009, q1009]; simp only [map_ofNat]; ring) (by simp) (by decide)
          (by simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat,
            Polynomial.map_X]; compute_degree!)
          (by dsimp [g1009]; simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
            Polynomial.map_X, Polynomial.map_mul, Polynomial.map_ofNat]; compute_degree!)
  have h_no_prime_denom (p : ℕ) (hp : p.Prime) (a : Fin 10 → ℤ)
      (hnd : ∃ k : Fin 10, ¬ ((p : ℤ) ∣ a k)) :
      ¬ IsIntegral ℤ (∑ i : Fin 10, ((a i : ℚ) / (p : ℚ)) • b i) := fun hy => by
    rcases hnd with ⟨k, hk⟩; set y : F45 := ∑ i : Fin 10, ((a i : ℚ) / (p : ℚ)) • b i
    let P : Matrix (Fin 10) (Fin 10) ℚ :=
      (1 : Matrix (Fin 10) (Fin 10) ℚ).updateRow k (fun j => (a j : ℚ) / (p : ℚ))
    have hP_det : P.det = (a k : ℚ) / (p : ℚ) := by
      dsimp [P]; rw [show (fun j : Fin 10 => (a j : ℚ) / (p : ℚ)) =
        ∑ r : Fin 10, ((a r : ℚ) / (p : ℚ)) • (1 : Matrix (Fin 10) (Fin 10) ℚ) r by
          ext j; simp [Matrix.one_apply],
        Matrix.det_updateRow_sum, Matrix.det_one, smul_eq_mul, mul_one]
    let b' := (P.map (algebraMap ℚ F45)).mulVec simplicialBasis45
    have hb'_int (i : Fin 10) : IsIntegral ℤ (b' i) := by
      by_cases hik : i = k
      · subst hik; exact (show b' i = y from by
          simp only [b', P, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.updateRow_self, y]
          exact Finset.sum_congr rfl fun j _ => by rw [hb j, Algebra.smul_def]).symm ▸ hy
      · exact (show b' i = simplicialBasis45 i from by
          simp [b', P, Matrix.mulVec, dotProduct, Matrix.updateRow_ne hik,
            Matrix.one_apply]).symm ▸ hB_int i
    have htr_int (i j : Fin 10) : ∃ m : ℤ, (m : ℚ) = Algebra.traceMatrix ℚ b' i j := by
      rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
      exact IsIntegrallyClosed.isIntegral_iff.mp
        (Algebra.isIntegral_trace (R := ℤ) (L := ℚ) (F := F45) ((hb'_int i).mul (hb'_int j)))
    choose M_tr hM_tr using htr_int
    have hdiscr_mul := Algebra.discr_of_matrix_mulVec simplicialBasis45 P
    change Algebra.discr ℚ b' = P.det ^ 2 * Algebra.discr ℚ simplicialBasis45 at hdiscr_mul
    rw [show Algebra.discr ℚ b' = (Matrix.of M_tr).det by
      rw [Algebra.discr_def, show Algebra.traceMatrix ℚ b' =
        (Int.castRingHom ℚ).mapMatrix (Matrix.of M_tr) from by
          ext i j; exact (hM_tr i j).symm, ← RingHom.map_det, eq_intCast],
      hP_det, h_discr_b] at hdiscr_mul
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hZ_eq : ((p : ℤ) ^ 2 * (Matrix.of M_tr).det : ℤ) = (a k) ^ 2 * (29 ^ 6 * 1009 ^ 3) :=
      Int.cast_injective (α := ℚ) <| by
        have hclear := congrArg (fun t : ℚ => (p : ℚ) ^ 2 * t) hdiscr_mul
        field_simp [hpQ] at hclear
        simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
        linear_combination hclear
    have hp_cases : p = 29 ∨ p = 1009 := by
      have hp_dvd : p ∣ 29 ^ 6 * 1009 ^ 3 := by
        have hdvd : (p : ℤ) ∣ (a k) ^ 2 * (29 ^ 6 * 1009 ^ 3) :=
          ⟨(p : ℤ) * (Matrix.of M_tr).det, by linear_combination -hZ_eq⟩
        exact_mod_cast (Int.Prime.dvd_mul' hp hdvd).resolve_left fun h => by
          rw [sq] at h; exact (Int.Prime.dvd_mul' hp h).elim hk hk
      rcases hp.dvd_mul.mp hp_dvd with h | h <;> [left; right] <;>
        exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h)
    let A : Polynomial ℤ := ∑ i : Fin 10, Polynomial.C (a i) * P_basis i
    have hpF : (p : F45) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hpy_eq : (p : F45) * y = ∑ i : Fin 10, (a i : F45) * simplicialBasis45 i := by
      dsimp [y]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [hb i, Algebra.smul_def, map_div₀, map_intCast, map_natCast]; field_simp [hpF]
    have hA_eval : Polynomial.aeval s45 A = (25 : F45) * ((p : F45) * y) := by
      rw [hpy_eq, Finset.mul_sum]; simp only [A, map_sum, map_mul, Polynomial.aeval_C]
      simp only [eq_intCast]
      exact Finset.sum_congr rfl fun i _ => by rw [← hP_basis i]; ring
    have hA_int : IsIntegral ℤ (Polynomial.aeval s45 A / (p : F45)) := by
      rw [show Polynomial.aeval s45 A / (p : F45) = (25 : F45) * y by rw [hA_eval]; field_simp]
      exact (isIntegral_algebraMap (x := (25 : ℤ))).mul hy
    have hgs_dvd_A : polyGs45 (ZMod p) ∣ A.map (Int.castRingHom (ZMod p)) := by
      rcases hp_cases with rfl | rfl <;> [exact h_ded29 A hA_int; exact h_ded1009 A hA_int]
    have : Fact p.Prime := ⟨hp⟩; rcases hgs_dvd_A with ⟨Qbar, hQbar⟩
    rcases h_lift_mod p Qbar with ⟨Q, hQ⟩
    rcases h_dvd_of_map_zero p (A - polyGs45 ℤ * Q) (by
      rw [Polynomial.map_sub, Polynomial.map_mul, hQ, polyGs45_map, hQbar, sub_self]) with ⟨R, hR⟩
    have h25y_eq : (25 : F45) * y = Polynomial.aeval s45 R := mul_left_cancel₀ hpF <| by
      have hev := congrArg (Polynomial.aeval s45) hR
      simp only [map_sub, map_mul, hgsZ_aeval, zero_mul, sub_zero, hA_eval,
        Polynomial.aeval_C] at hev
      simp only [eq_intCast, Int.cast_natCast] at hev; linear_combination hev
    rcases h_span_s R with ⟨c, hc⟩
    have ⟨u, v, huv⟩ : ∃ u v : ℤ, u * 25 + v * (p : ℤ) = 1 := by
      rcases hp_cases with rfl | rfl <;> [exact ⟨7, -6, by norm_num⟩; exact ⟨444, -11, by norm_num⟩]
    have hy_Z : y = ∑ i : Fin 10, ((u * c i + v * a i : ℤ) : ℚ) • b i := by
      have huvF : (u : F45) * 25 + (v : F45) * (p : F45) = 1 := by exact_mod_cast huv
      rw [show y = (u : F45) * ((25 : F45) * y) + (v : F45) * ((p : F45) * y) by
          linear_combination -y * huvF, h25y_eq, hc, hpy_eq, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [hb i, Algebra.smul_def, map_intCast]; push_cast; ring
    have hrepr := congrArg (fun w => b.repr w k) hy_Z
    dsimp [y] at hrepr; rw [b.repr_sum_self, b.repr_sum_self] at hrepr
    exact hk ⟨u * c k + v * a k, Int.cast_injective (α := ℚ) <| by
      have := congrArg (fun t : ℚ => (p : ℚ) * t) hrepr
      field_simp [hpQ] at this; push_cast at this ⊢; linarith⟩
  have h_int_coords (z : NumberField.RingOfIntegers F45) :
      ∃ c : Fin 10 → ℤ, (z : F45) = ∑ i : Fin 10, (c i : F45) * simplicialBasis45 i := by
    let c : Fin 10 → ℚ := fun i => b.repr (z : F45) i
    let d : ℕ := Finset.univ.lcm (fun i : Fin 10 => (c i).den)
    have hd_ne0 : d ≠ 0 := fun h0 => by
      rcases Finset.lcm_eq_zero_iff.mp h0 with ⟨i, _, hi⟩; exact (Rat.den_pos (c i)).ne' hi
    have hd_eq1 : d = 1 := by_contra fun hd1 => by
      rcases Nat.exists_prime_and_dvd hd1 with ⟨p, hp, hpd⟩
      let m := d / p; have hpm : p * m = d := Nat.mul_div_cancel' hpd
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd_ne0) hpd) hp.pos
      let q : Fin 10 → ℕ := fun i => d / (c i).den
      have hq_mul (i : Fin 10) : (c i).den * q i = d :=
        Nat.mul_div_cancel' (Finset.dvd_lcm (Finset.mem_univ i))
      let a : Fin 10 → ℤ := fun i => (c i).num * (q i : ℤ)
      have hy_eq : (m : ℤ) • (z : F45) = ∑ i, ((a i : ℚ) / (p : ℚ)) • b i := by
        rw [← Int.cast_smul_eq_zsmul ℚ, ← b.sum_repr (z : F45), Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_; rw [smul_smul]; refine congrArg (· • b i) ?_
        have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have hden : ((c i).den : ℚ) ≠ 0 := by exact_mod_cast (Rat.den_pos (c i)).ne'
        have hpmQ : (p : ℚ) * (m : ℚ) = (d : ℚ) := by exact_mod_cast hpm
        have hqQ : ((c i).den : ℚ) * (q i : ℚ) = (d : ℚ) := by exact_mod_cast hq_mul i
        dsimp [a]; push_cast; field_simp [hpQ]; apply mul_right_cancel₀ hden
        rw [show (m : ℚ) * c i * (p : ℚ) * ((c i).den : ℚ) =
          (c i * ((c i).den : ℚ)) * ((p : ℚ) * (m : ℚ)) by ring, Rat.mul_den_eq_num, hpmQ, ← hqQ]
        ring
      have hex_k : ∃ k, ¬ ((p : ℤ) ∣ a k) := by_contra fun hall => by
        push Not at hall
        have hdvd_m : ∀ i ∈ (Finset.univ : Finset (Fin 10)), (c i).den ∣ m := fun i _ => by
          rcases Int.Prime.dvd_mul' hp (hall i) with hnum | hq
          · exact ((c i).reduced.coprime_dvd_left (Int.ofNat_dvd_left.mp hnum)).symm
              |>.dvd_of_dvd_mul_left (hpm ▸ Finset.dvd_lcm (Finset.mem_univ i))
          · rcases Int.natCast_dvd_natCast.mp hq with ⟨r, hr⟩
            exact ⟨r, Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hpm, ← hq_mul i, hr]; ring)⟩
        have := Nat.le_of_dvd hm_pos (Finset.lcm_dvd hdvd_m); have := hp.two_le; nlinarith [hpm]
      exact h_no_prime_denom p hp a hex_k (hy_eq ▸ by
        rw [zsmul_eq_mul]; exact (isIntegral_algebraMap (x := (m : ℤ))).mul z.2)
    refine ⟨fun i => (c i).num, ?_⟩; conv_lhs => rw [← b.sum_repr (z : F45)]
    exact Finset.sum_congr rfl fun i _ => by
      have hden1 : (c i).den = 1 :=
        Nat.eq_one_of_dvd_one (hd_eq1 ▸ Finset.dvd_lcm (Finset.mem_univ i))
      have hc_int := Rat.mul_den_eq_num (c i); rw [hden1, Nat.cast_one, mul_one] at hc_int
      change c i • b i = ((c i).num : F45) * simplicialBasis45 i
      rw [hb i, Algebra.smul_def, hc_int]; simp
  have h_25 (z : NumberField.RingOfIntegers F45) :
      ∃ P : Polynomial ℤ, (25 : F45) * (z : F45) = Polynomial.aeval s45 P := by
    rcases h_int_coords z with ⟨c, hc⟩; refine ⟨∑ i, Polynomial.C (c i) * P_basis i, ?_⟩
    rw [hc, Finset.mul_sum]; simp only [map_sum, map_mul, Polynomial.aeval_C]
    simp only [eq_intCast]
    exact Finset.sum_congr rfl fun i _ => by rw [← hP_basis i]; ring
  have h_discrF : |NumberField.discr F45| = 29 ^ 6 * 1009 ^ 3 := by
    let v : Fin 10 → NumberField.RingOfIntegers F45 := fun i => ⟨simplicialBasis45 i, hB_int i⟩
    have hli : LinearIndependent ℤ v := LinearIndependent.of_comp
      (integralClosure ℤ F45).val.toLinearMap ((show LinearIndependent ℚ simplicialBasis45 by
        convert b.linearIndependent using 1; ext i; exact (hb i).symm).restrict_scalars' ℤ)
    have hsp : (⊤ : Submodule ℤ (NumberField.RingOfIntegers F45)) ≤
        Submodule.span ℤ (Set.range v) := fun z _ => by
      rcases h_int_coords z with ⟨c, hc⟩; rw [Submodule.mem_span_range_iff_exists_fun ℤ]
      exact ⟨c, NumberField.RingOfIntegers.ext <| by
        rw [hc]; push_cast; exact Finset.sum_congr rfl fun _ _ => by rw [zsmul_eq_mul]; rfl⟩
    let b_int := Module.Basis.mk hli hsp
    have hdiscr_Q : ((NumberField.discr F45 : ℤ) : ℚ) = 29 ^ 6 * 1009 ^ 3 := by
      rw [← NumberField.discr_eq_discr F45 b_int, Algebra.discr_def, show ((Algebra.traceMatrix ℤ
        b_int).det : ℚ) = (Int.castRingHom ℚ) (Algebra.traceMatrix ℤ b_int).det from rfl,
        RingHom.map_det, show (Int.castRingHom ℚ).mapMatrix (Algebra.traceMatrix ℤ b_int) =
          Algebra.traceMatrix ℚ simplicialBasis45 from by
          ext i j; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
            Algebra.traceForm_apply, eq_intCast]
          rw [Algebra.coe_trace_int,
            show (↑(b_int i * b_int j) : F45) = ↑(b_int i) * ↑(b_int j) from rfl,
            show (b_int i : F45) = simplicialBasis45 i from by rw [Module.Basis.mk_apply]; rfl,
            show (b_int j : F45) = simplicialBasis45 j from by rw [Module.Basis.mk_apply]; rfl],
        ← Algebra.discr_def, h_discr_b]
    rw [show NumberField.discr F45 = 29 ^ 6 * 1009 ^ 3 from by exact_mod_cast hdiscr_Q]; norm_num
  have h_quad_witness (r : ℤ) (q : ℕ) (hq_or : q = 19 ∨ q = 23 ∨ q = 29) (s₀ p₀ α₀ : ZMod q)
      (hgs_s0 : s₀ ^ 10 - 15 * s₀ ^ 8 + 63 * s₀ ^ 6 - 55 * s₀ ^ 5 - 85 * s₀ ^ 4 + 100 * s₀ ^ 3 +
        36 * s₀ ^ 2 - 45 * s₀ - 25 = 0)
      (hp0_eq : (25 : ZMod q) * p₀ = -s₀ ^ 7 + 14 * s₀ ^ 5 - 49 * s₀ ^ 3 + 65 * s₀ ^ 2 +
        36 * s₀ - 85)
      (hα0_eq : α₀ = (r : ZMod q) ^ 2 - (r : ZMod q) * s₀ + p₀)
      (hα0_nsq : α₀ ^ ((q - 1) / 2) = -1) : Irreducible (quadPoly45 r) := by
    have hq_info : q.Prime ∧ (25 : ZMod q) ≠ 0 ∧ 2 * ((q - 1) / 2) = q - 1 ∧
        1 ≤ (q - 1) / 2 ∧ (1 : ZMod q) ≠ -1 := by rcases hq_or with rfl | rfl | rfl <;> decide
    rcases hq_info with ⟨hq, h25ne, h2k, hk1, h1m1⟩; have : Fact q.Prime := ⟨hq⟩
    have hdegQ : (quadPoly45 r).natDegree = 2 := by simp only [quadPoly45]; compute_degree!
    have hneQ : quadPoly45 r ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hdegQ; omega
    rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three
      (by change 2 ≤ (quadPoly45 r).natDegree; omega)
      (by change (quadPoly45 r).natDegree ≤ 3; omega), Multiset.eq_zero_iff_forall_notMem]
    intro z hz; rw [Polynomial.mem_roots hneQ, Polynomial.IsRoot.def] at hz
    have hz2 : z ^ 2 = alpha45 r := by
      have : z ^ 2 - alpha45 r = 0 := by simpa [quadPoly45] using hz
      linear_combination this
    have hr_int : IsIntegral ℤ (r : F45) := by
      simpa using isIntegral_algebraMap (R := ℤ) (A := F45) (x := r)
    rcases h_25 ⟨z, IsIntegral.of_pow (by norm_num : 0 < 2)
      (hz2.symm ▸ ((hr_int.pow 2).sub (hr_int.mul hs_int)).add hp_int)⟩ with ⟨Pz, hPz⟩
    change (25 : F45) * z = Polynomial.aeval s45 Pz at hPz
    let D := Pz ^ 2 - (625 * Polynomial.C (r ^ 2) - 625 * Polynomial.C r * Polynomial.X + 25 * P0)
    have hα_def : alpha45 r = (r : F45) ^ 2 - (r : F45) * s45 + p45 := rfl
    rcases polyGs45_Z_dvd_of_aeval_zero (show Polynomial.aeval s45 D = 0 by
      simp only [D, map_sub, map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_C,
        Polynomial.aeval_X, ← hPz, hP0]
      simp only [eq_intCast]; linear_combination 625 * hz2 + 625 * hα_def)
      with ⟨Q, hQ⟩
    let πq := Int.castRingHom (ZMod q); have hev := congrArg (fun f => (f.map πq).eval s₀) hQ
    rw [Polynomial.map_mul, Polynomial.eval_mul, polyGs45_map,
      show (polyGs45 (ZMod q)).eval s₀ = 0 by simpa [polyGs45] using hgs_s0, zero_mul] at hev
    let w : ZMod q := (25 : ZMod q)⁻¹ * (Pz.map πq).eval s₀
    have hw2 : w ^ 2 = α₀ := by
      have hPz2 : ((Pz.map πq).eval s₀) ^ 2 = (25 : ZMod q) ^ 2 * α₀ := by
        simp only [D, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
          Polynomial.map_pow, Polynomial.map_ofNat, Polynomial.map_C, Polynomial.map_X,
          Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_ofNat, Polynomial.eval_C, Polynomial.eval_X, πq] at hev
        simp only [Int.coe_castRingHom, Int.cast_pow] at hev
        rw [show (P0.map πq).eval s₀ = -s₀ ^ 7 + 14 * s₀ ^ 5 - 49 * s₀ ^ 3 + 65 * s₀ ^ 2 +
          36 * s₀ - 85 by simp [P0, πq], ← hp0_eq] at hev
        linear_combination hev - 625 * hα0_eq
      dsimp [w]; rw [mul_pow, hPz2, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h25ne, one_pow, one_mul]
    by_cases hw0 : w = 0
    · rw [hw0, zero_pow (by norm_num)] at hw2; rw [← hw2, zero_pow (by omega)] at hα0_nsq
      exact one_ne_zero (by linear_combination hα0_nsq : (1 : ZMod q) = 0)
    · have hf := ZMod.pow_card_sub_one_eq_one hw0; rw [← h2k, pow_mul, hw2, hα0_nsq] at hf
      exact h1m1 hf.symm
  have h_quad (r : ℤ) (hr : r ∈ ({-2, -1, 0, 1, 2} : Finset ℤ)) : Irreducible (quadPoly45 r) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · refine h_quad_witness (-2) 19 (Or.inl rfl) 13 10 2 ?_ ?_ ?_ ?_ <;> decide
    · refine h_quad_witness (-1) 23 (Or.inr (Or.inl rfl)) 5 22 5 ?_ ?_ ?_ ?_ <;> decide
    · refine h_quad_witness 0 19 (Or.inl rfl) 13 10 10 ?_ ?_ ?_ ?_ <;> decide
    · refine h_quad_witness 1 23 (Or.inr (Or.inl rfl)) 7 13 7 ?_ ?_ ?_ ?_ <;> decide
    · refine h_quad_witness 2 29 (Or.inr (Or.inr rfl)) 17 4 3 ?_ ?_ ?_ ?_ <;> decide
  exact ⟨hs_int, hp_int, h_discrF, h_25, h_delta_norm, h_quad⟩

end SingmastersConjecture

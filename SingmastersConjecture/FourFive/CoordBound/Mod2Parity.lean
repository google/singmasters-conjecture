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
public import SingmastersConjecture.FourFive.CoordBound.Defs
public import SingmastersConjecture.FourFive.CoordBound.CantorHelpers

/-!
# Mod-2 Mordell–Weil Parity for Integral Points on `C_(4, 5)` (Pillar 5)

Proves `integral_point_mod2_parity`: any integral point `(u, Z)` with `u - θ = (r - θ) β²` has
Mordell–Weil coordinate vector `m` whose mod-2 reduction lies in `allowedCosets45`.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
/-- Any integral point `(u, Z)` reduces mod 2 to one of the five cosets in `allowedCosets45`. -/
theorem integral_point_mod2_parity (u Z : ℤ)
    (r : ℤ) (hr : r ∈ ({-2, -1, 0, 1, 2} : Finset ℤ))
    (β : K45) (_hβ : β ∈ ZTheta45)
    (heq : (u : K45) - theta45 = ((r : K45) - theta45) * β ^ 2)
    (hy : (5 * (Z : ℚ)) ^ 2 = (curvePoly45 ℚ).eval (u : ℚ))
    (hsmooth : 2 * (5 * (Z : ℚ)) ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval (u : ℚ) ≠ 0)
    (m : Fin 4 → ℤ)
    (hlin : j45Point (u : ℚ) (5 * (Z : ℚ)) hy hsmooth = j45LinComb m) :
    (fun i => (m i : ZMod 2)) ∈ allowedCosets45 :=
by
  open Polynomial in
  have hfZ_monic : (polyF45 ℤ).Monic := by
    rw [Monic, leadingCoeff,
      show (polyF45 ℤ).natDegree = 5 from by dsimp [polyF45]; compute_degree!]
    dsimp [polyF45]; simp [coeff_X_pow, coeff_X]
  have hfQ_irred : Irreducible (polyF45 ℚ) := irred_polyF45_45
  have : Fact (Irreducible (polyF45 ℚ)) := ⟨hfQ_irred⟩
  let x : Fin 4 → ℚ := ![-2, -1, 0, 1]
  let a : Fin 4 → ℕ := fun i => (m i).natAbs
  let D : ℕ := 1 + a 0 + a 1 + a 2 + a 3
  let y : Fin 4 → ℚ := fun i => if 0 ≤ m i then (-5 : ℚ) else 5
  let S := nonZeroDivisors (CoordRing45 ℚ)
  let K := FractionRing (CoordRing45 ℚ)
  have hre_ne : ∀ a0 : ℚ, (⟨X - C a0, 0⟩ : CoordRing45 ℚ) ≠ 0 := fun a0 h0 => by
    have := congrArg (fun z : CoordRing45 ℚ => z.re.natDegree) h0; simp at this
  have hprod_pt : ∀ (a0 b0 : ℚ) (hb : b0 ^ 2 = (curvePoly45 ℚ).eval a0)
      (hs : 2 * b0 ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval a0 ≠ 0),
      j45PointIdeal a0 b0 * j45PointIdeal a0 (-b0) = Ideal.span {(⟨X - C a0, 0⟩ : CoordRing45 ℚ)} :=
    fun a0 b0 hb hs => by
    have hxmap : algebraMap (CoordRing45 ℚ) K ⟨X - C a0, 0⟩ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hre_ne a0)
    have h1 := congrArg (FractionalIdeal.spanSingleton S (algebraMap (CoordRing45 ℚ) K
      ⟨X - C a0, 0⟩) * ·) (j45PointUnit a0 b0 hb hs).val_inv
    change _ * ((j45PointUnit a0 b0 hb hs).val * (FractionalIdeal.spanSingleton S _ *
      (j45PointIdeal a0 (-b0) : FractionalIdeal S K))) = _ at h1
    rw [mul_left_comm (j45PointUnit a0 b0 hb hs).val, ← mul_assoc,
      FractionalIdeal.spanSingleton_mul_spanSingleton, mul_inv_cancel₀ hxmap,
      FractionalIdeal.spanSingleton_one, one_mul, mul_one] at h1
    apply FractionalIdeal.coeIdeal_injective (K := K)
    dsimp only; rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton]; exact h1
  have hneg_pt : ∀ (a0 b0 : ℚ) (hb : b0 ^ 2 = (curvePoly45 ℚ).eval a0)
      (hs : 2 * b0 ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval a0 ≠ 0)
      (hb' : (-b0) ^ 2 = (curvePoly45 ℚ).eval a0)
      (hs' : 2 * (-b0) ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval a0 ≠ 0),
      -j45Point a0 b0 hb hs = j45Point a0 (-b0) hb' hs' := fun a0 b0 hb hs hb' hs' => by
    symm; rw [eq_neg_iff_add_eq_zero]
    change Additive.ofMul (ClassGroup.mk _ (j45PointUnit a0 (-b0) hb' hs') *
      ClassGroup.mk _ (j45PointUnit a0 b0 hb hs)) = 0
    have hcoe : ((j45PointUnit a0 (-b0) hb' hs' * j45PointUnit a0 b0 hb hs :
        (FractionalIdeal S K)ˣ) : FractionalIdeal S K) =
        ((j45PointIdeal a0 (-b0) * j45PointIdeal a0 b0 : Ideal (CoordRing45 ℚ)) :
          FractionalIdeal S K) := by rw [Units.val_mul, FractionalIdeal.coeIdeal_mul]; rfl
    rw [← map_mul, (ClassGroup.mk_eq_one_of_coe_ideal hcoe).mpr
      ⟨⟨X - C a0, 0⟩, hre_ne a0, by rw [mul_comm]; exact hprod_pt a0 b0 hb hs⟩]; rfl
  have hy_5 : ∀ i : Fin 4, (5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval (x i) := fun i => by
    fin_cases i <;> simp only [x, curvePoly45, polyF45, eval_mul, eval_add, eval_sub, eval_pow,
      eval_X, eval_ofNat] <;> norm_num
  have hy_i : ∀ i : Fin 4, (y i) ^ 2 = (curvePoly45 ℚ).eval (x i) := fun i => by
    dsimp only [y]; split_ifs <;> [rw [neg_sq]; skip] <;> exact hy_5 i
  have hs_i : ∀ i : Fin 4, 2 * y i ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval (x i) ≠ 0 := fun i =>
    Or.inl (by dsimp only [y]; split_ifs <;> norm_num)
  have hj45_eq : ∀ (a0 b1 b2 : ℚ) (hb1 : b1 ^ 2 = (curvePoly45 ℚ).eval a0)
      (hs1 : 2 * b1 ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval a0 ≠ 0)
      (hb2 : b2 ^ 2 = (curvePoly45 ℚ).eval a0)
      (hs2 : 2 * b2 ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval a0 ≠ 0),
      b1 = b2 → j45Point a0 b1 hb1 hs1 = j45Point a0 b2 hb2 hs2 := by
    rintro a0 b1 b2 hb1 hs1 hb2 hs2 rfl; rfl
  have hP_eq : ∀ i : Fin 4, (![P1_45, P2_45, P3_45, P4_45] : Fin 4 → J45 ℚ) i =
      j45Point (x i) 5 (hy_5 i) (Or.inl (by norm_num)) := fun i => by fin_cases i <;> rfl
  have hneg_term : ∀ i : Fin 4, -(m i • (![P1_45, P2_45, P3_45, P4_45] : Fin 4 → J45 ℚ) i) =
      (a i : ℕ) • j45Point (x i) (y i) (hy_i i) (hs_i i) := fun i => by
    by_cases h0 : 0 ≤ m i
    · rw [(Int.natAbs_of_nonneg h0).symm, natCast_zsmul, ← smul_neg]; congr 1
      rw [hP_eq i, hneg_pt (x i) 5 _ _ (by rw [neg_sq]; exact hy_5 i) (Or.inl (by norm_num))]
      exact hj45_eq (x i) (-5) (y i) _ _ _ _ (if_pos h0).symm
    · have hm : m i = -(a i : ℤ) := (Int.natAbs_eq (m i)).resolve_left (by omega)
      rw [hm, neg_zsmul, neg_neg, natCast_zsmul, hP_eq i]
      congr 1; exact hj45_eq (x i) 5 (y i) _ _ _ _ (if_neg h0).symm
  have hsum_zero : j45Point (u : ℚ) (5 * (Z : ℚ)) hy hsmooth +
      (a 0 • j45Point (x 0) (y 0) (hy_i 0) (hs_i 0) +
       a 1 • j45Point (x 1) (y 1) (hy_i 1) (hs_i 1) +
       a 2 • j45Point (x 2) (y 2) (hy_i 2) (hs_i 2) +
       a 3 • j45Point (x 3) (y 3) (hy_i 3) (hs_i 3)) = 0 := by
    have h0 : j45Point (u : ℚ) (5 * (Z : ℚ)) hy hsmooth + (-j45LinComb m) = 0 := by
      rw [hlin, add_neg_cancel]
    have hneg_lin : -j45LinComb m = a 0 • j45Point (x 0) (y 0) (hy_i 0) (hs_i 0) +
        a 1 • j45Point (x 1) (y 1) (hy_i 1) (hs_i 1) +
        a 2 • j45Point (x 2) (y 2) (hy_i 2) (hs_i 2) +
        a 3 • j45Point (x 3) (y 3) (hy_i 3) (hs_i 3) := by
      simp only [j45LinComb, neg_add]
      rw [← hneg_term 0, ← hneg_term 1, ← hneg_term 2, ← hneg_term 3]; rfl
    rwa [← hneg_lin]
  let U := j45PointUnit (u : ℚ) (5 * (Z : ℚ)) hy hsmooth *
    (j45PointUnit (x 0) (y 0) (hy_i 0) (hs_i 0) ^ a 0 *
     j45PointUnit (x 1) (y 1) (hy_i 1) (hs_i 1) ^ a 1 *
     j45PointUnit (x 2) (y 2) (hy_i 2) (hs_i 2) ^ a 2 *
     j45PointUnit (x 3) (y 3) (hy_i 3) (hs_i 3) ^ a 3)
  let J : Ideal (CoordRing45 ℚ) := j45PointIdeal (u : ℚ) (5 * (Z : ℚ)) *
    (j45PointIdeal (x 0) (y 0) ^ a 0 * j45PointIdeal (x 1) (y 1) ^ a 1 *
     j45PointIdeal (x 2) (y 2) ^ a 2 * j45PointIdeal (x 3) (y 3) ^ a 3)
  have hU_mk : ClassGroup.mk _ U = 1 := Additive.ofMul.injective <| by
    simpa only [U, j45Point, map_mul, map_pow, ofMul_mul, ofMul_pow, ofMul_one] using hsum_zero
  have hU_coe : (U : FractionalIdeal S K) = (J : FractionalIdeal S K) := by
    simp only [U, J, Units.val_mul, Units.val_pow_eq_pow_val, FractionalIdeal.coeIdeal_mul,
      FractionalIdeal.coeIdeal_pow]; rfl
  obtain ⟨c, _, hJ_span⟩ := (ClassGroup.mk_eq_one_of_coe_ideal hU_coe).mp hU_mk
  let σ : CoordRing45 ℚ →+* CoordRing45 ℚ :=
    { toFun := fun w => ⟨w.re, -w.im⟩
      map_one' := QuadraticAlgebra.ext rfl (by change -(0 : (ℚ)[X]) = 0; simp)
      map_mul' := fun _ _ => by apply QuadraticAlgebra.ext <;> (simp; try ring)
      map_zero' := QuadraticAlgebra.ext rfl (by change -(0 : (ℚ)[X]) = 0; simp)
      map_add' := fun _ _ => QuadraticAlgebra.ext (by simp) (by simp only [QuadraticAlgebra.im_add,
        neg_add]) }
  have hmap_pt : ∀ a0 b0 : ℚ, Ideal.map σ (j45PointIdeal a0 b0) = j45PointIdeal a0 (-b0) := by
    intro a0 b0; rw [j45PointIdeal, j45PointIdeal, Ideal.map_span]
    have h0 : σ ⟨X - C a0, 0⟩ = ⟨X - C a0, 0⟩ := by apply QuadraticAlgebra.ext <;> simp [σ]
    have h1 : σ ⟨-C b0, 1⟩ = -⟨-C (-b0), 1⟩ := by apply QuadraticAlgebra.ext <;> simp [σ]
    apply le_antisymm <;> rw [Ideal.span_le]
    · rintro _ ⟨z, rfl | rfl, rfl⟩
      · rw [h0]; exact Ideal.subset_span (Set.mem_insert _ _)
      · rw [h1]; exact neg_mem (Ideal.subset_span (Set.mem_insert_of_mem
          (⟨X - C a0, 0⟩ : CoordRing45 ℚ) (Set.mem_singleton _)))
    · rintro z (rfl | rfl)
      · have hmem : σ ⟨X - C a0, 0⟩ ∈
            Ideal.span (σ '' {(⟨X - C a0, 0⟩ : CoordRing45 ℚ), ⟨-C b0, 1⟩}) :=
          Ideal.subset_span (Set.mem_image_of_mem σ (Set.mem_insert _ _))
        rwa [h0] at hmem
      · rw [show (⟨-C (-b0), 1⟩ : CoordRing45 ℚ) = -(σ ⟨-C b0, 1⟩) by rw [h1, neg_neg]]
        exact neg_mem (Ideal.subset_span (Set.mem_image_of_mem σ (Set.mem_insert_of_mem
          (⟨X - C a0, 0⟩ : CoordRing45 ℚ) (Set.mem_singleton (⟨-C b0, 1⟩ : CoordRing45 ℚ)))))
  let P : (ℚ)[X] := (X - C (u : ℚ)) * ((X - C (x 0)) ^ a 0 * (X - C (x 1)) ^ a 1 *
    (X - C (x 2)) ^ a 2 * (X - C (x 3)) ^ a 3)
  have hJ_mul_conj_rhs : J * Ideal.map σ J =
      Ideal.span {(⟨c.re ^ 2 - curvePoly45 ℚ * c.im ^ 2, 0⟩ : CoordRing45 ℚ)} := by
    rw [hJ_span, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_mul_span_singleton]
    congr 2; apply QuadraticAlgebra.ext <;> simp [σ] <;> ring
  have hJ_mul_conj_lhs : J * Ideal.map σ J = Ideal.span {(⟨P, 0⟩ : CoordRing45 ℚ)} := by
    have hmapJ : Ideal.map σ J = j45PointIdeal (u : ℚ) (-(5 * (Z : ℚ))) *
        (j45PointIdeal (x 0) (-y 0) ^ a 0 * j45PointIdeal (x 1) (-y 1) ^ a 1 *
         j45PointIdeal (x 2) (-y 2) ^ a 2 * j45PointIdeal (x 3) (-y 3) ^ a 3) := by
      simp only [J, Ideal.map_mul, Ideal.map_pow, hmap_pt]
    have hrearr : ∀ (I0 J0 I1 J1 I2 J2 I3 J3 I4 J4 : Ideal (CoordRing45 ℚ)),
        (I0 * (I1 ^ a 0 * I2 ^ a 1 * I3 ^ a 2 * I4 ^ a 3)) *
        (J0 * (J1 ^ a 0 * J2 ^ a 1 * J3 ^ a 2 * J4 ^ a 3)) =
        (I0 * J0) * ((I1 * J1) ^ a 0 * (I2 * J2) ^ a 1 * (I3 * J3) ^ a 2 * (I4 * J4) ^ a 3) := by
      intro I0 J0 I1 J1 I2 J2 I3 J3 I4 J4; simp only [mul_pow]
      rw [mul_mul_mul_comm I0 _ J0 _,
        mul_mul_mul_comm (I1 ^ a 0 * I2 ^ a 1 * I3 ^ a 2) (I4 ^ a 3) _ (J4 ^ a 3),
        mul_mul_mul_comm (I1 ^ a 0 * I2 ^ a 1) (I3 ^ a 2) _ (J3 ^ a 2),
        mul_mul_mul_comm (I1 ^ a 0) (I2 ^ a 1) (J1 ^ a 0) (J2 ^ a 1)]
    have hpow_re : ∀ (p : (ℚ)[X]) (n : ℕ), (⟨p, 0⟩ : CoordRing45 ℚ) ^ n = ⟨p ^ n, 0⟩ := by
      intro p n; induction n with
      | zero => exact QuadraticAlgebra.ext rfl rfl
      | succ n ih => rw [pow_succ, pow_succ, ih]; apply QuadraticAlgebra.ext <;> simp
    have hmul_re : ∀ (p1 p2 : (ℚ)[X]), (⟨p1, 0⟩ : CoordRing45 ℚ) * ⟨p2, 0⟩ = ⟨p1 * p2, 0⟩ :=
      fun _ _ => QuadraticAlgebra.ext (by simp) (by simp)
    rw [hmapJ]; change _ = Ideal.span {(⟨P, 0⟩ : CoordRing45 ℚ)}; dsimp only [J]
    rw [hrearr, hprod_pt (u : ℚ) (5 * (Z : ℚ)) hy hsmooth,
      hprod_pt (x 0) (y 0) (hy_i 0) (hs_i 0), hprod_pt (x 1) (y 1) (hy_i 1) (hs_i 1),
      hprod_pt (x 2) (y 2) (hy_i 2) (hs_i 2), hprod_pt (x 3) (y 3) (hy_i 3) (hs_i 3)]
    simp only [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton, hpow_re,
      hmul_re, P]
  have hm_rest : ((X - C (x 0)) ^ a 0 * (X - C (x 1)) ^ a 1 * (X - C (x 2)) ^ a 2 *
      (X - C (x 3)) ^ a 3).Monic :=
    ((((monic_X_sub_C _).pow _).mul ((monic_X_sub_C _).pow _)).mul
      ((monic_X_sub_C _).pow _)).mul ((monic_X_sub_C _).pow _)
  have hP_monic : P.Monic := (monic_X_sub_C _).mul hm_rest
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  have hP_deg : P.natDegree = D := by
    have hm0 := (monic_X_sub_C (x 0)).pow (a 0); have hm1 := (monic_X_sub_C (x 1)).pow (a 1)
    have hm2 := (monic_X_sub_C (x 2)).pow (a 2); have hm3 := (monic_X_sub_C (x 3)).pow (a 3)
    have h1 : ((X - C (x 0)) ^ a 0 * (X - C (x 1)) ^ a 1 * (X - C (x 2)) ^ a 2 *
        (X - C (x 3)) ^ a 3).natDegree = a 0 + a 1 + a 2 + a 3 := by
      rw [(hm0.mul hm1 |>.mul hm2).natDegree_mul hm3, (hm0.mul hm1).natDegree_mul hm2,
        hm0.natDegree_mul hm1]; simp [natDegree_pow]
    dsimp only [P, D]; rw [(monic_X_sub_C _).natDegree_mul hm_rest, natDegree_X_sub_C, h1]; omega
  set p : (ℚ)[X] := c.re; set q : (ℚ)[X] := c.im
  set N : (ℚ)[X] := p ^ 2 - curvePoly45 ℚ * q ^ 2
  have hspan_eq : Ideal.span {(⟨N, 0⟩ : CoordRing45 ℚ)} = Ideal.span {(⟨P, 0⟩ : CoordRing45 ℚ)} :=
    hJ_mul_conj_rhs.symm.trans hJ_mul_conj_lhs
  obtain ⟨w1, hw1⟩ := Ideal.mem_span_singleton.mp
    (hspan_eq ▸ Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨w2, hw2⟩ := Ideal.mem_span_singleton.mp
    (hspan_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _))
  have hw1_re : N = P * w1.re := by
    simpa only [QuadraticAlgebra.re_mul, mul_zero, zero_mul, add_zero] using
      congrArg QuadraticAlgebra.re hw1
  have hw2_re : P = N * w2.re := by
    simpa only [QuadraticAlgebra.re_mul, mul_zero, zero_mul, add_zero] using
      congrArg QuadraticAlgebra.re hw2
  have hw12 : w1.re * w2.re = 1 :=
    mul_left_cancel₀ hP_ne (by rw [← mul_assoc, ← hw1_re, ← hw2_re, mul_one])
  have hw1_ne : w1.re ≠ 0 := fun h0 => one_ne_zero (by rw [← hw12, h0, zero_mul])
  have hw2_ne : w2.re ≠ 0 := fun h0 => one_ne_zero (by rw [← hw12, h0, mul_zero])
  have hw1_deg : w1.re.natDegree = 0 := by
    have := congrArg natDegree hw12; rw [natDegree_mul hw1_ne hw2_ne, natDegree_one] at this; omega
  set lam : ℚ := w1.re.coeff 0
  have hw1_C : w1.re = C lam := eq_C_of_natDegree_eq_zero hw1_deg
  have hlam_ne : lam ≠ 0 := fun h0 => hw1_ne (by rw [hw1_C, h0, map_zero])
  have hN_eq : p ^ 2 - curvePoly45 ℚ * q ^ 2 = C lam * P := by
    change N = C lam * P; rw [hw1_re, hw1_C, mul_comm]
  have hN_ne : N ≠ 0 := by
    change p ^ 2 - curvePoly45 ℚ * q ^ 2 ≠ 0
    rw [hN_eq]; exact mul_ne_zero (C_ne_zero.mpr hlam_ne) hP_ne
  have hN_deg : N.natDegree = D := by
    change (p ^ 2 - curvePoly45 ℚ * q ^ 2).natDegree = D
    rw [hN_eq, natDegree_C_mul hlam_ne, hP_deg]
  have hN_lc : N.leadingCoeff = lam := by
    change (p ^ 2 - curvePoly45 ℚ * q ^ 2).leadingCoeff = lam
    rw [hN_eq, leadingCoeff_mul, leadingCoeff_C, hP_monic.leadingCoeff, mul_one]
  have hF_split : curvePoly45 ℚ = C (5 : ℚ) * X ^ 5 + (-(25 : (ℚ)[X]) * X ^ 3 + 20 * X + 25) := by
    simp only [curvePoly45, polyF45, map_ofNat]; ring
  have hF_low : (-(25 : (ℚ)[X]) * X ^ 3 + 20 * X + 25).natDegree < 5 := by compute_degree!
  have hF_deg : (curvePoly45 ℚ).natDegree = 5 := by
    rw [show curvePoly45 ℚ = C (5 : ℚ) * polyF45 ℚ from rfl, natDegree_C_mul (by norm_num),
      polyF45_natDegree_45]
  have hF_ne : curvePoly45 ℚ ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hF_deg; omega
  have hF_lc : (curvePoly45 ℚ).leadingCoeff = 5 := by
    have hlow : (-(25 : (ℚ)[X]) * X ^ 3 + 20 * X + 25).degree < (C (5 : ℚ) * X ^ 5).degree := by
      rw [degree_eq_natDegree (mul_ne_zero (C_ne_zero.mpr (by norm_num)) (pow_ne_zero 5 X_ne_zero)),
        natDegree_C_mul (by norm_num), natDegree_X_pow]
      exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hF_low)
    rw [hF_split, leadingCoeff_add_of_degree_lt' hlow, leadingCoeff_mul, leadingCoeff_C,
      (monic_X_pow 5).leadingCoeff, mul_one]
  have hlam_sq : ∃ μ : ℚ, μ ≠ 0 ∧ lam = (-5 : ℚ) ^ D * μ ^ 2 := by
    have h5sq : ∀ n : ℕ, (-5 : ℚ) ^ (2 * n) = ((5 : ℚ) ^ n) ^ 2 := fun n => by
      rw [pow_mul, show (-5 : ℚ) ^ 2 = (5 : ℚ) ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul]
    have hcase_even : ∀ (hp_ne : p ≠ 0), D = 2 * p.natDegree → lam = p.leadingCoeff ^ 2 →
        ∃ μ : ℚ, μ ≠ 0 ∧ lam = (-5 : ℚ) ^ D * μ ^ 2 := fun hp_ne hD hlc =>
      ⟨p.leadingCoeff / 5 ^ p.natDegree,
        div_ne_zero (leadingCoeff_ne_zero.mpr hp_ne) (pow_ne_zero _ (by norm_num)), by
        rw [hlc, hD, div_pow, h5sq,
          mul_div_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ (by norm_num)))]⟩
    have hcase_odd : ∀ (hq_ne : q ≠ 0), D = 5 + 2 * q.natDegree → lam = -5 * q.leadingCoeff ^ 2 →
        ∃ μ : ℚ, μ ≠ 0 ∧ lam = (-5 : ℚ) ^ D * μ ^ 2 := fun hq_ne hD hlc =>
      ⟨q.leadingCoeff / 5 ^ (q.natDegree + 2),
        div_ne_zero (leadingCoeff_ne_zero.mpr hq_ne) (pow_ne_zero _ (by norm_num)), by
        rw [hlc, hD, show 5 + 2 * q.natDegree = 1 + 2 * (q.natDegree + 2) by omega, pow_add,
          pow_one, div_pow, h5sq, mul_assoc,
          mul_div_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ (by norm_num)))]⟩
    by_cases hq0 : q = 0
    · have hp_ne : p ≠ 0 := fun hp0 => hN_ne (by simp [N, hp0, hq0])
      have hN_p2 : N = p ^ 2 := by simp [N, hq0]
      exact hcase_even hp_ne (by rw [← hN_deg, hN_p2, natDegree_pow])
        (by rw [← hN_lc, hN_p2, leadingCoeff_pow])
    · by_cases hp0 : p = 0
      · have hN_q2 : N = -(curvePoly45 ℚ * q ^ 2) := by simp [N, hp0]
        exact hcase_odd hq0 (by rw [← hN_deg, hN_q2, natDegree_neg,
          natDegree_mul hF_ne (pow_ne_zero 2 hq0), hF_deg, natDegree_pow])
          (by rw [← hN_lc, hN_q2, leadingCoeff_neg, leadingCoeff_mul, hF_lc, leadingCoeff_pow]
              ring)
      · have hp2_deg : (p ^ 2).natDegree = 2 * p.natDegree := natDegree_pow p 2
        have hFq2_deg : (curvePoly45 ℚ * q ^ 2).natDegree = 5 + 2 * q.natDegree := by
          rw [natDegree_mul hF_ne (pow_ne_zero 2 hq0), hF_deg, natDegree_pow]
        rcases lt_or_gt_of_ne (show (p ^ 2).natDegree ≠ (curvePoly45 ℚ * q ^ 2).natDegree by omega)
          with hlt | hgt
        · have hdeg_lt : (p ^ 2).degree < (-(curvePoly45 ℚ * q ^ 2)).degree := by
            rw [degree_neg]; exact degree_lt_degree hlt
          exact hcase_odd hq0
            (by rw [← hN_deg]; change (p ^ 2 - curvePoly45 ℚ * q ^ 2).natDegree = _
                rw [natDegree_sub_eq_right_of_natDegree_lt hlt, hFq2_deg])
            (by rw [← hN_lc]; change (p ^ 2 - curvePoly45 ℚ * q ^ 2).leadingCoeff = _
                rw [sub_eq_add_neg, leadingCoeff_add_of_degree_lt hdeg_lt, leadingCoeff_neg,
                  leadingCoeff_mul, hF_lc, leadingCoeff_pow]; ring)
        · have hdeg_lt : (-(curvePoly45 ℚ * q ^ 2)).degree < (p ^ 2).degree := by
            rw [degree_neg]; exact degree_lt_degree hgt
          exact hcase_even hp0
            (by rw [← hN_deg]; change (p ^ 2 - curvePoly45 ℚ * q ^ 2).natDegree = _
                rw [natDegree_sub_eq_left_of_natDegree_lt hgt, hp2_deg])
            (by rw [← hN_lc]; change (p ^ 2 - curvePoly45 ℚ * q ^ 2).leadingCoeff = _
                rw [sub_eq_add_neg, leadingCoeff_add_of_degree_lt' hdeg_lt, leadingCoeff_pow])
  obtain ⟨μ, hμ_ne, hlam_eq⟩ := hlam_sq
  let θZ : ZTheta45 := ⟨theta45, Algebra.subset_adjoin (Set.mem_singleton theta45)⟩
  have htheta_root : theta45 ^ 5 - 5 * theta45 ^ 3 + 4 * theta45 + 5 = 0 := by
    have h : eval₂ (AdjoinRoot.of (polyF45 ℚ)) theta45 (X ^ 5 - 5 * X ^ 3 + 4 * X + 5) = 0 :=
      AdjoinRoot.eval₂_root (polyF45 ℚ)
    simpa only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_ofNat] using h
  have h5_fac_Z : ((-2 : ZTheta45) - θZ) * ((-1 : ZTheta45) - θZ) * ((0 : ZTheta45) - θZ) *
      ((1 : ZTheta45) - θZ) * ((2 : ZTheta45) - θZ) = (5 : ZTheta45) := Subtype.ext <| by
    change ((-2 : K45) - theta45) * ((-1 : K45) - theta45) * ((0 : K45) - theta45) *
      ((1 : K45) - theta45) * ((2 : K45) - theta45) = (5 : K45); linear_combination -htheta_root
  have h_int : IsIntegral ℤ theta45 := ⟨polyF45 ℤ, hfZ_monic, by
    simpa only [polyF45, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_ofNat] using
      htheta_root⟩
  have hmapQ : map (Int.castRingHom ℚ) (polyF45 ℤ) = polyF45 ℚ := by simp [polyF45]
  have hminQ : minpoly ℚ theta45 = polyF45 ℚ := (minpoly.eq_of_irreducible_of_monic hfQ_irred
    (by simpa only [polyF45, map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat] using
      htheta_root) (hmapQ ▸ hfZ_monic.map _)).symm
  have hminZ : minpoly ℤ theta45 = polyF45 ℤ :=
    map_injective (Int.castRingHom ℚ) Int.cast_injective
      ((hminQ ▸ minpoly.isIntegrallyClosed_eq_field_fractions' (K := ℚ) h_int).symm.trans
        hmapQ.symm)
  let e : ZTheta45 ≃ₐ[ℤ] AdjoinRoot (minpoly ℤ theta45) := (minpoly.equivAdjoin h_int).symm
  have he_theta : e θZ = AdjoinRoot.root (minpoly ℤ theta45) := by
    apply (minpoly.equivAdjoin h_int).injective
    have happ : (minpoly.equivAdjoin h_int) (e θZ) = θZ :=
      (minpoly.equivAdjoin h_int).apply_symm_apply θZ
    rw [happ]
    exact Subtype.ext (by
      change theta45 = ((minpoly.equivAdjoin h_int) (AdjoinRoot.root (minpoly ℤ theta45)) : K45)
      simp [minpoly.coe_equivAdjoin, AdjoinRoot.Minpoly.toAdjoin])
  have h_alpha_ne_K : ∀ j : ℤ, (j : K45) - theta45 ≠ 0 := fun j h0 => by
    have hmk : AdjoinRoot.mk (polyF45 ℚ) (C (j : ℚ) - X) = 0 := by
      simpa [theta45, AdjoinRoot.mk_C, AdjoinRoot.mk_X] using h0
    rw [AdjoinRoot.mk_eq_zero] at hmk
    have hdeg_le := natDegree_le_of_dvd hmk fun h1 =>
      X_sub_C_ne_zero (j : ℚ) (by linear_combination -h1)
    have hlin_deg : (C (j : ℚ) - X).natDegree ≤ 1 := by compute_degree!
    rw [polyF45_natDegree_45] at hdeg_le; omega
  have hz5_sq : ∀ x : ZMod 5, x ^ 2 = 0 → x = 0 := by decide
  have hmod5_descent : ∀ j0 : ℤ, j0 ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) → ∃ φ : ZTheta45 →+* ZMod 5,
      (∀ n : ℤ, φ (n : ZTheta45) = (n : ZMod 5)) ∧ φ θZ = (j0 : ZMod 5) ∧
      ∀ (k : ℕ) (A z : ZTheta45), φ A ≠ 0 → A * ((j0 : ZTheta45) - θZ) ^ (2 * k + 1) ≠ z ^ 2 := by
    intro j0 hj0
    have heval5 : eval₂ (Int.castRingHom (ZMod 5)) (j0 : ZMod 5) (minpoly ℤ theta45) = 0 := by
      rw [hminZ]; simp only [polyF45, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X,
        eval₂_ofNat, Finset.mem_insert, Finset.mem_singleton] at hj0 ⊢
      rcases hj0 with rfl | rfl | rfl | rfl | rfl <;> decide
    let π := AdjoinRoot.lift (Int.castRingHom (ZMod 5)) (j0 : ZMod 5) heval5
    let φ : ZTheta45 →+* ZMod 5 := π.comp e.toRingHom
    have hφ_int : ∀ n : ℤ, φ (n : ZTheta45) = (n : ZMod 5) := fun n => map_intCast φ n
    have hφ_theta : φ θZ = (j0 : ZMod 5) := by
      change π (e θZ) = (j0 : ZMod 5); rw [he_theta, AdjoinRoot.lift_root]
    have hdvd5 : ((j0 : ZTheta45) - θZ) ∣ (5 : ZTheta45) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj0
      rcases hj0 with rfl | rfl | rfl | rfl | rfl
      · exact ⟨((-1 : ZTheta45) - θZ) * ((0 : ZTheta45) - θZ) * ((1 : ZTheta45) - θZ) *
          ((2 : ZTheta45) - θZ), by rw [← h5_fac_Z]; ring⟩
      · exact ⟨((-2 : ZTheta45) - θZ) * ((0 : ZTheta45) - θZ) * ((1 : ZTheta45) - θZ) *
          ((2 : ZTheta45) - θZ), by rw [← h5_fac_Z]; ring⟩
      · exact ⟨((-2 : ZTheta45) - θZ) * ((-1 : ZTheta45) - θZ) * ((1 : ZTheta45) - θZ) *
          ((2 : ZTheta45) - θZ), by rw [← h5_fac_Z]; ring⟩
      · exact ⟨((-2 : ZTheta45) - θZ) * ((-1 : ZTheta45) - θZ) * ((0 : ZTheta45) - θZ) *
          ((2 : ZTheta45) - θZ), by rw [← h5_fac_Z]; ring⟩
      · exact ⟨((-2 : ZTheta45) - θZ) * ((-1 : ZTheta45) - θZ) * ((0 : ZTheta45) - θZ) *
          ((1 : ZTheta45) - θZ), by rw [← h5_fac_Z]; ring⟩
    have hker : ∀ x : ZTheta45, φ x = 0 → ((j0 : ZTheta45) - θZ) ∣ x := fun x hx => by
      obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective (e x)
      have hgeval : ((g.eval j0 : ℤ) : ZMod 5) = 0 := by
        have h1 : π (AdjoinRoot.mk (minpoly ℤ theta45) g) = 0 := hg ▸ hx
        rw [AdjoinRoot.lift_mk] at h1
        exact (by rw [eval, hom_eval₂]; simp :
          Int.castRingHom (ZMod 5) (g.eval j0) = eval₂ _ _ g).trans h1
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hgeval; obtain ⟨t, ht⟩ := hgeval
      simp only [Nat.cast_ofNat] at ht
      obtain ⟨h, hh⟩ := dvd_iff_isRoot.mpr (by
        rw [IsRoot.def, eval_sub, eval_C, ht, sub_self] : (g - C (5 * t)).IsRoot j0)
      have hg_eq : g = C t * C 5 + (C j0 - X) * (-h) := by
        rw [eq_add_of_sub_eq hh]; simp only [map_mul, map_ofNat]; ring
      let eR := e.toRingHom
      have hex_eq : e x = (t : AdjoinRoot (minpoly ℤ theta45)) * 5 +
          ((j0 : AdjoinRoot (minpoly ℤ theta45)) - AdjoinRoot.root (minpoly ℤ theta45)) *
            AdjoinRoot.mk (minpoly ℤ theta45) (-h) := by
        rw [← hg, hg_eq, map_add, map_mul, map_mul, map_sub, AdjoinRoot.mk_C, AdjoinRoot.mk_C,
          AdjoinRoot.mk_C, AdjoinRoot.mk_X]; simp [AdjoinRoot.of]
      have hx_eq : x = (t : ZTheta45) * 5 +
          ((j0 : ZTheta45) - θZ) * e.symm (AdjoinRoot.mk (minpoly ℤ theta45) (-h)) := by
        apply e.injective; change eR x = eR _
        rw [show eR x = e x from rfl, hex_eq, eR.map_add, eR.map_mul, eR.map_mul, eR.map_sub,
          map_intCast eR, map_intCast eR, map_ofNat eR,
          show eR θZ = AdjoinRoot.root (minpoly ℤ theta45) from he_theta,
          show eR (e.symm _) = AdjoinRoot.mk (minpoly ℤ theta45) (-h) from e.apply_symm_apply _]
      rw [hx_eq]; exact dvd_add (dvd_mul_of_dvd_right hdvd5 _) (dvd_mul_right _ _)
    have hα_ne : (j0 : ZTheta45) - θZ ≠ 0 := fun h0 => h_alpha_ne_K j0 <| by
      have hsub := congrArg (algebraMap ZTheta45 K45) h0
      change (j0 : K45) - (θZ : K45) = 0 at hsub; simpa [θZ] using hsub
    have hφ_α : φ ((j0 : ZTheta45) - θZ) = 0 := by rw [φ.map_sub, hφ_int, hφ_theta, sub_self]
    have hstep : ∀ (k : ℕ) (A z : ZTheta45), A * ((j0 : ZTheta45) - θZ) ^ (2 * k + 1) = z ^ 2 →
        ∃ z1, z = ((j0 : ZTheta45) - θZ) * z1 := fun k A z hEq =>
      hker z <| hz5_sq _ <| by
        have := congrArg φ hEq
        rw [φ.map_mul, φ.map_pow, φ.map_pow, hφ_α, zero_pow (by omega), mul_zero] at this
        exact this.symm
    refine ⟨φ, hφ_int, hφ_theta, fun k => ?_⟩
    induction k with
    | zero =>
      intro A z hA hEq; obtain ⟨z1, rfl⟩ := hstep 0 A z hEq
      have hA_eq := mul_left_cancel₀ hα_ne (by linear_combination hEq :
        ((j0 : ZTheta45) - θZ) * A = ((j0 : ZTheta45) - θZ) * (((j0 : ZTheta45) - θZ) * z1 ^ 2))
      apply hA; rw [hA_eq, φ.map_mul, hφ_α, zero_mul]
    | succ k ih =>
      intro A z hA hEq; obtain ⟨z1, rfl⟩ := hstep (k + 1) A z hEq
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega, pow_succ, pow_succ] at hEq
      exact ih A z1 hA <|
        mul_left_cancel₀ hα_ne <| mul_left_cancel₀ hα_ne (by linear_combination hEq)
  have heval_id : (aeval theta45 p) ^ 2 =
      ((μ : K45) * β) ^ 2 * (5 : K45) ^ D * ((r : K45) - theta45) *
      (((-2 : K45) - theta45) ^ a 0 * ((-1 : K45) - theta45) ^ a 1 *
       ((0 : K45) - theta45) ^ a 2 * ((1 : K45) - theta45) ^ a 3) := by
    have hF_theta : aeval theta45 (curvePoly45 ℚ) = 0 := by
      have hf : aeval theta45 (polyF45 ℚ) = 0 := by
        simpa only [polyF45, map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat] using
          htheta_root
      simp only [curvePoly45, map_mul, hf, mul_zero]
    have h1 := congrArg (aeval theta45) hN_eq; rw [hlam_eq] at h1
    simp only [P, map_sub, map_mul, map_pow, hF_theta, zero_mul, sub_zero, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one, Rat.smul_def, mul_one, x] at h1
    have hsign_pow : ∀ (γ : K45) (n : ℕ),
        (-5 : K45) ^ n * (theta45 - γ) ^ n = (5 : K45) ^ n * (γ - theta45) ^ n := fun γ n => by
      rw [← mul_pow, ← mul_pow]; congr 1; ring
    have hD_pow : ((-5 : ℚ) : K45) ^ D =
        (-5 : K45) * (-5 : K45) ^ a 0 * (-5 : K45) ^ a 1 * (-5 : K45) ^ a 2 * (-5 : K45) ^ a 3 := by
      push_cast; dsimp only [D]; simp only [pow_add, pow_one]
    have h5_pow : (5 : K45) ^ D =
        (5 : K45) * (5 : K45) ^ a 0 * (5 : K45) ^ a 1 * (5 : K45) ^ a 2 * (5 : K45) ^ a 3 := by
      dsimp only [D]; simp only [pow_add, pow_one]
    have hx_cast : ((![-2, -1, 0, 1] 0 : ℚ) : K45) = -2 ∧
        ((![-2, -1, 0, 1] 1 : ℚ) : K45) = -1 ∧ ((![-2, -1, 0, 1] 2 : ℚ) : K45) = 0 ∧
        ((![-2, -1, 0, 1] 3 : ℚ) : K45) = 1 := by simp
    rw [hD_pow, hx_cast.1, hx_cast.2.1, hx_cast.2.2.1, hx_cast.2.2.2] at h1; rw [h1, h5_pow]
    have hsu : (-5 : K45) * (theta45 - (u : K45)) = (5 : K45) * ((u : K45) - theta45) := by ring
    calc (-5 : K45) * (-5) ^ a 0 * (-5) ^ a 1 * (-5) ^ a 2 * (-5) ^ a 3 * (μ : K45) ^ 2 *
          ((theta45 - (u : K45)) * ((theta45 - -2) ^ a 0 * (theta45 - -1) ^ a 1 *
            (theta45 - 0) ^ a 2 * (theta45 - 1) ^ a 3))
        = (μ : K45) ^ 2 * ((-5 : K45) * (theta45 - (u : K45))) *
          ((-5 : K45) ^ a 0 * (theta45 - -2) ^ a 0) * ((-5 : K45) ^ a 1 * (theta45 - -1) ^ a 1) *
          ((-5 : K45) ^ a 2 * (theta45 - 0) ^ a 2) * ((-5 : K45) ^ a 3 * (theta45 - 1) ^ a 3) := by
          ring
      _ = _ := by rw [hsu, hsign_pow (-2), hsign_pow (-1), hsign_pow 0, hsign_pow 1, heq]; ring
  have hμβ_ne : (μ : K45) * β ≠ 0 := mul_ne_zero (by exact_mod_cast hμ_ne) fun hβ0 =>
    h_alpha_ne_K u (by rw [heq, hβ0, zero_pow (by norm_num), mul_zero])
  set w : K45 := aeval theta45 p / ((μ : K45) * β)
  have hw_sq : w ^ 2 = (5 : K45) ^ D * ((r : K45) - theta45) *
      (((-2 : K45) - theta45) ^ a 0 * ((-1 : K45) - theta45) ^ a 1 *
       ((0 : K45) - theta45) ^ a 2 * ((1 : K45) - theta45) ^ a 3) := by
    simp only [w, div_pow, heval_id]
    rw [mul_assoc (((μ : K45) * β) ^ 2), mul_assoc (((μ : K45) * β) ^ 2),
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hμβ_ne), ← mul_assoc]
  obtain ⟨h, hh⟩ := AdjoinRoot.mk_surjective w
  let d : ℕ := ∏ k ∈ h.support, (h.coeff k).den
  have hd_pos : 0 < d := Finset.prod_pos (fun k _ => Rat.den_pos (h.coeff k))
  have hdw_mem : (d : K45) * w ∈ ZTheta45 := by
    rw [show w = aeval theta45 h from by rw [← hh, ← AdjoinRoot.aeval_eq]; rfl,
      as_sum_support_C_mul_X_pow h, map_sum, Finset.mul_sum]
    apply Subalgebra.sum_mem; intro k hk
    obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun j => (h.coeff j).den) hk
    have hqK : (d : K45) * (h.coeff k : K45) = (((t : ℤ) * (h.coeff k).num : ℤ) : K45) := by
      have hq : ((d : ℚ) * h.coeff k) = (((t : ℤ) * (h.coeff k).num : ℤ) : ℚ) := by
        dsimp only [d]; rw [ht, Nat.cast_mul, mul_comm ((h.coeff k).den : ℚ), mul_assoc,
          mul_comm ((h.coeff k).den : ℚ), Rat.mul_den_eq_num]; push_cast; ring
      simpa using congrArg (Rat.cast : ℚ → K45) hq
    rw [show (d : K45) * aeval theta45 (C (h.coeff k) * X ^ k) =
        (((t : ℤ) * (h.coeff k).num : ℤ) : K45) * theta45 ^ k by
      simp only [map_mul, map_pow, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, Rat.smul_def,
        mul_one, ← mul_assoc, hqK]]
    exact Subalgebra.mul_mem ZTheta45 (Subalgebra.intCast_mem ZTheta45 _)
      (Subalgebra.pow_mem ZTheta45 (Algebra.subset_adjoin (Set.mem_singleton theta45)) k)
  let z : ZTheta45 := ⟨(d : K45) * w, hdw_mem⟩
  let s : ℕ := d.factorization 5; let d0 : ℕ := d / 5 ^ s
  have hd_fac : 5 ^ s * d0 = d := Nat.ordProj_mul_ordCompl_eq_self d 5
  have hd0_not_dvd : ¬ (5 ∣ d0) :=
    Nat.not_dvd_ordCompl (by decide : Nat.Prime 5) (Nat.pos_iff_ne_zero.mp hd_pos)
  let c0 : ℕ := (if r = -2 then 1 else 0) + a 0
  let c1 : ℕ := (if r = -1 then 1 else 0) + a 1
  let c2 : ℕ := (if r = 0 then 1 else 0) + a 2
  let c3 : ℕ := (if r = 1 then 1 else 0) + a 3
  let c4 : ℕ := if r = 2 then 1 else 0
  have hz_eq : z ^ 2 = (d0 : ZTheta45) ^ 2 *
      (((-2 : ZTheta45) - θZ) ^ (2 * s + D + c0) * ((-1 : ZTheta45) - θZ) ^ (2 * s + D + c1) *
       ((0 : ZTheta45) - θZ) ^ (2 * s + D + c2) * ((1 : ZTheta45) - θZ) ^ (2 * s + D + c3) *
       ((2 : ZTheta45) - θZ) ^ (2 * s + D + c4)) := Subtype.ext <| by
    have h5_fac_K : (5 : K45) = ((-2 : K45) - theta45) * ((-1 : K45) - theta45) *
        ((0 : K45) - theta45) * ((1 : K45) - theta45) * ((2 : K45) - theta45) := by
      linear_combination htheta_root
    have hd_K : (d : K45) = (5 : K45) ^ s * (d0 : K45) := by
      simpa using (congrArg (Nat.cast : ℕ → K45) hd_fac).symm
    have hr_fac : ((r : K45) - theta45) * (((-2 : K45) - theta45) ^ a 0 *
        ((-1 : K45) - theta45) ^ a 1 * ((0 : K45) - theta45) ^ a 2 *
        ((1 : K45) - theta45) ^ a 3) = ((-2 : K45) - theta45) ^ c0 *
        ((-1 : K45) - theta45) ^ c1 * ((0 : K45) - theta45) ^ c2 *
        ((1 : K45) - theta45) ^ c3 * ((2 : K45) - theta45) ^ c4 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        (simp only [c0, c1, c2, c3, c4, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one];
         norm_num; (try rw [pow_add]); ring)
    change ((d : K45) * w) ^ 2 = (d0 : K45) ^ 2 *
      (((-2 : K45) - theta45) ^ (2 * s + D + c0) * ((-1 : K45) - theta45) ^ (2 * s + D + c1) *
       ((0 : K45) - theta45) ^ (2 * s + D + c2) * ((1 : K45) - theta45) ^ (2 * s + D + c3) *
       ((2 : K45) - theta45) ^ (2 * s + D + c4))
    calc ((d : K45) * w) ^ 2 = (d0 : K45) ^ 2 * (5 : K45) ^ (2 * s + D) *
          (((r : K45) - theta45) * (((-2 : K45) - theta45) ^ a 0 * ((-1 : K45) - theta45) ^ a 1 *
             ((0 : K45) - theta45) ^ a 2 * ((1 : K45) - theta45) ^ a 3)) := by
          rw [mul_pow, hw_sq, hd_K, mul_pow, ← pow_mul, show s * 2 = 2 * s by omega, pow_add]; ring
      _ = _ := by rw [hr_fac, h5_fac_K]; simp only [mul_pow, pow_add]; ring
  have hd0_mod5 : (d0 : ZMod 5) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hd0_not_dvd
  have hparity_one : ∀ (j0 : ℤ), j0 ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) →
      ∀ (exp : ℕ) (a1 a2 a3 a4 : ℤ) (e1 e2 e3 e4 : ℕ),
      (a1 : ZMod 5) - (j0 : ZMod 5) ≠ 0 → (a2 : ZMod 5) - (j0 : ZMod 5) ≠ 0 →
      (a3 : ZMod 5) - (j0 : ZMod 5) ≠ 0 → (a4 : ZMod 5) - (j0 : ZMod 5) ≠ 0 →
      z ^ 2 = ((d0 : ZTheta45) ^ 2 * (((a1 : ZTheta45) - θZ) ^ e1 * ((a2 : ZTheta45) - θZ) ^ e2 *
        ((a3 : ZTheta45) - θZ) ^ e3 * ((a4 : ZTheta45) - θZ) ^ e4)) * ((j0 : ZTheta45) - θZ) ^ exp →
      exp % 2 = 0 := fun j0 hj0 exp a1 a2 a3 a4 e1 e2 e3 e4 h1 h2 h3 h4 hEq => by
    obtain ⟨φ, _, hφ_theta, hdesc⟩ := hmod5_descent j0 hj0
    by_contra hodd
    have hexp : exp = 2 * (exp / 2) + 1 := by omega
    rw [hexp] at hEq
    have hz5_mul : ∀ x y : ZMod 5, x ≠ 0 → y ≠ 0 → x * y ≠ 0 := by decide
    have hz5_pow : ∀ n (x : ZMod 5), x ≠ 0 → x ^ n ≠ 0 := fun n x hx => by
      induction n with
      | zero => rw [pow_zero]; decide
      | succ _ ih => exact hz5_mul _ _ ih hx
    refine hdesc (exp / 2) _ z ?_ hEq.symm
    simp only [φ.map_mul, φ.map_pow, φ.map_sub, map_natCast, map_intCast, hφ_theta]
    exact hz5_mul _ _ (hz5_pow 2 _ hd0_mod5) (hz5_mul _ _ (hz5_mul _ _ (hz5_mul _ _
      (hz5_pow e1 _ h1) (hz5_pow e2 _ h2)) (hz5_pow e3 _ h3)) (hz5_pow e4 _ h4))
  have he0 : (2 * s + D + c0) % 2 = 0 := hparity_one (-2) (by decide) _ (-1) 0 1 2
    (2 * s + D + c1) (2 * s + D + c2) (2 * s + D + c3) (2 * s + D + c4)
    (by decide) (by decide) (by decide) (by decide) (by rw [hz_eq]; push_cast; ring)
  have he1 : (2 * s + D + c1) % 2 = 0 := hparity_one (-1) (by decide) _ (-2) 0 1 2
    (2 * s + D + c0) (2 * s + D + c2) (2 * s + D + c3) (2 * s + D + c4)
    (by decide) (by decide) (by decide) (by decide) (by rw [hz_eq]; push_cast; ring)
  have he2 : (2 * s + D + c2) % 2 = 0 := hparity_one 0 (by decide) _ (-2) (-1) 1 2
    (2 * s + D + c0) (2 * s + D + c1) (2 * s + D + c3) (2 * s + D + c4)
    (by decide) (by decide) (by decide) (by decide) (by rw [hz_eq]; push_cast; ring)
  have he3 : (2 * s + D + c3) % 2 = 0 := hparity_one 1 (by decide) _ (-2) (-1) 0 2
    (2 * s + D + c0) (2 * s + D + c1) (2 * s + D + c2) (2 * s + D + c4)
    (by decide) (by decide) (by decide) (by decide) (by rw [hz_eq]; push_cast; ring)
  have he4 : (2 * s + D + c4) % 2 = 0 := hparity_one 2 (by decide) _ (-2) (-1) 0 1
    (2 * s + D + c0) (2 * s + D + c1) (2 * s + D + c2) (2 * s + D + c3)
    (by decide) (by decide) (by decide) (by decide) (by rw [hz_eq]; push_cast; ring)
  have hmod2_abs : ∀ i : Fin 4, (m i : ZMod 2) = ((a i : ℕ) : ZMod 2) := fun i => by
    rcases Int.natAbs_eq (m i) with hpos | hneg
    · rw [hpos]; simp [a]
    · rw [hneg]; simp only [Int.cast_neg, Int.cast_natCast, CharTwo.neg_eq, a]
  have hnat_mod : ∀ (n b : ℕ), n % 2 = b → (n : ZMod 2) = (b : ZMod 2) := fun n b hn => by
    rw [← Nat.div_add_mod n 2, hn]; push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
  have hmk_vec : ∀ b0 b1 b2 b3 : ℕ,
      a 0 % 2 = b0 → a 1 % 2 = b1 → a 2 % 2 = b2 → a 3 % 2 = b3 →
      (fun i => (m i : ZMod 2)) = ![(b0 : ZMod 2), b1, b2, b3] := fun b0 b1 b2 b3 h0 h1 h2 h3 => by
    ext i; fin_cases i <;> rw [hmod2_abs]
    · exact hnat_mod _ _ h0
    · exact hnat_mod _ _ h1
    · exact hnat_mod _ _ h2
    · exact hnat_mod _ _ h3
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [c0, c1, c2, c3, c4] at he0 he1 he2 he3 he4; norm_num at he0 he1 he2 he3 he4)
  · rw [hmk_vec 1 0 0 0 (by omega) (by omega) (by omega) (by omega)]; simp [allowedCosets45]
  · rw [hmk_vec 0 1 0 0 (by omega) (by omega) (by omega) (by omega)]; simp [allowedCosets45]
  · rw [hmk_vec 0 0 1 0 (by omega) (by omega) (by omega) (by omega)]; simp [allowedCosets45]
  · rw [hmk_vec 0 0 0 1 (by omega) (by omega) (by omega) (by omega)]; simp [allowedCosets45]
  · rw [hmk_vec 1 1 1 1 (by omega) (by omega) (by omega) (by omega)]; simp [allowedCosets45]

end SingmastersConjecture

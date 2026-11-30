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
  have hfZ_monic : (polyF45 ℤ).Monic := by
    have hlow : (-(5 : Polynomial ℤ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5).natDegree < 5 := by
      compute_degree!
    have hsplit : polyF45 ℤ =
        Polynomial.X ^ 5 + (-(5 : Polynomial ℤ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) := by
      simp only [polyF45]; ring
    rw [hsplit]
    exact (Polynomial.monic_X_pow 5).add_of_left (by
      rw [Polynomial.degree_eq_natDegree (Polynomial.monic_X_pow (R := ℤ) 5).ne_zero,
        Polynomial.natDegree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hlow))
  have hfQ_irred : Irreducible (polyF45 ℚ) := by
    let f2 : Polynomial (ZMod 2) := Polynomial.map (Int.castRingHom (ZMod 2)) (polyF45 ℤ)
    have hf2_eq : f2 = Polynomial.X ^ 5 + Polynomial.X ^ 3 + 1 := by
      simp only [f2, polyF45, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
      have h5 : (5 : Polynomial (ZMod 2)) = 1 := by
        rw [← map_ofNat Polynomial.C 5, ← map_one Polynomial.C]; congr 1
      have h4 : (4 : Polynomial (ZMod 2)) = 0 := by
        rw [← map_ofNat Polynomial.C 4, ← map_zero Polynomial.C]; congr 1
      have hneg : ∀ p : Polynomial (ZMod 2), -p = p := fun p => by
        ext n; simp [CharTwo.neg_eq]
      rw [h5, h4, one_mul, zero_mul, add_zero, sub_eq_add_neg, hneg]
    have hf2_deg : f2.natDegree = 5 := by
      rw [hf2_eq]
      have hlow : (Polynomial.X ^ 3 + (1 : Polynomial (ZMod 2))).natDegree < 5 := by
        compute_degree!
      rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by rw [Polynomial.natDegree_X_pow]; exact hlow), Polynomial.natDegree_X_pow]
    have hf2_ne : f2 ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hf2_deg; omega
    have hf2_eval : ∀ a : ZMod 2, f2.eval a ≠ 0 := by
      intro a; rw [hf2_eq]
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      fin_cases a <;> decide
    have hno_deg12 : ∀ d : Polynomial (ZMod 2), d ∣ f2 → d.natDegree = 1 ∨ d.natDegree = 2 →
        False := by
      intro d hd hdeg
      have hd_ne : d ≠ 0 := fun h0 => hf2_ne (zero_dvd_iff.mp (h0 ▸ hd))
      have hz2_one : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      have hroot_absurd : ∀ a : ZMod 2, d.eval a = 0 → False := by
        intro a ha
        rcases hd with ⟨q, hq⟩
        apply hf2_eval a
        rw [hq, Polynomial.eval_mul, ha, zero_mul]
      rcases hdeg with h1 | h2
      · have hlc : d.coeff 1 = 1 := hz2_one _ (by
          have h := Polynomial.leadingCoeff_ne_zero.mpr hd_ne
          rw [Polynomial.leadingCoeff, h1] at h
          exact h)
        have hd_form : d = Polynomial.X + Polynomial.C (d.coeff 0) := by
          ext n
          rcases n with _ | _ | n
          · simp
          · simp [hlc]
          · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : d.natDegree < n + 2),
              Polynomial.coeff_X]
        have hc0 : d.coeff 0 = 0 ∨ d.coeff 0 = 1 := by
          have : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
          exact this (d.coeff 0)
        rcases hc0 with h0 | h0
        · apply hroot_absurd 0; rw [hd_form, h0]; simp
        · apply hroot_absurd 1; rw [hd_form, h0]
          simp only [map_one, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
          decide
      · have hlc : d.coeff 2 = 1 := hz2_one _ (by
          have h := Polynomial.leadingCoeff_ne_zero.mpr hd_ne
          rw [Polynomial.leadingCoeff, h2] at h
          exact h)
        have hd_form : d = Polynomial.X ^ 2 + Polynomial.C (d.coeff 1) * Polynomial.X +
            Polynomial.C (d.coeff 0) := by
          ext n
          rcases n with _ | _ | _ | n
          · simp
          · simp
          · simp [hlc]
          · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : d.natDegree < n + 3),
              Polynomial.coeff_X_pow]
        have hz2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        rcases hz2_cases (d.coeff 1) with hc1 | hc1 <;> rcases hz2_cases (d.coeff 0) with hc0 | hc0
        · apply hroot_absurd 0; rw [hd_form, hc1, hc0]; simp
        · apply hroot_absurd 1; rw [hd_form, hc1, hc0]
          simp only [map_zero, zero_mul, add_zero, map_one, Polynomial.eval_add,
            Polynomial.eval_pow, Polynomial.eval_X, one_pow, Polynomial.eval_one]
          decide
        · apply hroot_absurd 0; rw [hd_form, hc1, hc0]; simp
        · have hd_eq : d = Polynomial.X ^ 2 + Polynomial.X + 1 := by
            rw [hd_form, hc1, hc0]; simp
          have h2z : (2 : Polynomial (ZMod 2)) = 0 := by
            rw [← map_ofNat Polynomial.C 2, ← map_zero Polynomial.C]; congr 1
          have hdiv_id : f2 = d * (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X) +
              (Polynomial.X + 1) := by
            rw [hf2_eq, hd_eq]
            linear_combination -(Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 +
              Polynomial.X) * h2z
          have hd_rem : d ∣ Polynomial.X + (1 : Polynomial (ZMod 2)) := by
            have : Polynomial.X + (1 : Polynomial (ZMod 2)) =
                f2 - d * (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X) := by
              linear_combination -hdiv_id
            rw [this]
            exact dvd_sub hd (dvd_mul_right d _)
          have hrem_ne : Polynomial.X + (1 : Polynomial (ZMod 2)) ≠ 0 := by
            intro h0
            have := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 1) h0
            simp [Polynomial.coeff_one] at this
          have hrem_deg : (Polynomial.X + (1 : Polynomial (ZMod 2))).natDegree ≤ 1 := by
            compute_degree!
          have hle := Polynomial.natDegree_le_of_dvd hd_rem hrem_ne
          omega
    have hf2_irred : Irreducible f2 := by
      refine ⟨?_, ?_⟩
      · intro hu
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      · intro g h hgh
        have hg_ne : g ≠ 0 := fun h0 => hf2_ne (by rw [hgh, h0, zero_mul])
        have hh_ne : h ≠ 0 := fun h0 => hf2_ne (by rw [hgh, h0, mul_zero])
        have hdeg_sum : g.natDegree + h.natDegree = 5 := by
          rw [← Polynomial.natDegree_mul hg_ne hh_ne, ← hgh, hf2_deg]
        by_cases hg0 : g.natDegree = 0
        · left
          rw [Polynomial.isUnit_iff]
          refine ⟨g.coeff 0, isUnit_iff_ne_zero.mpr ?_,
              (Polynomial.eq_C_of_natDegree_eq_zero hg0).symm⟩
          intro h0
          apply hg_ne
          rw [Polynomial.eq_C_of_natDegree_eq_zero hg0, h0, map_zero]
        · by_cases hh0 : h.natDegree = 0
          · right
            rw [Polynomial.isUnit_iff]
            refine ⟨h.coeff 0, isUnit_iff_ne_zero.mpr ?_,
                (Polynomial.eq_C_of_natDegree_eq_zero hh0).symm⟩
            intro h0
            apply hh_ne
            rw [Polynomial.eq_C_of_natDegree_eq_zero hh0, h0, map_zero]
          · exfalso
            have hcases : (g.natDegree = 1 ∨ g.natDegree = 2) ∨ (h.natDegree = 1 ∨ h.natDegree =
                2) := by omega
            rcases hcases with hgd | hhd
            · exact hno_deg12 g ⟨h, hgh⟩ hgd
            · exact hno_deg12 h ⟨g, by rw [mul_comm]; exact hgh⟩ hhd
    have hfZ_irred : Irreducible (polyF45 ℤ) :=
      Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) (polyF45 ℤ)
        hfZ_monic hf2_irred
    have hmapQ : Polynomial.map (Int.castRingHom ℚ) (polyF45 ℤ) = polyF45 ℚ := by
      simp [polyF45]
    rw [← hmapQ]
    exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hfZ_monic.isPrimitive).mp
        hfZ_irred
  have : Fact (Irreducible (polyF45 ℚ)) := ⟨hfQ_irred⟩
  let x : Fin 4 → ℚ := ![-2, -1, 0, 1]
  let a : Fin 4 → ℕ := fun i => (m i).natAbs
  let D : ℕ := 1 + a 0 + a 1 + a 2 + a 3
  let y : Fin 4 → ℚ := fun i => if 0 ≤ m i then (-5 : ℚ) else 5
  have hprod_pt : ∀ (a0 b0 : ℚ) (hb : b0 ^ 2 = (curvePoly45 ℚ).eval a0)
      (hs : 2 * b0 ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval a0 ≠ 0),
      j45PointIdeal a0 b0 * j45PointIdeal a0 (-b0) =
        Ideal.span {(⟨Polynomial.X - Polynomial.C a0, 0⟩ : CoordRing45 ℚ)} := by
    intro a0 b0 hb hs
    let S := nonZeroDivisors (CoordRing45 ℚ)
    have hxne : (⟨Polynomial.X - Polynomial.C a0, 0⟩ : CoordRing45 ℚ) ≠ 0 := by
      intro h0
      have := congrArg (fun z : CoordRing45 ℚ => z.re.natDegree) h0
      simp at this
    have hxmap : algebraMap (CoordRing45 ℚ) (FractionRing (CoordRing45 ℚ))
        ⟨Polynomial.X - Polynomial.C a0, 0⟩ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hxne
    have hmul_inv := (j45PointUnit a0 b0 hb hs).val_inv
    have hxeq : (j45PointUnit a0 b0 hb hs).val * (j45PointIdeal a0 (-b0) :
        FractionalIdeal S (FractionRing (CoordRing45 ℚ))) =
        FractionalIdeal.spanSingleton S
          (algebraMap (CoordRing45 ℚ) (FractionRing (CoordRing45 ℚ))
            ⟨Polynomial.X - Polynomial.C a0, 0⟩) := by
      have hstep : FractionalIdeal.spanSingleton S
          (algebraMap (CoordRing45 ℚ) (FractionRing (CoordRing45 ℚ))
            ⟨Polynomial.X - Polynomial.C a0, 0⟩) *
          ((j45PointUnit a0 b0 hb hs).val * (j45PointUnit a0 b0 hb hs).inv) =
          (j45PointUnit a0 b0 hb hs).val * (j45PointIdeal a0 (-b0) :
            FractionalIdeal S (FractionRing (CoordRing45 ℚ))) := by
        change FractionalIdeal.spanSingleton S _ *
          ((j45PointUnit a0 b0 hb hs).val *
            (FractionalIdeal.spanSingleton S _ * (j45PointIdeal a0 (-b0) :
              FractionalIdeal S (FractionRing (CoordRing45 ℚ))))) = _
        rw [mul_left_comm (j45PointUnit a0 b0 hb hs).val, ← mul_assoc,
          FractionalIdeal.spanSingleton_mul_spanSingleton, mul_inv_cancel₀ hxmap,
          FractionalIdeal.spanSingleton_one, one_mul]
      rw [← hstep, hmul_inv, mul_one]
    apply FractionalIdeal.coeIdeal_injective (K := FractionRing (CoordRing45 ℚ))
    dsimp only
    rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton]
    exact hxeq
  have hneg_pt : ∀ (a0 b0 : ℚ)
      (hb : b0 ^ 2 = (curvePoly45 ℚ).eval a0)
      (hs : 2 * b0 ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval a0 ≠ 0)
      (hb' : (-b0) ^ 2 = (curvePoly45 ℚ).eval a0)
      (hs' : 2 * (-b0) ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval a0 ≠ 0),
      -j45Point a0 b0 hb hs = j45Point a0 (-b0) hb' hs' := by
    intro a0 b0 hb hs hb' hs'
    symm
    rw [eq_neg_iff_add_eq_zero]
    change Additive.ofMul (ClassGroup.mk _ (j45PointUnit a0 (-b0) hb' hs') *
      ClassGroup.mk _ (j45PointUnit a0 b0 hb hs)) = 0
    rw [← map_mul]
    have h1 :
        ClassGroup.mk _ (j45PointUnit a0 (-b0) hb' hs' * j45PointUnit a0 b0 hb hs) = 1 := by
      let S := nonZeroDivisors (CoordRing45 ℚ)
      have hcoe : ((j45PointUnit a0 (-b0) hb' hs' * j45PointUnit a0 b0 hb hs :
          (FractionalIdeal S (FractionRing (CoordRing45 ℚ)))ˣ) :
            FractionalIdeal S (FractionRing (CoordRing45 ℚ))) =
          ((j45PointIdeal a0 (-b0) * j45PointIdeal a0 b0 : Ideal (CoordRing45 ℚ)) :
            FractionalIdeal S (FractionRing (CoordRing45 ℚ))) := by
        rw [Units.val_mul, FractionalIdeal.coeIdeal_mul]; rfl
      rw [ClassGroup.mk_eq_one_of_coe_ideal hcoe]
      have hxne : (⟨Polynomial.X - Polynomial.C a0, 0⟩ : CoordRing45 ℚ) ≠ 0 := by
        intro h0
        have := congrArg (fun z : CoordRing45 ℚ => z.re.natDegree) h0
        simp at this
      exact ⟨⟨Polynomial.X - Polynomial.C a0, 0⟩, hxne,
          by rw [mul_comm]; exact hprod_pt a0 b0 hb hs⟩
    exact congrArg Additive.ofMul h1
  have hy_i : ∀ i : Fin 4, (y i) ^ 2 = (curvePoly45 ℚ).eval (x i) := by
    intro i
    fin_cases i <;> dsimp only [x, y] <;> split_ifs <;>
      simp only [curvePoly45, polyF45, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat] <;>
      norm_num
  have hs_i : ∀ i : Fin 4, 2 * y i ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval (x i) ≠ 0 := by
    intro i
    left
    dsimp only [y]
    split_ifs <;> norm_num
  have hj45_eq : ∀ (a0 b1 b2 : ℚ) (hb1 : b1 ^ 2 = (curvePoly45 ℚ).eval a0)
      (hs1 : 2 * b1 ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval a0 ≠ 0)
      (hb2 : b2 ^ 2 = (curvePoly45 ℚ).eval a0)
      (hs2 : 2 * b2 ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval a0 ≠ 0),
      b1 = b2 → j45Point a0 b1 hb1 hs1 = j45Point a0 b2 hb2 hs2 := by
    intro a0 b1 b2 hb1 hs1 hb2 hs2 hb; subst hb; rfl
  have hneg_term : ∀ i : Fin 4,
      -(m i • (![P1_45, P2_45, P3_45, P4_45] : Fin 4 → J45 ℚ) i) =
      (a i : ℕ) • j45Point (x i) (y i) (hy_i i) (hs_i i) := by
    intro i
    by_cases h0 : 0 ≤ m i
    · have hm : m i = (a i : ℤ) := (Int.natAbs_of_nonneg h0).symm
      rw [hm, natCast_zsmul, ← smul_neg]
      congr 1
      have hy_eq : y i = -5 := if_pos h0
      fin_cases i <;> dsimp only at hy_eq ⊢
      · change -j45Point (-2) 5 _ _ = j45Point (-2) (y 0) (hy_i 0) (hs_i 0)
        rw [hneg_pt (-2) 5 _ _ (by simp [curvePoly45, polyF45]; norm_num) (Or.inl (by norm_num))]
        exact hj45_eq (-2) (-5) (y 0) _ _ _ _ hy_eq.symm
      · change -j45Point (-1) 5 _ _ = j45Point (-1) (y 1) (hy_i 1) (hs_i 1)
        rw [hneg_pt (-1) 5 _ _ (by simp [curvePoly45, polyF45]; norm_num) (Or.inl (by norm_num))]
        exact hj45_eq (-1) (-5) (y 1) _ _ _ _ hy_eq.symm
      · change -j45Point 0 5 _ _ = j45Point 0 (y 2) (hy_i 2) (hs_i 2)
        rw [hneg_pt 0 5 _ _ (by simp [curvePoly45, polyF45]; norm_num) (Or.inl (by norm_num))]
        exact hj45_eq 0 (-5) (y 2) _ _ _ _ hy_eq.symm
      · change -j45Point 1 5 _ _ = j45Point 1 (y 3) (hy_i 3) (hs_i 3)
        rw [hneg_pt 1 5 _ _ (by simp [curvePoly45, polyF45]; norm_num) (Or.inl (by norm_num))]
        exact hj45_eq 1 (-5) (y 3) _ _ _ _ hy_eq.symm
    · have hm : m i = -(a i : ℤ) := by
        rcases Int.natAbs_eq (m i) with hpos | hneg
        · omega
        · exact hneg
      rw [hm, neg_zsmul, neg_neg, natCast_zsmul]
      congr 1
      have hy_eq : y i = 5 := if_neg h0
      fin_cases i <;> dsimp only at hy_eq ⊢
      · exact hj45_eq (-2) 5 (y 0) _ _ _ _ hy_eq.symm
      · exact hj45_eq (-1) 5 (y 1) _ _ _ _ hy_eq.symm
      · exact hj45_eq 0 5 (y 2) _ _ _ _ hy_eq.symm
      · exact hj45_eq 1 5 (y 3) _ _ _ _ hy_eq.symm
  have hsum_zero :
      j45Point (u : ℚ) (5 * (Z : ℚ)) hy hsmooth +
        (a 0 • j45Point (x 0) (y 0) (hy_i 0) (hs_i 0) +
         a 1 • j45Point (x 1) (y 1) (hy_i 1) (hs_i 1) +
         a 2 • j45Point (x 2) (y 2) (hy_i 2) (hs_i 2) +
         a 3 • j45Point (x 3) (y 3) (hy_i 3) (hs_i 3)) = 0 := by
    have h0 : j45Point (u : ℚ) (5 * (Z : ℚ)) hy hsmooth + (-j45LinComb m) = 0 := by
      rw [hlin, add_neg_cancel]
    have hneg_lin : -j45LinComb m =
        a 0 • j45Point (x 0) (y 0) (hy_i 0) (hs_i 0) +
        a 1 • j45Point (x 1) (y 1) (hy_i 1) (hs_i 1) +
        a 2 • j45Point (x 2) (y 2) (hy_i 2) (hs_i 2) +
        a 3 • j45Point (x 3) (y 3) (hy_i 3) (hs_i 3) := by
      simp only [j45LinComb, neg_add]
      rw [← hneg_term 0, ← hneg_term 1, ← hneg_term 2, ← hneg_term 3]
      rfl
    rw [← hneg_lin]
    exact h0
  let S := nonZeroDivisors (CoordRing45 ℚ)
  let U := j45PointUnit (u : ℚ) (5 * (Z : ℚ)) hy hsmooth *
    (j45PointUnit (x 0) (y 0) (hy_i 0) (hs_i 0) ^ a 0 *
     j45PointUnit (x 1) (y 1) (hy_i 1) (hs_i 1) ^ a 1 *
     j45PointUnit (x 2) (y 2) (hy_i 2) (hs_i 2) ^ a 2 *
     j45PointUnit (x 3) (y 3) (hy_i 3) (hs_i 3) ^ a 3)
  let J : Ideal (CoordRing45 ℚ) :=
    j45PointIdeal (u : ℚ) (5 * (Z : ℚ)) *
    (j45PointIdeal (x 0) (y 0) ^ a 0 *
     j45PointIdeal (x 1) (y 1) ^ a 1 *
     j45PointIdeal (x 2) (y 2) ^ a 2 *
     j45PointIdeal (x 3) (y 3) ^ a 3)
  have hU_mk : ClassGroup.mk _ U = 1 := by
    have h0 : Additive.ofMul (ClassGroup.mk _ U) = Additive.ofMul 1 := by
      simpa only [U, j45Point, map_mul, map_pow, ofMul_mul, ofMul_pow, ofMul_one] using hsum_zero
    exact Additive.ofMul.injective h0
  have hU_coe : (U : FractionalIdeal S (FractionRing (CoordRing45 ℚ))) =
      (J : FractionalIdeal S (FractionRing (CoordRing45 ℚ))) := by
    simp only [U, J, Units.val_mul, Units.val_pow_eq_pow_val, FractionalIdeal.coeIdeal_mul,
      FractionalIdeal.coeIdeal_pow]
    rfl
  obtain ⟨c, hc_ne, hJ_span⟩ := (ClassGroup.mk_eq_one_of_coe_ideal hU_coe).mp hU_mk
  let σ : CoordRing45 ℚ →+* CoordRing45 ℚ :=
    { toFun := fun w => ⟨w.re, -w.im⟩
      map_one' := QuadraticAlgebra.ext rfl (by change -(0 : Polynomial ℚ) = 0; simp)
      map_mul' := fun w1 w2 => by
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul, neg_mul, mul_neg, neg_neg]
        · simp only [QuadraticAlgebra.im_mul, neg_mul, mul_neg]; ring
      map_zero' := QuadraticAlgebra.ext rfl (by change -(0 : Polynomial ℚ) = 0; simp)
      map_add' := fun w1 w2 => by
        apply QuadraticAlgebra.ext
        · simp
        · simp only [QuadraticAlgebra.im_add, neg_add] }
  have hmap_pt : ∀ a0 b0 : ℚ, Ideal.map σ (j45PointIdeal a0 b0) = j45PointIdeal a0 (-b0) := by
    intro a0 b0
    rw [j45PointIdeal, Ideal.map_span]
    have hset : σ '' ({⟨Polynomial.X - Polynomial.C a0, 0⟩, ⟨-Polynomial.C b0,
        1⟩} : Set (CoordRing45 ℚ)) =
        {⟨Polynomial.X - Polynomial.C a0, 0⟩, ⟨-Polynomial.C b0, -1⟩} := by
      ext z
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨w, rfl | rfl, rfl⟩
        · left; apply QuadraticAlgebra.ext <;> simp [σ]
        · right; apply QuadraticAlgebra.ext <;> simp [σ]
      · rintro (rfl | rfl)
        · exact ⟨⟨Polynomial.X - Polynomial.C a0, 0⟩, Or.inl rfl,
            by apply QuadraticAlgebra.ext <;> simp [σ]⟩
        · exact ⟨⟨-Polynomial.C b0, 1⟩, Or.inr rfl, by apply QuadraticAlgebra.ext <;> simp [σ]⟩
    rw [hset, j45PointIdeal]
    apply le_antisymm <;> rw [Ideal.span_le] <;> rintro z (rfl | rfl) <;> rw [SetLike.mem_coe]
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · have hmem : (⟨-Polynomial.C (-b0), 1⟩ : CoordRing45 ℚ) ∈
          Ideal.span {(⟨Polynomial.X - Polynomial.C a0, 0⟩ : CoordRing45 ℚ), ⟨-Polynomial.C (-b0),
            1⟩} :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hneg := neg_mem hmem
      convert hneg using 1
      apply QuadraticAlgebra.ext <;> simp
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · have hmem : (⟨-Polynomial.C b0, -1⟩ : CoordRing45 ℚ) ∈
          Ideal.span {(⟨Polynomial.X - Polynomial.C a0, 0⟩ : CoordRing45 ℚ), ⟨-Polynomial.C b0,
            -1⟩} :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hneg := neg_mem hmem
      convert hneg using 1
      apply QuadraticAlgebra.ext <;> simp
  let P : Polynomial ℚ :=
    (Polynomial.X - Polynomial.C (u : ℚ)) *
    ((Polynomial.X - Polynomial.C (x 0)) ^ a 0 *
     (Polynomial.X - Polynomial.C (x 1)) ^ a 1 *
     (Polynomial.X - Polynomial.C (x 2)) ^ a 2 *
     (Polynomial.X - Polynomial.C (x 3)) ^ a 3)
  have hJ_mul_conj_rhs : J * Ideal.map σ J =
      Ideal.span {(⟨c.re ^ 2 - curvePoly45 ℚ * c.im ^ 2, 0⟩ : CoordRing45 ℚ)} := by
    have hmapJ : Ideal.map σ J = Ideal.span {σ c} := by
      rw [hJ_span, Ideal.map_span, Set.image_singleton]
    rw [hmapJ, hJ_span, Ideal.span_singleton_mul_span_singleton]
    congr 2
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_mul, σ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        mul_neg]; ring
    · simp only [QuadraticAlgebra.im_mul, σ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        mul_neg]; ring
  have hJ_mul_conj_lhs : J * Ideal.map σ J = Ideal.span {(⟨P, 0⟩ : CoordRing45 ℚ)} := by
    have hmapJ : Ideal.map σ J =
        j45PointIdeal (u : ℚ) (-(5 * (Z : ℚ))) *
        (j45PointIdeal (x 0) (-y 0) ^ a 0 *
         j45PointIdeal (x 1) (-y 1) ^ a 1 *
         j45PointIdeal (x 2) (-y 2) ^ a 2 *
         j45PointIdeal (x 3) (-y 3) ^ a 3) := by
      simp only [J, Ideal.map_mul, Ideal.map_pow, hmap_pt]
    rw [hmapJ]
    have hrearr : ∀ (I0 J0 I1 J1 I2 J2 I3 J3 I4 J4 : Ideal (CoordRing45 ℚ)),
        (I0 * (I1 ^ a 0 * I2 ^ a 1 * I3 ^ a 2 * I4 ^ a 3)) *
        (J0 * (J1 ^ a 0 * J2 ^ a 1 * J3 ^ a 2 * J4 ^ a 3)) =
        (I0 * J0) * ((I1 * J1) ^ a 0 * (I2 * J2) ^ a 1 * (I3 * J3) ^ a 2 * (I4 * J4) ^ a 3) := by
      intro I0 J0 I1 J1 I2 J2 I3 J3 I4 J4
      simp only [mul_pow]
      rw [mul_mul_mul_comm I0 _ J0 _,
        mul_mul_mul_comm (I1 ^ a 0 * I2 ^ a 1 * I3 ^ a 2) (I4 ^ a 3) _ (J4 ^ a 3),
        mul_mul_mul_comm (I1 ^ a 0 * I2 ^ a 1) (I3 ^ a 2) _ (J3 ^ a 2),
        mul_mul_mul_comm (I1 ^ a 0) (I2 ^ a 1) (J1 ^ a 0) (J2 ^ a 1)]
    change _ = Ideal.span {(⟨P, 0⟩ : CoordRing45 ℚ)}
    dsimp only [J]
    rw [hrearr, hprod_pt (u : ℚ) (5 * (Z : ℚ)) hy hsmooth,
      hprod_pt (x 0) (y 0) (hy_i 0) (hs_i 0),
      hprod_pt (x 1) (y 1) (hy_i 1) (hs_i 1),
      hprod_pt (x 2) (y 2) (hy_i 2) (hs_i 2),
      hprod_pt (x 3) (y 3) (hy_i 3) (hs_i 3)]
    simp only [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
    have hpow_re : ∀ (p : Polynomial ℚ) (n : ℕ),
        (⟨p, 0⟩ : CoordRing45 ℚ) ^ n = ⟨p ^ n, 0⟩ := by
      intro p n
      induction n with
      | zero => exact QuadraticAlgebra.ext rfl rfl
      | succ n ih =>
        rw [pow_succ, pow_succ, ih]
        apply QuadraticAlgebra.ext <;> simp
    have hmul_re : ∀ (p1 p2 : Polynomial ℚ),
        (⟨p1, 0⟩ : CoordRing45 ℚ) * ⟨p2, 0⟩ = ⟨p1 * p2, 0⟩ := by
      intro p1 p2; apply QuadraticAlgebra.ext <;> simp
    simp only [hpow_re, hmul_re, P]
  have hP_monic : P.Monic :=
    (Polynomial.monic_X_sub_C _).mul
      ((((Polynomial.monic_X_sub_C _).pow _).mul ((Polynomial.monic_X_sub_C _).pow _)).mul
        ((Polynomial.monic_X_sub_C _).pow _) |>.mul ((Polynomial.monic_X_sub_C _).pow _))
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  have hP_deg : P.natDegree = D := by
    have h1 : ((Polynomial.X - Polynomial.C (x 0)) ^ a 0 *
        (Polynomial.X - Polynomial.C (x 1)) ^ a 1 *
        (Polynomial.X - Polynomial.C (x 2)) ^ a 2 *
        (Polynomial.X - Polynomial.C (x 3)) ^ a 3).natDegree =
        a 0 + a 1 + a 2 + a 3 := by
      have hm0 := (Polynomial.monic_X_sub_C (x 0)).pow (a 0)
      have hm1 := (Polynomial.monic_X_sub_C (x 1)).pow (a 1)
      have hm2 := (Polynomial.monic_X_sub_C (x 2)).pow (a 2)
      have hm3 := (Polynomial.monic_X_sub_C (x 3)).pow (a 3)
      rw [Polynomial.Monic.natDegree_mul (hm0.mul hm1 |>.mul hm2) hm3,
        Polynomial.Monic.natDegree_mul (hm0.mul hm1) hm2,
        Polynomial.Monic.natDegree_mul hm0 hm1]
      simp [Polynomial.natDegree_pow]
    have hm_rest : ((Polynomial.X - Polynomial.C (x 0)) ^ a 0 *
        (Polynomial.X - Polynomial.C (x 1)) ^ a 1 *
        (Polynomial.X - Polynomial.C (x 2)) ^ a 2 *
        (Polynomial.X - Polynomial.C (x 3)) ^ a 3).Monic :=
      ((((Polynomial.monic_X_sub_C _).pow _).mul ((Polynomial.monic_X_sub_C _).pow _)).mul
        ((Polynomial.monic_X_sub_C _).pow _)).mul ((Polynomial.monic_X_sub_C _).pow _)
    dsimp only [P, D]
    rw [Polynomial.Monic.natDegree_mul (Polynomial.monic_X_sub_C _) hm_rest,
      Polynomial.natDegree_X_sub_C, h1]
    omega
  set p : Polynomial ℚ := c.re
  set q : Polynomial ℚ := c.im
  set N : Polynomial ℚ := p ^ 2 - curvePoly45 ℚ * q ^ 2
  have hspan_eq : Ideal.span {(⟨N, 0⟩ : CoordRing45 ℚ)} = Ideal.span {(⟨P, 0⟩ : CoordRing45 ℚ)} :=
    hJ_mul_conj_rhs.symm.trans hJ_mul_conj_lhs
  have hN_mem : (⟨N, 0⟩ : CoordRing45 ℚ) ∈ Ideal.span {(⟨P, 0⟩ : CoordRing45 ℚ)} := by
    rw [← hspan_eq]; exact Ideal.subset_span (Set.mem_singleton _)
  have hP_mem : (⟨P, 0⟩ : CoordRing45 ℚ) ∈ Ideal.span {(⟨N, 0⟩ : CoordRing45 ℚ)} := by
    rw [hspan_eq]; exact Ideal.subset_span (Set.mem_singleton _)
  rw [Ideal.mem_span_singleton] at hN_mem hP_mem
  obtain ⟨w1, hw1⟩ := hN_mem
  obtain ⟨w2, hw2⟩ := hP_mem
  have hw1_re : N = P * w1.re := by
    have := congrArg QuadraticAlgebra.re hw1
    simpa only [QuadraticAlgebra.re_mul, mul_zero, zero_mul, add_zero] using this
  have hw2_re : P = N * w2.re := by
    have := congrArg QuadraticAlgebra.re hw2
    simpa only [QuadraticAlgebra.re_mul, mul_zero, zero_mul, add_zero] using this
  have hw12 : w1.re * w2.re = 1 := by
    have hmul : P * (w1.re * w2.re) = P * 1 := by
      rw [← mul_assoc, ← hw1_re, ← hw2_re, mul_one]
    exact mul_left_cancel₀ hP_ne hmul
  have hw1_ne : w1.re ≠ 0 := fun h0 => one_ne_zero (by rw [← hw12, h0, zero_mul])
  have hw2_ne : w2.re ≠ 0 := fun h0 => one_ne_zero (by rw [← hw12, h0, mul_zero])
  have hw1_deg : w1.re.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hw12
    rw [Polynomial.natDegree_mul hw1_ne hw2_ne, Polynomial.natDegree_one] at this
    omega
  set lam : ℚ := w1.re.coeff 0
  have hw1_C : w1.re = Polynomial.C lam := Polynomial.eq_C_of_natDegree_eq_zero hw1_deg
  have hlam_ne : lam ≠ 0 := fun h0 => hw1_ne (by rw [hw1_C, h0, map_zero])
  have hN_eq : p ^ 2 - curvePoly45 ℚ * q ^ 2 = Polynomial.C lam * P := by
    change N = Polynomial.C lam * P
    rw [hw1_re, hw1_C, mul_comm]
  have hN_ne : N ≠ 0 := by
    change p ^ 2 - curvePoly45 ℚ * q ^ 2 ≠ 0
    rw [hN_eq]; exact mul_ne_zero (Polynomial.C_ne_zero.mpr hlam_ne) hP_ne
  have hN_deg : N.natDegree = D := by
    change (p ^ 2 - curvePoly45 ℚ * q ^ 2).natDegree = D
    rw [hN_eq, Polynomial.natDegree_C_mul hlam_ne, hP_deg]
  have hN_lc : N.leadingCoeff = lam := by
    change (p ^ 2 - curvePoly45 ℚ * q ^ 2).leadingCoeff = lam
    rw [hN_eq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hP_monic.leadingCoeff,
        mul_one]
  have hF_deg : (curvePoly45 ℚ).natDegree = 5 := by
    have hlow : (-(25 : Polynomial ℚ) * Polynomial.X ^ 3 + 20 * Polynomial.X + 25).natDegree < 5 :=
        by
      compute_degree!
    have hsplit : curvePoly45 ℚ =
        Polynomial.C (5 : ℚ) * Polynomial.X ^ 5 +
        (-(25 : Polynomial ℚ) * Polynomial.X ^ 3 + 20 * Polynomial.X + 25) := by
      simp only [curvePoly45, polyF45, map_ofNat]; ring
    rw [hsplit, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X_pow]; exact hlow),
      Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X_pow]
  have hF_ne : curvePoly45 ℚ ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hF_deg; omega
  have hF_lc : (curvePoly45 ℚ).leadingCoeff = 5 := by
    have hlow : (-(25 : Polynomial ℚ) * Polynomial.X ^ 3 + 20 * Polynomial.X + 25).degree <
        (Polynomial.C (5 : ℚ) * Polynomial.X ^ 5).degree := by
      have hl : (-(25 : Polynomial ℚ) * Polynomial.X ^ 3 + 20 * Polynomial.X + 25).natDegree < 5 :=
          by
        compute_degree!
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero (Polynomial.C_ne_zero.mpr (by norm_num))
          (pow_ne_zero 5 Polynomial.X_ne_zero)),
        Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hl)
    have hsplit : curvePoly45 ℚ =
        Polynomial.C (5 : ℚ) * Polynomial.X ^ 5 +
        (-(25 : Polynomial ℚ) * Polynomial.X ^ 3 + 20 * Polynomial.X + 25) := by
      simp only [curvePoly45, polyF45, map_ofNat]; ring
    rw [hsplit, Polynomial.leadingCoeff_add_of_degree_lt' hlow, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C, (Polynomial.monic_X_pow 5).leadingCoeff, mul_one]
  have hlam_sq : ∃ μ : ℚ, μ ≠ 0 ∧ lam = (-5 : ℚ) ^ D * μ ^ 2 := by
    have hcase_even : ∀ (hp_ne : p ≠ 0), D = 2 * p.natDegree → lam = p.leadingCoeff ^ 2 →
        ∃ μ : ℚ, μ ≠ 0 ∧ lam = (-5 : ℚ) ^ D * μ ^ 2 := by
      intro hp_ne hD hlc
      refine ⟨p.leadingCoeff / 5 ^ p.natDegree,
        div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp_ne) (pow_ne_zero _ (by norm_num)), ?_⟩
      rw [hlc, hD, div_pow]
      have h5 : (-5 : ℚ) ^ (2 * p.natDegree) = ((5 : ℚ) ^ p.natDegree) ^ 2 := by
        rw [pow_mul, show (-5 : ℚ) ^ 2 = (5 : ℚ) ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul]
      rw [h5, mul_div_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ (by norm_num)))]
    have hcase_odd : ∀ (hq_ne : q ≠ 0), D = 5 + 2 * q.natDegree → lam = -5 * q.leadingCoeff ^ 2 →
        ∃ μ : ℚ, μ ≠ 0 ∧ lam = (-5 : ℚ) ^ D * μ ^ 2 := by
      intro hq_ne hD hlc
      refine ⟨q.leadingCoeff / 5 ^ (q.natDegree + 2),
        div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq_ne) (pow_ne_zero _ (by norm_num)), ?_⟩
      rw [hlc, hD, show 5 + 2 * q.natDegree = 1 + 2 * (q.natDegree + 2) by omega,
        pow_add, pow_one, div_pow]
      have h5 : (-5 : ℚ) ^ (2 * (q.natDegree + 2)) = ((5 : ℚ) ^ (q.natDegree + 2)) ^ 2 := by
        rw [pow_mul, show (-5 : ℚ) ^ 2 = (5 : ℚ) ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul]
      rw [h5, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ (by norm_num)))]
    by_cases hq0 : q = 0
    · have hp_ne : p ≠ 0 := by
        intro hp0; apply hN_ne; simp [N, hp0, hq0]
      have hN_p2 : N = p ^ 2 := by simp [N, hq0]
      exact hcase_even hp_ne
        (by rw [← hN_deg, hN_p2, Polynomial.natDegree_pow])
        (by rw [← hN_lc, hN_p2, Polynomial.leadingCoeff_pow])
    · by_cases hp0 : p = 0
      · have hN_q2 : N = -(curvePoly45 ℚ * q ^ 2) := by simp [N, hp0]
        exact hcase_odd hq0
          (by rw [← hN_deg, hN_q2, Polynomial.natDegree_neg,
              Polynomial.natDegree_mul hF_ne (pow_ne_zero 2 hq0), hF_deg, Polynomial.natDegree_pow])
          (by rw [← hN_lc, hN_q2, Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_mul,
              hF_lc, Polynomial.leadingCoeff_pow]; ring)
      · have hp2_deg : (p ^ 2).natDegree = 2 * p.natDegree := Polynomial.natDegree_pow p 2
        have hFq2_ne : curvePoly45 ℚ * q ^ 2 ≠ 0 := mul_ne_zero hF_ne (pow_ne_zero 2 hq0)
        have hFq2_deg : (curvePoly45 ℚ * q ^ 2).natDegree = 5 + 2 * q.natDegree := by
          rw [Polynomial.natDegree_mul hF_ne (pow_ne_zero 2 hq0), hF_deg, Polynomial.natDegree_pow]
        rcases lt_or_gt_of_ne (show (p ^ 2).natDegree ≠ (curvePoly45 ℚ * q ^ 2).natDegree by omega)
          with hlt | hgt
        · have hdeg_lt : (p ^ 2).degree < (-(curvePoly45 ℚ * q ^ 2)).degree := by
            rw [Polynomial.degree_neg]
            exact Polynomial.degree_lt_degree hlt
          exact hcase_odd hq0
            (by rw [← hN_deg]; change (p ^ 2 - curvePoly45 ℚ * q ^ 2).natDegree = _
                rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt hlt, hFq2_deg])
            (by rw [← hN_lc]; change (p ^ 2 - curvePoly45 ℚ * q ^ 2).leadingCoeff = _
                rw [sub_eq_add_neg, Polynomial.leadingCoeff_add_of_degree_lt hdeg_lt,
                  Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_mul, hF_lc,
                  Polynomial.leadingCoeff_pow]; ring)
        · have hdeg_lt : (-(curvePoly45 ℚ * q ^ 2)).degree < (p ^ 2).degree := by
            rw [Polynomial.degree_neg]
            exact Polynomial.degree_lt_degree hgt
          exact hcase_even hp0
            (by rw [← hN_deg]; change (p ^ 2 - curvePoly45 ℚ * q ^ 2).natDegree = _
                rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hgt, hp2_deg])
            (by rw [← hN_lc]; change (p ^ 2 - curvePoly45 ℚ * q ^ 2).leadingCoeff = _
                rw [sub_eq_add_neg, Polynomial.leadingCoeff_add_of_degree_lt' hdeg_lt,
                  Polynomial.leadingCoeff_pow])
  obtain ⟨μ, hμ_ne, hlam_eq⟩ := hlam_sq
  let θZ : ZTheta45 := ⟨theta45, Algebra.subset_adjoin (Set.mem_singleton theta45)⟩
  have htheta_root : theta45 ^ 5 - 5 * theta45 ^ 3 + 4 * theta45 + 5 = 0 := by
    have h : Polynomial.eval₂ (AdjoinRoot.of (polyF45 ℚ)) theta45
        (Polynomial.X ^ 5 - 5 * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) = 0 :=
      AdjoinRoot.eval₂_root (polyF45 ℚ)
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat] at h
    exact h
  have h5_fac_Z :
      ((-2 : ZTheta45) - θZ) * ((-1 : ZTheta45) - θZ) * ((0 : ZTheta45) - θZ) *
      ((1 : ZTheta45) - θZ) * ((2 : ZTheta45) - θZ) = (5 : ZTheta45) := by
    apply Subtype.ext
    change ((-2 : K45) - theta45) * ((-1 : K45) - theta45) * ((0 : K45) - theta45) *
      ((1 : K45) - theta45) * ((2 : K45) - theta45) = (5 : K45)
    linear_combination -htheta_root
  have h_int : IsIntegral ℤ theta45 := by
    refine ⟨polyF45 ℤ, hfZ_monic, ?_⟩
    simp only [polyF45, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat]
    exact htheta_root
  have hminQ : minpoly ℚ theta45 = polyF45 ℚ := by
    symm
    apply minpoly.eq_of_irreducible_of_monic hfQ_irred
    · simp only [polyF45, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, map_ofNat]
      exact htheta_root
    · have hmapQ : Polynomial.map (Int.castRingHom ℚ) (polyF45 ℤ) = polyF45 ℚ := by
        simp [polyF45]
      rw [← hmapQ]
      exact hfZ_monic.map _
  have hminZ : minpoly ℤ theta45 = polyF45 ℤ := by
    have hmap := minpoly.isIntegrallyClosed_eq_field_fractions' (K := ℚ) h_int
    rw [hminQ] at hmap
    have hmapQ : Polynomial.map (Int.castRingHom ℚ) (polyF45 ℤ) = polyF45 ℚ := by
      simp [polyF45]
    have hmap2 : Polynomial.map (Int.castRingHom ℚ) (minpoly ℤ theta45) =
        Polynomial.map (Int.castRingHom ℚ) (polyF45 ℤ) :=
      hmap.symm.trans hmapQ.symm
    exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hmap2
  let e : ZTheta45 ≃ₐ[ℤ] AdjoinRoot (minpoly ℤ theta45) := (minpoly.equivAdjoin h_int).symm
  have he_theta : e θZ = AdjoinRoot.root (minpoly ℤ theta45) := by
    apply (minpoly.equivAdjoin h_int).injective
    have happ : (minpoly.equivAdjoin h_int) (e θZ) = θZ :=
      (minpoly.equivAdjoin h_int).apply_symm_apply θZ
    rw [happ]
    apply Subtype.ext
    change theta45 = ((minpoly.equivAdjoin h_int) (AdjoinRoot.root (minpoly ℤ theta45)) : K45)
    simp [minpoly.coe_equivAdjoin, AdjoinRoot.Minpoly.toAdjoin]
  have h_alpha_ne_K : ∀ j : ℤ, (j : K45) - theta45 ≠ 0 := by
    intro j h0
    have hmk : AdjoinRoot.mk (polyF45 ℚ) (Polynomial.C (j : ℚ) - Polynomial.X) = 0 := by
      simpa [theta45, AdjoinRoot.mk_C, AdjoinRoot.mk_X] using h0
    rw [AdjoinRoot.mk_eq_zero] at hmk
    have hlin_ne : Polynomial.C (j : ℚ) - Polynomial.X ≠ 0 := by
      intro h1
      exact Polynomial.X_sub_C_ne_zero (j : ℚ) (by linear_combination -h1)
    have hdeg_le := Polynomial.natDegree_le_of_dvd hmk hlin_ne
    have hfQ_deg : (polyF45 ℚ).natDegree = 5 := by
      have hmapQ : Polynomial.map (Int.castRingHom ℚ) (polyF45 ℤ) = polyF45 ℚ := by
        simp [polyF45]
      rw [← hmapQ, Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
      have hlow : (-(5 : Polynomial ℤ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5).natDegree < 5 :=
          by
        compute_degree!
      have hsplit : polyF45 ℤ =
          Polynomial.X ^ 5 + (-(5 : Polynomial ℤ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) := by
        simp only [polyF45]; ring
      rw [hsplit, Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by rw [Polynomial.natDegree_X_pow]; exact hlow), Polynomial.natDegree_X_pow]
    have hlin_deg : (Polynomial.C (j : ℚ) - Polynomial.X).natDegree ≤ 1 := by
      compute_degree!
    omega
  have hz5_sq : ∀ x : ZMod 5, x ^ 2 = 0 → x = 0 := by decide
  have hz5_mul : ∀ x y : ZMod 5, x ≠ 0 → y ≠ 0 → x * y ≠ 0 := by decide
  have hz5_pow : ∀ (n : ℕ) (x : ZMod 5), x ≠ 0 → x ^ n ≠ 0 := by
    intro n x hx
    induction n with
    | zero => rw [pow_zero]; decide
    | succ n ih => rw [pow_succ]; exact hz5_mul _ _ ih hx
  have hmod5_descent : ∀ j0 : ℤ, j0 ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) →
      ∃ φ : ZTheta45 →+* ZMod 5,
        (∀ n : ℤ, φ (n : ZTheta45) = (n : ZMod 5)) ∧
        φ θZ = (j0 : ZMod 5) ∧
        ∀ (k : ℕ) (A z : ZTheta45), φ A ≠ 0 →
          A * ((j0 : ZTheta45) - θZ) ^ (2 * k + 1) ≠ z ^ 2 := by
    intro j0 hj0
    have heval5 : Polynomial.eval₂ (Int.castRingHom (ZMod 5)) (j0 : ZMod 5) (minpoly ℤ theta45) =
        0 := by
      rw [hminZ]
      simp only [polyF45, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj0
      rcases hj0 with rfl | rfl | rfl | rfl | rfl <;> decide
    let φ : ZTheta45 →+* ZMod 5 :=
      (AdjoinRoot.lift (Int.castRingHom (ZMod 5)) (j0 : ZMod 5) heval5).comp e.toRingHom
    have hφ_int : ∀ n : ℤ, φ (n : ZTheta45) = (n : ZMod 5) := fun n => map_intCast φ n
    have hφ_theta : φ θZ = (j0 : ZMod 5) := by
      change AdjoinRoot.lift (Int.castRingHom (ZMod 5)) (j0 : ZMod 5) heval5 (e θZ) = (j0 : ZMod 5)
      rw [he_theta, AdjoinRoot.lift_root]
    have hdvd5 : ((j0 : ZTheta45) - θZ) ∣ (5 : ZTheta45) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj0
      rcases hj0 with rfl | rfl | rfl | rfl | rfl
      · exact ⟨((-1 : ZTheta45) - θZ) * ((0 : ZTheta45) - θZ) * ((1 : ZTheta45) -
          θZ) * ((2 : ZTheta45) - θZ),
          by rw [← h5_fac_Z]; ring⟩
      · exact ⟨((-2 : ZTheta45) - θZ) * ((0 : ZTheta45) - θZ) * ((1 : ZTheta45) -
          θZ) * ((2 : ZTheta45) - θZ),
          by rw [← h5_fac_Z]; ring⟩
      · exact ⟨((-2 : ZTheta45) - θZ) * ((-1 : ZTheta45) - θZ) * ((1 : ZTheta45) -
          θZ) * ((2 : ZTheta45) - θZ),
          by rw [← h5_fac_Z]; ring⟩
      · exact ⟨((-2 : ZTheta45) - θZ) * ((-1 : ZTheta45) - θZ) * ((0 : ZTheta45) -
          θZ) * ((2 : ZTheta45) - θZ),
          by rw [← h5_fac_Z]; ring⟩
      · exact ⟨((-2 : ZTheta45) - θZ) * ((-1 : ZTheta45) - θZ) * ((0 : ZTheta45) -
          θZ) * ((1 : ZTheta45) - θZ),
          by rw [← h5_fac_Z]; ring⟩
    have hker : ∀ x : ZTheta45, φ x = 0 → ((j0 : ZTheta45) - θZ) ∣ x := by
      intro x hx
      obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective (e x)
      have hgeval : ((g.eval j0 : ℤ) : ZMod 5) = 0 := by
        have h1 : AdjoinRoot.lift (Int.castRingHom (ZMod 5)) (j0 : ZMod 5) heval5
            (AdjoinRoot.mk (minpoly ℤ theta45) g) = 0 := by
          rw [hg]; exact hx
        rw [AdjoinRoot.lift_mk] at h1
        rw [← h1]
        have h2 : (Int.castRingHom (ZMod 5)) (g.eval j0) =
            Polynomial.eval₂ (Int.castRingHom (ZMod 5)) (j0 : ZMod 5) g := by
          rw [Polynomial.eval, Polynomial.hom_eval₂]; simp
        exact h2
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hgeval
      obtain ⟨t, ht⟩ := hgeval
      simp only [Nat.cast_ofNat] at ht
      have hdvd_g : Polynomial.X - Polynomial.C j0 ∣ g - Polynomial.C (5 * t) := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
            Polynomial.eval_C,
          ht, sub_self]
      obtain ⟨h, hh⟩ := hdvd_g
      have hg_eq : g = Polynomial.C t * Polynomial.C 5 + (Polynomial.C j0 - Polynomial.X) * (-h) :=
          by
        have := eq_add_of_sub_eq hh
        rw [this]; simp only [map_mul, map_ofNat]; ring
      have hex_eq : e x = (t : AdjoinRoot (minpoly ℤ theta45)) * 5 +
          ((j0 : AdjoinRoot (minpoly ℤ theta45)) - AdjoinRoot.root (minpoly ℤ theta45)) *
            AdjoinRoot.mk (minpoly ℤ theta45) (-h) := by
        rw [← hg, hg_eq, map_add, map_mul, map_mul, map_sub, AdjoinRoot.mk_C, AdjoinRoot.mk_C,
          AdjoinRoot.mk_C, AdjoinRoot.mk_X]
        simp [AdjoinRoot.of]
      have hx_eq : x = (t : ZTheta45) * 5 +
          ((j0 : ZTheta45) - θZ) * e.symm (AdjoinRoot.mk (minpoly ℤ theta45) (-h)) := by
        apply e.injective
        let eR : ZTheta45 →+* AdjoinRoot (minpoly ℤ theta45) := e.toRingHom
        change eR x = eR _
        rw [show eR x = e x from rfl, hex_eq, eR.map_add, eR.map_mul, eR.map_mul, eR.map_sub,
          map_intCast eR, map_intCast eR, map_ofNat eR,
          show eR θZ = AdjoinRoot.root (minpoly ℤ theta45) from he_theta,
          show eR (e.symm (AdjoinRoot.mk (minpoly ℤ theta45) (-h))) =
            AdjoinRoot.mk (minpoly ℤ theta45) (-h) from e.apply_symm_apply _]
      rw [hx_eq]
      exact dvd_add (dvd_mul_of_dvd_right hdvd5 _) (dvd_mul_right _ _)
    have hα_ne : (j0 : ZTheta45) - θZ ≠ 0 := by
      intro h0
      apply h_alpha_ne_K j0
      have hsub := congrArg (algebraMap ZTheta45 K45) h0
      simp only [map_sub, map_intCast, map_zero, θZ] at hsub
      exact hsub
    have hφ_α : φ ((j0 : ZTheta45) - θZ) = 0 := by
      rw [φ.map_sub, hφ_int, hφ_theta, sub_self]
    refine ⟨φ, hφ_int, hφ_theta, ?_⟩
    intro k
    induction k with
    | zero =>
      intro A z hA hEq
      have hφz2 : φ z ^ 2 = 0 := by
        have := congrArg φ hEq
        rw [φ.map_mul, φ.map_pow, φ.map_pow, hφ_α] at this
        simpa using this.symm
      have hφz : φ z = 0 := hz5_sq _ hφz2
      obtain ⟨z1, hz1⟩ := hker z hφz
      rw [hz1] at hEq
      have hEq' : ((j0 : ZTheta45) - θZ) * A = ((j0 : ZTheta45) - θZ) * (((j0 : ZTheta45) -
          θZ) * z1 ^ 2) := by
        linear_combination hEq
      have hA_eq : A = ((j0 : ZTheta45) - θZ) * z1 ^ 2 := mul_left_cancel₀ hα_ne hEq'
      apply hA
      rw [hA_eq, φ.map_mul, hφ_α, zero_mul]
    | succ k ih =>
      intro A z hA hEq
      have hφz2 : φ z ^ 2 = 0 := by
        have := congrArg φ hEq
        rw [φ.map_mul, φ.map_pow, φ.map_pow, hφ_α,
          zero_pow (by omega : 2 * (k + 1) + 1 ≠ 0), mul_zero] at this
        exact this.symm
      have hφz : φ z = 0 := hz5_sq _ hφz2
      obtain ⟨z1, hz1⟩ := hker z hφz
      rw [hz1] at hEq
      have hEq1 : ((j0 : ZTheta45) - θZ) * (A * ((j0 : ZTheta45) - θZ) ^ (2 * k + 2)) =
          ((j0 : ZTheta45) - θZ) * (((j0 : ZTheta45) - θZ) * z1 ^ 2) := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, pow_succ] at hEq
        linear_combination hEq
      have hEq2 : A * ((j0 : ZTheta45) - θZ) ^ (2 * k + 2) = ((j0 : ZTheta45) - θZ) * z1 ^ 2 :=
        mul_left_cancel₀ hα_ne hEq1
      have hEq3 : ((j0 : ZTheta45) - θZ) * (A * ((j0 : ZTheta45) - θZ) ^ (2 * k + 1)) =
          ((j0 : ZTheta45) - θZ) * z1 ^ 2 := by
        rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ] at hEq2
        linear_combination hEq2
      exact ih A z1 hA (mul_left_cancel₀ hα_ne hEq3)
  have heval_id : (Polynomial.aeval theta45 p) ^ 2 =
      ((μ : K45) * β) ^ 2 * (5 : K45) ^ D * ((r : K45) - theta45) *
      (((-2 : K45) - theta45) ^ a 0 * ((-1 : K45) - theta45) ^ a 1 *
       ((0 : K45) - theta45) ^ a 2 * ((1 : K45) - theta45) ^ a 3) := by
    have hF_theta : Polynomial.aeval theta45 (curvePoly45 ℚ) = 0 := by
      have hf_theta : Polynomial.aeval theta45 (polyF45 ℚ) = 0 := by
        simp only [polyF45, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, map_ofNat]
        exact htheta_root
      simp only [curvePoly45, map_mul, hf_theta, mul_zero]
    have h1 := congrArg (Polynomial.aeval theta45) hN_eq
    rw [hlam_eq] at h1
    simp only [P, map_sub, map_mul, map_pow, hF_theta, zero_mul, sub_zero,
      Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one] at h1
    have hC_cast : ∀ q0 : ℚ, (q0 • (1 : K45)) = (q0 : K45) := fun q0 => by
      rw [Rat.smul_def, mul_one]
    simp only [hC_cast] at h1
    have hD_pow : ((-5 : K45) ^ D) =
        (-5 : K45) * (-5 : K45) ^ a 0 * (-5 : K45) ^ a 1 * (-5 : K45) ^ a 2 * (-5 : K45) ^ a 3 := by
      dsimp only [D]; simp only [pow_add, pow_one]
    have h5_pow : ((5 : K45) ^ D) =
        (5 : K45) * (5 : K45) ^ a 0 * (5 : K45) ^ a 1 * (5 : K45) ^ a 2 * (5 : K45) ^ a 3 := by
      dsimp only [D]; simp only [pow_add, pow_one]
    have hsign_pow : ∀ (γ : K45) (n : ℕ),
        (-5 : K45) ^ n * (theta45 - γ) ^ n = (5 : K45) ^ n * (γ - theta45) ^ n := by
      intro γ n
      rw [← mul_pow, ← mul_pow]
      congr 1; ring
    have hx_cast : ((x 0 : ℚ) : K45) = (-2 : K45) ∧ ((x 1 : ℚ) : K45) = (-1 : K45) ∧
        ((x 2 : ℚ) : K45) = (0 : K45) ∧ ((x 3 : ℚ) : K45) = (1 : K45) := by
      simp [x]
    rw [hx_cast.1, hx_cast.2.1, hx_cast.2.2.1, hx_cast.2.2.2] at h1
    have hcast_m5 : ((-5 : ℚ) : K45) = (-5 : K45) := by push_cast; rfl
    rw [hcast_m5, hD_pow] at h1
    rw [h1, h5_pow]
    have hs0 := hsign_pow (-2 : K45) (a 0)
    have hs1 := hsign_pow (-1 : K45) (a 1)
    have hs2 := hsign_pow (0 : K45) (a 2)
    have hs3 := hsign_pow (1 : K45) (a 3)
    have hsu : (-5 : K45) * (theta45 - (u : K45)) = (5 : K45) * ((u : K45) - theta45) := by ring
    have hcast_u : (((u : ℚ) : K45)) = (u : K45) := by push_cast; rfl
    rw [hcast_u]
    calc
      (-5 : K45) * (-5) ^ a 0 * (-5) ^ a 1 * (-5) ^ a 2 * (-5) ^ a 3 * (μ : K45) ^ 2 *
          ((theta45 - (u : K45)) *
            ((theta45 - -2) ^ a 0 * (theta45 - -1) ^ a 1 *
             (theta45 - 0) ^ a 2 * (theta45 - 1) ^ a 3))
          = (μ : K45) ^ 2 * ((-5 : K45) * (theta45 - (u : K45))) *
            ((-5 : K45) ^ a 0 * (theta45 - -2) ^ a 0) *
            ((-5 : K45) ^ a 1 * (theta45 - -1) ^ a 1) *
            ((-5 : K45) ^ a 2 * (theta45 - 0) ^ a 2) *
            ((-5 : K45) ^ a 3 * (theta45 - 1) ^ a 3) := by ring
      _ = (μ : K45) ^ 2 * ((5 : K45) * ((u : K45) - theta45)) *
            ((5 : K45) ^ a 0 * ((-2 : K45) - theta45) ^ a 0) *
            ((5 : K45) ^ a 1 * ((-1 : K45) - theta45) ^ a 1) *
            ((5 : K45) ^ a 2 * ((0 : K45) - theta45) ^ a 2) *
            ((5 : K45) ^ a 3 * ((1 : K45) - theta45) ^ a 3) := by
          rw [hsu, hs0, hs1, hs2, hs3]
      _ = ((μ : K45) * β) ^ 2 *
            (5 * 5 ^ a 0 * 5 ^ a 1 * 5 ^ a 2 * 5 ^ a 3) * ((r : K45) - theta45) *
            (((-2 : K45) - theta45) ^ a 0 * ((-1 : K45) - theta45) ^ a 1 *
             ((0 : K45) - theta45) ^ a 2 * ((1 : K45) - theta45) ^ a 3) := by
          rw [heq]; ring
  have hμβ_ne : (μ : K45) * β ≠ 0 := by
    apply mul_ne_zero
    · exact_mod_cast hμ_ne
    · intro hβ0
      apply h_alpha_ne_K u
      rw [heq, hβ0, zero_pow (by norm_num), mul_zero]
  set w : K45 := Polynomial.aeval theta45 p / ((μ : K45) * β)
  have hw_sq : w ^ 2 = (5 : K45) ^ D * ((r : K45) - theta45) *
      (((-2 : K45) - theta45) ^ a 0 * ((-1 : K45) - theta45) ^ a 1 *
       ((0 : K45) - theta45) ^ a 2 * ((1 : K45) - theta45) ^ a 3) := by
    simp only [w, div_pow, heval_id]
    rw [mul_assoc (((μ : K45) * β) ^ 2), mul_assoc (((μ : K45) * β) ^ 2),
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hμβ_ne), ← mul_assoc]
  obtain ⟨h, hh⟩ := AdjoinRoot.mk_surjective w
  let d : ℕ := ∏ k ∈ h.support, (h.coeff k).den
  have hd_pos : 0 < d := Finset.prod_pos (fun k _ => Rat.den_pos (h.coeff k))
  have hd_ne : d ≠ 0 := Nat.pos_iff_ne_zero.mp hd_pos
  have hdw_mem : (d : K45) * w ∈ ZTheta45 := by
    have hw_aeval : w = Polynomial.aeval theta45 h := by
      rw [← hh, ← AdjoinRoot.aeval_eq]; rfl
    rw [hw_aeval, Polynomial.as_sum_support_C_mul_X_pow h, map_sum, Finset.mul_sum]
    apply Subalgebra.sum_mem
    intro k hk
    have hdvd : (h.coeff k).den ∣ d := Finset.dvd_prod_of_mem (fun j => (h.coeff j).den) hk
    obtain ⟨t, ht⟩ := hdvd
    have hcoeff_eq : (d : K45) * Polynomial.aeval theta45 (Polynomial.C (h.coeff k) *
        Polynomial.X ^ k) =
        (((t : ℤ) * (h.coeff k).num : ℤ) : K45) * theta45 ^ k := by
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, Rat.smul_def, mul_one]
      have hq : ((d : ℚ) * h.coeff k) = (((t : ℤ) * (h.coeff k).num : ℤ) : ℚ) := by
        rw [ht, Nat.cast_mul, mul_comm ((h.coeff k).den : ℚ), mul_assoc,
          mul_comm ((h.coeff k).den : ℚ), Rat.mul_den_eq_num]
        push_cast; ring
      have hqK : (d : K45) * (h.coeff k : K45) = (((t : ℤ) * (h.coeff k).num : ℤ) : K45) := by
        have := congrArg (Rat.cast : ℚ → K45) hq
        simpa using this
      rw [← mul_assoc, hqK]
    rw [hcoeff_eq]
    apply Subalgebra.mul_mem
    · exact Subalgebra.intCast_mem ZTheta45 ((t : ℤ) * (h.coeff k).num)
    · exact Subalgebra.pow_mem ZTheta45 (Algebra.subset_adjoin (Set.mem_singleton theta45)) k
  let z : ZTheta45 := ⟨(d : K45) * w, hdw_mem⟩
  let s : ℕ := d.factorization 5
  let d0 : ℕ := d / 5 ^ s
  have h5_prime : Nat.Prime 5 := by decide
  have hd_fac : 5 ^ s * d0 = d := Nat.ordProj_mul_ordCompl_eq_self d 5
  have hd0_not_dvd : ¬ (5 ∣ d0) := Nat.not_dvd_ordCompl h5_prime hd_ne
  let c0 : ℕ := (if r = -2 then 1 else 0) + a 0
  let c1 : ℕ := (if r = -1 then 1 else 0) + a 1
  let c2 : ℕ := (if r = 0 then 1 else 0) + a 2
  let c3 : ℕ := (if r = 1 then 1 else 0) + a 3
  let c4 : ℕ := if r = 2 then 1 else 0
  have hz_eq : z ^ 2 = (d0 : ZTheta45) ^ 2 *
      (((-2 : ZTheta45) - θZ) ^ (2 * s + D + c0) *
       ((-1 : ZTheta45) - θZ) ^ (2 * s + D + c1) *
       ((0 : ZTheta45) - θZ) ^ (2 * s + D + c2) *
       ((1 : ZTheta45) - θZ) ^ (2 * s + D + c3) *
       ((2 : ZTheta45) - θZ) ^ (2 * s + D + c4)) := by
    apply Subtype.ext
    have h5_fac_K : (5 : K45) =
        ((-2 : K45) - theta45) * ((-1 : K45) - theta45) * ((0 : K45) - theta45) *
        ((1 : K45) - theta45) * ((2 : K45) - theta45) := by
      linear_combination htheta_root
    have hd_K : (d : K45) = (5 : K45) ^ s * (d0 : K45) := by
      have := congrArg (Nat.cast : ℕ → K45) hd_fac
      simpa using this.symm
    have hr_fac :
        ((r : K45) - theta45) *
          (((-2 : K45) - theta45) ^ a 0 * ((-1 : K45) - theta45) ^ a 1 *
           ((0 : K45) - theta45) ^ a 2 * ((1 : K45) - theta45) ^ a 3) =
        ((-2 : K45) - theta45) ^ c0 * ((-1 : K45) - theta45) ^ c1 *
        ((0 : K45) - theta45) ^ c2 * ((1 : K45) - theta45) ^ c3 *
        ((2 : K45) - theta45) ^ c4 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        (simp only [c0, c1, c2, c3, c4, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one];
         norm_num; (try rw [pow_add]); ring)
    change ((d : K45) * w) ^ 2 = (d0 : K45) ^ 2 *
      (((-2 : K45) - theta45) ^ (2 * s + D + c0) *
       ((-1 : K45) - theta45) ^ (2 * s + D + c1) *
       ((0 : K45) - theta45) ^ (2 * s + D + c2) *
       ((1 : K45) - theta45) ^ (2 * s + D + c3) *
       ((2 : K45) - theta45) ^ (2 * s + D + c4))
    calc
      ((d : K45) * w) ^ 2 = (d0 : K45) ^ 2 * (5 : K45) ^ (2 * s + D) *
          (((r : K45) - theta45) *
            (((-2 : K45) - theta45) ^ a 0 * ((-1 : K45) - theta45) ^ a 1 *
             ((0 : K45) - theta45) ^ a 2 * ((1 : K45) - theta45) ^ a 3)) := by
        rw [mul_pow, hw_sq, hd_K, mul_pow, ← pow_mul, show s * 2 = 2 * s by omega, pow_add]; ring
      _ = (d0 : K45) ^ 2 * (5 : K45) ^ (2 * s + D) *
          (((-2 : K45) - theta45) ^ c0 * ((-1 : K45) - theta45) ^ c1 *
           ((0 : K45) - theta45) ^ c2 * ((1 : K45) - theta45) ^ c3 *
           ((2 : K45) - theta45) ^ c4) := by rw [hr_fac]
      _ = _ := by rw [h5_fac_K]; simp only [mul_pow, pow_add]; ring
  have hd0_mod5 : (d0 : ZMod 5) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hd0_not_dvd
  have hparity_one : ∀ (j0 : ℤ) (hj0 : j0 ∈ ({-2, -1, 0, 1, 2} : Finset ℤ))
      (exp : ℕ) (A : ZTheta45),
      z ^ 2 = A * ((j0 : ZTheta45) - θZ) ^ exp →
      (∀ φ : ZTheta45 →+* ZMod 5, (∀ n : ℤ, φ (n : ZTheta45) = (n : ZMod 5)) →
        φ θZ = (j0 : ZMod 5) → φ A ≠ 0) →
      exp % 2 = 0 := by
    intro j0 hj0 exp A hEq hφA
    obtain ⟨φ, hφ_int, hφ_theta, hdesc⟩ := hmod5_descent j0 hj0
    by_contra hodd
    have hmod1 : exp % 2 = 1 := by omega
    have hexp : exp = 2 * (exp / 2) + 1 := by omega
    rw [hexp] at hEq
    exact hdesc (exp / 2) A z (hφA φ hφ_int hφ_theta) hEq.symm
  have hφ_sub_int : ∀ (φ : ZTheta45 →+* ZMod 5) (j1 j2 : ℤ),
      φ θZ = (j2 : ZMod 5) → φ ((j1 : ZTheta45) - θZ) = (j1 : ZMod 5) - (j2 : ZMod 5) := by
    intro φ j1 j2 hφt
    rw [φ.map_sub, map_intCast φ, hφt]
  have hφ_prod_ne : ∀ (φ : ZTheta45 →+* ZMod 5) (j0 a1 a2 a3 a4 : ℤ) (e1 e2 e3 e4 : ℕ),
      φ θZ = (j0 : ZMod 5) →
      (a1 : ZMod 5) - (j0 : ZMod 5) ≠ 0 →
      (a2 : ZMod 5) - (j0 : ZMod 5) ≠ 0 →
      (a3 : ZMod 5) - (j0 : ZMod 5) ≠ 0 →
      (a4 : ZMod 5) - (j0 : ZMod 5) ≠ 0 →
      φ ((d0 : ZTheta45) ^ 2 *
        (((a1 : ZTheta45) - θZ) ^ e1 *
         ((a2 : ZTheta45) - θZ) ^ e2 *
         ((a3 : ZTheta45) - θZ) ^ e3 *
         ((a4 : ZTheta45) - θZ) ^ e4)) ≠ 0 := by
    intro φ j0 a1 a2 a3 a4 e1 e2 e3 e4 hφt h1 h2 h3 h4
    rw [φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul,
      φ.map_pow, φ.map_pow, φ.map_pow, φ.map_pow, φ.map_pow,
      map_natCast φ, hφ_sub_int φ a1 j0 hφt, hφ_sub_int φ a2 j0 hφt,
      hφ_sub_int φ a3 j0 hφt, hφ_sub_int φ a4 j0 hφt]
    exact hz5_mul _ _ (hz5_pow 2 _ hd0_mod5)
      (hz5_mul _ _ (hz5_mul _ _ (hz5_mul _ _ (hz5_pow e1 _ h1) (hz5_pow e2 _ h2))
        (hz5_pow e3 _ h3)) (hz5_pow e4 _ h4))
  have he0 : (2 * s + D + c0) % 2 = 0 :=
    hparity_one (-2) (by decide) (2 * s + D + c0) _
      (by rw [hz_eq]; simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]; ring)
      (fun φ _ hφt => hφ_prod_ne φ (-2) (-1) 0 1 2
        (2 * s + D + c1) (2 * s + D + c2) (2 * s + D + c3) (2 * s + D + c4) hφt
        (by decide) (by decide) (by decide) (by decide))
  have he1 : (2 * s + D + c1) % 2 = 0 :=
    hparity_one (-1) (by decide) (2 * s + D + c1) _
      (by rw [hz_eq]; simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]; ring)
      (fun φ _ hφt => hφ_prod_ne φ (-1) (-2) 0 1 2
        (2 * s + D + c0) (2 * s + D + c2) (2 * s + D + c3) (2 * s + D + c4) hφt
        (by decide) (by decide) (by decide) (by decide))
  have he2 : (2 * s + D + c2) % 2 = 0 :=
    hparity_one 0 (by decide) (2 * s + D + c2) _
      (by rw [hz_eq]; simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]; ring)
      (fun φ _ hφt => hφ_prod_ne φ 0 (-2) (-1) 1 2
        (2 * s + D + c0) (2 * s + D + c1) (2 * s + D + c3) (2 * s + D + c4) hφt
        (by decide) (by decide) (by decide) (by decide))
  have he3 : (2 * s + D + c3) % 2 = 0 :=
    hparity_one 1 (by decide) (2 * s + D + c3) _
      (by rw [hz_eq]; simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]; ring)
      (fun φ _ hφt => hφ_prod_ne φ 1 (-2) (-1) 0 2
        (2 * s + D + c0) (2 * s + D + c1) (2 * s + D + c2) (2 * s + D + c4) hφt
        (by decide) (by decide) (by decide) (by decide))
  have he4 : (2 * s + D + c4) % 2 = 0 :=
    hparity_one 2 (by decide) (2 * s + D + c4) _
      (by rw [hz_eq]; simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]; ring)
      (fun φ _ hφt => hφ_prod_ne φ 2 (-2) (-1) 0 1
        (2 * s + D + c0) (2 * s + D + c1) (2 * s + D + c2) (2 * s + D + c3) hφt
        (by decide) (by decide) (by decide) (by decide))
  have hmod2_abs : ∀ i : Fin 4, (m i : ZMod 2) = ((a i : ℕ) : ZMod 2) := by
    intro i
    rcases Int.natAbs_eq (m i) with hpos | hneg
    · rw [hpos]; simp [a]
    · rw [hneg]; simp only [Int.cast_neg, Int.cast_natCast, CharTwo.neg_eq, a]
  have hnat_zmod0 : ∀ n : ℕ, n % 2 = 0 → (n : ZMod 2) = 0 := fun n hn =>
    (ZMod.natCast_eq_zero_iff n 2).mpr (Nat.dvd_of_mod_eq_zero hn)
  have hnat_zmod1 : ∀ n : ℕ, n % 2 = 1 → (n : ZMod 2) = 1 := fun n hn => by
    have h : n = 2 * (n / 2) + 1 := by omega
    rw [h]; push_cast
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_mul, zero_add]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · have hvec : (fun i => (m i : ZMod 2)) = ![1, 0, 0, 0] := by
      simp only [c0, c1, c2, c3, c4] at he0 he1 he2 he3 he4
      norm_num at he0 he1 he2 he3 he4
      ext i; fin_cases i <;> rw [hmod2_abs]
      · exact hnat_zmod1 (a 0) (by omega)
      · exact hnat_zmod0 (a 1) (by omega)
      · exact hnat_zmod0 (a 2) (by omega)
      · exact hnat_zmod0 (a 3) (by omega)
    rw [hvec]; simp [allowedCosets45]
  · have hvec : (fun i => (m i : ZMod 2)) = ![0, 1, 0, 0] := by
      simp only [c0, c1, c2, c3, c4] at he0 he1 he2 he3 he4
      norm_num at he0 he1 he2 he3 he4
      ext i; fin_cases i <;> rw [hmod2_abs]
      · exact hnat_zmod0 (a 0) (by omega)
      · exact hnat_zmod1 (a 1) (by omega)
      · exact hnat_zmod0 (a 2) (by omega)
      · exact hnat_zmod0 (a 3) (by omega)
    rw [hvec]; simp [allowedCosets45]
  · have hvec : (fun i => (m i : ZMod 2)) = ![0, 0, 1, 0] := by
      simp only [c0, c1, c2, c3, c4] at he0 he1 he2 he3 he4
      norm_num at he0 he1 he2 he3 he4
      ext i; fin_cases i <;> rw [hmod2_abs]
      · exact hnat_zmod0 (a 0) (by omega)
      · exact hnat_zmod0 (a 1) (by omega)
      · exact hnat_zmod1 (a 2) (by omega)
      · exact hnat_zmod0 (a 3) (by omega)
    rw [hvec]; simp [allowedCosets45]
  · have hvec : (fun i => (m i : ZMod 2)) = ![0, 0, 0, 1] := by
      simp only [c0, c1, c2, c3, c4] at he0 he1 he2 he3 he4
      norm_num at he0 he1 he2 he3 he4
      ext i; fin_cases i <;> rw [hmod2_abs]
      · exact hnat_zmod0 (a 0) (by omega)
      · exact hnat_zmod0 (a 1) (by omega)
      · exact hnat_zmod0 (a 2) (by omega)
      · exact hnat_zmod1 (a 3) (by omega)
    rw [hvec]; simp [allowedCosets45]
  · have hvec : (fun i => (m i : ZMod 2)) = ![1, 1, 1, 1] := by
      simp only [c0, c1, c2, c3, c4] at he0 he1 he2 he3 he4
      norm_num at he0 he1 he2 he3 he4
      ext i; fin_cases i <;> rw [hmod2_abs]
      · exact hnat_zmod1 (a 0) (by omega)
      · exact hnat_zmod1 (a 1) (by omega)
      · exact hnat_zmod1 (a 2) (by omega)
      · exact hnat_zmod1 (a 3) (by omega)
    rw [hvec]; simp [allowedCosets45]

end SingmastersConjecture

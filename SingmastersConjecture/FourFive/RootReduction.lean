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
public import SingmastersConjecture.FourFive.Matveev
public import SingmastersConjecture.FourFive.Quintic
public import SingmastersConjecture.FourFive.SquareFactorization
public import SingmastersConjecture.FourFive.Baker

/-!
# Root reduction of the `(4, 5)` collision theorem

Proves `no_four_five_collision_of_pillars`: the only solutions of `C(n, 4) = C(k, 5)` with
`n ≥ 4`, `k ≥ 5` are `(4, 5)` and `(9, 9)`, assuming

* Matveev's theorem (`MatveevRealLinearFormBound`, never an axiom),
* the Mordell–Weil basis statement (`jacobian_mw_basis`),
* the coordinate bound and parity statement (`integral_point_coord_bound_and_parity`), and
* the Mordell–Weil sieve statement (`refined_mw_sieve_exclusion`).

The last three are stated here as hypotheses, verbatim from the pillar theorems, so that this
glue can be checked independently of them; `FourFive/Main.lean` discharges them.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
/-- Root glue of the `(4, 5)` collision proof, conditional on Matveev's theorem and on the
statements of pillars 4, 5 and 6. -/
theorem no_four_five_collision_of_pillars
    (h_matveev : MatveevRealLinearFormBound)
    (h_mw : ∀ D : J45 ℚ, ∃! m : Fin 4 → ℤ, D = j45LinComb m)
    (h_coord : ∀ (u Z : ℤ) (_hu : 3 ≤ u)
      (_hcurve : 5 * Z ^ 2 = u ^ 5 - 5 * u ^ 3 + 4 * u + 5)
      (_hlog : Real.log (u : ℝ) ≤ (10 : ℝ) ^ 120)
      (r : ℤ) (_hr : r ∈ ({-2, -1, 0, 1, 2} : Finset ℤ))
      (β : K45) (_hβ : β ∈ ZTheta45)
      (_heq : (u : K45) - theta45 = ((r : K45) - theta45) * β ^ 2)
      (hy : (5 * (Z : ℚ)) ^ 2 = (curvePoly45 ℚ).eval (u : ℚ))
      (hsmooth : 2 * (5 * (Z : ℚ)) ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval (u : ℚ) ≠ 0)
      (m : Fin 4 → ℤ)
      (_hlin : j45Point (u : ℚ) (5 * (Z : ℚ)) hy hsmooth = j45LinComb m),
      (fun i => (m i : ZMod 2)) ∈ allowedCosets45 ∧
      (m 0) ^ 2 + (m 1) ^ 2 + (m 2) ^ 2 + (m 3) ^ 2 ≤ (10 : ℤ) ^ 122)
    (h_sieve : ∃ L : AddSubgroup (Fin 4 → ℤ),
      (∀ w ∈ L, w ≠ 0 →
        ((10 : ℤ) ^ 61 + 3) ^ 2 < (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 + (w 3) ^ 2) ∧
      (∀ (u Z W : ℤ), 3 ≤ u → 5 ≤ Z →
        5 * Z ^ 2 = u ^ 5 - 5 * u ^ 3 + 4 * u + 5 →
        W ^ 2 = 4 * Z + 5 →
        ∀ (hy : (5 * (Z : ℚ)) ^ 2 = (curvePoly45 ℚ).eval (u : ℚ))
          (hsmooth : 2 * (5 * (Z : ℚ)) ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval (u : ℚ) ≠ 0)
          (m : Fin 4 → ℤ),
          j45Point (u : ℚ) (5 * (Z : ℚ)) hy hsmooth = j45LinComb m →
          (fun i => (m i : ZMod 2)) ∈ allowedCosets45 →
          ∃ v ∈ knownVectors45, m - v ∈ L)) :
    ∀ n k : ℕ, 4 ≤ n → 5 ≤ k → n.choose 4 = k.choose 5 →
      (n = 4 ∧ k = 5) ∨ (n = 9 ∧ k = 9) :=
  by
  have hEvalF : ∀ x : ℚ, (curvePoly45 ℚ).eval x = 5 * (x ^ 5 - 5 * x ^ 3 + 4 * x + 5) := by
    intro x
    simp only [curvePoly45, polyF45, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
  have hneg_pt : ∀ (a b : ℚ)
      (hb : b ^ 2 = (curvePoly45 ℚ).eval a)
      (hs : 2 * b ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval a ≠ 0)
      (hb' : (-b) ^ 2 = (curvePoly45 ℚ).eval a)
      (hs' : 2 * (-b) ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval a ≠ 0),
      -j45Point a b hb hs = j45Point a (-b) hb' hs' := by
    intro a b hb hs hb' hs'
    symm
    rw [eq_neg_iff_add_eq_zero]
    change Additive.ofMul (ClassGroup.mk _ (j45PointUnit a (-b) hb' hs') *
      ClassGroup.mk _ (j45PointUnit a b hb hs)) = 0
    rw [← map_mul]
    have h1 : ClassGroup.mk _ (j45PointUnit a (-b) hb' hs' * j45PointUnit a b hb hs) = 1 := by
      let S := nonZeroDivisors (CoordRing45 ℚ)
      have hcoe : ((j45PointUnit a (-b) hb' hs' * j45PointUnit a b hb hs :
          (FractionalIdeal S (FractionRing (CoordRing45 ℚ)))ˣ) :
            FractionalIdeal S (FractionRing (CoordRing45 ℚ))) =
          ((j45PointIdeal a (-b) * j45PointIdeal a b : Ideal (CoordRing45 ℚ)) :
            FractionalIdeal S (FractionRing (CoordRing45 ℚ))) := by
        rw [Units.val_mul, FractionalIdeal.coeIdeal_mul]
        rfl
      rw [ClassGroup.mk_eq_one_of_coe_ideal hcoe]
      have hmul_inv := (j45PointUnit a b hb hs).val_inv
      have hxne : (⟨Polynomial.X - Polynomial.C a, 0⟩ : CoordRing45 ℚ) ≠ 0 := by
        intro h0
        have := congrArg (fun z : CoordRing45 ℚ => z.re.natDegree) h0
        simp at this
      have hxmap : algebraMap (CoordRing45 ℚ) (FractionRing (CoordRing45 ℚ))
          ⟨Polynomial.X - Polynomial.C a, 0⟩ ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hxne
      have hxeq : (j45PointUnit a b hb hs).val * (j45PointUnit a (-b) hb' hs').val =
          FractionalIdeal.spanSingleton S
            (algebraMap (CoordRing45 ℚ) (FractionRing (CoordRing45 ℚ))
              ⟨Polynomial.X - Polynomial.C a, 0⟩) := by
        have hstep : FractionalIdeal.spanSingleton S
            (algebraMap (CoordRing45 ℚ) (FractionRing (CoordRing45 ℚ))
              ⟨Polynomial.X - Polynomial.C a, 0⟩) *
            ((j45PointUnit a b hb hs).val * (j45PointUnit a b hb hs).inv) =
            (j45PointUnit a b hb hs).val * (j45PointUnit a (-b) hb' hs').val := by
          change FractionalIdeal.spanSingleton S _ *
            ((j45PointUnit a b hb hs).val *
              (FractionalIdeal.spanSingleton S _ * (j45PointUnit a (-b) hb' hs').val)) = _
          rw [mul_left_comm (j45PointUnit a b hb hs).val, ← mul_assoc,
            FractionalIdeal.spanSingleton_mul_spanSingleton, mul_inv_cancel₀ hxmap,
            FractionalIdeal.spanSingleton_one, one_mul]
        rw [← hstep, hmul_inv, mul_one]
      have hid : j45PointIdeal a (-b) * j45PointIdeal a b =
          Ideal.span {⟨Polynomial.X - Polynomial.C a, 0⟩} := by
        apply FractionalIdeal.coeIdeal_injective (K := FractionRing (CoordRing45 ℚ))
        dsimp only
        rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton, mul_comm]
        exact hxeq
      exact ⟨⟨Polynomial.X - Polynomial.C a, 0⟩, hxne, hid⟩
    exact congrArg Additive.ofMul h1
  have hinj_pt : ∀ (a₁ b₁ a₂ b₂ : ℚ)
      (hb₁ : b₁ ^ 2 = (curvePoly45 ℚ).eval a₁)
      (hs₁ : 2 * b₁ ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval a₁ ≠ 0)
      (hb₂ : b₂ ^ 2 = (curvePoly45 ℚ).eval a₂)
      (hs₂ : 2 * b₂ ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval a₂ ≠ 0),
      j45Point a₁ b₁ hb₁ hs₁ = j45Point a₂ b₂ hb₂ hs₂ → a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ b₁ a₂ b₂ hb₁ hs₁ hb₂ hs₂ heq_pt
    have hb₂' : (-b₂) ^ 2 = (curvePoly45 ℚ).eval a₂ := by rw [neg_sq]; exact hb₂
    have hs₂' : 2 * (-b₂) ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval a₂ ≠ 0 := by
      rcases hs₂ with h | h
      · exact Or.inl (fun h0 => h (by linarith only [h0]))
      · exact Or.inr h
    have hzero : j45Point a₁ b₁ hb₁ hs₁ + j45Point a₂ (-b₂) hb₂' hs₂' = 0 := by
      rw [← hneg_pt a₂ b₂ hb₂ hs₂ hb₂' hs₂', heq_pt, add_neg_cancel]
    have hmk1 : ClassGroup.mk _ (j45PointUnit a₁ b₁ hb₁ hs₁ * j45PointUnit a₂ (-b₂) hb₂' hs₂') =
        1 := by
      have h0 : Additive.ofMul (ClassGroup.mk _ (j45PointUnit a₁ b₁ hb₁ hs₁) *
          ClassGroup.mk _ (j45PointUnit a₂ (-b₂) hb₂' hs₂')) = Additive.ofMul 1 := hzero
      rw [← map_mul] at h0
      exact Additive.ofMul.injective h0
    let S := nonZeroDivisors (CoordRing45 ℚ)
    have hcoe : ((j45PointUnit a₁ b₁ hb₁ hs₁ * j45PointUnit a₂ (-b₂) hb₂' hs₂' :
        (FractionalIdeal S (FractionRing (CoordRing45 ℚ)))ˣ) :
          FractionalIdeal S (FractionRing (CoordRing45 ℚ))) =
        ((j45PointIdeal a₁ b₁ * j45PointIdeal a₂ (-b₂) : Ideal (CoordRing45 ℚ)) :
          FractionalIdeal S (FractionRing (CoordRing45 ℚ))) := by
      rw [Units.val_mul, FractionalIdeal.coeIdeal_mul]
      rfl
    rcases (ClassGroup.mk_eq_one_of_coe_ideal hcoe).mp hmk1 with ⟨c, hc_ne, hJ_eq⟩
    set J := j45PointIdeal a₁ b₁ * j45PointIdeal a₂ (-b₂)
    have hxx_mem : (⟨(Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₂), 0⟩ :
        CoordRing45 ℚ) ∈ J := by
      have h1 : (⟨Polynomial.X - Polynomial.C a₁, 0⟩ : CoordRing45 ℚ) ∈ j45PointIdeal a₁ b₁ :=
        Ideal.subset_span (Set.mem_insert _ _)
      have h2 : (⟨Polynomial.X - Polynomial.C a₂, 0⟩ : CoordRing45 ℚ) ∈ j45PointIdeal a₂ (-b₂) :=
        Ideal.subset_span (Set.mem_insert _ _)
      have := Ideal.mul_mem_mul h1 h2
      convert this using 1
      apply QuadraticAlgebra.ext <;> simp
    rw [hJ_eq, Ideal.mem_span_singleton] at hxx_mem
    rcases hxx_mem with ⟨d, hd⟩
    have hnorm_eq : ((Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₂)) ^ 2 =
        QuadraticAlgebra.norm c * QuadraticAlgebra.norm d := by
      have := congrArg QuadraticAlgebra.norm hd
      rw [map_mul, QuadraticAlgebra.norm_def] at this
      simpa [sq] using this
    have hprod_ne : ((Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₂)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero (Polynomial.X_sub_C_ne_zero a₁) (Polynomial.X_sub_C_ne_zero a₂))
    have hnc_ne : QuadraticAlgebra.norm c ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hnorm_eq; exact hprod_ne hnorm_eq
    have hnd_ne : QuadraticAlgebra.norm d ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hnorm_eq; exact hprod_ne hnorm_eq
    have hdeg_norm : (QuadraticAlgebra.norm c).natDegree ≤ 4 := by
      have hd1 := congrArg Polynomial.natDegree hnorm_eq
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a₁)
        (Polynomial.X_sub_C_ne_zero a₂), Polynomial.natDegree_X_sub_C,
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_mul hnc_ne hnd_ne] at hd1
      omega
    have hdegF : (curvePoly45 ℚ).natDegree = 5 := by
      have hX5 : ((5 : Polynomial ℚ) * Polynomial.X ^ 5).natDegree = 5 := by
        rw [show (5 : Polynomial ℚ) = Polynomial.C (5 : ℚ) from rfl,
          Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X_pow]
      have hlow : (-(25 : Polynomial ℚ) * Polynomial.X ^ 3 + 20 * Polynomial.X + 25).natDegree <
          5 := by
        compute_degree!
      have heq : curvePoly45 ℚ =
          (5 : Polynomial ℚ) * Polynomial.X ^ 5 +
          (-(25 : Polynomial ℚ) * Polynomial.X ^ 3 + 20 * Polynomial.X + 25) := by
        simp only [curvePoly45, polyF45]; ring
      rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)]
      exact hX5
    have hFne : curvePoly45 ℚ ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hdegF; omega
    have hcim : c.im = 0 := by
      by_contra hq0
      have hnorm_c : QuadraticAlgebra.norm c = c.re ^ 2 - curvePoly45 ℚ * c.im ^ 2 := by
        rw [QuadraticAlgebra.norm_def]; simp [sq, mul_assoc]
      have hFq_deg : (curvePoly45 ℚ * c.im ^ 2).natDegree = 5 + 2 * c.im.natDegree := by
        rw [Polynomial.natDegree_mul hFne (pow_ne_zero 2 hq0), Polynomial.natDegree_pow, hdegF]
      have hdeg_ge : 5 ≤ (QuadraticAlgebra.norm c).natDegree := by
        rw [hnorm_c]
        by_cases hp0 : c.re = 0
        · rw [hp0, zero_pow (by norm_num), zero_sub, Polynomial.natDegree_neg, hFq_deg]; omega
        · have hp_deg : (c.re ^ 2).natDegree = 2 * c.re.natDegree := Polynomial.natDegree_pow _ 2
          rcases lt_or_gt_of_ne (show (c.re ^ 2).natDegree ≠ (curvePoly45 ℚ * c.im ^ 2).natDegree by
              omega)
            with hlt | hgt
          · rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt hlt, hFq_deg]; omega
          · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hgt]; omega
      omega
    set p : Polynomial ℚ := c.re
    have hc_eq : c = ⟨p, 0⟩ := QuadraticAlgebra.ext rfl hcim
    have hp_ne : p ≠ 0 := by
      intro h0; apply hc_ne; rw [hc_eq, h0]; rfl
    have hp_deg_le : p.natDegree ≤ 2 := by
      have hnc : QuadraticAlgebra.norm c = p ^ 2 := by
        rw [hc_eq, QuadraticAlgebra.norm_def]; simp [sq]
      rw [hnc, Polynomial.natDegree_pow] at hdeg_norm
      omega
    have hev_vanish : ∀ (a b : ℚ), b ^ 2 = (curvePoly45 ℚ).eval a →
        ∀ z ∈ j45PointIdeal a b, z.re.eval a + z.im.eval a * b = 0 := by
      intro a b hb z hz
      let ev : CoordRing45 ℚ →+* ℚ :=
        { toFun := fun w => w.re.eval a + w.im.eval a * b
          map_one' := by
            change (1 : Polynomial ℚ).eval a + (0 : Polynomial ℚ).eval a * b = 1
            simp
          map_mul' := fun w₁ w₂ => by
            simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Polynomial.eval_add,
              Polynomial.eval_mul, zero_mul, add_zero]
            linear_combination -(w₁.im.eval a * w₂.im.eval a) * hb
          map_zero' := by
            change (0 : Polynomial ℚ).eval a + (0 : Polynomial ℚ).eval a * b = 0
            simp
          map_add' := fun w₁ w₂ => by
            simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, Polynomial.eval_add]
            ring }
      have hle : j45PointIdeal a b ≤ RingHom.ker ev := by
        rw [j45PointIdeal, Ideal.span_le]
        rintro w (rfl | rfl) <;> simp [ev]
      exact hle hz
    have hc_in_J : c ∈ J := by rw [hJ_eq]; exact Ideal.subset_span (Set.mem_singleton c)
    have hp_a₁ : p.eval a₁ = 0 := by
      have := hev_vanish a₁ b₁ hb₁ c (Ideal.mul_le_left hc_in_J)
      simpa [hc_eq] using this
    have hp_a₂ : p.eval a₂ = 0 := by
      have := hev_vanish a₂ (-b₂) hb₂' c (Ideal.mul_le_right hc_in_J)
      simpa [hc_eq] using this
    have hp_deg_ge1 : 1 ≤ p.natDegree := by
      by_contra hlt
      have hdeg0 : p.natDegree = 0 := by omega
      have hpC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      rw [hpC, Polynomial.eval_C] at hp_a₁
      rw [hpC, hp_a₁, map_zero] at hp_ne
      exact hp_ne rfl
    have hp_deg_ne2 : p.natDegree ≠ 2 := by
      intro hdeg2
      have hmem : (⟨Polynomial.X - Polynomial.C a₁, 0⟩ : CoordRing45 ℚ) * ⟨Polynomial.C b₂,
          1⟩ ∈ J := by
        apply Ideal.mul_mem_mul
        · exact Ideal.subset_span (Set.mem_insert _ _)
        · exact Ideal.subset_span (by simp)
      rw [hJ_eq, Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨w, hw⟩
      have him := congrArg QuadraticAlgebra.im hw
      simp only [hc_eq, QuadraticAlgebra.im_mul, mul_one, zero_mul, add_zero] at him
      have hs_ne : w.im ≠ 0 := by
        intro h0; rw [h0, mul_zero] at him; exact Polynomial.X_sub_C_ne_zero a₁ him
      have hdeg_im := congrArg Polynomial.natDegree him
      rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_mul hp_ne hs_ne, hdeg2] at hdeg_im
      omega
    have hp_deg1 : p.natDegree = 1 := by omega
    have ha_eq : a₁ = a₂ := by
      have hdiv1 : Polynomial.X - Polynomial.C a₁ ∣ p := Polynomial.dvd_iff_isRoot.mpr hp_a₁
      rcases hdiv1 with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hp_ne hq
      have hq_deg : q.natDegree = 0 := by
        have := congrArg Polynomial.natDegree hq
        rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a₁) hq_ne,
          Polynomial.natDegree_X_sub_C, hp_deg1] at this
        omega
      have hqC := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
      have hqc_ne : q.coeff 0 ≠ 0 := by
        intro h0; rw [hqC, h0, map_zero] at hq_ne; exact hq_ne rfl
      rw [hq, hqC, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_C] at hp_a₂
      rcases mul_eq_zero.mp hp_a₂ with hsub | h0
      · linarith only [hsub]
      · exact absurd h0 hqc_ne
    have hb_eq : b₁ = b₂ := by
      have hmem : (⟨-Polynomial.C b₁, 1⟩ : CoordRing45 ℚ) * ⟨Polynomial.C b₂, 1⟩ ∈ J := by
        apply Ideal.mul_mem_mul
        · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        · exact Ideal.subset_span (by simp)
      rw [hJ_eq, Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨w, hw⟩
      have him := congrArg QuadraticAlgebra.im hw
      simp only [hc_eq, QuadraticAlgebra.im_mul, mul_one, one_mul, zero_mul, add_zero] at him
      have hev := congrArg (Polynomial.eval a₁) him
      simp only [Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_C,
        Polynomial.eval_mul, hp_a₁, zero_mul] at hev
      linarith only [hev]
    exact ⟨ha_eq, hb_eq⟩
  have hy_m2 : (5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval (-2) := by rw [hEvalF]; norm_num
  have hy_m1 : (5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval (-1) := by rw [hEvalF]; norm_num
  have hy_0 : (5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval 0 := by rw [hEvalF]; norm_num
  have hy_1 : (5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval 1 := by rw [hEvalF]; norm_num
  have hy_2 : (5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval 2 := by rw [hEvalF]; norm_num
  have hy_m2n : (-5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval (-2) := by rw [hEvalF]; norm_num
  have hy_m1n : (-5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval (-1) := by rw [hEvalF]; norm_num
  have hy_0n : (-5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval 0 := by rw [hEvalF]; norm_num
  have hy_1n : (-5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval 1 := by rw [hEvalF]; norm_num
  have hy_2n : (-5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval 2 := by rw [hEvalF]; norm_num
  have hy_3 : (25 : ℚ) ^ 2 = (curvePoly45 ℚ).eval 3 := by rw [hEvalF]; norm_num
  have hy_3n : (-25 : ℚ) ^ 2 = (curvePoly45 ℚ).eval 3 := by rw [hEvalF]; norm_num
  have hy_7 : (275 : ℚ) ^ 2 = (curvePoly45 ℚ).eval 7 := by rw [hEvalF]; norm_num
  have hy_7n : (-275 : ℚ) ^ 2 = (curvePoly45 ℚ).eval 7 := by rw [hEvalF]; norm_num
  have hs_5 : ∀ x : ℚ, 2 * (5 : ℚ) ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval x ≠ 0 :=
    fun _ => Or.inl (by norm_num)
  have hs_m5 : ∀ x : ℚ, 2 * (-5 : ℚ) ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval x ≠ 0 :=
    fun _ => Or.inl (by norm_num)
  have hs_25 : 2 * (25 : ℚ) ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval 3 ≠ 0 := Or.inl (by norm_num)
  have hs_m25 : 2 * (-25 : ℚ) ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval 3 ≠ 0 := Or.inl (by norm_num)
  have hs_275 : 2 * (275 : ℚ) ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval 7 ≠ 0 := Or.inl (by norm_num)
  have hs_m275 : 2 * (-275 : ℚ) ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval 7 ≠ 0 := Or.inl (by norm_num)
  have hj45_irrel : ∀ (a b : ℚ) (h1 h2 : b ^ 2 = (curvePoly45 ℚ).eval a)
      (s1 s2 : 2 * b ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval a ≠ 0),
      j45Point a b h1 s1 = j45Point a b h2 s2 := fun _ _ _ _ _ _ => rfl
  have hspan_coprime : ∀ (a₁ a₂ h s t : Polynomial ℚ) (c : ℚ), c ≠ 0 →
      s * a₁ + t * a₂ = Polynomial.C c →
      Ideal.span {(⟨a₁, 0⟩ : CoordRing45 ℚ), ⟨-h, 1⟩} *
      Ideal.span {(⟨a₂, 0⟩ : CoordRing45 ℚ), ⟨-h, 1⟩} =
      Ideal.span {(⟨a₁ * a₂, 0⟩ : CoordRing45 ℚ), ⟨-h, 1⟩} := by
    intro a₁ a₂ h s t c hc hst
    apply le_antisymm
    · rw [Ideal.span_mul_span, Ideal.span_le]
      rintro z ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rw [SetLike.mem_coe]
      dsimp only
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · have : (⟨a₁, 0⟩ : CoordRing45 ℚ) * ⟨a₂, 0⟩ = ⟨a₁ * a₂, 0⟩ := by
          apply QuadraticAlgebra.ext <;> simp
        rw [this]
        exact Ideal.subset_span (Set.mem_insert _ _)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton
          _)))
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton
          _)))
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton
          _)))
    · rw [Ideal.span_le]
      rintro z (rfl | rfl)
      · rw [SetLike.mem_coe]
        have := Ideal.mul_mem_mul
          (Ideal.subset_span (Set.mem_insert (⟨a₁, 0⟩ : CoordRing45 ℚ) {⟨-h, 1⟩}))
          (Ideal.subset_span (Set.mem_insert (⟨a₂, 0⟩ : CoordRing45 ℚ) {⟨-h, 1⟩}))
        convert this using 1
        apply QuadraticAlgebra.ext <;> simp
      · rw [SetLike.mem_coe]
        have h1 := Ideal.mul_mem_left _ (⟨s, 0⟩ : CoordRing45 ℚ) (Ideal.mul_mem_mul
          (Ideal.subset_span (Set.mem_insert (⟨a₁, 0⟩ : CoordRing45 ℚ) {⟨-h, 1⟩}))
          (Ideal.subset_span (Set.mem_insert_of_mem (⟨a₂,
            0⟩ : CoordRing45 ℚ) (Set.mem_singleton ⟨-h, 1⟩))))
        have h2 := Ideal.mul_mem_left _ (⟨t, 0⟩ : CoordRing45 ℚ) (Ideal.mul_mem_mul
          (Ideal.subset_span (Set.mem_insert_of_mem (⟨a₁,
            0⟩ : CoordRing45 ℚ) (Set.mem_singleton ⟨-h, 1⟩)))
          (Ideal.subset_span (Set.mem_insert (⟨a₂, 0⟩ : CoordRing45 ℚ) {⟨-h, 1⟩})))
        have hsum := Ideal.mul_mem_left _ (⟨Polynomial.C c⁻¹, 0⟩ : CoordRing45 ℚ)
          (Ideal.add_mem _ h1 h2)
        have hcc : Polynomial.C c⁻¹ * Polynomial.C c = (1 : Polynomial ℚ) := by
          rw [← map_mul, inv_mul_cancel₀ hc, map_one]
        convert hsum using 1
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, mul_zero, zero_mul,
            add_zero, neg_mul]
          calc -h = Polynomial.C c⁻¹ * Polynomial.C c * (-h) := by rw [hcc, one_mul]
            _ = Polynomial.C c⁻¹ * ((s * a₁ + t * a₂) * (-h)) := by rw [hst, mul_assoc]
            _ = Polynomial.C c⁻¹ * (s * (a₁ * -h) + t * -(h * a₂)) := by ring
        · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add, mul_zero, zero_mul,
            mul_one, one_mul, add_zero, zero_add]
          calc (1 : Polynomial ℚ) = Polynomial.C c⁻¹ * Polynomial.C c := hcc.symm
            _ = Polynomial.C c⁻¹ * (s * a₁ + t * a₂) := by rw [hst]
  have hspan_cong : ∀ (a h₁ h₂ q : Polynomial ℚ), h₁ - h₂ = a * q →
      Ideal.span {(⟨a, 0⟩ : CoordRing45 ℚ), ⟨-h₁, 1⟩} =
      Ideal.span {(⟨a, 0⟩ : CoordRing45 ℚ), ⟨-h₂, 1⟩} := by
    intro a h₁ h₂ q hq
    apply le_antisymm <;> rw [Ideal.span_le] <;> rintro z (rfl | rfl) <;> rw [SetLike.mem_coe]
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · have hsub := Ideal.sub_mem _
        (Ideal.subset_span (Set.mem_insert_of_mem (⟨a, 0⟩ : CoordRing45 ℚ) (Set.mem_singleton ⟨-h₂,
          1⟩)))
        (Ideal.mul_mem_right (⟨q, 0⟩ : CoordRing45 ℚ) _
          (Ideal.subset_span (Set.mem_insert (⟨a, 0⟩ : CoordRing45 ℚ) {⟨-h₂, 1⟩})))
      convert hsub using 1
      apply QuadraticAlgebra.ext <;> simp
      linear_combination -hq
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · have hadd := Ideal.add_mem _
        (Ideal.subset_span (Set.mem_insert_of_mem (⟨a, 0⟩ : CoordRing45 ℚ) (Set.mem_singleton ⟨-h₁,
          1⟩)))
        (Ideal.mul_mem_right (⟨q, 0⟩ : CoordRing45 ℚ) _
          (Ideal.subset_span (Set.mem_insert (⟨a, 0⟩ : CoordRing45 ℚ) {⟨-h₁, 1⟩})))
      convert hadd using 1
      apply QuadraticAlgebra.ext <;> simp
      linear_combination hq
  have hspan_principal : ∀ (a h : Polynomial ℚ) (c : ℚ), c ≠ 0 →
      curvePoly45 ℚ - h ^ 2 = Polynomial.C c * a →
      Ideal.span {(⟨a, 0⟩ : CoordRing45 ℚ), ⟨-h, 1⟩} = Ideal.span {(⟨-h, 1⟩ : CoordRing45 ℚ)} := by
    intro a h c hc hF
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro z (rfl | rfl)
      · rw [SetLike.mem_coe, Ideal.mem_span_singleton]
        refine ⟨⟨Polynomial.C c⁻¹ * h, Polynomial.C c⁻¹⟩, ?_⟩
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul, neg_mul, mul_one]
          have hc1 : Polynomial.C c⁻¹ * Polynomial.C c = (1 : Polynomial ℚ) := by
            rw [← map_mul, inv_mul_cancel₀ hc, map_one]
          calc
            a = Polynomial.C c⁻¹ * Polynomial.C c * a := by rw [hc1, one_mul]
            _ = Polynomial.C c⁻¹ * (curvePoly45 ℚ - h ^ 2) := by rw [mul_assoc, hF]
            _ = -(h * (Polynomial.C c⁻¹ * h)) + curvePoly45 ℚ * Polynomial.C c⁻¹ := by ring
        · simp only [QuadraticAlgebra.im_mul, one_mul, neg_mul]
          ring
      · exact Ideal.subset_span (Set.mem_singleton _)
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hc10 : Polynomial.C (10 : ℚ)⁻¹ * (10 : Polynomial ℚ) = 1 := by
    rw [show (10 : Polynomial ℚ) = Polynomial.C 10 from rfl, ← map_mul]; norm_num
  have hP3_sq : j45PointIdeal (0 : ℚ) 5 * j45PointIdeal (0 : ℚ) 5 =
      Ideal.span {(⟨Polynomial.X ^ 2, 0⟩ : CoordRing45 ℚ), ⟨-(2 * Polynomial.X + 5), 1⟩} := by
    let I3 : Ideal (CoordRing45 ℚ) :=
      Ideal.span {⟨Polynomial.X ^ 2, 0⟩, ⟨-(2 * Polynomial.X + 5), 1⟩}
    have hI3_1 : (⟨Polynomial.X ^ 2, 0⟩ : CoordRing45 ℚ) ∈ I3 :=
      Ideal.subset_span (Set.mem_insert _ _)
    have hI3_2 : (⟨-(2 * Polynomial.X + 5), 1⟩ : CoordRing45 ℚ) ∈ I3 :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    apply le_antisymm
    · rw [j45PointIdeal, Ideal.span_mul_span, Ideal.span_le]
      rintro z ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rw [SetLike.mem_coe]
      dsimp only
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · have : (⟨Polynomial.X - Polynomial.C 0, 0⟩ : CoordRing45 ℚ) * ⟨Polynomial.X -
          Polynomial.C 0, 0⟩ =
            ⟨Polynomial.X ^ 2, 0⟩ := by
          apply QuadraticAlgebra.ext
          · simp only [QuadraticAlgebra.re_mul, map_zero, sub_zero, mul_zero, add_zero, sq]
          · simp only [QuadraticAlgebra.im_mul, mul_zero, zero_mul, add_zero]
        rw [this]; exact hI3_1
      · have hmem := Ideal.add_mem I3
          (Ideal.mul_mem_left I3 (⟨Polynomial.X, 0⟩ : CoordRing45 ℚ) hI3_2)
          (Ideal.mul_mem_left I3 (⟨2, 0⟩ : CoordRing45 ℚ) hI3_1)
        convert hmem using 1
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, map_zero, map_ofNat,
            sub_zero, mul_zero, zero_mul, add_zero]; ring
        · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add, map_zero, sub_zero,
            mul_one, mul_zero, zero_mul, add_zero]
      · have hmem := Ideal.add_mem I3
          (Ideal.mul_mem_left I3 (⟨Polynomial.X, 0⟩ : CoordRing45 ℚ) hI3_2)
          (Ideal.mul_mem_left I3 (⟨2, 0⟩ : CoordRing45 ℚ) hI3_1)
        convert hmem using 1
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, map_zero, map_ofNat,
            sub_zero, mul_zero, zero_mul, add_zero]; ring
        · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add, map_zero, sub_zero,
            mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
      · have hmem := Ideal.sub_mem I3
          (Ideal.mul_mem_left I3 (⟨5 * Polynomial.X ^ 3 - 25 * Polynomial.X,
            0⟩ : CoordRing45 ℚ) hI3_1)
          (Ideal.mul_mem_left I3 (⟨10, 0⟩ : CoordRing45 ℚ) hI3_2)
        convert hmem using 1
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_sub]
          simp only [curvePoly45, polyF45, map_ofNat, mul_one, mul_zero, add_zero]; ring
        · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_sub, map_ofNat,
            mul_one, one_mul, mul_zero, zero_mul, add_zero]; ring
    · rw [Ideal.span_le]
      rintro z (rfl | rfl) <;> rw [SetLike.mem_coe, j45PointIdeal]
      · have h1 := Ideal.mul_mem_mul
          (Ideal.subset_span (Set.mem_insert (⟨Polynomial.X - Polynomial.C 0,
            0⟩ : CoordRing45 ℚ) {⟨-Polynomial.C 5, 1⟩}))
          (Ideal.subset_span (Set.mem_insert (⟨Polynomial.X - Polynomial.C 0,
            0⟩ : CoordRing45 ℚ) {⟨-Polynomial.C 5, 1⟩}))
        convert h1 using 1
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul, map_zero, sub_zero, mul_zero, add_zero, sq]
        · simp only [QuadraticAlgebra.im_mul, mul_zero, zero_mul, add_zero]
      · have h1 := Ideal.mul_mem_mul
          (Ideal.subset_span (Set.mem_insert (⟨Polynomial.X - Polynomial.C 0,
            0⟩ : CoordRing45 ℚ) {⟨-Polynomial.C 5, 1⟩}))
          (Ideal.subset_span (Set.mem_insert (⟨Polynomial.X - Polynomial.C 0,
            0⟩ : CoordRing45 ℚ) {⟨-Polynomial.C 5, 1⟩}))
        have h2 := Ideal.mul_mem_mul
          (Ideal.subset_span (Set.mem_insert_of_mem (⟨Polynomial.X - Polynomial.C 0,
            0⟩ : CoordRing45 ℚ) (Set.mem_singleton ⟨-Polynomial.C 5, 1⟩)))
          (Ideal.subset_span (Set.mem_insert_of_mem (⟨Polynomial.X - Polynomial.C 0,
            0⟩ : CoordRing45 ℚ) (Set.mem_singleton ⟨-Polynomial.C 5, 1⟩)))
        have hcomb := Ideal.mul_mem_left _ (⟨Polynomial.C (10 : ℚ)⁻¹, 0⟩ : CoordRing45 ℚ)
          (Ideal.sub_mem _ (Ideal.mul_mem_left _ (⟨5 * Polynomial.X ^ 3 - 25 * Polynomial.X,
            0⟩ : CoordRing45 ℚ) h1) h2)
        convert hcomb using 1
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_sub, mul_zero, zero_mul,
            mul_one, add_zero, sub_zero, map_zero, map_ofNat, neg_mul, mul_neg, neg_neg]
          have hpoly : (5 * Polynomial.X ^ 3 - 25 * Polynomial.X) * (Polynomial.X * Polynomial.X) -
              (25 + curvePoly45 ℚ) = 10 * -(2 * Polynomial.X + 5) := by
            simp only [curvePoly45, polyF45]; ring
          calc -(2 * Polynomial.X + 5)
              = Polynomial.C (10 : ℚ)⁻¹ * 10 * -(2 * Polynomial.X + 5) := by rw [hc10, one_mul]
            _ = Polynomial.C (10 : ℚ)⁻¹ * (10 * -(2 * Polynomial.X + 5)) := by rw [mul_assoc]
            _ = _ := by rw [← hpoly]; ring
        · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_sub, mul_zero, zero_mul,
            mul_one, one_mul, add_zero, sub_zero, map_zero, map_ofNat, mul_neg]
          calc (1 : Polynomial ℚ) = Polynomial.C (10 : ℚ)⁻¹ * 10 := hc10.symm
            _ = _ := by ring
  have hP4_sq : j45PointIdeal (1 : ℚ) 5 * j45PointIdeal (1 : ℚ) 5 =
      Ideal.span {(⟨(Polynomial.X - 1) ^ 2, 0⟩ : CoordRing45 ℚ), ⟨-(-3 * Polynomial.X + 8), 1⟩} :=
        by
    let I4 : Ideal (CoordRing45 ℚ) :=
      Ideal.span {⟨(Polynomial.X - 1) ^ 2, 0⟩, ⟨-(-3 * Polynomial.X + 8), 1⟩}
    have hI4_1 : (⟨(Polynomial.X - 1) ^ 2, 0⟩ : CoordRing45 ℚ) ∈ I4 :=
      Ideal.subset_span (Set.mem_insert _ _)
    have hI4_2 : (⟨-(-3 * Polynomial.X + 8), 1⟩ : CoordRing45 ℚ) ∈ I4 :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    apply le_antisymm
    · rw [j45PointIdeal, Ideal.span_mul_span, Ideal.span_le]
      rintro z ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rw [SetLike.mem_coe]
      dsimp only
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · have : (⟨Polynomial.X - Polynomial.C 1, 0⟩ : CoordRing45 ℚ) * ⟨Polynomial.X -
          Polynomial.C 1, 0⟩ =
            ⟨(Polynomial.X - 1) ^ 2, 0⟩ := by
          apply QuadraticAlgebra.ext
          · simp only [QuadraticAlgebra.re_mul, map_one, mul_zero, add_zero, sq]
          · simp only [QuadraticAlgebra.im_mul, mul_zero, zero_mul, add_zero]
        rw [this]; exact hI4_1
      · have hmem := Ideal.sub_mem I4
          (Ideal.mul_mem_left I4 (⟨Polynomial.X - 1, 0⟩ : CoordRing45 ℚ) hI4_2)
          (Ideal.mul_mem_left I4 (⟨3, 0⟩ : CoordRing45 ℚ) hI4_1)
        convert hmem using 1
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_sub, map_one, map_ofNat,
            mul_zero, zero_mul, add_zero]; ring
        · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_sub, map_one,
            mul_one, mul_zero, zero_mul, add_zero, sub_zero]
      · have hmem := Ideal.sub_mem I4
          (Ideal.mul_mem_left I4 (⟨Polynomial.X - 1, 0⟩ : CoordRing45 ℚ) hI4_2)
          (Ideal.mul_mem_left I4 (⟨3, 0⟩ : CoordRing45 ℚ) hI4_1)
        convert hmem using 1
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_sub, map_one, map_ofNat,
            mul_zero, zero_mul, add_zero]; ring
        · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_sub, map_one,
            mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      · have hmem := Ideal.sub_mem I4
          (Ideal.mul_mem_left I4 (⟨5 * Polynomial.X ^ 3 + 10 * Polynomial.X ^ 2 -
            10 * Polynomial.X - 30, 0⟩ : CoordRing45 ℚ) hI4_1)
          (Ideal.mul_mem_left I4 (⟨10, 0⟩ : CoordRing45 ℚ) hI4_2)
        convert hmem using 1
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_sub]
          simp only [curvePoly45, polyF45, map_ofNat, mul_one, mul_zero, add_zero]; ring
        · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_sub, map_ofNat,
            mul_one, one_mul, mul_zero, zero_mul, add_zero]; ring
    · rw [Ideal.span_le]
      rintro z (rfl | rfl) <;> rw [SetLike.mem_coe, j45PointIdeal]
      · have h1 := Ideal.mul_mem_mul
          (Ideal.subset_span (Set.mem_insert (⟨Polynomial.X - Polynomial.C 1,
            0⟩ : CoordRing45 ℚ) {⟨-Polynomial.C 5, 1⟩}))
          (Ideal.subset_span (Set.mem_insert (⟨Polynomial.X - Polynomial.C 1,
            0⟩ : CoordRing45 ℚ) {⟨-Polynomial.C 5, 1⟩}))
        convert h1 using 1
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul, map_one, mul_zero, add_zero, sq]
        · simp only [QuadraticAlgebra.im_mul, mul_zero, zero_mul, add_zero]
      · have h1 := Ideal.mul_mem_mul
          (Ideal.subset_span (Set.mem_insert (⟨Polynomial.X - Polynomial.C 1,
            0⟩ : CoordRing45 ℚ) {⟨-Polynomial.C 5, 1⟩}))
          (Ideal.subset_span (Set.mem_insert (⟨Polynomial.X - Polynomial.C 1,
            0⟩ : CoordRing45 ℚ) {⟨-Polynomial.C 5, 1⟩}))
        have h2 := Ideal.mul_mem_mul
          (Ideal.subset_span (Set.mem_insert_of_mem (⟨Polynomial.X - Polynomial.C 1,
            0⟩ : CoordRing45 ℚ) (Set.mem_singleton ⟨-Polynomial.C 5, 1⟩)))
          (Ideal.subset_span (Set.mem_insert_of_mem (⟨Polynomial.X - Polynomial.C 1,
            0⟩ : CoordRing45 ℚ) (Set.mem_singleton ⟨-Polynomial.C 5, 1⟩)))
        have hcomb := Ideal.mul_mem_left _ (⟨Polynomial.C (10 : ℚ)⁻¹, 0⟩ : CoordRing45 ℚ)
          (Ideal.sub_mem _
            (Ideal.mul_mem_left _ (⟨5 * Polynomial.X ^ 3 + 10 * Polynomial.X ^ 2 -
              10 * Polynomial.X - 30, 0⟩ : CoordRing45 ℚ) h1)
            h2)
        convert hcomb using 1
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_sub, mul_zero, zero_mul,
            mul_one, add_zero, map_one, map_ofNat, mul_neg]
          have hpoly : (5 * Polynomial.X ^ 3 + 10 * Polynomial.X ^ 2 - 10 * Polynomial.X - 30) *
              ((Polynomial.X - 1) * (Polynomial.X - 1)) - (25 + curvePoly45 ℚ) =
              10 * -(-3 * Polynomial.X + 8) := by
            simp only [curvePoly45, polyF45]; ring
          calc -(-3 * Polynomial.X + 8)
              = Polynomial.C (10 : ℚ)⁻¹ * 10 * -(-3 * Polynomial.X + 8) := by rw [hc10, one_mul]
            _ = Polynomial.C (10 : ℚ)⁻¹ * (10 * -(-3 * Polynomial.X + 8)) := by rw [mul_assoc]
            _ = _ := by rw [← hpoly]; ring
        · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_sub, mul_zero, zero_mul,
            mul_one, one_mul, add_zero, map_one, map_ofNat, mul_neg]
          calc (1 : Polynomial ℚ) = Polynomial.C (10 : ℚ)⁻¹ * 10 := hc10.symm
            _ = _ := by ring
  have hrel_1111 : P1_45 + P2_45 + P3_45 + P4_45 = j45Point 2 (-5) hy_2n (hs_m5 2) := by
    rw [← hneg_pt 2 5 hy_2 (hs_5 2) hy_2n (hs_m5 2), eq_neg_iff_add_eq_zero]
    let S := nonZeroDivisors (CoordRing45 ℚ)
    let U := j45PointUnit (-2 : ℚ) 5 hy_m2 (hs_5 (-2)) *
      j45PointUnit (-1 : ℚ) 5 hy_m1 (hs_5 (-1)) *
      j45PointUnit (0 : ℚ) 5 hy_0 (hs_5 0) *
      j45PointUnit (1 : ℚ) 5 hy_1 (hs_5 1) *
      j45PointUnit (2 : ℚ) 5 hy_2 (hs_5 2)
    have hU : ClassGroup.mk _ U = 1 := by
      have hcoe : (U : FractionalIdeal S (FractionRing (CoordRing45 ℚ))) =
          ((j45PointIdeal (-2 : ℚ) 5 * j45PointIdeal (-1 : ℚ) 5 * j45PointIdeal (0 : ℚ) 5 *
            j45PointIdeal (1 : ℚ) 5 * j45PointIdeal (2 : ℚ) 5 : Ideal (CoordRing45 ℚ)) :
            FractionalIdeal S (FractionRing (CoordRing45 ℚ))) := by
        simp only [U, Units.val_mul, FractionalIdeal.coeIdeal_mul]; rfl
      rw [ClassGroup.mk_eq_one_of_coe_ideal hcoe]
      refine ⟨⟨-(5 : Polynomial ℚ), 1⟩, ?_, ?_⟩
      · intro h0; exact one_ne_zero (congrArg QuadraticAlgebra.im h0)
      · have h12 := hspan_coprime (Polynomial.X - Polynomial.C (-2)) (Polynomial.X -
          Polynomial.C (-1))
          (Polynomial.C 5) 1 (-1) 1 (by norm_num) (by simp only [map_neg, map_ofNat, map_one]; ring)
        have h123 := hspan_coprime ((Polynomial.X - Polynomial.C (-2)) * (Polynomial.X -
            Polynomial.C (-1)))
          (Polynomial.X - Polynomial.C 0) (Polynomial.C 5) 1 (-Polynomial.X - 3) 2 (by norm_num)
          (by simp only [map_neg, map_ofNat, map_one, map_zero]; ring)
        have h1234 := hspan_coprime
          (((Polynomial.X - Polynomial.C (-2)) * (Polynomial.X - Polynomial.C (-1))) *
            (Polynomial.X - Polynomial.C 0))
          (Polynomial.X - Polynomial.C 1) (Polynomial.C 5) 1 (-Polynomial.X ^ 2 -
            4 * Polynomial.X - 6) 6
          (by norm_num) (by simp only [map_neg, map_ofNat, map_one, map_zero]; ring)
        have h12345 := hspan_coprime
          ((((Polynomial.X - Polynomial.C (-2)) * (Polynomial.X -
            Polynomial.C (-1))) * (Polynomial.X - Polynomial.C 0)) *
            (Polynomial.X - Polynomial.C 1))
          (Polynomial.X - Polynomial.C 2) (Polynomial.C 5) 1
          (-Polynomial.X ^ 3 - 4 * Polynomial.X ^ 2 - 7 * Polynomial.X - 12) 24 (by norm_num)
          (by simp only [map_neg, map_ofNat, map_one, map_zero]; ring)
        have hpr := hspan_principal
          (((((Polynomial.X - Polynomial.C (-2)) * (Polynomial.X -
            Polynomial.C (-1))) * (Polynomial.X - Polynomial.C 0)) *
            (Polynomial.X - Polynomial.C 1)) * (Polynomial.X - Polynomial.C 2))
          (Polynomial.C 5) 5 (by norm_num)
          (by simp only [curvePoly45, polyF45, map_neg, map_ofNat, map_one, map_zero]; ring)
        simp only [j45PointIdeal]
        rw [h12, h123, h1234, h12345, hpr]
        simp only [map_ofNat]
    have hlhs : P1_45 + P2_45 + P3_45 + P4_45 + j45Point 2 5 hy_2 (hs_5 2) =
        Additive.ofMul (ClassGroup.mk _ U) := by
      simp only [P1_45, P2_45, P3_45, P4_45, j45Point, U, map_mul]
      rfl
    rw [hlhs, hU]; rfl
  have hrel_1022 : P1_45 + (2 : ℤ) • P3_45 + (2 : ℤ) • P4_45 = j45Point 3 25 hy_3 hs_25 := by
    rw [← sub_eq_zero, sub_eq_add_neg, hneg_pt 3 25 hy_3 hs_25 hy_3n hs_m25]
    let S := nonZeroDivisors (CoordRing45 ℚ)
    let U := j45PointUnit (-2 : ℚ) 5 hy_m2 (hs_5 (-2)) *
      (j45PointUnit (0 : ℚ) 5 hy_0 (hs_5 0) * j45PointUnit (0 : ℚ) 5 hy_0 (hs_5 0)) *
      (j45PointUnit (1 : ℚ) 5 hy_1 (hs_5 1) * j45PointUnit (1 : ℚ) 5 hy_1 (hs_5 1)) *
      j45PointUnit (3 : ℚ) (-25) hy_3n hs_m25
    have hU : ClassGroup.mk _ U = 1 := by
      have hcoe : (U : FractionalIdeal S (FractionRing (CoordRing45 ℚ))) =
          ((j45PointIdeal (-2 : ℚ) 5 * (j45PointIdeal (0 : ℚ) 5 * j45PointIdeal (0 : ℚ) 5) *
            (j45PointIdeal (1 : ℚ) 5 * j45PointIdeal (1 : ℚ) 5) *
            j45PointIdeal (3 : ℚ) (-25) : Ideal (CoordRing45 ℚ)) :
            FractionalIdeal S (FractionRing (CoordRing45 ℚ))) := by
        simp only [U, Units.val_mul, FractionalIdeal.coeIdeal_mul]; rfl
      rw [ClassGroup.mk_eq_one_of_coe_ideal hcoe]
      let h1 : Polynomial ℚ := -Polynomial.X ^ 3 - Polynomial.X ^ 2 + 2 * Polynomial.X + 5
      refine ⟨⟨-h1, 1⟩, ?_, ?_⟩
      · intro h0; exact one_ne_zero (congrArg QuadraticAlgebra.im h0)
      · rw [hP3_sq, hP4_sq]
        have hc1 : j45PointIdeal (-2 : ℚ) 5 =
            Ideal.span {(⟨Polynomial.X + 2, 0⟩ : CoordRing45 ℚ), ⟨-h1, 1⟩} := by
          have ha : Polynomial.X - Polynomial.C (-2 : ℚ) = Polynomial.X + 2 := by
            simp only [map_neg, map_ofNat]; ring
          simp only [j45PointIdeal, ha]
          exact (hspan_cong (Polynomial.X + 2) h1 (Polynomial.C 5) (-Polynomial.X ^ 2 +
              Polynomial.X)
            (by simp only [h1, map_ofNat]; ring)).symm
        have hc2 : Ideal.span {(⟨Polynomial.X ^ 2, 0⟩ : CoordRing45 ℚ), ⟨-(2 * Polynomial.X + 5),
            1⟩} =
            Ideal.span {(⟨Polynomial.X ^ 2, 0⟩ : CoordRing45 ℚ), ⟨-h1, 1⟩} :=
          (hspan_cong (Polynomial.X ^ 2) h1 (2 * Polynomial.X + 5) (-Polynomial.X - 1)
            (by simp only [h1]; ring)).symm
        have hc3 : Ideal.span {(⟨(Polynomial.X - 1) ^ 2, 0⟩ : CoordRing45 ℚ),
            ⟨-(-3 * Polynomial.X + 8), 1⟩} =
            Ideal.span {(⟨(Polynomial.X - 1) ^ 2, 0⟩ : CoordRing45 ℚ), ⟨-h1, 1⟩} :=
          (hspan_cong ((Polynomial.X - 1) ^ 2) h1 (-3 * Polynomial.X + 8) (-Polynomial.X - 3)
            (by simp only [h1]; ring)).symm
        have hc4 : j45PointIdeal (3 : ℚ) (-25) =
            Ideal.span {(⟨Polynomial.X - 3, 0⟩ : CoordRing45 ℚ), ⟨-h1, 1⟩} := by
          have ha : Polynomial.X - Polynomial.C (3 : ℚ) = Polynomial.X - 3 := by
            simp only [map_ofNat]
          simp only [j45PointIdeal, ha]
          exact (hspan_cong (Polynomial.X - 3) h1 (Polynomial.C (-25)) (-Polynomial.X ^ 2 -
              4 * Polynomial.X - 10)
            (by simp only [h1, map_neg, map_ofNat]; ring)).symm
        rw [hc1, hc2, hc3, hc4]
        have hm1 := hspan_coprime (Polynomial.X + 2) (Polynomial.X ^ 2) h1
          (-Polynomial.X + 2) 1 4 (by norm_num) (by simp only [map_ofNat]; ring)
        have hm2 := hspan_coprime ((Polynomial.X + 2) * Polynomial.X ^ 2) ((Polynomial.X -
            1) ^ 2) h1
          (-7 * Polynomial.X + 10) (7 * Polynomial.X ^ 2 + 18 * Polynomial.X + 9) 9
          (by norm_num) (by simp only [map_ofNat]; ring)
        have hm3 := hspan_coprime (((Polynomial.X + 2) * Polynomial.X ^ 2) * (Polynomial.X - 1) ^ 2)
          (Polynomial.X - 3) h1 1
          (-(Polynomial.X ^ 4 + 3 * Polynomial.X ^ 3 + 6 * Polynomial.X ^ 2 +
            20 * Polynomial.X + 60)) 180
          (by norm_num) (by simp only [map_ofNat]; ring)
        have hpr := hspan_principal
          ((((Polynomial.X + 2) * Polynomial.X ^ 2) * (Polynomial.X - 1) ^ 2) * (Polynomial.X - 3))
          h1 (-1) (by norm_num) (by simp only [curvePoly45, polyF45, h1, map_neg, map_one]; ring)
        rw [hm1, hm2, hm3, hpr]
    have hlhs : P1_45 + (2 : ℤ) • P3_45 + (2 : ℤ) • P4_45 + j45Point 3 (-25) hy_3n hs_m25 =
        Additive.ofMul (ClassGroup.mk _ U) := by
      simp only [P1_45, P3_45, P4_45, j45Point, U, two_zsmul, map_mul]
      rfl
    rw [hlhs, hU]; rfl
  have hrel_m111m1 : -P1_45 + P2_45 + P3_45 - P4_45 = j45Point 7 275 hy_7 hs_275 := by
    rw [sub_eq_add_neg, ← sub_eq_zero, sub_eq_add_neg]
    have hP1n : -P1_45 = j45Point (-2) (-5) hy_m2n (hs_m5 (-2)) := by
      rw [P1_45, hj45_irrel (-2) 5 _ hy_m2 _ (hs_5 (-2)),
          hneg_pt (-2) 5 hy_m2 (hs_5 (-2)) hy_m2n (hs_m5 (-2))]
    have hP4n : -P4_45 = j45Point 1 (-5) hy_1n (hs_m5 1) := by
      rw [P4_45, hj45_irrel 1 5 _ hy_1 _ (hs_5 1), hneg_pt 1 5 hy_1 (hs_5 1) hy_1n (hs_m5 1)]
    rw [hP1n, hP4n, hneg_pt 7 275 hy_7 hs_275 hy_7n hs_m275]
    let S := nonZeroDivisors (CoordRing45 ℚ)
    let U := j45PointUnit (-2 : ℚ) (-5) hy_m2n (hs_m5 (-2)) *
      j45PointUnit (-1 : ℚ) 5 hy_m1 (hs_5 (-1)) *
      j45PointUnit (0 : ℚ) 5 hy_0 (hs_5 0) *
      j45PointUnit (1 : ℚ) (-5) hy_1n (hs_m5 1) *
      j45PointUnit (7 : ℚ) (-275) hy_7n hs_m275
    have hU : ClassGroup.mk _ U = 1 := by
      have hcoe : (U : FractionalIdeal S (FractionRing (CoordRing45 ℚ))) =
          ((j45PointIdeal (-2 : ℚ) (-5) * j45PointIdeal (-1 : ℚ) 5 * j45PointIdeal (0 : ℚ) 5 *
            j45PointIdeal (1 : ℚ) (-5) * j45PointIdeal (7 : ℚ) (-275) : Ideal (CoordRing45 ℚ)) :
            FractionalIdeal S (FractionRing (CoordRing45 ℚ))) := by
        simp only [U, Units.val_mul, FractionalIdeal.coeIdeal_mul]; rfl
      rw [ClassGroup.mk_eq_one_of_coe_ideal hcoe]
      let h2 : Polynomial ℚ := -5 * Polynomial.X ^ 2 - 5 * Polynomial.X + 5
      refine ⟨⟨-h2, 1⟩, ?_, ?_⟩
      · intro h0; exact one_ne_zero (congrArg QuadraticAlgebra.im h0)
      · have hc1 : j45PointIdeal (-2 : ℚ) (-5) =
            Ideal.span {(⟨Polynomial.X + 2, 0⟩ : CoordRing45 ℚ), ⟨-h2, 1⟩} := by
          have ha : Polynomial.X - Polynomial.C (-2 : ℚ) = Polynomial.X + 2 := by
            simp only [map_neg, map_ofNat]; ring
          simp only [j45PointIdeal, ha]
          exact (hspan_cong (Polynomial.X + 2) h2 (Polynomial.C (-5)) (-5 * Polynomial.X + 5)
            (by simp only [h2, map_neg, map_ofNat]; ring)).symm
        have hc2 : j45PointIdeal (-1 : ℚ) 5 =
            Ideal.span {(⟨Polynomial.X + 1, 0⟩ : CoordRing45 ℚ), ⟨-h2, 1⟩} := by
          have ha : Polynomial.X - Polynomial.C (-1 : ℚ) = Polynomial.X + 1 := by
            simp only [map_neg, map_one]; ring
          simp only [j45PointIdeal, ha]
          exact (hspan_cong (Polynomial.X + 1) h2 (Polynomial.C 5) (-5 * Polynomial.X)
            (by simp only [h2, map_ofNat]; ring)).symm
        have hc3 : j45PointIdeal (0 : ℚ) 5 =
            Ideal.span {(⟨Polynomial.X, 0⟩ : CoordRing45 ℚ), ⟨-h2, 1⟩} := by
          have ha : Polynomial.X - Polynomial.C (0 : ℚ) = Polynomial.X := by simp
          simp only [j45PointIdeal, ha]
          exact (hspan_cong Polynomial.X h2 (Polynomial.C 5) (-5 * Polynomial.X - 5)
            (by simp only [h2, map_ofNat]; ring)).symm
        have hc4 : j45PointIdeal (1 : ℚ) (-5) =
            Ideal.span {(⟨Polynomial.X - 1, 0⟩ : CoordRing45 ℚ), ⟨-h2, 1⟩} := by
          have ha : Polynomial.X - Polynomial.C (1 : ℚ) = Polynomial.X - 1 := by simp
          simp only [j45PointIdeal, ha]
          exact (hspan_cong (Polynomial.X - 1) h2 (Polynomial.C (-5)) (-5 * Polynomial.X - 10)
            (by simp only [h2, map_neg, map_ofNat]; ring)).symm
        have hc5 : j45PointIdeal (7 : ℚ) (-275) =
            Ideal.span {(⟨Polynomial.X - 7, 0⟩ : CoordRing45 ℚ), ⟨-h2, 1⟩} := by
          have ha : Polynomial.X - Polynomial.C (7 : ℚ) = Polynomial.X - 7 := by
            simp only [map_ofNat]
          simp only [j45PointIdeal, ha]
          exact (hspan_cong (Polynomial.X - 7) h2 (Polynomial.C (-275)) (-5 * Polynomial.X - 40)
            (by simp only [h2, map_neg, map_ofNat]; ring)).symm
        rw [hc1, hc2, hc3, hc4, hc5]
        have hm1 := hspan_coprime (Polynomial.X + 2) (Polynomial.X + 1) h2 1 (-1) 1 (by norm_num)
          (by simp only [map_one]; ring)
        have hm2 := hspan_coprime ((Polynomial.X + 2) * (Polynomial.X + 1)) Polynomial.X h2
          1 (-Polynomial.X - 3) 2 (by norm_num) (by simp only [map_ofNat]; ring)
        have hm3 := hspan_coprime (((Polynomial.X + 2) * (Polynomial.X + 1)) * Polynomial.X)
          (Polynomial.X - 1) h2 1 (-Polynomial.X ^ 2 - 4 * Polynomial.X - 6) 6 (by norm_num)
          (by simp only [map_ofNat]; ring)
        have hm4 := hspan_coprime ((((Polynomial.X + 2) * (Polynomial.X +
            1)) * Polynomial.X) * (Polynomial.X - 1))
          (Polynomial.X - 7) h2 1
          (-(Polynomial.X ^ 3 + 9 * Polynomial.X ^ 2 + 62 * Polynomial.X + 432)) 3024 (by norm_num)
          (by simp only [map_ofNat]; ring)
        have hpr := hspan_principal
          (((((Polynomial.X + 2) * (Polynomial.X + 1)) * Polynomial.X) * (Polynomial.X -
            1)) * (Polynomial.X - 7))
          h2 5 (by norm_num) (by simp only [curvePoly45, polyF45, h2, map_ofNat]; ring)
        rw [hm1, hm2, hm3, hm4, hpr]
    have hlhs : j45Point (-2) (-5) hy_m2n (hs_m5 (-2)) + P2_45 + P3_45 +
        j45Point 1 (-5) hy_1n (hs_m5 1) + j45Point 7 (-275) hy_7n hs_m275 =
        Additive.ofMul (ClassGroup.mk _ U) := by
      simp only [P2_45, P3_45, j45Point, U, map_mul]
      rfl
    rw [hlhs, hU]; rfl
  clear hspan_coprime hspan_cong hspan_principal hc10 hP3_sq hP4_sq hj45_irrel
    hy_m2 hy_m1 hy_0 hy_1 hy_3n hy_7n hs_m25 hs_m275
  intro n k hn hk hchoose
  have hdesc4 : n.descFactorial 4 = 24 * n.choose 4 := by
    simpa [Nat.factorial] using Nat.descFactorial_eq_factorial_mul_choose n 4
  have hdesc5 : k.descFactorial 5 = 120 * k.choose 5 := by
    simpa [Nat.factorial] using Nat.descFactorial_eq_factorial_mul_choose k 5
  have h4z : 24 * (n.choose 4 : ℤ) =
      (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) := by
    have h1 : (n.descFactorial 4 : ℤ) = 24 * (n.choose 4 : ℤ) := by exact_mod_cast hdesc4
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero] at h1
    push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_sub (by omega : 3 ≤ n)] at h1
    rw [← h1]; ring
  have h5z : 120 * (k.choose 5 : ℤ) =
      (k : ℤ) * ((k : ℤ) - 1) * ((k : ℤ) - 2) * ((k : ℤ) - 3) * ((k : ℤ) - 4) := by
    have h1 : (k.descFactorial 5 : ℤ) = 120 * (k.choose 5 : ℤ) := by exact_mod_cast hdesc5
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero] at h1
    push_cast [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k),
      Nat.cast_sub (by omega : 3 ≤ k), Nat.cast_sub (by omega : 4 ≤ k)] at h1
    rw [← h1]; ring
  set u : ℤ := (k : ℤ) - 2
  set Z : ℤ := (n : ℤ) ^ 2 - 3 * (n : ℤ) + 1
  set W : ℤ := 2 * (n : ℤ) - 3
  have hu : 3 ≤ u := by omega
  have hZ : 5 ≤ Z := by
    have hnz : (4 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    have hZeq : Z = ((n : ℤ) - 4) * ((n : ℤ) + 1) + 5 := by simp only [Z]; ring
    nlinarith only [hZeq, hnz]
  have hchoose_z : (n.choose 4 : ℤ) = (k.choose 5 : ℤ) := congrArg Nat.cast hchoose
  have hcurve : 5 * Z ^ 2 = u ^ 5 - 5 * u ^ 3 + 4 * u + 5 := by
    have hZsq : Z ^ 2 = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) + 1 := by
      simp only [Z]; ring
    have hupoly : u ^ 5 - 5 * u ^ 3 + 4 * u =
        (k : ℤ) * ((k : ℤ) - 1) * ((k : ℤ) - 2) * ((k : ℤ) - 3) * ((k : ℤ) - 4) := by
      simp only [u]; ring
    linarith only [h4z, h5z, hchoose_z, hZsq, hupoly]
  have hWsq : W ^ 2 = 4 * Z + 5 := by simp only [W, Z]; ring
  have hex_r : ∃ r ∈ ({-2, -1, 0, 1, 2} : Finset ℤ), (5 : ℤ) ∣ u - r := by
    have hmod_lt : 0 ≤ u % 5 ∧ u % 5 < 5 :=
      ⟨Int.emod_nonneg u (by norm_num), Int.emod_lt_of_pos u (by norm_num)⟩
    have hdiv : ∀ r : ℤ, (u - r) % 5 = 0 → (5 : ℤ) ∣ u - r := fun r hr => Int.dvd_of_emod_eq_zero hr
    by_cases h0 : u % 5 = 0
    · exact ⟨0, by decide, hdiv 0 (by omega)⟩
    by_cases h1 : u % 5 = 1
    · exact ⟨1, by decide, hdiv 1 (by omega)⟩
    by_cases h2 : u % 5 = 2
    · exact ⟨2, by decide, hdiv 2 (by omega)⟩
    by_cases h3 : u % 5 = 3
    · exact ⟨-2, by decide, hdiv (-2) (by omega)⟩
    · exact ⟨-1, by decide, hdiv (-1) (by omega)⟩
  rcases hex_r with ⟨r, hr, hmod⟩
  rcases quintic_ring_pid_and_units with ⟨hirred, hs3⟩
  have : Fact (Irreducible (polyF45 ℚ)) := ⟨hirred⟩
  rcases hs3 with ⟨h_ok, h_discr, _, _, h_pid, h_units⟩
  rcases integral_point_exact_square_factorization h_ok h_discr h_pid h_units u Z hcurve r hr hmod
    with ⟨β, hβ, heq⟩
  have hlog : Real.log (u : ℝ) ≤ (10 : ℝ) ^ 120 :=
    baker_matveev_height_bound h_matveev u hu r hr β hβ heq
  have hy : (5 * (Z : ℚ)) ^ 2 = (curvePoly45 ℚ).eval (u : ℚ) := by
    have hcq : 5 * (Z : ℚ) ^ 2 = (u : ℚ) ^ 5 - 5 * (u : ℚ) ^ 3 + 4 * (u : ℚ) + 5 := by
      exact_mod_cast hcurve
    rw [hEvalF]
    linarith only [hcq]
  have hsmooth : 2 * (5 * (Z : ℚ)) ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval (u : ℚ) ≠ 0 := by
    left
    have hZq : (5 : ℚ) ≤ (Z : ℚ) := by exact_mod_cast hZ
    linarith only [hZq]
  rcases (h_mw (j45Point (u : ℚ) (5 * (Z : ℚ)) hy hsmooth)).exists with ⟨m, hm⟩
  rcases h_coord u Z hu hcurve hlog r hr β hβ heq hy hsmooth m hm
    with ⟨hcoset, hnorm_m⟩
  rcases h_sieve with ⟨L, hL_short, hL_sieve⟩
  rcases hL_sieve u Z W hu hZ hcurve hWsq hy hsmooth m hm hcoset with ⟨v, hv_mem, hmv_mem⟩
  have hv_norm : (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 ≤ 9 := by
    simp only [knownVectors45, Finset.mem_insert, Finset.mem_singleton] at hv_mem
    rcases hv_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  have hmv_zero : m - v = 0 := by
    by_contra hne
    have hgt := hL_short (m - v) hmv_mem hne
    set M : ℤ := (m 0) ^ 2 + (m 1) ^ 2 + (m 2) ^ 2 + (m 3) ^ 2
    set V : ℤ := (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2
    set D : ℤ := m 0 * v 0 + m 1 * v 1 + m 2 * v 2 + m 3 * v 3
    have hD_sq : D ^ 2 ≤ M * V := by
      have hlag : M * V - D ^ 2 =
          (m 0 * v 1 - m 1 * v 0) ^ 2 + (m 0 * v 2 - m 2 * v 0) ^ 2 +
          (m 0 * v 3 - m 3 * v 0) ^ 2 + (m 1 * v 2 - m 2 * v 1) ^ 2 +
          (m 1 * v 3 - m 3 * v 1) ^ 2 + (m 2 * v 3 - m 3 * v 2) ^ 2 := by
        simp only [M, V, D]; ring
      have hnn : 0 ≤ M * V - D ^ 2 := by rw [hlag]; positivity
      linarith only [hnn]
    have hMV : M * V ≤ (10 : ℤ) ^ 122 * 9 :=
      mul_le_mul hnorm_m hv_norm (by simp only [V]; positivity) (by positivity)
    have hD_bound : D ^ 2 ≤ (3 * (10 : ℤ) ^ 61) ^ 2 := by
      calc D ^ 2 ≤ (10 : ℤ) ^ 122 * 9 := hD_sq.trans hMV
        _ = (3 * (10 : ℤ) ^ 61) ^ 2 := by ring
    have hD_neg : -D ≤ 3 * (10 : ℤ) ^ 61 := by
      by_contra hlt
      push Not at hlt
      have hC0 : (0 : ℤ) ≤ 3 * (10 : ℤ) ^ 61 := by positivity
      have hsq : (3 * (10 : ℤ) ^ 61) ^ 2 < (-D) ^ 2 := by nlinarith only [hlt, hC0]
      rw [neg_sq] at hsq
      linarith only [hsq, hD_bound]
    have hexp : ((m - v) 0) ^ 2 + ((m - v) 1) ^ 2 + ((m - v) 2) ^ 2 + ((m - v) 3) ^ 2 =
        M - 2 * D + V := by
      simp only [M, V, D, Pi.sub_apply]; ring
    have h122 : ((10 : ℤ) ^ 61 + 3) ^ 2 = (10 : ℤ) ^ 122 + 2 * (3 * (10 : ℤ) ^ 61) + 9 := by ring
    linarith only [hgt, hexp, hnorm_m, hv_norm, hD_neg, h122]
  have hm_eq_v : m = v := sub_eq_zero.mp hmv_zero
  rw [hm_eq_v] at hm
  simp only [knownVectors45, Finset.mem_insert, Finset.mem_singleton] at hv_mem
  rcases hv_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [j45LinComb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_zsmul, zero_zsmul, add_zero, P1_45] at hm
    have ⟨hux, _⟩ := hinj_pt _ _ _ _ _ _ _ _ hm
    have : u = -2 := by exact_mod_cast hux
    omega
  · simp only [j45LinComb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      neg_zsmul, one_zsmul, zero_zsmul, add_zero, P1_45] at hm
    rw [hneg_pt (-2) 5 _ _ hy_m2n (hs_m5 (-2))] at hm
    have ⟨hux, _⟩ := hinj_pt _ _ _ _ _ _ _ _ hm
    have : u = -2 := by exact_mod_cast hux
    omega
  · simp only [j45LinComb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_zsmul, zero_zsmul, zero_add, add_zero, P2_45] at hm
    have ⟨hux, _⟩ := hinj_pt _ _ _ _ _ _ _ _ hm
    have : u = -1 := by exact_mod_cast hux
    omega
  · simp only [j45LinComb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      neg_zsmul, one_zsmul, zero_zsmul, zero_add, add_zero, P2_45] at hm
    rw [hneg_pt (-1) 5 _ _ hy_m1n (hs_m5 (-1))] at hm
    have ⟨hux, _⟩ := hinj_pt _ _ _ _ _ _ _ _ hm
    have : u = -1 := by exact_mod_cast hux
    omega
  · simp only [j45LinComb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_zsmul, zero_zsmul, zero_add, add_zero, P3_45] at hm
    have ⟨hux, _⟩ := hinj_pt _ _ _ _ _ _ _ _ hm
    have : u = 0 := by exact_mod_cast hux
    omega
  · simp only [j45LinComb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      neg_zsmul, one_zsmul, zero_zsmul, zero_add, add_zero, P3_45] at hm
    rw [hneg_pt 0 5 _ _ hy_0n (hs_m5 0)] at hm
    have ⟨hux, _⟩ := hinj_pt _ _ _ _ _ _ _ _ hm
    have : u = 0 := by exact_mod_cast hux
    omega
  · simp only [j45LinComb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_zsmul, zero_zsmul, zero_add, add_zero, P4_45] at hm
    have ⟨hux, _⟩ := hinj_pt _ _ _ _ _ _ _ _ hm
    have : u = 1 := by exact_mod_cast hux
    omega
  · simp only [j45LinComb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      neg_zsmul, one_zsmul, zero_zsmul, zero_add, add_zero, P4_45] at hm
    rw [hneg_pt 1 5 _ _ hy_1n (hs_m5 1)] at hm
    have ⟨hux, _⟩ := hinj_pt _ _ _ _ _ _ _ _ hm
    have : u = 1 := by exact_mod_cast hux
    omega
  · simp only [j45LinComb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_zsmul] at hm
    rw [hrel_1111] at hm
    have ⟨hux, _⟩ := hinj_pt _ _ _ _ _ _ _ _ hm
    have : u = 2 := by exact_mod_cast hux
    omega
  · have hneg_1111 : j45LinComb ![-1, -1, -1, -1] = j45Point 2 5 hy_2 (hs_5 2) := by
      have hsum : j45LinComb ![-1, -1, -1, -1] = -(P1_45 + P2_45 + P3_45 + P4_45) := by
        simp only [j45LinComb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          neg_zsmul, one_zsmul]
        abel
      have hy_2nn : (-(-5 : ℚ)) ^ 2 = (curvePoly45 ℚ).eval 2 := by rw [neg_neg]; exact hy_2
      have hs_2nn : 2 * (-(-5 : ℚ)) ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval 2 ≠ 0 :=
        Or.inl (by norm_num)
      rw [hsum, hrel_1111, hneg_pt 2 (-5) hy_2n (hs_m5 2) hy_2nn hs_2nn]
      have h5eq : (-(-5 : ℚ)) = 5 := by norm_num
      simp only [h5eq]
    rw [hneg_1111] at hm
    have ⟨hux, _⟩ := hinj_pt _ _ _ _ _ _ _ _ hm
    have : u = 2 := by exact_mod_cast hux
    omega
  · have h1022 : j45LinComb ![1, 0, 2, 2] = P1_45 + (2 : ℤ) • P3_45 + (2 : ℤ) • P4_45 := by
      simp only [j45LinComb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        one_zsmul, zero_zsmul, add_zero]
    rw [h1022, hrel_1022] at hm
    have ⟨hux, hZy⟩ := hinj_pt _ _ _ _ _ _ _ _ hm
    have hu3 : u = 3 := by exact_mod_cast hux
    have hZ5 : Z = 5 := by
      have hZq : (Z : ℚ) = 5 := by linarith only [hZy]
      exact_mod_cast hZq
    left
    constructor
    · have : ((n : ℤ) - 4) * ((n : ℤ) + 1) = 0 := by simp only [Z] at hZ5; linarith only [hZ5]
      rcases mul_eq_zero.mp this with h | h <;> omega
    · omega
  · have hm111m1 : j45LinComb ![-1, 1, 1, -1] = -P1_45 + P2_45 + P3_45 - P4_45 := by
      simp only [j45LinComb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        neg_zsmul, one_zsmul]
      abel
    rw [hm111m1, hrel_m111m1] at hm
    have ⟨hux, hZy⟩ := hinj_pt _ _ _ _ _ _ _ _ hm
    have hu7 : u = 7 := by exact_mod_cast hux
    have hZ55 : Z = 55 := by
      have hZq : (Z : ℚ) = 55 := by linarith only [hZy]
      exact_mod_cast hZq
    right
    constructor
    · have : ((n : ℤ) - 9) * ((n : ℤ) + 6) = 0 := by simp only [Z] at hZ55; linarith only [hZ55]
      rcases mul_eq_zero.mp this with h | h <;> omega
    · omega

end SingmastersConjecture

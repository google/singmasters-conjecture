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
public import SingmastersConjecture.FourFive.Sieve.Defs
public import SingmastersConjecture.FourFive.Sieve.CantorSoundness.Common

/-!
# Mordell–Weil Sieve Cantor Soundness: Mumford Ideal Class Theory
-/

@[expose] public section

namespace SingmastersConjecture

private abbrev FI45 (p : ℕ) [Fact p.Prime] :=
  FractionalIdeal (nonZeroDivisors (CoordRing45 (ZMod p))) (FractionRing (CoordRing45 (ZMod p)))

/-- Bézout witness showing `curvePoly45 (ZMod p)` is separable modulo a good prime `p`. -/
theorem s45_F_bezout (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [h5 : Fact ((5 : ZMod p) ≠ 0)] :
    ∃ A B : Polynomial (ZMod p),
      A * curvePoly45 (ZMod p) + B * (curvePoly45 (ZMod p)).derivative = 1 := by
  rcases hp with ⟨hp_prime, _, _, hp29, hp1009⟩
  have h29261_ne : (29261 : ZMod p) ≠ 0 := fun h0 =>
    (hp_prime.dvd_mul.mp ((show 29261 = 29 * 1009 by norm_num) ▸
      (ZMod.natCast_eq_zero_iff 29261 p).mp (by simpa using h0))).elim
      (fun h => hp29 ((Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp h))
      (fun h => hp1009 ((Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp h))
  let P : Polynomial (ZMod p) :=
    3650 * Polynomial.X ^ 3 + 2500 * Polynomial.X ^ 2 - 4400 * Polynomial.X + 5625
  let Q : Polynomial (ZMod p) :=
    -730 * Polynomial.X ^ 4 - 500 * Polynomial.X ^ 3 + 2340 * Polynomial.X ^ 2 -
      125 * Polynomial.X + 284
  have hder : (curvePoly45 (ZMod p)).derivative =
      5 * (5 * Polynomial.X ^ 4 - 15 * Polynomial.X ^ 2 + 4) := by
    simp only [curvePoly45, polyF45, Polynomial.derivative_mul, Polynomial.derivative_add,
      Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_X,
      Polynomial.derivative_ofNat, Nat.cast_ofNat, map_ofNat]; ring
  have hpoly : P * curvePoly45 (ZMod p) +
      Q * (5 * (5 * Polynomial.X ^ 4 - 15 * Polynomial.X ^ 2 + 4)) =
      Polynomial.C (5 * 29261 : ZMod p) := by
    simp only [P, Q, curvePoly45, polyF45, map_mul, map_ofNat]; ring
  refine ⟨Polynomial.C (5 * 29261 : ZMod p)⁻¹ * P, Polynomial.C (5 * 29261 : ZMod p)⁻¹ * Q, ?_⟩
  have h1 : Polynomial.C (5 * 29261 : ZMod p)⁻¹ * Polynomial.C (5 * 29261 : ZMod p) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (mul_ne_zero h5.out h29261_ne), map_one]
  rw [hder]; linear_combination h1 + Polynomial.C (5 * 29261 : ZMod p)⁻¹ * hpoly

/-- Product of conjugate Mumford ideals equals the principal ideal `(a)`. -/
theorem s45_mum_mul_conj (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (a b : Polynomial (ZMod p)) (hdvd : a ∣ curvePoly45 (ZMod p) - b ^ 2) :
    j45MumfordIdeal a b * j45MumfordIdeal a (-b) = Ideal.span {⟨a, 0⟩} := by
  rcases hdvd with ⟨c, hc⟩
  apply le_antisymm
  · simp only [j45MumfordIdeal, Ideal.span_mul_span, Ideal.span_le]
    rintro z ⟨x, hx, y, hy, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · refine ⟨⟨c, 0⟩, QuadraticAlgebra.ext ?_ (by simp)⟩
      simp only [QuadraticAlgebra.re_mul, mul_one, neg_neg, mul_zero, add_zero]
      rw [neg_mul, ← sq]; linear_combination hc
  · rw [Ideal.span_singleton_le_iff_mem]
    have memM : ∀ {x y : CoordRing45 (ZMod p)},
        x = ⟨a, 0⟩ ∨ x = ⟨-b, 1⟩ → y = ⟨a, 0⟩ ∨ y = ⟨- -b, 1⟩ →
        x * y ∈ j45MumfordIdeal a b * j45MumfordIdeal a (-b) := fun hx hy =>
      Ideal.mul_mem_mul (Ideal.subset_span hx) (Ideal.subset_span hy)
    have hm_a : (⟨a * a, 0⟩ : CoordRing45 (ZMod p)) ∈
        j45MumfordIdeal a b * j45MumfordIdeal a (-b) := by
      convert memM (Or.inl rfl) (Or.inl rfl) using 1; apply QuadraticAlgebra.ext <;> simp
    have hm_2b : (⟨2 * b * a, 0⟩ : CoordRing45 (ZMod p)) ∈
        j45MumfordIdeal a b * j45MumfordIdeal a (-b) := by
      convert Ideal.sub_mem _ (memM (Or.inl rfl) (Or.inr rfl))
        (memM (Or.inr rfl) (Or.inl rfl)) using 1
      apply QuadraticAlgebra.ext <;> simp; ring
    have hm_c : (⟨c * a, 0⟩ : CoordRing45 (ZMod p)) ∈
        j45MumfordIdeal a b * j45MumfordIdeal a (-b) := by
      convert memM (Or.inr rfl) (Or.inr rfl) using 1
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_mul, mul_one, neg_neg, neg_mul]
        rw [← sq]; linear_combination -hc
      · simp
    set g1 := EuclideanDomain.gcd (2 * b) c
    set g := EuclideanDomain.gcd a g1
    have hga : g ∣ a := EuclideanDomain.gcd_dvd_left a g1
    have hg2b : g ∣ 2 * b :=
      dvd_trans (EuclideanDomain.gcd_dvd_right a g1) (EuclideanDomain.gcd_dvd_left (2 * b) c)
    have hgc : g ∣ c :=
      dvd_trans (EuclideanDomain.gcd_dvd_right a g1) (EuclideanDomain.gcd_dvd_right (2 * b) c)
    have hgb : g ∣ b := by
      rcases hg2b with ⟨q, hq⟩
      refine ⟨Polynomial.C (2 : ZMod p)⁻¹ * q, ?_⟩
      have h2c : Polynomial.C (2 : ZMod p)⁻¹ * (2 : Polynomial (ZMod p)) = 1 := by
        rw [← Polynomial.C_ofNat, ← map_mul, inv_mul_cancel₀ h2, map_one]
      calc b = Polynomial.C (2 : ZMod p)⁻¹ * (2 * b) := by rw [← mul_assoc, h2c, one_mul]
        _ = g * (Polynomial.C (2 : ZMod p)⁻¹ * q) := by rw [hq]; ring
    have hF_eq : curvePoly45 (ZMod p) = b ^ 2 + a * c := by linear_combination hc
    have hgF : g ∣ curvePoly45 (ZMod p) :=
      hF_eq ▸ dvd_add (dvd_pow hgb (by norm_num)) (dvd_mul_of_dvd_left hga c)
    have hgFp : g ∣ (curvePoly45 (ZMod p)).derivative := by
      rw [hF_eq, Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_mul]
      simpa only [Nat.cast_ofNat] using dvd_add
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by simpa using hgb) _) _)
        (dvd_add (dvd_mul_of_dvd_right hgc _) (dvd_mul_of_dvd_left hga _))
    rcases s45_F_bezout p hp with ⟨A, B, hAB⟩
    rcases (hAB ▸ dvd_add (dvd_mul_of_dvd_right hgF A) (dvd_mul_of_dvd_right hgFp B) : g ∣ 1)
      with ⟨u, hu⟩
    have h1_comb : (u * EuclideanDomain.gcdA a g1) * a +
        (u * EuclideanDomain.gcdB a g1 * EuclideanDomain.gcdA (2 * b) c) * (2 * b) +
        (u * EuclideanDomain.gcdB a g1 * EuclideanDomain.gcdB (2 * b) c) * c = 1 := by
      have hbez1 := EuclideanDomain.gcd_eq_gcd_ab (2 * b) c
      have hbez := EuclideanDomain.gcd_eq_gcd_ab a g1
      linear_combination u * (-hbez) + u * EuclideanDomain.gcdB a g1 * (-hbez1) - hu
    convert Ideal.add_mem _ (Ideal.add_mem _
        (Ideal.mul_mem_left _ (⟨u * EuclideanDomain.gcdA a g1, 0⟩ : CoordRing45 (ZMod p)) hm_a)
        (Ideal.mul_mem_left _
          (⟨u * EuclideanDomain.gcdB a g1 * EuclideanDomain.gcdA (2 * b) c, 0⟩ :
            CoordRing45 (ZMod p)) hm_2b))
      (Ideal.mul_mem_left _
        (⟨u * EuclideanDomain.gcdB a g1 * EuclideanDomain.gcdB (2 * b) c, 0⟩ :
          CoordRing45 (ZMod p)) hm_c) using 1
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, mul_zero, add_zero]
      linear_combination -a * h1_comb
    · simp

/-- Invertible fractional ideal for a valid Mumford pair `(a, b)`. -/
noncomputable def s45MumUnit (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (a b : Polynomial (ZMod p)) (ha : a ≠ 0) (hdvd : a ∣ curvePoly45 (ZMod p) - b ^ 2) :
    (FractionalIdeal (nonZeroDivisors (CoordRing45 (ZMod p)))
      (FractionRing (CoordRing45 (ZMod p))))ˣ :=
  Units.mkOfMulEqOne
    (j45MumfordIdeal a b : FractionalIdeal (nonZeroDivisors (CoordRing45 (ZMod p)))
      (FractionRing (CoordRing45 (ZMod p))))
    (FractionalIdeal.spanSingleton (nonZeroDivisors (CoordRing45 (ZMod p)))
        (algebraMap (CoordRing45 (ZMod p)) (FractionRing (CoordRing45 (ZMod p))) ⟨a, 0⟩)⁻¹ *
      (j45MumfordIdeal a (-b) : FractionalIdeal (nonZeroDivisors (CoordRing45 (ZMod p)))
        (FractionRing (CoordRing45 (ZMod p)))))
    (by
      have hamap : algebraMap (CoordRing45 (ZMod p)) (FractionRing (CoordRing45 (ZMod p))) ⟨a, 0⟩ ≠
          0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (s45_re_zero_ne ha)
      rw [mul_left_comm, ← FractionalIdeal.coeIdeal_mul, s45_mum_mul_conj p hp h2 a b hdvd,
        FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton,
        inv_mul_cancel₀ hamap, FractionalIdeal.spanSingleton_one])

/-- Class in `J45 (ZMod p)` represented by a Mumford pair `(a, b)`. -/
noncomputable def s45MumClass (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (a b : Polynomial (ZMod p)) (ha : a ≠ 0) (hdvd : a ∣ curvePoly45 (ZMod p) - b ^ 2) :
    J45 (ZMod p) :=
  Additive.ofMul (ClassGroup.mk _ (s45MumUnit p hp h2 a b ha hdvd))

/-- Map a concrete `Sieve45Div` into `J45 (ZMod p)` when valid, `0` otherwise. -/
noncomputable def s45ToJ (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0) (d : Sieve45Div) :
    J45 (ZMod p) :=
  @dite _ (s45Valid p d) (Classical.propDecidable _)
    (fun h => s45MumClass p hp h2 (s45DivA p d) (s45DivB p d)
      (s45_divA_ne p d) (s45_valid_dvd p d h))
    (fun _ => 0)

theorem s45_toJ_eq (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (d : Sieve45Div) (h : s45Valid p d) :
    s45ToJ p hp h2 d = s45MumClass p hp h2 (s45DivA p d) (s45DivB p d)
      (s45_divA_ne p d) (s45_valid_dvd p d h) := dif_pos h

theorem s45_mumClass_classOf (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (a b : Polynomial (ZMod p)) (ha : a ≠ 0) (hd : a ∣ curvePoly45 (ZMod p) - b ^ 2) :
    j45ClassOfIdeal (s45MumClass p hp h2 a b ha hd) (j45MumfordIdeal a b) :=
  ⟨s45MumUnit p hp h2 a b ha hd, rfl, rfl⟩

private theorem s45MumUnit_coe (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (a b : Polynomial (ZMod p)) (ha : a ≠ 0) (hd : a ∣ curvePoly45 (ZMod p) - b ^ 2) :
    ((s45MumUnit p hp h2 a b ha hd : (FI45 p)ˣ) : FI45 p) =
      (j45MumfordIdeal a b : Ideal (CoordRing45 (ZMod p))) := rfl

theorem s45_mumClass_eq_of_ideal (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (a1 b1 a2 b2 : Polynomial (ZMod p)) ha1 hd1 ha2 hd2
    (hid : j45MumfordIdeal a1 b1 = j45MumfordIdeal a2 b2) :
    s45MumClass p hp h2 a1 b1 ha1 hd1 = s45MumClass p hp h2 a2 b2 ha2 hd2 :=
  congrArg (fun u => Additive.ofMul (ClassGroup.mk _ u)) (Units.ext (by
    rw [s45MumUnit_coe, s45MumUnit_coe, hid]))

theorem s45_mumClass_zero (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0) :
    s45MumClass p hp h2 1 0 one_ne_zero (one_dvd _) = 0 := by
  refine congrArg Additive.ofMul ((ClassGroup.mk_eq_one_of_coe_ideal (s45MumUnit_coe ..)).mpr ?_)
  refine ⟨1, one_ne_zero, le_antisymm (by rw [Ideal.span_singleton_one]; exact le_top) ?_⟩
  rw [Ideal.span_singleton_le_iff_mem]
  exact Ideal.subset_span (Set.mem_insert_iff.mpr (Or.inl (QuadraticAlgebra.ext
    (by simp [QuadraticAlgebra.re_one]) (by simp [QuadraticAlgebra.im_one]))))

theorem s45_toJ_zero (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0) :
    s45ToJ p hp h2 s45Zero = 0 := by
  rw [s45_toJ_eq p hp h2 s45Zero trivial]; exact s45_mumClass_zero p hp h2

theorem s45_mumClass_scale (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (c : ZMod p) (a b : Polynomial (ZMod p)) (hc : c ≠ 0)
    (ha1 : Polynomial.C c * a ≠ 0) (hd1 : Polynomial.C c * a ∣ curvePoly45 (ZMod p) - b ^ 2)
    (ha2 : a ≠ 0) (hd2 : a ∣ curvePoly45 (ZMod p) - b ^ 2) :
    s45MumClass p hp h2 (Polynomial.C c * a) b ha1 hd1 = s45MumClass p hp h2 a b ha2 hd2 := by
  apply s45_mumClass_eq_of_ideal; dsimp only [j45MumfordIdeal]
  apply le_antisymm <;> rw [Ideal.span_le] <;> rintro _ (rfl | rfl)
  · rw [show (⟨Polynomial.C c * a, 0⟩ : CoordRing45 (ZMod p)) = ⟨Polynomial.C c, 0⟩ * ⟨a, 0⟩
      from QuadraticAlgebra.ext (by simp) (by simp)]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
  · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · rw [show (⟨a, 0⟩ : CoordRing45 (ZMod p)) = ⟨Polynomial.C c⁻¹, 0⟩ * ⟨Polynomial.C c * a, 0⟩
      from QuadraticAlgebra.ext (by simp [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc]) (by simp)]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
  · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

theorem s45_mumClass_add_eq_zero_iff (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (a1 b1 a2 b2 : Polynomial (ZMod p))
    (ha1 : a1 ≠ 0) (hd1 : a1 ∣ curvePoly45 (ZMod p) - b1 ^ 2)
    (ha2 : a2 ≠ 0) (hd2 : a2 ∣ curvePoly45 (ZMod p) - b2 ^ 2) :
    s45MumClass p hp h2 a1 b1 ha1 hd1 + s45MumClass p hp h2 a2 b2 ha2 hd2 = 0 ↔
      ∃ z : CoordRing45 (ZMod p), z ≠ 0 ∧
        j45MumfordIdeal a1 b1 * j45MumfordIdeal a2 b2 = Ideal.span {z} := by
  have hcoe : ((s45MumUnit p hp h2 a1 b1 ha1 hd1 * s45MumUnit p hp h2 a2 b2 ha2 hd2 : _) :
      FI45 p) = ((j45MumfordIdeal a1 b1 * j45MumfordIdeal a2 b2 :
        Ideal (CoordRing45 (ZMod p))) : FI45 p) := by
    rw [Units.val_mul, s45MumUnit_coe, s45MumUnit_coe, ← FractionalIdeal.coeIdeal_mul]
  dsimp only [s45MumClass]
  rw [← ClassGroup.mk_eq_one_of_coe_ideal hcoe]
  exact ⟨fun hz => Additive.ofMul.injective (by rwa [map_mul]),
    fun h1 => by rw [map_mul] at h1; have h := congrArg Additive.ofMul h1; exact h⟩

theorem s45_mumClass_neg (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (a b : Polynomial (ZMod p)) (ha : a ≠ 0) (hd1 : a ∣ curvePoly45 (ZMod p) - b ^ 2)
    (hd2 : a ∣ curvePoly45 (ZMod p) - (-b) ^ 2) :
    s45MumClass p hp h2 a (-b) ha hd2 = -(s45MumClass p hp h2 a b ha hd1) := by
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact (s45_mumClass_add_eq_zero_iff p hp h2 a b a (-b) ha hd1 ha hd2).mpr
    ⟨⟨a, 0⟩, s45_re_zero_ne ha, s45_mum_mul_conj p hp h2 a b hd1⟩

theorem s45_mumClass_add3_eq_zero (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (a1 b1 a2 b2 a3 b3 : Polynomial (ZMod p))
    (ha1 : a1 ≠ 0) (hd1 : a1 ∣ curvePoly45 (ZMod p) - b1 ^ 2)
    (ha2 : a2 ≠ 0) (hd2 : a2 ∣ curvePoly45 (ZMod p) - b2 ^ 2)
    (ha3 : a3 ≠ 0) (hd3 : a3 ∣ curvePoly45 (ZMod p) - b3 ^ 2)
    (z : CoordRing45 (ZMod p)) (hz : z ≠ 0)
    (hsp : j45MumfordIdeal a1 b1 * j45MumfordIdeal a2 b2 * j45MumfordIdeal a3 b3 =
      Ideal.span {z}) :
    s45MumClass p hp h2 a1 b1 ha1 hd1 + s45MumClass p hp h2 a2 b2 ha2 hd2 +
      s45MumClass p hp h2 a3 b3 ha3 hd3 = 0 := by
  have hcoe : ((s45MumUnit p hp h2 a1 b1 ha1 hd1 * s45MumUnit p hp h2 a2 b2 ha2 hd2 *
      s45MumUnit p hp h2 a3 b3 ha3 hd3 : _) : FI45 p) =
      ((j45MumfordIdeal a1 b1 * j45MumfordIdeal a2 b2 * j45MumfordIdeal a3 b3 :
        Ideal (CoordRing45 (ZMod p))) : FI45 p) := by
    rw [Units.val_mul, Units.val_mul, s45MumUnit_coe, s45MumUnit_coe, s45MumUnit_coe,
      ← FractionalIdeal.coeIdeal_mul, ← FractionalIdeal.coeIdeal_mul]
  dsimp only [s45MumClass]
  have h1 := (ClassGroup.mk_eq_one_of_coe_ideal hcoe).mpr ⟨z, hz, hsp⟩
  rw [map_mul, map_mul] at h1; have h2 := congrArg Additive.ofMul h1; exact h2

private theorem s45_mum2_norm (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    {a1 b1 a2 b2 : Polynomial (ZMod p)}
    (hd1 : a1 ∣ curvePoly45 (ZMod p) - b1 ^ 2)
    (hd2 : a2 ∣ curvePoly45 (ZMod p) - b2 ^ 2) :
    (j45MumfordIdeal a1 b1 * j45MumfordIdeal a2 b2) *
      Ideal.map (s45ConjRing p) (j45MumfordIdeal a1 b1 * j45MumfordIdeal a2 b2) =
      Ideal.span {⟨a1 * a2, 0⟩} := by
  rw [Ideal.map_mul, s45_conj_mum, s45_conj_mum, s45_ideal_swap4,
    s45_mum_mul_conj p hp h2 a1 b1 hd1, s45_mum_mul_conj p hp h2 a2 b2 hd2, s45_span_re_mul]

theorem s45_mumClass_add_of_ideal (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (a1 b1 a2 b2 y : Polynomial (ZMod p))
    (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0)
    (hd1 : a1 ∣ curvePoly45 (ZMod p) - b1 ^ 2) (hd2 : a2 ∣ curvePoly45 (ZMod p) - b2 ^ 2)
    (hd12 : a1 * a2 ∣ curvePoly45 (ZMod p) - y ^ 2)
    (hid : j45MumfordIdeal a1 b1 * j45MumfordIdeal a2 b2 = j45MumfordIdeal (a1 * a2) y) :
    s45MumClass p hp h2 (a1 * a2) y (mul_ne_zero ha1 ha2) hd12 =
      s45MumClass p hp h2 a1 b1 ha1 hd1 + s45MumClass p hp h2 a2 b2 ha2 hd2 := by
  have hzero3 : s45MumClass p hp h2 a1 b1 ha1 hd1 + s45MumClass p hp h2 a2 b2 ha2 hd2 +
      s45MumClass p hp h2 (a1 * a2) (-y) (mul_ne_zero ha1 ha2)
        (by simpa [neg_sq] using hd12) = 0 :=
    s45_mumClass_add3_eq_zero p hp h2 a1 b1 a2 b2 (a1 * a2) (-y) ha1 hd1 ha2 hd2
      (mul_ne_zero ha1 ha2) (by simpa [neg_sq] using hd12) ⟨a1 * a2, 0⟩
      (s45_re_zero_ne (mul_ne_zero ha1 ha2)) (by rw [hid, s45_mum_mul_conj p hp h2 _ _ hd12])
  rw [s45_mumClass_neg p hp h2 (a1 * a2) y (mul_ne_zero ha1 ha2) hd12] at hzero3
  exact (eq_of_sub_eq_zero (by rw [← hzero3]; abel)).symm

/-- Ideal equality for two divisors summed to `(a1 * a2, y)` via CRT congruences. -/
theorem s45_mum_mul_ideal_eq_of_dvd (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (a1 b1 a2 b2 y : Polynomial (ZMod p)) (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0)
    (hd1 : a1 ∣ curvePoly45 (ZMod p) - b1 ^ 2) (hd2 : a2 ∣ curvePoly45 (ZMod p) - b2 ^ 2)
    (hy1 : a1 ∣ y - b1) (hy2 : a2 ∣ y - b2) (hd12 : a1 * a2 ∣ curvePoly45 (ZMod p) - y ^ 2) :
    j45MumfordIdeal a1 b1 * j45MumfordIdeal a2 b2 = j45MumfordIdeal (a1 * a2) y := by
  have hle : j45MumfordIdeal a1 b1 * j45MumfordIdeal a2 b2 ≤ j45MumfordIdeal (a1 * a2) y := by
    dsimp only [j45MumfordIdeal]; rw [Ideal.span_mul_span, Ideal.span_le]
    rintro z ⟨x, hx, w, hw, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hw
    rcases hx with rfl | rfl <;> rcases hw with rfl | rfl
    · exact s45_mem_mum (u := 1) (v := 0) (QuadraticAlgebra.ext (by simp) (by simp))
    · rcases hy2 with ⟨q2, hq2⟩
      exact s45_mem_mum (u := q2) (v := a1) (QuadraticAlgebra.ext
        (by simp [QuadraticAlgebra.re_add]; linear_combination a1 * hq2) (by simp))
    · rcases hy1 with ⟨q1, hq1⟩
      exact s45_mem_mum (u := q1) (v := a2) (QuadraticAlgebra.ext
        (by simp [QuadraticAlgebra.re_add]; linear_combination a2 * hq1) (by simp))
    · rcases hy1 with ⟨q1, hq1⟩; rcases hy2 with ⟨q2, hq2⟩; rcases hd12 with ⟨c12, hc12⟩
      exact s45_mem_mum (u := c12 + q1 * q2) (v := -(b1 + b2)) (QuadraticAlgebra.ext
        (by simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, mul_zero, add_zero,
              mul_one, neg_mul]; linear_combination hc12 + (y - b2) * hq1 + (a1 * q1) * hq2)
        (by simp; ring))
  exact s45_master_eq p _ _ ⟨a1 * a2, 0⟩ (s45_re_zero_ne (mul_ne_zero ha1 ha2)) hle
    (s45_mum2_norm p hp h2 hd1 hd2) (by rw [s45_conj_mum]; exact s45_mum_mul_conj p hp h2 _ _ hd12)

/-- Injectivity of reduced degree `≤ 2` Mumford representations in `J45 (ZMod p)`. -/
theorem s45_mum_inj (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (a1 b1 a2 b2 : Polynomial (ZMod p))
    (ha1 : a1 ≠ 0) (hd1 : a1 ∣ curvePoly45 (ZMod p) - b1 ^ 2)
    (ha2 : a2 ≠ 0) (hd2 : a2 ∣ curvePoly45 (ZMod p) - b2 ^ 2)
    (hm1 : a1.Monic) (hm2 : a2.Monic) (hdeg1 : a1.natDegree ≤ 2) (hdeg2 : a2.natDegree ≤ 2)
    (hb1 : (a1 = 1 ∧ b1 = 0) ∨ b1.natDegree < a1.natDegree)
    (hb2 : (a2 = 1 ∧ b2 = 0) ∨ b2.natDegree < a2.natDegree)
    (heq : s45MumClass p hp h2 a1 b1 ha1 hd1 = s45MumClass p hp h2 a2 b2 ha2 hd2) :
    a1 = a2 ∧ b1 = b2 := by
  have hdegF := s45_degF p
  have hFne : curvePoly45 (ZMod p) ≠ 0 := s45_curvePoly_ne p
  have hd2_neg : a2 ∣ curvePoly45 (ZMod p) - (-b2) ^ 2 := by simpa [neg_sq] using hd2
  have hzero :
      s45MumClass p hp h2 a1 b1 ha1 hd1 + s45MumClass p hp h2 a2 (-b2) ha2 hd2_neg = 0 := by
    rw [s45_mumClass_neg p hp h2 a2 b2 ha2 hd2 hd2_neg, heq, add_neg_cancel]
  rcases (s45_mumClass_add_eq_zero_iff p hp h2 a1 b1 a2 (-b2) ha1 hd1 ha2 hd2_neg).mp hzero with
    ⟨z, hz_ne, hz_eq⟩
  have hnorm_eq : Ideal.span {(⟨a1 * a2, 0⟩ : CoordRing45 (ZMod p))} =
      Ideal.span {(⟨z.re ^ 2 - curvePoly45 (ZMod p) * z.im ^ 2, 0⟩ : CoordRing45 (ZMod p))} := by
    have h := s45_mum2_norm p hp h2 hd1 hd2_neg
    rw [hz_eq, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_mul_span_singleton,
      show z * s45ConjRing p z = ⟨z.re ^ 2 - curvePoly45 (ZMod p) * z.im ^ 2, 0⟩ from
        QuadraticAlgebra.ext (by simp [s45ConjRing_apply, sq]; ring)
          (by simp [s45ConjRing_apply]; ring)] at h
    exact h.symm
  have hassoc : ∃ c : ZMod p, c ≠ 0 ∧ z.re ^ 2 - curvePoly45 (ZMod p) * z.im ^ 2 =
      Polynomial.C c * (a1 * a2) := by
    rcases Ideal.mem_span_singleton.mp
      (hnorm_eq ▸ Ideal.subset_span (Set.mem_singleton _)) with ⟨q2, hq2⟩
    rcases Ideal.mem_span_singleton.mp
      (hnorm_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _)) with ⟨q1, hq1⟩
    have hre1 : z.re ^ 2 - curvePoly45 (ZMod p) * z.im ^ 2 = a1 * a2 * q1.re := by
      simpa [QuadraticAlgebra.re_mul] using congrArg QuadraticAlgebra.re hq1
    have hre2 : a1 * a2 = (z.re ^ 2 - curvePoly45 (ZMod p) * z.im ^ 2) * q2.re := by
      simpa [QuadraticAlgebra.re_mul] using congrArg QuadraticAlgebra.re hq2
    have hq12 : q1.re * q2.re = 1 :=
      mul_left_cancel₀ (mul_ne_zero ha1 ha2) (by linear_combination -hre2 - q2.re * hre1)
    have hq1_ne : q1.re ≠ 0 := fun h0 => by simp [h0] at hq12
    have hq2_ne : q2.re ≠ 0 := fun h0 => by simp [h0] at hq12
    have hdeg_q1 : q1.re.natDegree = 0 := by
      have := congrArg Polynomial.natDegree hq12
      rw [Polynomial.natDegree_mul hq1_ne hq2_ne, Polynomial.natDegree_one] at this; omega
    set c0 : ZMod p := q1.re.coeff 0
    have hq1_c : q1.re = Polynomial.C c0 := Polynomial.eq_C_of_natDegree_eq_zero hdeg_q1
    refine ⟨c0, fun h0 => hq1_ne (by rw [hq1_c, h0, map_zero]), ?_⟩
    rw [hre1, hq1_c]; ring
  rcases hassoc with ⟨c, hc_ne, hnorm_poly⟩
  have hzim0 : z.im = 0 := by
    by_contra hq0
    have hrhs_deg : (Polynomial.C c * (a1 * a2)).natDegree ≤ 4 := by
      rw [Polynomial.natDegree_C_mul hc_ne, Polynomial.natDegree_mul ha1 ha2]; omega
    have h2d : (curvePoly45 (ZMod p) * z.im ^ 2).natDegree = 5 + 2 * z.im.natDegree := by
      rw [Polynomial.natDegree_mul hFne (pow_ne_zero 2 hq0), Polynomial.natDegree_pow, hdegF]
    have hdiff_deg : (z.re ^ 2 - curvePoly45 (ZMod p) * z.im ^ 2).natDegree ≥ 5 := by
      by_cases hre0 : z.re = 0
      · rw [hre0, zero_pow (by norm_num), zero_sub, Polynomial.natDegree_neg, h2d]; omega
      · have h1d : (z.re ^ 2).natDegree = 2 * z.re.natDegree := Polynomial.natDegree_pow _ _
        have hne_d : (z.re ^ 2).natDegree ≠ (curvePoly45 (ZMod p) * z.im ^ 2).natDegree := by omega
        rw [sub_eq_add_neg]
        rcases lt_or_gt_of_ne hne_d with hlt | hgt
        · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by rwa [Polynomial.natDegree_neg]),
            Polynomial.natDegree_neg, h2d]; omega
        · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rwa [Polynomial.natDegree_neg])]
          omega
    rw [hnorm_poly] at hdiff_deg; omega
  have hz_eq_re : z = ⟨z.re, 0⟩ := QuadraticAlgebra.ext rfl hzim0
  have hzre_ne : z.re ≠ 0 := fun h0 => hz_ne (QuadraticAlgebra.ext h0 hzim0)
  have hz_im {w : CoordRing45 (ZMod p)} (hw : w ∈ Ideal.span {z}) : z.re ∣ w.im := by
    rcases Ideal.mem_span_singleton.mp hw with ⟨q, hq⟩
    rw [hz_eq_re] at hq
    exact ⟨q.im, by simpa [QuadraticAlgebra.im_mul] using congrArg QuadraticAlgebra.im hq⟩
  have h_im_l : (⟨a1, 0⟩ * ⟨- -b2, 1⟩ : CoordRing45 (ZMod p)).im = a1 := by simp
  have h_im_r : (⟨-b1, 1⟩ * ⟨a2, 0⟩ : CoordRing45 (ZMod p)).im = a2 := by simp
  have hz_dvd_a1 : z.re ∣ a1 := h_im_l ▸ hz_im (hz_eq ▸ Ideal.mul_mem_mul
    (Ideal.subset_span (Set.mem_insert _ _))
    (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have hz_dvd_a2 : z.re ∣ a2 := h_im_r ▸ hz_im (hz_eq ▸ Ideal.mul_mem_mul
    (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    (Ideal.subset_span (Set.mem_insert _ _)))
  have hdeg_z1 := Polynomial.natDegree_le_of_dvd hz_dvd_a1 ha1
  have hdeg_z2 := Polynomial.natDegree_le_of_dvd hz_dvd_a2 ha2
  have hdeg_sum : 2 * z.re.natDegree = a1.natDegree + a2.natDegree := by
    rw [hzim0, zero_pow (by norm_num), mul_zero, sub_zero] at hnorm_poly
    have := congrArg Polynomial.natDegree hnorm_poly
    rwa [Polynomial.natDegree_pow, Polynomial.natDegree_C_mul hc_ne,
      Polynomial.natDegree_mul ha1 ha2] at this
  rcases hz_dvd_a1 with ⟨u1, hu1⟩; rcases hz_dvd_a2 with ⟨u2, hu2⟩
  have hu1_ne : u1 ≠ 0 := fun h0 => ha1 (by rw [hu1, h0, mul_zero])
  have hu2_ne : u2 ≠ 0 := fun h0 => ha2 (by rw [hu2, h0, mul_zero])
  have hu1_deg : u1.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hu1; rw [Polynomial.natDegree_mul hzre_ne hu1_ne] at this
    omega
  have hu2_deg : u2.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hu2; rw [Polynomial.natDegree_mul hzre_ne hu2_ne] at this
    omega
  have ha1_eq_a2 : a1 = a2 := by
    have hlc1 := congrArg Polynomial.leadingCoeff hu1
    have hlc2 := congrArg Polynomial.leadingCoeff hu2
    rw [hm1.leadingCoeff, Polynomial.leadingCoeff_mul] at hlc1
    rw [hm2.leadingCoeff, Polynomial.leadingCoeff_mul] at hlc2
    have hlc_u :=
      mul_left_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hzre_ne) (hlc1.symm.trans hlc2)
    have hu_eq : u1 = u2 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hu1_deg,
        Polynomial.eq_C_of_natDegree_eq_zero hu2_deg]
      rw [Polynomial.leadingCoeff, hu1_deg, Polynomial.leadingCoeff, hu2_deg] at hlc_u
      rw [hlc_u]
    rw [hu1, hu2, hu_eq]
  subst ha1_eq_a2; refine ⟨rfl, ?_⟩
  have ha1_dvd_diff : a1 ∣ b2 - b1 := by
    have hzd := hz_im (hz_eq ▸ Ideal.mul_mem_mul
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    simp only [QuadraticAlgebra.im_mul, one_mul, mul_one, neg_neg] at hzd
    rcases hzd with ⟨q, hq⟩
    set c0u : ZMod p := u1.coeff 0
    have hu1_c : u1 = Polynomial.C c0u := Polynomial.eq_C_of_natDegree_eq_zero hu1_deg
    have hu1_cne : c0u ≠ 0 := fun h0 => hu1_ne (by rw [hu1_c, h0, map_zero])
    refine ⟨Polynomial.C c0u⁻¹ * q, ?_⟩
    rw [hu1, hu1_c]
    calc b2 - b1 = z.re * q := by linear_combination hq
      _ = z.re * (Polynomial.C c0u * Polynomial.C c0u⁻¹) * q := by
        rw [← map_mul, mul_inv_cancel₀ hu1_cne, map_one, mul_one]
      _ = z.re * Polynomial.C c0u * (Polynomial.C c0u⁻¹ * q) := by ring
  rcases hb1 with ⟨rfl, rfl⟩ | hlt1
  · rcases hb2 with ⟨_, rfl⟩ | hlt2 <;> [rfl; (simp at hlt2)]
  · rcases hb2 with ⟨rfl, _⟩ | hlt2
    · simp at hlt1
    · by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd ha1_dvd_diff (sub_ne_zero.mpr (Ne.symm hne))
      have hlt := lt_of_le_of_lt (Polynomial.natDegree_sub_le b2 b1) (max_lt hlt2 hlt1)
      omega

/-- Soundness of Cantor composition over `J45 (ZMod p)`. -/
theorem s45_comp_sound (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (a1 b1 a2 b2 d a1' a2' b12' s1 s2 s3 braw qb a b : Polynomial (ZMod p))
    (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (hd : d ≠ 0)
    (hd1 : a1 ∣ curvePoly45 (ZMod p) - b1 ^ 2) (hd2 : a2 ∣ curvePoly45 (ZMod p) - b2 ^ 2)
    (hbez : s1 * a1 + s2 * a2 + s3 * (b1 + b2) = d)
    (ha1' : d * a1' = a1) (ha2' : d * a2' = a2) (hb12' : d * b12' = b1 + b2) (ha_eq : a = a1' * a2')
    (hbraw : d * braw = s1 * a1 * b2 + s2 * a2 * b1 + s3 * (b1 * b2 + curvePoly45 (ZMod p)))
    (hqb : qb * a + b = braw) :
    ∃ (ha : a ≠ 0) (hdvd : a ∣ curvePoly45 (ZMod p) - b ^ 2),
      s45MumClass p hp h2 a b ha hdvd =
        s45MumClass p hp h2 a1 b1 ha1 hd1 + s45MumClass p hp h2 a2 b2 ha2 hd2 := by
  rcases hd1 with ⟨c1, hc1⟩; rcases hd2 with ⟨c2, hc2⟩
  have ha_ne : a ≠ 0 := by
    rw [ha_eq]; exact mul_ne_zero (fun h0 => ha1 (by rw [← ha1', h0, mul_zero]))
      (fun h0 => ha2 (by rw [← ha2', h0, mul_zero]))
  have hda_eq : d ^ 2 * a = a1 * a2 := by rw [ha_eq]; linear_combination a1' * d * ha2' + a2 * ha1'
  have hdvd_sub : ∀ (aA bA cA sA aB bB sB aA' aB' : Polynomial (ZMod p)),
      curvePoly45 (ZMod p) - bA ^ 2 = aA * cA → sA * aA + sB * aB + s3 * (bA + bB) = d →
      d * aA' = aA → a = aA' * aB' →
      d * braw = sA * aA * bB + sB * aB * bA + s3 * (bA * bB + curvePoly45 (ZMod p)) →
      aA' ∣ b - bA := by
    intro aA bA cA sA aB bB sB aA' aB' hcA hbz haA' ha' hbr
    refine ⟨sA * (bB - bA) + s3 * cA - qb * aB', mul_left_cancel₀ hd ?_⟩
    have h1 : d * (braw - bA) = sA * aA * (bB - bA) + s3 * (curvePoly45 (ZMod p) - bA ^ 2) := by
      linear_combination hbr + bA * hbz
    rw [hcA] at h1
    calc d * (b - bA) = aA * (sA * (bB - bA) + s3 * cA) - d * (qb * a) := by
          linear_combination h1 + d * hqb
      _ = d * (aA' * (sA * (bB - bA) + s3 * cA - qb * aB')) := by
          rw [ha']; linear_combination -(sA * (bB - bA) + s3 * cA) * haA'
  have ha1'_dvd_b1 : a1' ∣ b - b1 :=
    hdvd_sub a1 b1 c1 s1 a2 b2 s2 a1' a2' hc1 hbez ha1' ha_eq hbraw
  have ha2'_dvd_b2 : a2' ∣ b - b2 :=
    hdvd_sub a2 b2 c2 s2 a1 b1 s1 a2' a1' hc2 (by linear_combination hbez) ha2'
      (by rw [ha_eq, mul_comm]) (by linear_combination hbraw)
  have hq3_d : (b1 * b2 + curvePoly45 (ZMod p)) - (b1 + b2) * b =
      d * a * (s1 * c2 + s2 * c1 + b12' * qb) := by
    apply mul_left_cancel₀ hd
    have h0 : d * (b1 * b2 + curvePoly45 (ZMod p)) - (b1 + b2) * (d * braw) =
        s1 * a1 * (curvePoly45 (ZMod p) - b2 ^ 2) + s2 * a2 * (curvePoly45 (ZMod p) - b1 ^ 2) := by
      linear_combination (b1 * b2 + curvePoly45 (ZMod p)) * (-hbez) - (b1 + b2) * hbraw
    rw [hc1, hc2] at h0
    linear_combination h0 - (b1 + b2) * d * hqb - (s1 * c2 + s2 * c1) * hda_eq - d * qb * a * hb12'
  have ha_dvd_Fb2 : a ∣ curvePoly45 (ZMod p) - b ^ 2 := by
    rcases ha1'_dvd_b1 with ⟨q1, hq1⟩; rcases ha2'_dvd_b2 with ⟨q2, hq2⟩
    refine ⟨d * (s1 * c2 + s2 * c1 + b12' * qb) - q1 * q2, ?_⟩
    have hprod : (b - b1) * (b - b2) = a * (q1 * q2) := by rw [hq1, hq2, ha_eq]; ring
    linear_combination hq3_d - hprod
  have hle : j45MumfordIdeal a1 b1 * j45MumfordIdeal a2 b2 ≤
      Ideal.span {⟨d, 0⟩} * j45MumfordIdeal a b := by
    dsimp only [j45MumfordIdeal]; rw [Ideal.span_mul_span, Ideal.span_le]
    rintro z ⟨x, hx, y, hy, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    have mkMem {u v : Polynomial (ZMod p)} {w : CoordRing45 (ZMod p)}
        (hw : w = ⟨d, 0⟩ * (⟨u, 0⟩ * ⟨a, 0⟩ + ⟨v, 0⟩ * ⟨-b, 1⟩)) :
        w ∈ Ideal.span {(⟨d, 0⟩ : CoordRing45 (ZMod p))} *
          Ideal.span {(⟨a, 0⟩ : CoordRing45 (ZMod p)), ⟨-b, 1⟩} :=
      hw ▸ Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
        (s45_mem_mum (u := u) (v := v) rfl)
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · refine mkMem (u := d) (v := 0) (QuadraticAlgebra.ext ?_ (by simp))
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, mul_zero, zero_mul, add_zero]
      linear_combination -hda_eq
    · rcases ha2'_dvd_b2 with ⟨q2, hq2⟩
      refine mkMem (u := q2) (v := a1') (QuadraticAlgebra.ext ?_ ?_)
      · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, mul_zero, zero_mul, add_zero,
          mul_one]; rw [ha_eq]; linear_combination b2 * ha1' + d * a1' * hq2
      · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add, mul_zero, zero_mul, add_zero,
          mul_one]; linear_combination -ha1'
    · rcases ha1'_dvd_b1 with ⟨q1, hq1⟩
      refine mkMem (u := q1) (v := a2') (QuadraticAlgebra.ext ?_ ?_)
      · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, mul_zero, zero_mul, add_zero,
          mul_one]; rw [ha_eq]; linear_combination b1 * ha2' + d * a2' * hq1
      · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add, mul_zero, zero_mul, add_zero,
          mul_one]; linear_combination -ha2'
    · refine mkMem (u := s1 * c2 + s2 * c1 + b12' * qb) (v := -b12') (QuadraticAlgebra.ext ?_ ?_)
      · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, mul_zero, zero_mul, add_zero,
          mul_one, neg_mul]; linear_combination hq3_d - b * hb12'
      · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add, mul_zero, zero_mul, add_zero,
          mul_one]; linear_combination hb12'
  have hid_eq : j45MumfordIdeal a1 b1 * j45MumfordIdeal a2 b2 =
      Ideal.span {⟨d, 0⟩} * j45MumfordIdeal a b := by
    apply s45_master_eq p _ _ ⟨a1 * a2, 0⟩ (s45_re_zero_ne (mul_ne_zero ha1 ha2)) hle
      (s45_mum2_norm p hp h2 ⟨c1, hc1⟩ ⟨c2, hc2⟩)
    rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, s45_conj_mum,
      show s45ConjRing p ⟨d, 0⟩ = ⟨d, 0⟩ from
        QuadraticAlgebra.ext (by simp [s45ConjRing_apply]) (by simp [s45ConjRing_apply]),
      s45_ideal_swap4, s45_mum_mul_conj p hp h2 a b ha_dvd_Fb2, s45_span_re_mul, s45_span_re_mul]
    congr 2; exact QuadraticAlgebra.ext (by rw [← sq]; exact hda_eq) (by simp)
  refine ⟨ha_ne, ha_dvd_Fb2, ?_⟩
  have hzero := s45_mumClass_add3_eq_zero p hp h2 a1 b1 a2 b2 a (-b) ha1 ⟨c1, hc1⟩ ha2 ⟨c2, hc2⟩
    ha_ne (by simpa [neg_sq] using ha_dvd_Fb2) ⟨d * a, 0⟩ (s45_re_zero_ne (mul_ne_zero hd ha_ne))
    (by rw [hid_eq, mul_assoc, s45_mum_mul_conj p hp h2 a b ha_dvd_Fb2, s45_span_re_mul])
  rw [s45_mumClass_neg p hp h2 a b ha_ne ha_dvd_Fb2] at hzero
  exact (eq_of_sub_eq_zero (by rw [← hzero]; abel)).symm

/-- Soundness of Cantor reduction step over `J45 (ZMod p)`. -/
theorem s45_red_sound (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (a b ap qb2 bp : Polynomial (ZMod p)) (c : ZMod p)
    (hc : c ≠ 0) (ha : a ≠ 0) (hap : ap ≠ 0)
    (hF : a * (Polynomial.C c * ap) = curvePoly45 (ZMod p) - b ^ 2)
    (hbp : qb2 * ap + bp = -b) :
    ∃ (hd1 : a ∣ curvePoly45 (ZMod p) - b ^ 2) (hd2 : ap ∣ curvePoly45 (ZMod p) - bp ^ 2),
      s45MumClass p hp h2 ap bp hap hd2 = s45MumClass p hp h2 a b ha hd1 := by
  have hd1 : a ∣ curvePoly45 (ZMod p) - b ^ 2 := ⟨Polynomial.C c * ap, hF.symm⟩
  have hd2 : ap ∣ curvePoly45 (ZMod p) - bp ^ 2 :=
    ⟨Polynomial.C c * a + qb2 * (bp - b), by linear_combination -hF - (bp - b) * hbp⟩
  have hle : j45MumfordIdeal a b * j45MumfordIdeal ap (-bp) ≤ Ideal.span {⟨-b, 1⟩} := by
    dsimp only [j45MumfordIdeal]; rw [Ideal.span_mul_span, Ideal.span_le]
    rintro z ⟨x, hx, y, hy, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    have hcc : Polynomial.C c⁻¹ * Polynomial.C c = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hc, map_one]
    have h1 : Polynomial.C c⁻¹ * (curvePoly45 (ZMod p) - b ^ 2) = a * ap := by
      rw [← hF, mul_left_comm a, ← mul_assoc, hcc, one_mul]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · refine ⟨⟨Polynomial.C c⁻¹ * b, Polynomial.C c⁻¹⟩, QuadraticAlgebra.ext ?_ (by simp; ring)⟩
      simp only [QuadraticAlgebra.re_mul, mul_zero, add_zero, neg_mul, mul_one]
      rw [← h1]; ring
    · refine ⟨⟨a - qb2 * (Polynomial.C c⁻¹ * b), -(qb2 * Polynomial.C c⁻¹)⟩,
        QuadraticAlgebra.ext ?_ ?_⟩
      · simp only [QuadraticAlgebra.re_mul, mul_zero, add_zero, mul_one, neg_mul, neg_neg]
        linear_combination a * hbp + qb2 * h1
      · simp only [QuadraticAlgebra.im_mul, mul_zero, add_zero, mul_one, one_mul, neg_mul]; ring
    · exact ⟨⟨ap, 0⟩, rfl⟩
    · exact ⟨⟨- -bp, 1⟩, rfl⟩
  have hid_eq : j45MumfordIdeal a b * j45MumfordIdeal ap (-bp) = Ideal.span {⟨-b, 1⟩} := by
    apply s45_master_eq p _ _ ⟨a * ap, 0⟩ (s45_re_zero_ne (mul_ne_zero ha hap)) hle
      (s45_mum2_norm p hp h2 hd1 (by simpa [neg_sq] using hd2))
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_mul_span_singleton,
      show (⟨-b, 1⟩ : CoordRing45 (ZMod p)) * s45ConjRing p ⟨-b, 1⟩ =
          ⟨Polynomial.C (-c), 0⟩ * ⟨a * ap, 0⟩ from QuadraticAlgebra.ext (by
            simp only [s45ConjRing_apply, QuadraticAlgebra.re_mul, mul_zero, add_zero, neg_mul,
              mul_neg, neg_neg, mul_one, map_neg]; linear_combination hF)
        (by simp [s45ConjRing_apply])]
    exact Ideal.span_singleton_mul_left_unit (isUnit_iff_exists_inv.mpr
      ⟨⟨Polynomial.C (-c)⁻¹, 0⟩, QuadraticAlgebra.ext
        (by simp [← map_mul, mul_inv_cancel₀ hc, QuadraticAlgebra.re_one])
        (by simp [QuadraticAlgebra.im_one])⟩) ⟨a * ap, 0⟩
  refine ⟨hd1, hd2, ?_⟩
  have hzero : s45MumClass p hp h2 a b ha hd1 +
      s45MumClass p hp h2 ap (-bp) hap (by simpa [neg_sq] using hd2) = 0 :=
    (s45_mumClass_add_eq_zero_iff p hp h2 a b ap (-bp) ha hd1 hap
      (by simpa [neg_sq] using hd2)).mpr
      ⟨⟨-b, 1⟩, fun h0 => (one_ne_zero : (1 : Polynomial (ZMod p)) ≠ 0) (by
        simpa [QuadraticAlgebra.im_zero] using congrArg QuadraticAlgebra.im h0), hid_eq⟩
  rw [s45_mumClass_neg p hp h2 ap bp hap hd2] at hzero
  exact (eq_of_sub_eq_zero (by rw [← hzero]; abel)).symm

end SingmastersConjecture

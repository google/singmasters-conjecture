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

/-!
# Mordell–Weil Sieve Cantor Soundness: MumfordCore (Pillar 6)

Proves `sieve45_cantor_mumford_core`.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
/-- Cantor soundness component `sieve45_cantor_mumford_core`. -/
theorem sieve45_cantor_mumford_core (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0) :
    ∃ toClass : ∀ (a b : Polynomial (ZMod p)), a ≠ 0 →
        a ∣ curvePoly45 (ZMod p) - b ^ 2 → J45 (ZMod p),
      (∀ a b ha hd, j45ClassOfIdeal (toClass a b ha hd) (j45MumfordIdeal a b)) ∧
      (∀ a b, a ∣ curvePoly45 (ZMod p) - b ^ 2 →
        j45MumfordIdeal a b * j45MumfordIdeal a (-b) = Ideal.span {⟨a, 0⟩}) ∧
      (∀ a1 b1 a2 b2 ha1 hd1 ha2 hd2,
        j45MumfordIdeal a1 b1 = j45MumfordIdeal a2 b2 →
        toClass a1 b1 ha1 hd1 = toClass a2 b2 ha2 hd2) ∧
      (toClass 1 0 one_ne_zero (one_dvd _) = 0) ∧
      (∀ a b ha hd1 hd2, toClass a (-b) ha hd2 = -(toClass a b ha hd1)) ∧
      (∀ (c : ZMod p) (a b : Polynomial (ZMod p)), c ≠ 0 →
        ∀ (ha1 : Polynomial.C c * a ≠ 0) (hd1 : Polynomial.C c * a ∣ curvePoly45 (ZMod p) - b ^ 2)
          (ha2 : a ≠ 0) (hd2 : a ∣ curvePoly45 (ZMod p) - b ^ 2),
        toClass (Polynomial.C c * a) b ha1 hd1 = toClass a b ha2 hd2) ∧
      (∀ (a1 b1 a2 b2 : Polynomial (ZMod p))
        (ha1 : a1 ≠ 0) (hd1 : a1 ∣ curvePoly45 (ZMod p) - b1 ^ 2)
        (ha2 : a2 ≠ 0) (hd2 : a2 ∣ curvePoly45 (ZMod p) - b2 ^ 2),
        toClass a1 b1 ha1 hd1 + toClass a2 b2 ha2 hd2 = 0 ↔
          ∃ z : CoordRing45 (ZMod p), z ≠ 0 ∧
            j45MumfordIdeal a1 b1 * j45MumfordIdeal a2 b2 = Ideal.span {z}) ∧
      (∀ (a1 b1 a2 b2 a3 b3 : Polynomial (ZMod p))
        (ha1 : a1 ≠ 0) (hd1 : a1 ∣ curvePoly45 (ZMod p) - b1 ^ 2)
        (ha2 : a2 ≠ 0) (hd2 : a2 ∣ curvePoly45 (ZMod p) - b2 ^ 2)
        (ha3 : a3 ≠ 0) (hd3 : a3 ∣ curvePoly45 (ZMod p) - b3 ^ 2)
        (z : CoordRing45 (ZMod p)), z ≠ 0 →
        j45MumfordIdeal a1 b1 * j45MumfordIdeal a2 b2 * j45MumfordIdeal a3 b3 = Ideal.span {z} →
        toClass a1 b1 ha1 hd1 + toClass a2 b2 ha2 hd2 + toClass a3 b3 ha3 hd3 = 0) ∧
      (∀ a1 b1 a2 b2 y : Polynomial (ZMod p),
        ∀ (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0)
          (hd1 : a1 ∣ curvePoly45 (ZMod p) - b1 ^ 2)
          (hd2 : a2 ∣ curvePoly45 (ZMod p) - b2 ^ 2)
          (hd12 : a1 * a2 ∣ curvePoly45 (ZMod p) - y ^ 2),
        j45MumfordIdeal a1 b1 * j45MumfordIdeal a2 b2 = j45MumfordIdeal (a1 * a2) y →
        toClass (a1 * a2) y (mul_ne_zero ha1 ha2) hd12 =
          toClass a1 b1 ha1 hd1 + toClass a2 b2 ha2 hd2) :=
  by
  let s45MumIdeal {q : ℕ} [Fact q.Prime] (a b : Polynomial (ZMod q)) : Ideal (CoordRing45 (ZMod q))
      :=
    j45MumfordIdeal a b
  have s45_F_bezout (p : ℕ) (hp : Sieve45GoodPrime p)
      [Fact p.Prime] [h5 : Fact ((5 : ZMod p) ≠ 0)] :
      ∃ A B : Polynomial (ZMod p),
        A * curvePoly45 (ZMod p) + B * (curvePoly45 (ZMod p)).derivative = 1 := by
    rcases hp with ⟨hp_prime, _, _, hp29, hp1009⟩
    have h29261_ne : (29261 : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ 29261 := (ZMod.natCast_eq_zero_iff 29261 p).mp (by simpa using h0)
      have hfac : 29261 = 29 * 1009 := by norm_num
      rw [hfac] at hd
      rcases hp_prime.dvd_mul.mp hd with h1 | h1
      · exact hp29 ((Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp h1)
      · exact hp1009 ((Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp h1)
    have hder : (curvePoly45 (ZMod p)).derivative =
        5 * (5 * Polynomial.X ^ 4 - 15 * Polynomial.X ^ 2 + 4) := by
      simp only [curvePoly45, polyF45, Polynomial.derivative_mul, Polynomial.derivative_add,
        Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_X,
        Polynomial.derivative_ofNat, Nat.cast_ofNat, map_ofNat]
      ring
    have hc_ne : (5 * 29261 : ZMod p) ≠ 0 := mul_ne_zero h5.out h29261_ne
    refine ⟨Polynomial.C (5 * 29261 : ZMod p)⁻¹ *
        (3650 * Polynomial.X ^ 3 + 2500 * Polynomial.X ^ 2 - 4400 * Polynomial.X + 5625),
      Polynomial.C (5 * 29261 : ZMod p)⁻¹ *
        (-730 * Polynomial.X ^ 4 - 500 * Polynomial.X ^ 3 + 2340 * Polynomial.X ^ 2 -
          125 * Polynomial.X + 284), ?_⟩
    rw [hder]
    have hpoly : (3650 * Polynomial.X ^ 3 + 2500 * Polynomial.X ^ 2 - 4400 * Polynomial.X + 5625) *
          curvePoly45 (ZMod p) +
        (-730 * Polynomial.X ^ 4 - 500 * Polynomial.X ^ 3 + 2340 * Polynomial.X ^ 2 -
          125 * Polynomial.X + 284) * (5 * (5 * Polynomial.X ^ 4 - 15 * Polynomial.X ^ 2 + 4)) =
        Polynomial.C (5 * 29261 : ZMod p) := by
      simp only [curvePoly45, polyF45]
      rw [show Polynomial.C (5 * 29261 : ZMod p) = 5 * 29261 from by simp only [map_mul, map_ofNat]]
      ring
    calc _ = Polynomial.C (5 * 29261 : ZMod p)⁻¹ *
          ((3650 * Polynomial.X ^ 3 + 2500 * Polynomial.X ^ 2 - 4400 * Polynomial.X + 5625) *
            curvePoly45 (ZMod p) +
          (-730 * Polynomial.X ^ 4 - 500 * Polynomial.X ^ 3 + 2340 * Polynomial.X ^ 2 -
            125 * Polynomial.X + 284) * (5 * (5 * Polynomial.X ^ 4 - 15 * Polynomial.X ^ 2 +
              4))) := by ring
      _ = Polynomial.C (5 * 29261 : ZMod p)⁻¹ * Polynomial.C (5 * 29261 : ZMod p) := by rw [hpoly]
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hc_ne, map_one]
  have s45_mum_mul_conj
      (a b : Polynomial (ZMod p)) (hdvd : a ∣ curvePoly45 (ZMod p) - b ^ 2) :
      s45MumIdeal a b * s45MumIdeal a (-b) = Ideal.span {⟨a, 0⟩} := by
    rcases hdvd with ⟨c, hc⟩
    apply le_antisymm
    · simp only [s45MumIdeal, j45MumfordIdeal, Ideal.span_mul_span, Ideal.span_le]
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
      have hg1 : (⟨a, 0⟩ : CoordRing45 (ZMod p)) * ⟨a, 0⟩ ∈ s45MumIdeal a b * s45MumIdeal a (-b) :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _)) (Ideal.subset_span
          (Set.mem_insert _ _))
      have hg2 : (⟨a, 0⟩ : CoordRing45 (ZMod p)) * ⟨- -b, 1⟩ ∈ s45MumIdeal a b *
          s45MumIdeal a (-b) :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have hg3 : (⟨-b, 1⟩ : CoordRing45 (ZMod p)) * ⟨a, 0⟩ ∈ s45MumIdeal a b * s45MumIdeal a (-b) :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (Ideal.subset_span (Set.mem_insert _ _))
      have hg4 : (⟨-b, 1⟩ : CoordRing45 (ZMod p)) * ⟨- -b, 1⟩ ∈ s45MumIdeal a b *
          s45MumIdeal a (-b) :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have hm_a : (⟨a * a, 0⟩ : CoordRing45 (ZMod p)) ∈ s45MumIdeal a b * s45MumIdeal a (-b) := by
        convert hg1 using 1; apply QuadraticAlgebra.ext <;> simp
      have hm_2b : (⟨2 * b * a, 0⟩ : CoordRing45 (ZMod p)) ∈ s45MumIdeal a b *
          s45MumIdeal a (-b) := by
        convert Ideal.sub_mem _ hg2 hg3 using 1
        apply QuadraticAlgebra.ext
        · simp; ring
        · simp
      have hm_c : (⟨c * a, 0⟩ : CoordRing45 (ZMod p)) ∈ s45MumIdeal a b * s45MumIdeal a (-b) := by
        convert hg4 using 1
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
          rw [show (2 : Polynomial (ZMod p)) = Polynomial.C (2 : ZMod p) from rfl, ← map_mul,
            inv_mul_cancel₀ h2, map_one]
        calc b = 1 * b := (one_mul _).symm
          _ = Polynomial.C (2 : ZMod p)⁻¹ * (2 * b) := by rw [← h2c, mul_assoc]
          _ = Polynomial.C (2 : ZMod p)⁻¹ * (g * q) := by rw [hq]
          _ = g * (Polynomial.C (2 : ZMod p)⁻¹ * q) := by ring
      have hF_eq : curvePoly45 (ZMod p) = b ^ 2 + a * c := by linear_combination hc
      have hgF : g ∣ curvePoly45 (ZMod p) := by
        rw [hF_eq]; exact dvd_add (dvd_pow hgb (by norm_num)) (dvd_mul_of_dvd_left hga c)
      have hgFp : g ∣ (curvePoly45 (ZMod p)).derivative := by
        rw [hF_eq, Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_mul]
        have h1 : g ∣ Polynomial.C (2 : ZMod p) * b ^ (2 - 1) * b.derivative :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by simpa using hgb) _) _
        have h2' : g ∣ a.derivative * c + a * c.derivative :=
          dvd_add (dvd_mul_of_dvd_right hgc _) (dvd_mul_of_dvd_left hga _)
        simpa only [Nat.cast_ofNat] using dvd_add h1 h2'
      rcases s45_F_bezout p hp with ⟨A, B, hAB⟩
      have hg1_dvd : g ∣ 1 := by
        rw [← hAB]; exact dvd_add (dvd_mul_of_dvd_right hgF A) (dvd_mul_of_dvd_right hgFp B)
      rcases hg1_dvd with ⟨u, hu⟩
      have hbez1 : g1 = (2 * b) * EuclideanDomain.gcdA (2 * b) c +
          c * EuclideanDomain.gcdB (2 * b) c :=
        EuclideanDomain.gcd_eq_gcd_ab (2 * b) c
      have hbez : g = a * EuclideanDomain.gcdA a g1 + g1 * EuclideanDomain.gcdB a g1 :=
        EuclideanDomain.gcd_eq_gcd_ab a g1
      set r1 := u * EuclideanDomain.gcdA a g1
      set r2 := u * EuclideanDomain.gcdB a g1 * EuclideanDomain.gcdA (2 * b) c
      set r3 := u * EuclideanDomain.gcdB a g1 * EuclideanDomain.gcdB (2 * b) c
      have h1_comb : r1 * a + r2 * (2 * b) + r3 * c = 1 := by
        dsimp only [r1, r2, r3]
        linear_combination u * (-hbez) + u * EuclideanDomain.gcdB a g1 * (-hbez1) - hu
      have hmem := Ideal.add_mem _ (Ideal.add_mem _
        (Ideal.mul_mem_left _ (⟨r1, 0⟩ : CoordRing45 (ZMod p)) hm_a)
        (Ideal.mul_mem_left _ (⟨r2, 0⟩ : CoordRing45 (ZMod p)) hm_2b))
        (Ideal.mul_mem_left _ (⟨r3, 0⟩ : CoordRing45 (ZMod p)) hm_c)
      convert hmem using 1
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, mul_zero, add_zero]
        linear_combination -a * h1_comb
      · simp
  have hgen : ∀ {k : Type} [Field k] [Fact ((5 : k) ≠ 0)],
      (∀ a b : Polynomial k, a ∣ curvePoly45 k - b ^ 2 →
        j45MumfordIdeal a b * j45MumfordIdeal a (-b) = Ideal.span {⟨a, 0⟩}) →
      ∃ toClass : ∀ (a b : Polynomial k), a ≠ 0 →
          a ∣ curvePoly45 k - b ^ 2 → J45 k,
        (∀ a b ha hd, j45ClassOfIdeal (toClass a b ha hd) (j45MumfordIdeal a b)) ∧
        (∀ a b, a ∣ curvePoly45 k - b ^ 2 →
          j45MumfordIdeal a b * j45MumfordIdeal a (-b) = Ideal.span {⟨a, 0⟩}) ∧
        (∀ a1 b1 a2 b2 ha1 hd1 ha2 hd2,
          j45MumfordIdeal a1 b1 = j45MumfordIdeal a2 b2 →
          toClass a1 b1 ha1 hd1 = toClass a2 b2 ha2 hd2) ∧
        (toClass 1 0 one_ne_zero (one_dvd _) = 0) ∧
        (∀ a b ha hd1 hd2, toClass a (-b) ha hd2 = -(toClass a b ha hd1)) ∧
        (∀ (c : k) (a b : Polynomial k), c ≠ 0 →
          ∀ (ha1 : Polynomial.C c * a ≠ 0) (hd1 : Polynomial.C c * a ∣ curvePoly45 k - b ^ 2)
            (ha2 : a ≠ 0) (hd2 : a ∣ curvePoly45 k - b ^ 2),
          toClass (Polynomial.C c * a) b ha1 hd1 = toClass a b ha2 hd2) ∧
        (∀ (a1 b1 a2 b2 : Polynomial k)
          (ha1 : a1 ≠ 0) (hd1 : a1 ∣ curvePoly45 k - b1 ^ 2)
          (ha2 : a2 ≠ 0) (hd2 : a2 ∣ curvePoly45 k - b2 ^ 2),
          toClass a1 b1 ha1 hd1 + toClass a2 b2 ha2 hd2 = 0 ↔
            ∃ z : CoordRing45 k, z ≠ 0 ∧
              j45MumfordIdeal a1 b1 * j45MumfordIdeal a2 b2 = Ideal.span {z}) ∧
        (∀ (a1 b1 a2 b2 a3 b3 : Polynomial k)
          (ha1 : a1 ≠ 0) (hd1 : a1 ∣ curvePoly45 k - b1 ^ 2)
          (ha2 : a2 ≠ 0) (hd2 : a2 ∣ curvePoly45 k - b2 ^ 2)
          (ha3 : a3 ≠ 0) (hd3 : a3 ∣ curvePoly45 k - b3 ^ 2)
          (z : CoordRing45 k), z ≠ 0 →
          j45MumfordIdeal a1 b1 * j45MumfordIdeal a2 b2 * j45MumfordIdeal a3 b3 = Ideal.span {z} →
          toClass a1 b1 ha1 hd1 + toClass a2 b2 ha2 hd2 + toClass a3 b3 ha3 hd3 = 0) ∧
        (∀ a1 b1 a2 b2 y : Polynomial k,
          ∀ (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0)
            (hd1 : a1 ∣ curvePoly45 k - b1 ^ 2)
            (hd2 : a2 ∣ curvePoly45 k - b2 ^ 2)
            (hd12 : a1 * a2 ∣ curvePoly45 k - y ^ 2),
          j45MumfordIdeal a1 b1 * j45MumfordIdeal a2 b2 = j45MumfordIdeal (a1 * a2) y →
          toClass (a1 * a2) y (mul_ne_zero ha1 ha2) hd12 =
            toClass a1 b1 ha1 hd1 + toClass a2 b2 ha2 hd2) := by
    intro k _ _ hconj
    let F := FractionalIdeal (nonZeroDivisors (CoordRing45 k)) (FractionRing (CoordRing45 k))
    obtain ⟨mkUnit, mkUnit_val⟩ :
        ∃ f : ∀ (a b : Polynomial k), a ≠ 0 → a ∣ curvePoly45 k - b ^ 2 → Fˣ,
          ∀ (a b : Polynomial k) (ha : a ≠ 0) (hdvd : a ∣ curvePoly45 k - b ^ 2),
            ((f a b ha hdvd : Fˣ) : F) = (j45MumfordIdeal a b : F) := by
      refine ⟨fun a b ha hdvd => Units.mkOfMulEqOne
          (j45MumfordIdeal a b : F)
          (FractionalIdeal.spanSingleton (nonZeroDivisors (CoordRing45 k))
              (algebraMap (CoordRing45 k) (FractionRing (CoordRing45 k)) ⟨a, 0⟩)⁻¹ *
            (j45MumfordIdeal a (-b) : F))
          (by
            have hane : (⟨a, 0⟩ : CoordRing45 k) ≠ 0 :=
              fun h0 => ha <| by
                simpa [QuadraticAlgebra.re_zero] using congrArg QuadraticAlgebra.re h0
            have hamap : algebraMap (CoordRing45 k) (FractionRing (CoordRing45 k)) ⟨a, 0⟩ ≠ 0 :=
              (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hane
            rw [mul_left_comm, ← FractionalIdeal.coeIdeal_mul, hconj a b hdvd,
              FractionalIdeal.coeIdeal_span_singleton,
                FractionalIdeal.spanSingleton_mul_spanSingleton,
              inv_mul_cancel₀ hamap, FractionalIdeal.spanSingleton_one]),
        fun _ _ _ _ => rfl⟩
    let mkClass (a b : Polynomial k) (ha : a ≠ 0) (hdvd : a ∣ curvePoly45 k - b ^ 2) : J45 k :=
      Additive.ofMul (ClassGroup.mk _ (mkUnit a b ha hdvd))
    have hEq : ∀ a1 b1 a2 b2 ha1 hd1 ha2 hd2,
        j45MumfordIdeal a1 b1 = j45MumfordIdeal a2 b2 →
        mkClass a1 b1 ha1 hd1 = mkClass a2 b2 ha2 hd2 := by
      intro a1 b1 a2 b2 ha1 hd1 ha2 hd2 hid
      exact congrArg (fun u => Additive.ofMul (ClassGroup.mk _ u))
        (Units.ext (by rw [mkUnit_val, mkUnit_val, hid]))
    have hzero : mkClass 1 0 one_ne_zero (one_dvd _) = 0 := by
      change Additive.ofMul (ClassGroup.mk _ (mkUnit 1 0 one_ne_zero (one_dvd _))) =
          Additive.ofMul 1
      apply congrArg Additive.ofMul
      rw [ClassGroup.mk_eq_one_of_coe_ideal (mkUnit_val 1 0 one_ne_zero (one_dvd _))]
      refine ⟨1, one_ne_zero, le_antisymm (by rw [Ideal.span_singleton_one]; exact le_top) ?_⟩
      rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span (Set.mem_insert_iff.mpr (Or.inl (QuadraticAlgebra.ext
        (by simp [QuadraticAlgebra.re_one]) (by simp [QuadraticAlgebra.im_one]))))
    have hneg : ∀ a b ha hd1 hd2, mkClass a (-b) ha hd2 = -(mkClass a b ha hd1) := by
      intro a b ha hd1 hd2
      rw [eq_neg_iff_add_eq_zero, add_comm]
      change Additive.ofMul (ClassGroup.mk _ (mkUnit a b ha hd1) *
        ClassGroup.mk _ (mkUnit a (-b) ha hd2)) = Additive.ofMul 1
      rw [← map_mul]; apply congrArg Additive.ofMul
      have hcoe : ((mkUnit a b ha hd1 * mkUnit a (-b) ha hd2 : Fˣ) : F) =
          ((j45MumfordIdeal a b * j45MumfordIdeal a (-b) : Ideal (CoordRing45 k)) : F) := by
        rw [Units.val_mul, mkUnit_val, mkUnit_val, ← FractionalIdeal.coeIdeal_mul]
      rw [ClassGroup.mk_eq_one_of_coe_ideal hcoe]
      exact ⟨⟨a, 0⟩,
          fun h0 => ha (by simpa [QuadraticAlgebra.re_zero] using congrArg QuadraticAlgebra.re h0),
        hconj a b hd1⟩
    have hscale : ∀ (c : k) (a b : Polynomial k), c ≠ 0 →
        ∀ (ha1 : Polynomial.C c * a ≠ 0) (hd1 : Polynomial.C c * a ∣ curvePoly45 k - b ^ 2)
          (ha2 : a ≠ 0) (hd2 : a ∣ curvePoly45 k - b ^ 2),
        mkClass (Polynomial.C c * a) b ha1 hd1 = mkClass a b ha2 hd2 := by
      intro c a b hc ha1 hd1 ha2 hd2
      apply hEq
      dsimp only [j45MumfordIdeal]
      apply le_antisymm <;> rw [Ideal.span_le] <;> rintro _ (rfl | rfl)
      · have : (⟨Polynomial.C c * a, 0⟩ : CoordRing45 k) = ⟨Polynomial.C c, 0⟩ * ⟨a, 0⟩ := by
          apply QuadraticAlgebra.ext <;> simp
        rw [this]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
      · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      · have : (⟨a, 0⟩ : CoordRing45 k) = ⟨Polynomial.C c⁻¹, 0⟩ * ⟨Polynomial.C c * a, 0⟩ := by
          apply QuadraticAlgebra.ext
          · simp [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc]
          · simp
        rw [this]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
      · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hmul2_iff : ∀ (a1 b1 a2 b2 : Polynomial k)
        (ha1 : a1 ≠ 0) (hd1 : a1 ∣ curvePoly45 k - b1 ^ 2)
        (ha2 : a2 ≠ 0) (hd2 : a2 ∣ curvePoly45 k - b2 ^ 2),
        mkClass a1 b1 ha1 hd1 + mkClass a2 b2 ha2 hd2 = 0 ↔
          ∃ z : CoordRing45 k, z ≠ 0 ∧ j45MumfordIdeal a1 b1 * j45MumfordIdeal a2 b2 =
            Ideal.span {z} := by
      intro a1 b1 a2 b2 ha1 hd1 ha2 hd2
      have hcoe : ((mkUnit a1 b1 ha1 hd1 * mkUnit a2 b2 ha2 hd2 : Fˣ) : F) =
          ((j45MumfordIdeal a1 b1 * j45MumfordIdeal a2 b2 : Ideal (CoordRing45 k)) : F) := by
        rw [Units.val_mul, mkUnit_val, mkUnit_val, ← FractionalIdeal.coeIdeal_mul]
      rw [← ClassGroup.mk_eq_one_of_coe_ideal hcoe]
      constructor
      · intro hz; apply Additive.ofMul.injective; rw [map_mul]; exact hz
      · intro h1; change Additive.ofMul (ClassGroup.mk _ (mkUnit a1 b1 ha1 hd1) *
          ClassGroup.mk _ (mkUnit a2 b2 ha2 hd2)) = Additive.ofMul 1
        rw [← map_mul, h1]
    have hmul3_of : ∀ (a1 b1 a2 b2 a3 b3 : Polynomial k)
        (ha1 : a1 ≠ 0) (hd1 : a1 ∣ curvePoly45 k - b1 ^ 2)
        (ha2 : a2 ≠ 0) (hd2 : a2 ∣ curvePoly45 k - b2 ^ 2)
        (ha3 : a3 ≠ 0) (hd3 : a3 ∣ curvePoly45 k - b3 ^ 2)
        (z : CoordRing45 k), z ≠ 0 →
        j45MumfordIdeal a1 b1 * j45MumfordIdeal a2 b2 * j45MumfordIdeal a3 b3 = Ideal.span {z} →
        mkClass a1 b1 ha1 hd1 + mkClass a2 b2 ha2 hd2 + mkClass a3 b3 ha3 hd3 = 0 := by
      intro a1 b1 a2 b2 a3 b3 ha1 hd1 ha2 hd2 ha3 hd3 z hzne hsp
      change Additive.ofMul (ClassGroup.mk _ (mkUnit a1 b1 ha1 hd1) *
        ClassGroup.mk _ (mkUnit a2 b2 ha2 hd2) *
        ClassGroup.mk _ (mkUnit a3 b3 ha3 hd3)) = Additive.ofMul 1
      rw [← map_mul, ← map_mul]; apply congrArg Additive.ofMul
      have hcoe : ((mkUnit a1 b1 ha1 hd1 * mkUnit a2 b2 ha2 hd2 * mkUnit a3 b3 ha3 hd3 : Fˣ) : F) =
          ((j45MumfordIdeal a1 b1 * j45MumfordIdeal a2 b2 *
            j45MumfordIdeal a3 b3 : Ideal (CoordRing45 k)) : F) := by
        rw [Units.val_mul, Units.val_mul, mkUnit_val, mkUnit_val, mkUnit_val,
          ← FractionalIdeal.coeIdeal_mul, ← FractionalIdeal.coeIdeal_mul]
      rw [ClassGroup.mk_eq_one_of_coe_ideal hcoe]
      exact ⟨z, hzne, hsp⟩
    refine ⟨mkClass, ?_, hconj, hEq, hzero, hneg, hscale, hmul2_iff, hmul3_of, ?_⟩
    · intro a b ha hd; exact ⟨mkUnit a b ha hd, mkUnit_val a b ha hd, rfl⟩
    · intro a1 b1 a2 b2 y ha1 ha2 hd1 hd2 hd12 hcomp_id
      symm
      have hzero3 : mkClass a1 b1 ha1 hd1 + mkClass a2 b2 ha2 hd2 +
          mkClass (a1 * a2) (-y) (mul_ne_zero ha1 ha2) (by simpa [neg_sq] using hd12) = 0 :=
        hmul3_of a1 b1 a2 b2 (a1 *
          a2) (-y) ha1 hd1 ha2 hd2 (mul_ne_zero ha1 ha2) (by simpa [neg_sq] using hd12)
          ⟨a1 * a2,
            0⟩ (fun h0 => mul_ne_zero ha1 ha2 <| by
              simpa [QuadraticAlgebra.re_zero] using congrArg QuadraticAlgebra.re h0)
          (by rw [hcomp_id, hconj (a1 * a2) y hd12])
      rw [hneg (a1 * a2) y (mul_ne_zero ha1 ha2) hd12] at hzero3
      exact eq_of_sub_eq_zero (by rw [← hzero3]; abel)
  exact hgen s45_mum_mul_conj

end SingmastersConjecture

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

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Shared Definitions for the `(4, 5)` Pascal's Triangle Collision Proof

Defines the quintic polynomial `polyF45`, the genus-2 hyperelliptic curve polynomial
`curvePoly45`, the quintic number field `K45 = ℚ(θ)`, its order `ZTheta45 = ℤ[θ]`,
fundamental units `eps1_45`, `eps2_45`, the curve coordinate ring `CoordRing45`, the
Jacobian `J45`, its four Mordell–Weil generators `P1_45`..`P4_45`, and the sieve sets
`allowedCosets45` and `knownVectors45`.
-/

@[expose] public section

namespace SingmastersConjecture

/-- The monic quintic `u⁵ - 5u³ + 4u + 5` underlying the `(4, 5)` collision curve. -/
noncomputable def polyF45 (R : Type*) [CommRing R] : Polynomial R :=
  Polynomial.X ^ 5 - 5 * Polynomial.X ^ 3 + 4 * Polynomial.X + 5

/-- The genus-2 hyperelliptic curve polynomial `5 * (u⁵ - 5u³ + 4u + 5)`. -/
noncomputable def curvePoly45 (R : Type*) [CommRing R] : Polynomial R :=
  5 * polyF45 R

/-- The quintic number field `K = ℚ(θ)` where `polyF45 θ = 0`. -/
abbrev K45 : Type := AdjoinRoot (polyF45 ℚ)

/-- The canonical root `θ` of `polyF45` in `K45`. -/
noncomputable def theta45 : K45 := AdjoinRoot.root (polyF45 ℚ)

/-- The monogenic order `ℤ[θ] ⊂ K45`. -/
noncomputable def ZTheta45 : Subalgebra ℤ K45 :=
  Algebra.adjoin ℤ ({theta45} : Set K45)

/-- First fundamental unit `ε₁ = θ⁴ + 2θ³ - 2θ² - 4θ - 3` of `ℤ[θ]`. -/
noncomputable def eps1_45 : K45 :=
  theta45 ^ 4 + 2 * theta45 ^ 3 - 2 * theta45 ^ 2 - 4 * theta45 - 3

/-- Second fundamental unit `ε₂ = θ⁴ + 2θ³ - 2θ² - 5θ - 3` of `ℤ[θ]`. -/
noncomputable def eps2_45 : K45 :=
  theta45 ^ 4 + 2 * theta45 ^ 3 - 2 * theta45 ^ 2 - 5 * theta45 - 3

/-- Affine coordinate ring `k[u, y] / (y² - curvePoly45 u)` of `C_{4,5}` over a field `k`. -/
abbrev CoordRing45 (k : Type*) [Field k] : Type _ :=
  QuadraticAlgebra (Polynomial k) (curvePoly45 k) 0

instance instFactFiveNeZeroRat : Fact ((5 : ℚ) ≠ 0) :=
  ⟨by norm_num⟩

instance instIsDomainCoordRing45 (k : Type*) [Field k] [h5 : Fact ((5 : k) ≠ 0)] :
    IsDomain (CoordRing45 k) := by
  have hdegF : (curvePoly45 k).natDegree = 5 := by
    have hX5 : ((5 : Polynomial k) * Polynomial.X ^ 5).natDegree = 5 := by
      rw [show (5 : Polynomial k) = Polynomial.C (5 : k) from rfl,
        Polynomial.natDegree_C_mul h5.out, Polynomial.natDegree_X_pow]
    have hlow :
        (-(25 : Polynomial k) * Polynomial.X ^ 3 + 20 * Polynomial.X + 25).natDegree < 5 := by
      compute_degree!
    have heq : curvePoly45 k =
        (5 : Polynomial k) * Polynomial.X ^ 5 +
        (-(25 : Polynomial k) * Polynomial.X ^ 3 + 20 * Polynomial.X + 25) := by
      simp only [curvePoly45, polyF45]
      ring
    rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)]
    exact hX5
  have hFne : curvePoly45 k ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdegF
    omega
  have hnorm_zero : ∀ z : CoordRing45 k, QuadraticAlgebra.norm z = 0 → z = 0 := by
    intro z hz
    rw [QuadraticAlgebra.norm_def] at hz
    simp only [zero_mul, add_zero] at hz
    have hq : z.im = 0 := by
      by_contra hq0
      have h1 : z.re * z.re = curvePoly45 k * z.im * z.im := sub_eq_zero.mp hz
      have h1' : z.re ^ 2 = curvePoly45 k * z.im ^ 2 := by
        simpa [sq, mul_assoc] using h1
      have hrhs_ne : curvePoly45 k * z.im ^ 2 ≠ 0 :=
        mul_ne_zero hFne (pow_ne_zero 2 hq0)
      have hp0 : z.re ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by norm_num)] at h1'
        exact hrhs_ne h1'.symm
      have hdeg := congrArg Polynomial.natDegree h1'
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul hFne (pow_ne_zero 2 hq0),
        Polynomial.natDegree_pow, hdegF] at hdeg
      omega
    have hp : z.re = 0 := by
      rw [hq, mul_zero, sub_zero] at hz
      exact mul_self_eq_zero.mp hz
    exact QuadraticAlgebra.ext hp hq
  have : Nontrivial (CoordRing45 k) :=
    ⟨⟨1, 0, fun h => one_ne_zero (congrArg QuadraticAlgebra.re h)⟩⟩
  have : NoZeroDivisors (CoordRing45 k) :=
    ⟨fun {a b} hab => by
      have hmul : QuadraticAlgebra.norm a * QuadraticAlgebra.norm b = 0 := by
        rw [← map_mul, hab, QuadraticAlgebra.norm_def]
        simp
      rcases mul_eq_zero.mp hmul with ha | hb
      · exact Or.inl (hnorm_zero a ha)
      · exact Or.inr (hnorm_zero b hb)⟩
  exact NoZeroDivisors.to_isDomain _

/-- The Jacobian `J_{4,5}(k)`, modeled as the additive ideal class group of `CoordRing45 k`. -/
abbrev J45 (k : Type*) [Field k] [Fact ((5 : k) ≠ 0)] : Type _ :=
  Additive (ClassGroup (CoordRing45 k))

/-- Maximal ideal `(X - u, y - y₀)` associated to an affine point `(u, y₀)` on `C_{4,5}`. -/
noncomputable def j45PointIdeal {k : Type*} [Field k] (u y : k) : Ideal (CoordRing45 k) :=
  Ideal.span {⟨Polynomial.X - Polynomial.C u, 0⟩, ⟨-Polynomial.C y, 1⟩}

/-- Invertible fractional ideal representing a smooth affine point `(u, y)` on `C_{4,5}`. -/
noncomputable def j45PointUnit {k : Type*} [Field k] [Fact ((5 : k) ≠ 0)]
    (u y : k) (hy : y ^ 2 = (curvePoly45 k).eval u)
    (hsmooth : 2 * y ≠ 0 ∨ (curvePoly45 k).derivative.eval u ≠ 0) :
    (FractionalIdeal (nonZeroDivisors (CoordRing45 k)) (FractionRing (CoordRing45 k)))ˣ :=
  Units.mkOfMulEqOne
    (j45PointIdeal u y :
      FractionalIdeal (nonZeroDivisors (CoordRing45 k)) (FractionRing (CoordRing45 k)))
    (FractionalIdeal.spanSingleton (nonZeroDivisors (CoordRing45 k))
        (algebraMap (CoordRing45 k) (FractionRing (CoordRing45 k))
          ⟨Polynomial.X - Polynomial.C u, 0⟩)⁻¹ *
      (j45PointIdeal u (-y) :
        FractionalIdeal (nonZeroDivisors (CoordRing45 k)) (FractionRing (CoordRing45 k))))
    (by
      let xEl : CoordRing45 k := ⟨Polynomial.X - Polynomial.C u, 0⟩
      have hxne : xEl ≠ 0 := by
        intro h0
        have hre : Polynomial.X - Polynomial.C u = 0 := congrArg QuadraticAlgebra.re h0
        have hdeg := congrArg Polynomial.natDegree hre
        simp at hdeg
      have hxmap : algebraMap (CoordRing45 k) (FractionRing (CoordRing45 k)) xEl ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hxne
      have hprod : j45PointIdeal u y * j45PointIdeal u (-y) = Ideal.span {xEl} := by
        have hdvd : Polynomial.X - Polynomial.C u ∣ curvePoly45 k - Polynomial.C (y ^ 2) := by
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
            Polynomial.eval_C, hy, sub_self]
        rcases hdvd with ⟨Q, hQ⟩
        apply le_antisymm
        · simp only [j45PointIdeal, Ideal.span_mul_span, Ideal.span_le]
          rintro z ⟨a, ha, b, hb, rfl⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
          rw [SetLike.mem_coe, Ideal.mem_span_singleton]
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact dvd_mul_right _ _
          · exact dvd_mul_right _ _
          · exact dvd_mul_left _ _
          · refine ⟨⟨Q, 0⟩, ?_⟩
            apply QuadraticAlgebra.ext
            · simp only [QuadraticAlgebra.re_mul, mul_one, mul_zero, add_zero, neg_mul,
                map_neg, neg_neg, xEl]
              rw [← sq, ← map_pow]
              linear_combination hQ
            · simp [xEl]
        · rw [Ideal.span_singleton_le_iff_mem]
          have hgen1 : xEl * ⟨Polynomial.C y, 1⟩ ∈ j45PointIdeal u y * j45PointIdeal u (-y) := by
            apply Ideal.mul_mem_mul
            · exact Ideal.subset_span (Set.mem_insert _ _)
            · exact Ideal.subset_span (by simp)
          have hgen2 : (⟨-Polynomial.C y, 1⟩ : CoordRing45 k) * xEl ∈
              j45PointIdeal u y * j45PointIdeal u (-y) := by
            apply Ideal.mul_mem_mul
            · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
            · exact Ideal.subset_span (Set.mem_insert _ _)
          have hgen3 : (⟨-Polynomial.C y, 1⟩ : CoordRing45 k) * ⟨Polynomial.C y, 1⟩ ∈
              j45PointIdeal u y * j45PointIdeal u (-y) := by
            apply Ideal.mul_mem_mul
            · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
            · exact Ideal.subset_span (by simp)
          have hgen0 : xEl * xEl ∈ j45PointIdeal u y * j45PointIdeal u (-y) := by
            apply Ideal.mul_mem_mul
            · exact Ideal.subset_span (Set.mem_insert _ _)
            · exact Ideal.subset_span (Set.mem_insert _ _)
          rcases hsmooth with h2y | hder
          · have hsub := Ideal.sub_mem _ hgen1 hgen2
            have hmul := Ideal.mul_mem_left _ (⟨Polynomial.C (2 * y)⁻¹, 0⟩ : CoordRing45 k) hsub
            convert hmul using 1
            apply QuadraticAlgebra.ext
            · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_sub, mul_zero, zero_mul,
                add_zero, neg_mul, xEl]
              have hc : Polynomial.C (2 * y)⁻¹ * Polynomial.C (2 * y) = (1 : Polynomial k) := by
                rw [← map_mul, inv_mul_cancel₀ h2y, map_one]
              calc
                Polynomial.X - Polynomial.C u
                    = Polynomial.C (2 * y)⁻¹ * Polynomial.C (2 * y) *
                        (Polynomial.X - Polynomial.C u) := by
                      rw [hc, one_mul]
                _ = Polynomial.C (2 * y)⁻¹ *
                      ((Polynomial.X - Polynomial.C u) * Polynomial.C y -
                        -(Polynomial.C y * (Polynomial.X - Polynomial.C u))) := by
                      rw [map_mul, map_ofNat]; ring
            · simp [xEl]
          · have hQu : Q.eval u = (curvePoly45 k).derivative.eval u := by
              have hd := congrArg Polynomial.derivative hQ
              simp only [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
                Polynomial.derivative_mul, Polynomial.derivative_X, one_mul] at hd
              have hev := congrArg (Polynomial.eval u) hd
              simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
                Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hev
              exact hev.symm
            set c0 : k := Q.eval u
            have hQu_ne : c0 ≠ 0 := hQu.symm ▸ hder
            have hdvdQ : Polynomial.X - Polynomial.C u ∣ Q - Polynomial.C c0 := by
              rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
                Polynomial.eval_C, sub_self]
            rcases hdvdQ with ⟨R, hR⟩
            have hsub :=
              Ideal.sub_mem _ hgen3 (Ideal.mul_mem_right (⟨R, 0⟩ : CoordRing45 k) _ hgen0)
            have hmul := Ideal.mul_mem_left _ (⟨Polynomial.C c0⁻¹, 0⟩ : CoordRing45 k) hsub
            convert hmul using 1
            apply QuadraticAlgebra.ext
            · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_sub,
                QuadraticAlgebra.im_sub, mul_zero, zero_mul, mul_one, one_mul, add_zero, sub_zero,
                neg_mul, xEl]
              have hQeq : -(Polynomial.C y * Polynomial.C y) + curvePoly45 k =
                  (Polynomial.X - Polynomial.C u) * Q := by
                rw [← sq, ← map_pow]; linear_combination hQ
              have hQsplit : Q = Polynomial.C c0 + (Polynomial.X - Polynomial.C u) * R :=
                eq_add_of_sub_eq' hR
              have hc : Polynomial.C c0⁻¹ * Polynomial.C c0 = (1 : Polynomial k) := by
                rw [← map_mul, inv_mul_cancel₀ hQu_ne, map_one]
              calc
                Polynomial.X - Polynomial.C u
                    = Polynomial.C c0⁻¹ * Polynomial.C c0 *
                        (Polynomial.X - Polynomial.C u) := by rw [hc, one_mul]
                _ = Polynomial.C c0⁻¹ *
                      (-(Polynomial.C y * Polynomial.C y) + curvePoly45 k -
                        (Polynomial.X - Polynomial.C u) * (Polynomial.X - Polynomial.C u) * R) := by
                      rw [hQeq, hQsplit]; ring
            · simp [xEl]
      rw [mul_left_comm, ← FractionalIdeal.coeIdeal_mul, hprod,
        FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton,
        inv_mul_cancel₀ hxmap, FractionalIdeal.spanSingleton_one])

/-- Abel–Jacobi image `[(u, y) - ∞]` in `J45 k`. -/
noncomputable def j45Point {k : Type*} [Field k] [Fact ((5 : k) ≠ 0)]
    (u y : k) (hy : y ^ 2 = (curvePoly45 k).eval u)
    (hsmooth : 2 * y ≠ 0 ∨ (curvePoly45 k).derivative.eval u ≠ 0) : J45 k :=
  Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 k)) (j45PointUnit u y hy hsmooth))

/-- First Mordell–Weil generator `P₁ = [(-2, 5) - ∞]` of `J45 ℚ`. -/
noncomputable def P1_45 : J45 ℚ :=
  j45Point (-2) 5
    (by simp only [curvePoly45, polyF45, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]; norm_num)
    (Or.inl (by norm_num))

/-- Second Mordell–Weil generator `P₂ = [(-1, 5) - ∞]` of `J45 ℚ`. -/
noncomputable def P2_45 : J45 ℚ :=
  j45Point (-1) 5
    (by simp only [curvePoly45, polyF45, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]; norm_num)
    (Or.inl (by norm_num))

/-- Third Mordell–Weil generator `P₃ = [(0, 5) - ∞]` of `J45 ℚ`. -/
noncomputable def P3_45 : J45 ℚ :=
  j45Point 0 5
    (by simp only [curvePoly45, polyF45, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]; norm_num)
    (Or.inl (by norm_num))

/-- Fourth Mordell–Weil generator `P₄ = [(1, 5) - ∞]` of `J45 ℚ`. -/
noncomputable def P4_45 : J45 ℚ :=
  j45Point 1 5
    (by simp only [curvePoly45, polyF45, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]; norm_num)
    (Or.inl (by norm_num))

/-- Integer linear combination `m₀ P₁ + m₁ P₂ + m₂ P₃ + m₃ P₄` in `J45 ℚ`. -/
noncomputable def j45LinComb (m : Fin 4 → ℤ) : J45 ℚ :=
  m 0 • P1_45 + m 1 • P2_45 + m 2 • P3_45 + m 3 • P4_45

/-- The five `J45(ℚ) / 2 J45(ℚ)` cosets admissible for integral points on `C_{4,5}`. -/
def allowedCosets45 : Finset (Fin 4 → ZMod 2) :=
  {![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 1, 1, 1]}

/-- The twelve known Mordell–Weil coordinate vectors corresponding to integral points. -/
def knownVectors45 : Finset (Fin 4 → ℤ) :=
  {![1, 0, 0, 0], ![-1, 0, 0, 0],
   ![0, 1, 0, 0], ![0, -1, 0, 0],
   ![0, 0, 1, 0], ![0, 0, -1, 0],
   ![0, 0, 0, 1], ![0, 0, 0, -1],
   ![1, 1, 1, 1], ![-1, -1, -1, -1],
   ![1, 0, 2, 2], ![-1, 1, 1, -1]}

end SingmastersConjecture

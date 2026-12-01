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
public import SingmastersConjecture.FourFive.Sieve.Defs

/-!
# Good Reduction Modulo Sieve Primes (Pillar 6)

Proves `sieve45_good_reduction_mod_p`: reduction of integral points and basis vectors on `J45`
modulo any good sieve prime `p ∉ {2, 5, 29, 1009}`.
-/

@[expose] public section

namespace SingmastersConjecture

private abbrev RZ := QuadraticAlgebra (Polynomial ℤ) (curvePoly45 ℤ) 0

private theorem evalF_eq (R : Type) [CommRing R] (x : R) :
    (curvePoly45 R).eval x = 5 * (x ^ 5 - 5 * x ^ 3 + 4 * x + 5) := by
  simp only [curvePoly45, polyF45, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]

private theorem evalFp_eq (R : Type) [CommRing R] (x : R) :
    (curvePoly45 R).derivative.eval x = 5 * (5 * x ^ 4 - 15 * x ^ 2 + 4) := by
  have hder : (curvePoly45 R).derivative =
      5 * (5 * Polynomial.X ^ 4 - 15 * Polynomial.X ^ 2 + 4) := by
    simp only [curvePoly45, polyF45, Polynomial.derivative_mul, Polynomial.derivative_add,
      Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_X,
      Polynomial.derivative_ofNat, Nat.cast_ofNat, map_ofNat]; ring
  rw [hder]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]

private theorem rz_isDomain : IsDomain RZ := by
  have hdegFZ : (curvePoly45 ℤ).natDegree = 5 := by
    have heq : curvePoly45 ℤ = (5 : Polynomial ℤ) * Polynomial.X ^ 5 +
        (-(25 : Polynomial ℤ) * Polynomial.X ^ 3 + 20 * Polynomial.X + 25) := by
      simp only [curvePoly45, polyF45]; ring
    have hlow : (-(25 : Polynomial ℤ) * Polynomial.X ^ 3 + 20 * Polynomial.X + 25).natDegree < 5 :=
      by compute_degree!
    rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hlow),
      show (5 : Polynomial ℤ) = Polynomial.C (5 : ℤ) from rfl,
      Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X_pow]
  have hFne : curvePoly45 ℤ ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hdegFZ; omega
  have hnorm0 : ∀ z : RZ, QuadraticAlgebra.norm z = 0 → z = 0 := by
    intro z hz; rw [QuadraticAlgebra.norm_def] at hz; simp only [zero_mul, add_zero] at hz
    have hq : z.im = 0 := by
      by_contra hq0
      have h1' : z.re ^ 2 = curvePoly45 ℤ * z.im ^ 2 := by
        have := sub_eq_zero.mp hz; simpa [sq, mul_assoc] using this
      have hrhs_ne : curvePoly45 ℤ * z.im ^ 2 ≠ 0 := mul_ne_zero hFne (pow_ne_zero 2 hq0)
      have hre0 : z.re ≠ 0 := fun h0 => by
        rw [h0, zero_pow (by norm_num)] at h1'; exact hrhs_ne h1'.symm
      have hdeg := congrArg Polynomial.natDegree h1'
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul hFne (pow_ne_zero 2 hq0),
        Polynomial.natDegree_pow, hdegFZ] at hdeg; omega
    exact QuadraticAlgebra.ext
      (by rw [hq, mul_zero, sub_zero] at hz; exact mul_self_eq_zero.mp hz) hq
  have : Nontrivial RZ := ⟨⟨1, 0, fun h => one_ne_zero (congrArg QuadraticAlgebra.re h)⟩⟩
  have : NoZeroDivisors RZ := ⟨fun {a b} hab => by
    have hmul : QuadraticAlgebra.norm a * QuadraticAlgebra.norm b = 0 := by
      rw [← map_mul, hab, QuadraticAlgebra.norm_def]; simp
    exact (mul_eq_zero.mp hmul).imp (hnorm0 a) (hnorm0 b)⟩
  exact NoZeroDivisors.to_isDomain _

private noncomputable def mkCoordHom {k : Type} [Field k] (f : ℤ →+* k) : RZ →+* CoordRing45 k where
  toFun z := ⟨z.re.map f, z.im.map f⟩
  map_one' := by
    apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_zero' := QuadraticAlgebra.ext (by simp) (by simp)
  map_add' _ _ := QuadraticAlgebra.ext (by simp) (by simp)
  map_mul' a b := by
    have hmapF : (curvePoly45 ℤ).map f = curvePoly45 k := by
      simp only [curvePoly45, polyF45, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
    apply QuadraticAlgebra.ext
    · simp [QuadraticAlgebra.re_mul, Polynomial.map_add, Polynomial.map_mul, hmapF]
    · simp [QuadraticAlgebra.im_mul, Polynomial.map_add, Polynomial.map_mul]

private theorem natCast_coord {k : Type} [Field k] (n : ℕ) :
    (n : CoordRing45 k) = ⟨Polynomial.C (n : k), 0⟩ := by
  induction n with
  | zero => exact QuadraticAlgebra.ext (by simp) (by simp)
  | succ m hm =>
    rw [Nat.cast_succ, hm]
    apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

private theorem intCast_coord {k : Type} [Field k] (n : ℤ) :
    (n : CoordRing45 k) = ⟨Polynomial.C (n : k), 0⟩ := by
  cases n with
  | ofNat m => simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; exact natCast_coord m
  | negSucc m =>
    rw [Int.cast_negSucc, natCast_coord (m + 1)]
    exact QuadraticAlgebra.ext (by simp) (by simp)

private theorem inv_C_mul_coord {k : Type} [Field k] {c : k} (hc : c ≠ 0) :
    (⟨Polynomial.C c⁻¹, 0⟩ : CoordRing45 k) * ⟨Polynomial.C c, 0⟩ = 1 := by
  apply QuadraticAlgebra.ext
  · simp only [QuadraticAlgebra.re_mul, mul_zero, add_zero, QuadraticAlgebra.re_one]
    rw [← Polynomial.C_mul, inv_mul_cancel₀ hc, map_one]
  · simp [QuadraticAlgebra.im_one]

private theorem coord_clear_Q (x : CoordRing45 ℚ) :
    ∃ (N : ℕ) (xZ : RZ), N ≠ 0 ∧ (N : CoordRing45 ℚ) * x = mkCoordHom (Int.castRingHom ℚ) xZ := by
  have hpoly : ∀ f : Polynomial ℚ, ∃ (N : ℕ) (fZ : Polynomial ℤ),
      N ≠ 0 ∧ Polynomial.C (N : ℚ) * f = fZ.map (Int.castRingHom ℚ) := by
    intro f
    let D : ℕ := ∏ n ∈ f.support, (f.coeff n).den
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n _ => (f.coeff n).den_nz
    refine ⟨D, ∑ n ∈ f.support, Polynomial.monomial n ((f.coeff n).num *
      ((D / (f.coeff n).den : ℕ) : ℤ)), hD_ne, ?_⟩
    ext n
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]; rw [Finset.sum_ite_eq']
    by_cases hmem : n ∈ f.support
    · rw [if_pos hmem]
      have hdvd : (f.coeff n).den ∣ D := Finset.dvd_prod_of_mem _ hmem
      have hden_ne : ((f.coeff n).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f.coeff n).den_nz
      change (D : ℚ) * f.coeff n = (((f.coeff n).num * ((D / (f.coeff n).den : ℕ) : ℤ) : ℤ) : ℚ)
      conv_lhs => rw [← Rat.num_div_den (f.coeff n)]
      rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hden_ne]; field_simp
    · rw [if_neg hmem, Polynomial.notMem_support_iff.mp hmem, mul_zero, map_zero]
  rcases hpoly x.re with ⟨N1, rZ, hN1, hrZ⟩
  rcases hpoly x.im with ⟨N2, sZ, hN2, hsZ⟩
  refine ⟨N1 * N2, ⟨Polynomial.C (N2 : ℤ) * rZ, Polynomial.C (N1 : ℤ) * sZ⟩,
    mul_ne_zero hN1 hN2, QuadraticAlgebra.ext ?_ ?_⟩
  · change Polynomial.C ((N1 * N2 : ℕ) : ℚ) * x.re + curvePoly45 ℚ * 0 * x.im =
      (Polynomial.C (N2 : ℤ) * rZ).map (Int.castRingHom ℚ)
    simp only [zero_mul, mul_zero, add_zero, Polynomial.map_mul, Polynomial.map_C]
    rw [← hrZ, Nat.cast_mul, map_mul]; simp only [eq_intCast, Int.cast_natCast]; ring
  · change Polynomial.C ((N1 * N2 : ℕ) : ℚ) * x.im + 0 * x.re + 0 * 0 * x.im =
      (Polynomial.C (N1 : ℤ) * sZ).map (Int.castRingHom ℚ)
    simp only [zero_mul, add_zero, Polynomial.map_mul, Polynomial.map_C]
    rw [← hsZ, Nat.cast_mul, map_mul]; simp only [eq_intCast, Int.cast_natCast]; ring

private noncomputable def ptZ (a b : ℤ) : Ideal RZ :=
  Ideal.span {⟨Polynomial.X - Polynomial.C a, 0⟩, ⟨-Polynomial.C b, 1⟩}

private theorem ideal_map_ptZ {k : Type} [Field k] (f : ℤ →+* k) (a b : ℤ) :
    Ideal.map (mkCoordHom f) (ptZ a b) = j45PointIdeal (f a) (f b) := by
  simp only [ptZ, j45PointIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  congr 1; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor <;> rintro (rfl | rfl)
  · left; exact QuadraticAlgebra.ext (by simp [mkCoordHom]) (by simp [mkCoordHom])
  · right; exact QuadraticAlgebra.ext (by simp [mkCoordHom]) (by simp [mkCoordHom])
  · left; exact QuadraticAlgebra.ext (by simp [mkCoordHom]) (by simp [mkCoordHom])
  · right; exact QuadraticAlgebra.ext (by simp [mkCoordHom]) (by simp [mkCoordHom])

private theorem ideal_map_prod {k : Type} [Field k] (f : ℤ →+* k) (l : List (ℤ × ℤ)) :
    Ideal.map (mkCoordHom f) (l.map fun ab => ptZ ab.1 ab.2).prod =
    (l.map fun ab => j45PointIdeal (f ab.1) (f ab.2)).prod := by
  induction l with
  | nil => simp [Ideal.map_top]
  | cons a t iht => simp only [List.map_cons, List.prod_cons, Ideal.map_mul, iht, ideal_map_ptZ]

private theorem poly_deriv_dvd_Q {R : Type} [CommRing R] (f : Polynomial R) (a b : R)
    (hab : b ^ 2 = f.eval a) :
    ∃ Q R' : Polynomial R, f - Polynomial.C (b ^ 2) = (Polynomial.X - Polynomial.C a) * Q ∧
      Q.eval a = f.derivative.eval a ∧
      Q = Polynomial.C (Q.eval a) + (Polynomial.X - Polynomial.C a) * R' := by
  have hdvd : Polynomial.X - Polynomial.C a ∣ f - Polynomial.C (b ^ 2) := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_C, hab, sub_self]
  rcases hdvd with ⟨Q, hQ⟩
  have hQa : Q.eval a = f.derivative.eval a := by
    have hd := congrArg Polynomial.derivative hQ
    simp only [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
      Polynomial.derivative_mul, Polynomial.derivative_X, one_mul] at hd
    have hev := congrArg (Polynomial.eval a) hd
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hev
    exact hev.symm
  rcases (Polynomial.dvd_iff_isRoot.mpr
    (by simp : (Q - Polynomial.C (Q.eval a)).IsRoot a)) with ⟨R', hR'⟩
  exact ⟨Q, R', hQ, hQa, eq_add_of_sub_eq' hR'⟩

private theorem ptZ_mul_le (a b : ℤ) (hab : b ^ 2 = (curvePoly45 ℤ).eval a) :
    ptZ a b * ptZ a (-b) ≤ Ideal.span {(⟨Polynomial.X - Polynomial.C a, 0⟩ : RZ)} := by
  rcases poly_deriv_dvd_Q (curvePoly45 ℤ) a b hab with ⟨Q, _, hQ, _, _⟩
  simp only [ptZ, Ideal.span_mul_span, Ideal.span_le]
  rintro z ⟨x, hx, y, hy, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rw [SetLike.mem_coe, Ideal.mem_span_singleton]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact dvd_mul_right _ _
  · exact dvd_mul_right _ _
  · exact dvd_mul_left _ _
  · refine ⟨⟨Q, 0⟩, QuadraticAlgebra.ext ?_ (by simp)⟩
    simp only [QuadraticAlgebra.re_mul, mul_one, map_neg, neg_neg, mul_zero, add_zero]
    rw [neg_mul, show Polynomial.C b * Polynomial.C b = Polynomial.C (b ^ 2) by rw [sq, map_mul]]
    linear_combination hQ

private theorem ptZ_gcd_mem (a b : ℤ) (hab : b ^ 2 = (curvePoly45 ℤ).eval a) :
    ((Int.gcd (2 * b) ((curvePoly45 ℤ).derivative.eval a) : ℤ) : RZ) *
      ⟨Polynomial.X - Polynomial.C a, 0⟩ ∈ ptZ a b * ptZ a (-b) := by
  let xEl : RZ := ⟨Polynomial.X - Polynomial.C a, 0⟩
  rcases poly_deriv_dvd_Q (curvePoly45 ℤ) a b hab with ⟨Q, R, hQ, hQa, hQsplit⟩
  have h1 : ((2 * b : ℤ) : RZ) * xEl ∈ ptZ a b * ptZ a (-b) := by
    have hg1 : xEl * ⟨Polynomial.C b, 1⟩ ∈ ptZ a b * ptZ a (-b) :=
      Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _)) (Ideal.subset_span (by simp))
    have hg2 : (⟨-Polynomial.C b, 1⟩ : RZ) * xEl ∈ ptZ a b * ptZ a (-b) :=
      Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (Ideal.subset_span (Set.mem_insert _ _))
    convert Ideal.sub_mem _ hg1 hg2 using 1
    apply QuadraticAlgebra.ext
    · change Polynomial.C (2 * b) * (Polynomial.X - Polynomial.C a) + curvePoly45 ℤ * 0 * 0 =
        (Polynomial.X - Polynomial.C a) * Polynomial.C b + curvePoly45 ℤ * 0 * 1 -
        (-Polynomial.C b * (Polynomial.X - Polynomial.C a) + curvePoly45 ℤ * 1 * 0)
      rw [map_mul, map_ofNat]; ring
    · change Polynomial.C (2 * b) * 0 + 0 * (Polynomial.X - Polynomial.C a) + 0 * 0 * 0 =
        ((Polynomial.X - Polynomial.C a) * 1 + 0 * Polynomial.C b + 0 * 0 * 1) -
        (-Polynomial.C b * 0 + 1 * (Polynomial.X - Polynomial.C a) + 0 * 1 * 0)
      ring
  have h2' : (((curvePoly45 ℤ).derivative.eval a : ℤ) : RZ) * xEl ∈ ptZ a b * ptZ a (-b) := by
    have hg3 : (⟨-Polynomial.C b, 1⟩ : RZ) * ⟨Polynomial.C b, 1⟩ ∈ ptZ a b * ptZ a (-b) :=
      Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (Ideal.subset_span (by simp))
    have hg0 : xEl * xEl ∈ ptZ a b * ptZ a (-b) :=
      Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
        (Ideal.subset_span (Set.mem_insert _ _))
    convert Ideal.sub_mem _ hg3 (Ideal.mul_mem_right (⟨R, 0⟩ : RZ) _ hg0) using 1
    apply QuadraticAlgebra.ext
    · change Polynomial.C ((curvePoly45 ℤ).derivative.eval a) * (Polynomial.X - Polynomial.C a) +
          curvePoly45 ℤ * 0 * 0 = (-Polynomial.C b * Polynomial.C b + curvePoly45 ℤ * 1 * 1) -
        (((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C a) +
          curvePoly45 ℤ * 0 * 0) * R + curvePoly45 ℤ * ((Polynomial.X - Polynomial.C a) * 0 +
          0 * (Polynomial.X - Polynomial.C a) + 0 * 0 * 0) * 0)
      have hQeq : -(Polynomial.C b * Polynomial.C b) + curvePoly45 ℤ =
          (Polynomial.X - Polynomial.C a) * Q := by
        rw [show -(Polynomial.C b * Polynomial.C b) = -Polynomial.C (b ^ 2) by rw [sq, map_mul]]
        linear_combination hQ
      rw [← hQa]; linear_combination -hQeq - (Polynomial.X - Polynomial.C a) * hQsplit
    · simp [xEl]
  have hcomb := Ideal.add_mem _
    (Ideal.mul_mem_left _ ((Int.gcdA (2 * b) ((curvePoly45 ℤ).derivative.eval a) : ℤ) : RZ) h1)
    (Ideal.mul_mem_left _ ((Int.gcdB (2 * b) ((curvePoly45 ℤ).derivative.eval a) : ℤ) : RZ) h2')
  have hbez : ((Int.gcd (2 * b) ((curvePoly45 ℤ).derivative.eval a) : ℤ) : RZ) =
      ((Int.gcdA (2 * b) ((curvePoly45 ℤ).derivative.eval a) : ℤ) : RZ) * ((2 * b : ℤ) : RZ) +
      ((Int.gcdB (2 * b) ((curvePoly45 ℤ).derivative.eval a) : ℤ) : RZ) *
        (((curvePoly45 ℤ).derivative.eval a : ℤ) : RZ) := by
    have h0 := Int.gcd_eq_gcd_ab (2 * b) ((curvePoly45 ℤ).derivative.eval a)
    have := congrArg (Int.cast : ℤ → RZ) h0
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] at this ⊢; rw [this]; ring
  convert hcomb using 1; rw [hbez]; ring

private theorem cancel_xEl (xEl : RZ) (hxne : xEl ≠ 0) (I : Ideal RZ) (w : RZ)
    (hw : xEl * w ∈ Ideal.span {xEl} * I) : w ∈ I := by
  have : IsDomain RZ := rz_isDomain
  have hspan : Ideal.span {xEl} * I = Submodule.map (LinearMap.mulLeft _ xEl) I := by
    apply le_antisymm
    · rw [Ideal.mul_le]; intro a ha b hb
      rcases Ideal.mem_span_singleton.mp ha with ⟨q, rfl⟩
      exact ⟨q * b, Ideal.mul_mem_left I q hb, by dsimp; ring⟩
    · rintro _ ⟨b, hb, rfl⟩; exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) hb
  rw [hspan] at hw
  rcases hw with ⟨b, hb, hxb⟩
  exact (mul_left_cancel₀ hxne hxb) ▸ hb

private theorem neg_j45Point {k : Type} [Field k] [Fact ((5 : k) ≠ 0)] (a b : k)
    (hb : b ^ 2 = (curvePoly45 k).eval a)
    (hs : 2 * b ≠ 0 ∨ (curvePoly45 k).derivative.eval a ≠ 0)
    (hb' : (-b) ^ 2 = (curvePoly45 k).eval a)
    (hs' : 2 * (-b) ≠ 0 ∨ (curvePoly45 k).derivative.eval a ≠ 0) :
    -j45Point a b hb hs = j45Point a (-b) hb' hs' := by
  symm; rw [eq_neg_iff_add_eq_zero]
  change Additive.ofMul (ClassGroup.mk _ (j45PointUnit a (-b) hb' hs') *
    ClassGroup.mk _ (j45PointUnit a b hb hs)) = 0
  rw [← map_mul]
  have hcoe : ((j45PointUnit a (-b) hb' hs' * j45PointUnit a b hb hs :
      (FractionalIdeal (nonZeroDivisors (CoordRing45 k)) (FractionRing (CoordRing45 k)))ˣ) :
        FractionalIdeal (nonZeroDivisors (CoordRing45 k)) (FractionRing (CoordRing45 k))) =
      ((j45PointIdeal a (-b) * j45PointIdeal a b : Ideal (CoordRing45 k)) :
        FractionalIdeal (nonZeroDivisors (CoordRing45 k)) (FractionRing (CoordRing45 k))) := by
    rw [Units.val_mul, FractionalIdeal.coeIdeal_mul]; rfl
  refine congrArg Additive.ofMul ((ClassGroup.mk_eq_one_of_coe_ideal hcoe).mpr ?_)
  let xEl : CoordRing45 k := ⟨Polynomial.X - Polynomial.C a, 0⟩
  have hxne : xEl ≠ 0 := fun h0 => by
    have hre : Polynomial.X - Polynomial.C a = 0 := by
      simpa [xEl, QuadraticAlgebra.re_zero] using congrArg QuadraticAlgebra.re h0
    have hdeg := congrArg Polynomial.natDegree hre
    rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_zero] at hdeg; exact one_ne_zero hdeg
  refine ⟨xEl, hxne, ?_⟩
  rw [mul_comm]
  rcases poly_deriv_dvd_Q (curvePoly45 k) a b hb with ⟨Q, R, hQ, hQa, hQsplit⟩
  apply le_antisymm
  · simp only [j45PointIdeal, Ideal.span_mul_span, Ideal.span_le]
    rintro z ⟨x, hx, y, hy, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · refine ⟨⟨Q, 0⟩, QuadraticAlgebra.ext ?_ (by simp [xEl])⟩
      simp only [QuadraticAlgebra.re_mul, mul_one, map_neg, neg_neg, xEl, mul_zero, add_zero]
      rw [neg_mul, show Polynomial.C b * Polynomial.C b = Polynomial.C (b ^ 2) by rw [sq, map_mul]]
      linear_combination hQ
  · rw [Ideal.span_singleton_le_iff_mem]
    have hgen1 : xEl * ⟨Polynomial.C b, 1⟩ ∈ j45PointIdeal a b * j45PointIdeal a (-b) :=
      Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _)) (Ideal.subset_span (by simp))
    have hgen2 : (⟨-Polynomial.C b, 1⟩ : CoordRing45 k) * xEl ∈
        j45PointIdeal a b * j45PointIdeal a (-b) :=
      Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (Ideal.subset_span (Set.mem_insert _ _))
    have hgen3 : (⟨-Polynomial.C b, 1⟩ : CoordRing45 k) * ⟨Polynomial.C b, 1⟩ ∈
        j45PointIdeal a b * j45PointIdeal a (-b) :=
      Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (Ideal.subset_span (by simp))
    have hgen0 : xEl * xEl ∈ j45PointIdeal a b * j45PointIdeal a (-b) :=
      Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
        (Ideal.subset_span (Set.mem_insert _ _))
    rcases hs with h2y | hder
    · convert Ideal.mul_mem_left _ (⟨Polynomial.C (2 * b)⁻¹, 0⟩ : CoordRing45 k)
        (Ideal.sub_mem _ hgen1 hgen2) using 1
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_sub, mul_zero, zero_mul,
          add_zero, neg_mul, xEl]
        have hc : Polynomial.C (2 * b)⁻¹ * Polynomial.C (2 * b) = (1 : Polynomial k) := by
          rw [← map_mul, inv_mul_cancel₀ h2y, map_one]
        calc Polynomial.X - Polynomial.C a
            = Polynomial.C (2 * b)⁻¹ * Polynomial.C (2 * b) * (Polynomial.X - Polynomial.C a) := by
              rw [hc, one_mul]
          _ = Polynomial.C (2 * b)⁻¹ * ((Polynomial.X - Polynomial.C a) * Polynomial.C b -
                -(Polynomial.C b * (Polynomial.X - Polynomial.C a))) := by
              rw [map_mul, map_ofNat]; ring
      · simp [xEl]
    · set c0 : k := Q.eval a
      have hQu_ne : c0 ≠ 0 := hQa.symm ▸ hder
      convert Ideal.mul_mem_left _ (⟨Polynomial.C c0⁻¹, 0⟩ : CoordRing45 k)
        (Ideal.sub_mem _ hgen3 (Ideal.mul_mem_right (⟨R, 0⟩ : CoordRing45 k) _ hgen0)) using 1
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_sub,
          QuadraticAlgebra.im_sub, mul_zero, zero_mul, mul_one, one_mul, add_zero, sub_zero,
          neg_mul, xEl]
        have hQeq : -(Polynomial.C b * Polynomial.C b) + curvePoly45 k =
            (Polynomial.X - Polynomial.C a) * Q := by
          rw [show Polynomial.C b * Polynomial.C b = Polynomial.C (b ^ 2) by rw [sq, map_mul]]
          linear_combination hQ
        have hc : Polynomial.C c0⁻¹ * Polynomial.C c0 = (1 : Polynomial k) := by
          rw [← map_mul, inv_mul_cancel₀ hQu_ne, map_one]
        calc Polynomial.X - Polynomial.C a
            = Polynomial.C c0⁻¹ * Polynomial.C c0 * (Polynomial.X - Polynomial.C a) := by
              rw [hc, one_mul]
          _ = Polynomial.C c0⁻¹ * (-(Polynomial.C b * Polynomial.C b) + curvePoly45 k -
                (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C a) * R) := by
              rw [hQeq, hQsplit]; ring
      · simp [xEl]

private noncomputable def evalPt {k : Type} [Field k] [Fact ((5 : k) ≠ 0)]
    (f : ℤ →+* k) (ab : ℤ × ℤ) : J45 k :=
  @dite _ ((f ab.2) ^ 2 = (curvePoly45 k).eval (f ab.1) ∧
      (2 * f ab.2 ≠ 0 ∨ (curvePoly45 k).derivative.eval (f ab.1) ≠ 0))
    (Classical.propDecidable _) (fun h => j45Point (f ab.1) (f ab.2) h.1 h.2) (fun _ => 0)

private theorem list_zero_iff {k : Type} [Field k] [Fact ((5 : k) ≠ 0)]
    (f : ℤ →+* k) (pts : List (ℤ × ℤ))
    (hpts : ∀ ab ∈ pts, (f ab.2) ^ 2 = (curvePoly45 k).eval (f ab.1) ∧
      (2 * f ab.2 ≠ 0 ∨ (curvePoly45 k).derivative.eval (f ab.1) ≠ 0)) :
    ((pts.map (evalPt f)).sum = 0 ↔
      ∃ α : CoordRing45 k, α ≠ 0 ∧
        (pts.map (fun ab => j45PointIdeal (f ab.1) (f ab.2))).prod = Ideal.span {α}) := by
  let S := nonZeroDivisors (CoordRing45 k)
  let evalUnit : ℤ × ℤ → (FractionalIdeal S (FractionRing (CoordRing45 k)))ˣ := fun ab =>
    @dite _ ((f ab.2) ^ 2 = (curvePoly45 k).eval (f ab.1) ∧
        (2 * f ab.2 ≠ 0 ∨ (curvePoly45 k).derivative.eval (f ab.1) ≠ 0))
      (Classical.propDecidable _) (fun h => j45PointUnit (f ab.1) (f ab.2) h.1 h.2) (fun _ => 1)
  have hsum_eq : ∀ l : List (ℤ × ℤ),
      (l.map (evalPt f)).sum = Additive.ofMul (ClassGroup.mk _ (l.map evalUnit).prod) := by
    intro l; induction l with
    | nil => simp [map_one]
    | cons a t iht =>
      simp only [List.map_cons, List.sum_cons, List.prod_cons, iht, map_mul]
      have ha : evalPt f a = Additive.ofMul (ClassGroup.mk _ (evalUnit a)) := by
        dsimp only [evalPt, evalUnit]
        split_ifs
        · rfl
        · simp [map_one]
      rw [ha]; rfl
  have hcoe_prod : ∀ l : List (ℤ × ℤ),
      (∀ ab ∈ l, (f ab.2) ^ 2 = (curvePoly45 k).eval (f ab.1) ∧
        (2 * f ab.2 ≠ 0 ∨ (curvePoly45 k).derivative.eval (f ab.1) ≠ 0)) →
      (((l.map evalUnit).prod : (FractionalIdeal S (FractionRing (CoordRing45 k)))ˣ) :
          FractionalIdeal S (FractionRing (CoordRing45 k))) =
      (((l.map (fun ab => j45PointIdeal (f ab.1) (f ab.2))).prod : Ideal (CoordRing45 k)) :
          FractionalIdeal S (FractionRing (CoordRing45 k))) := by
    intro l; induction l with
    | nil => intro _; simp
    | cons a t iht =>
      intro hl
      have ha := hl a List.mem_cons_self
      simp only [List.map_cons, List.prod_cons, Units.val_mul, FractionalIdeal.coeIdeal_mul,
        iht fun ab hab => hl ab (List.mem_cons_of_mem _ hab)]
      congr 1; simp only [evalUnit, dif_pos ha]; rfl
  rw [hsum_eq pts]
  exact ⟨fun h0 => (ClassGroup.mk_eq_one_of_coe_ideal (hcoe_prod pts hpts)).mp
      (Additive.ofMul.injective h0),
    fun h1 => congrArg Additive.ofMul
      ((ClassGroup.mk_eq_one_of_coe_ideal (hcoe_prod pts hpts)).mpr h1)⟩

private def mkTerm (xi mi : ℤ) : List (ℤ × ℤ) :=
  if 0 ≤ mi then List.replicate mi.natAbs (xi, -5) else List.replicate mi.natAbs (xi, 5)

private theorem mkTerm_sum {k : Type} [Field k] [Fact ((5 : k) ≠ 0)] (f : ℤ →+* k)
    (xi mi : ℤ) (hy5 : (f 5) ^ 2 = (curvePoly45 k).eval (f xi))
    (hs5 : 2 * f 5 ≠ 0 ∨ (curvePoly45 k).derivative.eval (f xi) ≠ 0) :
    ((mkTerm xi mi).map (evalPt f)).sum = -(mi • j45Point (f xi) (f 5) hy5 hs5) := by
  have hevalPt : ∀ ab hy0 hs0,
      evalPt f ab = j45Point (f ab.1) (f ab.2) hy0 hs0 := fun ab h1 h2 => by
    dsimp only [evalPt]; rw [dif_pos ⟨h1, h2⟩]
  dsimp only [mkTerm]
  by_cases hmi : 0 ≤ mi
  · rw [if_pos hmi, List.map_replicate, List.sum_replicate]
    have hy_m5 : (f (-5)) ^ 2 = (curvePoly45 k).eval (f xi) := by rw [map_neg, neg_sq]; exact hy5
    have hs_m5 : 2 * f (-5) ≠ 0 ∨ (curvePoly45 k).derivative.eval (f xi) ≠ 0 := by
      rw [map_neg]; exact hs5.imp (fun h h0 => h (by linear_combination -h0)) id
    rw [hevalPt (xi, -5) hy_m5 hs_m5]
    have hneg : j45Point (f xi) (f (-5)) hy_m5 hs_m5 = -j45Point (f xi) (f 5) hy5 hs5 := by
      have h1 := neg_j45Point (f xi) (f 5) hy5 hs5 (by rw [neg_sq]; exact hy5)
        (hs5.imp (fun h h0 => h (by linear_combination -h0)) id)
      rw [h1]; congr 1; exact map_neg f 5
    rw [hneg, smul_neg, ← natCast_zsmul, Int.natAbs_of_nonneg hmi]
  · rw [if_neg hmi, List.map_replicate, List.sum_replicate, hevalPt (xi, 5) hy5 hs5,
      ← natCast_zsmul, Int.ofNat_natAbs_of_nonpos (by omega), neg_smul]

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
/-- Good reduction of `C45` and `J45` integral points modulo any `Sieve45GoodPrime`. -/
theorem sieve45_good_reduction_mod_p (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (u Z W : ℤ)
    (hcurve : 5 * Z ^ 2 = u ^ 5 - 5 * u ^ 3 + 4 * u + 5)
    (hW : W ^ 2 = 4 * Z + 5)
    (hy : (5 * (Z : ℚ)) ^ 2 = (curvePoly45 ℚ).eval (u : ℚ))
    (hsmooth : 2 * (5 * (Z : ℚ)) ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval (u : ℚ) ≠ 0)
    (m : Fin 4 → ℤ)
    (hpt : j45Point (u : ℚ) (5 * (Z : ℚ)) hy hsmooth = j45LinComb m) :
    ∃ (hy_p : (5 * (Z : ZMod p)) ^ 2 = (curvePoly45 (ZMod p)).eval (u : ZMod p))
      (hs_p : 2 * (5 * (Z : ZMod p)) ≠ 0 ∨
        (curvePoly45 (ZMod p)).derivative.eval (u : ZMod p) ≠ 0),
      j45Point (u : ZMod p) (5 * (Z : ZMod p)) hy_p hs_p =
        m 0 • sieve45BasisModP p h2 0 + m 1 • sieve45BasisModP p h2 1 +
        m 2 • sieve45BasisModP p h2 2 + m 3 • sieve45BasisModP p h2 3 ∧
      ((W : ZMod p)) ^ 2 = 4 * (5 : ZMod p)⁻¹ * (5 * (Z : ZMod p)) + 5 := by
  rcases hp with ⟨hp_prime, hp2, hp5, hp29, hp1009⟩
  have h5p : (5 : ZMod p) ≠ 0 := Fact.out
  have hp_int_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
  have h_not_dvd_29261 : ¬ ((p : ℤ) ∣ 29261) := fun hd => by
    rw [show (29261 : ℤ) = 29 * 1009 by norm_num] at hd
    rcases hp_int_prime.dvd_or_dvd hd with h1 | h1
    · exact hp29 ((Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp
        (Int.natCast_dvd_natCast.mp h1))
    · exact hp1009 ((Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp
        (Int.natCast_dvd_natCast.mp h1))
  have h_not_dvd_2 : ¬ ((p : ℤ) ∣ 2) := fun hd =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp (Int.natCast_dvd_natCast.mp hd))
  have h_not_dvd_5 : ¬ ((p : ℤ) ∣ 5) := fun hd =>
    hp5 ((Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp (Int.natCast_dvd_natCast.mp hd))
  have hbezout_eval : ∀ a : ℤ,
      (3650 * a ^ 3 + 2500 * a ^ 2 - 4400 * a + 5625) * (a ^ 5 - 5 * a ^ 3 + 4 * a + 5) +
      (-730 * a ^ 4 - 500 * a ^ 3 + 2340 * a ^ 2 - 125 * a + 284) * (5 * a ^ 4 - 15 * a ^ 2 + 4) =
      29261 := fun a => by ring
  have hgcd_not_dvd : ∀ a b : ℤ, b ^ 2 = (curvePoly45 ℤ).eval a →
      ¬ ((p : ℤ) ∣ (Int.gcd (2 * b) ((curvePoly45 ℤ).derivative.eval a) : ℤ)) := by
    intro a b hab hd
    have hpb :=
      (hp_int_prime.dvd_or_dvd (dvd_trans hd (Int.gcd_dvd_left _ _))).resolve_left h_not_dvd_2
    have hpf : (p : ℤ) ∣ a ^ 5 - 5 * a ^ 3 + 4 * a + 5 :=
      (hp_int_prime.dvd_or_dvd
        (by rw [← evalF_eq, ← hab]; exact dvd_pow hpb (by norm_num))).resolve_left h_not_dvd_5
    have hpf' : (p : ℤ) ∣ 5 * a ^ 4 - 15 * a ^ 2 + 4 := by
      have hd2 := dvd_trans hd (Int.gcd_dvd_right _ _); rw [evalFp_eq] at hd2
      exact (hp_int_prime.dvd_or_dvd hd2).resolve_left h_not_dvd_5
    exact h_not_dvd_29261 <| by
      rw [← hbezout_eval a]
      exact dvd_add (dvd_mul_of_dvd_right hpf _) (dvd_mul_of_dvd_right hpf' _)
  have hy_p : (5 * (Z : ZMod p)) ^ 2 = (curvePoly45 (ZMod p)).eval (u : ZMod p) := by
    rw [evalF_eq]
    have hcast : ((5 * Z ^ 2 : ℤ) : ZMod p) = ((u ^ 5 - 5 * u ^ 3 + 4 * u + 5 : ℤ) : ZMod p) :=
      congrArg (Int.cast : ℤ → ZMod p) hcurve
    push_cast at hcast; linear_combination 5 * hcast
  have hs_p : 2 * (5 * (Z : ZMod p)) ≠ 0 ∨
      (curvePoly45 (ZMod p)).derivative.eval (u : ZMod p) ≠ 0 := by
    by_contra h; push Not at h; rcases h with ⟨h1, h2'⟩
    have hd1 : (p : ℤ) ∣ 2 * (5 * Z) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact h1)
    have hd2 : (p : ℤ) ∣ (curvePoly45 ℤ).derivative.eval u :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp <| by
        rw [evalFp_eq]; push_cast; rw [← evalFp_eq]; exact h2'
    exact hgcd_not_dvd u (5 * Z) (by rw [evalF_eq]; linarith)
      (Int.natCast_dvd_natCast.mpr (Int.dvd_gcd hd1 hd2))
  have hW_p : ((W : ZMod p)) ^ 2 = 4 * (5 : ZMod p)⁻¹ * (5 * (Z : ZMod p)) + 5 := by
    have hcast : ((W ^ 2 : ℤ) : ZMod p) = ((4 * Z + 5 : ℤ) : ZMod p) :=
      congrArg (Int.cast : ℤ → ZMod p) hW
    push_cast at hcast; rw [hcast]
    calc (4 : ZMod p) * (Z : ZMod p) + 5
        = 4 * ((5 : ZMod p)⁻¹ * 5) * (Z : ZMod p) + 5 := by rw [inv_mul_cancel₀ h5p, mul_one]
      _ = 4 * (5 : ZMod p)⁻¹ * (5 * (Z : ZMod p)) + 5 := by ring
  refine ⟨hy_p, hs_p, ?_, hW_p⟩
  have : IsDomain RZ := rz_isDomain
  let ιQ := mkCoordHom (Int.castRingHom ℚ)
  let redP := mkCoordHom (Int.castRingHom (ZMod p))
  have hιQ_inj : Function.Injective ιQ := fun a b h => QuadraticAlgebra.ext
    (Polynomial.map_injective _ Int.cast_injective (congrArg QuadraticAlgebra.re h))
    (Polynomial.map_injective _ Int.cast_injective (congrArg QuadraticAlgebra.im h))
  have hredP_ker : ∀ z : RZ, redP z = 0 ↔ ∃ w : RZ, z = (p : RZ) * w := by
    intro z; constructor
    · intro hz
      have hpoly : ∀ q : Polynomial ℤ, q.map (Int.castRingHom (ZMod p)) = 0 →
          ∃ q' : Polynomial ℤ, q = Polynomial.C (p : ℤ) * q' := by
        intro q hq
        refine ⟨∑ n ∈ q.support, Polynomial.monomial n (q.coeff n / (p : ℤ)), ?_⟩
        ext n; rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_monomial]; rw [Finset.sum_ite_eq']
        have hdvd : (p : ℤ) ∣ q.coeff n := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
          have := congrArg (fun f => f.coeff n) hq; simpa [Polynomial.coeff_map] using this)
        by_cases hmem : n ∈ q.support
        · rw [if_pos hmem, Int.mul_ediv_cancel' hdvd]
        · rw [if_neg hmem, mul_zero]; exact Polynomial.notMem_support_iff.mp hmem
      rcases hpoly z.re (congrArg QuadraticAlgebra.re hz) with ⟨r', hr'⟩
      rcases hpoly z.im (congrArg QuadraticAlgebra.im hz) with ⟨s', hs'⟩
      exact ⟨⟨r', s'⟩, QuadraticAlgebra.ext (by simp [hr']) (by simp [hs'])⟩
    · rintro ⟨w, rfl⟩
      rw [map_mul, map_natCast, show (p : CoordRing45 (ZMod p)) = 0 from by
        apply QuadraticAlgebra.ext
        · change (p : Polynomial (ZMod p)) = 0
          rw [← Polynomial.C_eq_natCast, ZMod.natCast_self, map_zero]
        · rfl, zero_mul]
  have hptZ_p_sat : ∀ a b : ℤ, b ^ 2 = (curvePoly45 ℤ).eval a →
      ∀ z : RZ, (p : RZ) * z ∈ ptZ a b → z ∈ ptZ a b := by
    intro a b hab z hz
    let ev : RZ →+* ℤ :=
      { toFun := fun w => w.re.eval a + w.im.eval a * b
        map_one' := by change (1 : Polynomial ℤ).eval a + (0 : Polynomial ℤ).eval a * b = 1; simp
        map_zero' := by change (0 : Polynomial ℤ).eval a + (0 : Polynomial ℤ).eval a * b = 0; simp
        map_add' := fun _ _ => by
          simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, Polynomial.eval_add]; ring
        map_mul' := fun w₁ w₂ => by
          simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Polynomial.eval_add,
            Polynomial.eval_mul, zero_mul, add_zero]
          linear_combination -(w₁.im.eval a * w₂.im.eval a) * hab }
    have hle : ptZ a b ≤ RingHom.ker ev := by
      dsimp only [ptZ]; rw [Ideal.span_le]; rintro w (rfl | rfl) <;> simp [ev]
    have hev_pz : ev ((p : RZ) * z) = 0 := hle hz
    rw [map_mul, map_natCast] at hev_pz
    have hev_z : ev z = 0 :=
      (mul_eq_zero.mp hev_pz).resolve_left (Nat.cast_ne_zero.mpr hp_prime.ne_zero)
    rcases (Polynomial.dvd_iff_isRoot.mpr
      (by simp : (z.re - Polynomial.C (z.re.eval a)).IsRoot a)) with ⟨qr, hqr⟩
    rcases (Polynomial.dvd_iff_isRoot.mpr
      (by simp : (z.im - Polynomial.C (z.im.eval a)).IsRoot a)) with ⟨qs, hqs⟩
    have hdecomp : z = (⟨qr, qs⟩ : RZ) * ⟨Polynomial.X - Polynomial.C a, 0⟩ +
        ⟨Polynomial.C (z.im.eval a), 0⟩ * ⟨-Polynomial.C b, 1⟩ := by
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, mul_zero, add_zero, mul_one]
        have h1 : z.re = Polynomial.C (z.re.eval a) + qr * (Polynomial.X - Polynomial.C a) := by
          linear_combination hqr
        have h2' : Polynomial.C (z.re.eval a) = -Polynomial.C (z.im.eval a * b) := by
          rw [← map_neg]; congr 1; linarith [show z.re.eval a + z.im.eval a * b = 0 from hev_z]
        rw [h1, h2', map_mul]; ring
      · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, mul_zero, zero_mul, add_zero,
          mul_one]
        linear_combination hqs
    rw [hdecomp]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have hprod_p_sat : ∀ (L : List (ℤ × ℤ)), (∀ ab ∈ L, ab.2 ^ 2 = (curvePoly45 ℤ).eval ab.1) →
      ∀ z : RZ, (p : RZ) * z ∈ (L.map fun ab => ptZ ab.1 ab.2).prod →
      ∃ c : ℤ, ¬ ((p : ℤ) ∣ c) ∧ (c : RZ) * z ∈ (L.map fun ab => ptZ ab.1 ab.2).prod := by
    intro L; induction L with
    | nil =>
      intro _ _ _
      exact ⟨1, fun hd => hp_prime.not_dvd_one (Int.natCast_dvd_natCast.mp hd), by simp⟩
    | cons hd tl ih =>
      intro hL z hz
      simp only [List.map_cons, List.prod_cons] at hz ⊢
      have hhd := hL hd List.mem_cons_self
      have htl : ∀ ab ∈ tl, ab.2 ^ 2 = (curvePoly45 ℤ).eval ab.1 := fun ab hab =>
        hL ab (List.mem_cons_of_mem _ hab)
      set A' := (tl.map fun ab => ptZ ab.1 ab.2).prod
      have hz_p1 := hptZ_p_sat hd.1 hd.2 hhd z (Ideal.mul_le_left hz)
      let xEl : RZ := ⟨Polynomial.X - Polynomial.C hd.1, 0⟩
      have hxEl_ne : xEl ≠ 0 := fun h0 => by
        have hdeg := congrArg Polynomial.natDegree
          (by simpa [xEl, QuadraticAlgebra.re_zero] using congrArg QuadraticAlgebra.re h0 :
            Polynomial.X - Polynomial.C hd.1 = 0)
        rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_zero] at hdeg; exact one_ne_zero hdeg
      have hgen_sat : ∀ g ∈ ptZ hd.1 (-hd.2), ∃ c : ℤ, ¬ ((p : ℤ) ∣ c) ∧
          (c : RZ) * (z * g) ∈ Ideal.span {xEl} * A' := by
        intro g hg
        rcases Ideal.mem_span_singleton.mp (ptZ_mul_le hd.1 hd.2 hhd (Ideal.mul_mem_mul hz_p1 hg))
          with ⟨w, hw⟩
        have hpxw : xEl * ((p : RZ) * w) ∈ Ideal.span {xEl} * A' := by
          have h2' : (ptZ hd.1 hd.2 * A') * ptZ hd.1 (-hd.2) ≤ Ideal.span {xEl} * A' := by
            rw [mul_right_comm]; exact Ideal.mul_mono_left (ptZ_mul_le hd.1 hd.2 hhd)
          have h3 : xEl * ((p : RZ) * w) = ((p : RZ) * z) * g := by
            calc xEl * ((p : RZ) * w) = (p : RZ) * (xEl * w) := by ring
              _ = (p : RZ) * (z * g) := by rw [← hw]
              _ = ((p : RZ) * z) * g := by ring
          rw [h3]; exact h2' (Ideal.mul_mem_mul hz hg)
        rcases ih htl w (cancel_xEl xEl hxEl_ne A' ((p : RZ) * w) hpxw) with ⟨c, hc, hcw⟩
        exact ⟨c, hc, by
          rw [hw, show (c : RZ) * (xEl * w) = xEl * ((c : RZ) * w) by ring]
          exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) hcw⟩
      rcases hgen_sat xEl (Ideal.subset_span (Set.mem_insert _ _)) with ⟨c1, hc1, h1⟩
      rcases hgen_sat ⟨Polynomial.C hd.2, 1⟩ (Ideal.subset_span (by simp)) with ⟨c2, hc2, h2'⟩
      have hc12_mem : ∀ g ∈ ptZ hd.1 (-hd.2),
          ((c1 * c2 : ℤ) : RZ) * z * g ∈ Ideal.span {xEl} * A' := by
        intro g hg
        refine Submodule.span_induction ?_ (by simp)
          (fun _ _ _ _ hx hy => by rw [mul_add]; exact Ideal.add_mem _ hx hy)
          (fun r x _ hx => by
            change ((c1 * c2 : ℤ) : RZ) * z * (r * x) ∈ Ideal.span {xEl} * A'
            rw [show ((c1 * c2 : ℤ) : RZ) * z * (r * x) =
              r * (((c1 * c2 : ℤ) : RZ) * z * x) by ring]
            exact Ideal.mul_mem_left _ r hx) hg
        rintro g0 (rfl | rfl)
        · push_cast; rw [show (c1 : RZ) * c2 * z * xEl = c2 * (c1 * (z * xEl)) by ring]
          exact Ideal.mul_mem_left _ _ h1
        · push_cast
          have heq : (⟨-Polynomial.C (-hd.2), 1⟩ : RZ) = ⟨Polynomial.C hd.2, 1⟩ := by
            apply QuadraticAlgebra.ext <;> simp
          rw [heq, show (c1 : RZ) * c2 * z * ⟨Polynomial.C hd.2, 1⟩ =
            c1 * (c2 * (z * ⟨Polynomial.C hd.2, 1⟩)) by ring]
          exact Ideal.mul_mem_left _ _ h2'
      set d_hd : ℤ := (Int.gcd (2 * hd.2) ((curvePoly45 ℤ).derivative.eval hd.1) : ℤ)
      have hd_mem : (d_hd : RZ) * xEl ∈ ptZ hd.1 hd.2 * ptZ hd.1 (-hd.2) :=
        ptZ_gcd_mem hd.1 hd.2 hhd
      have hmul_mem : ((c1 * c2 : ℤ) : RZ) * z * ((d_hd : RZ) * xEl) ∈
          Ideal.span {xEl} * (ptZ hd.1 hd.2 * A') := by
        refine Submodule.mul_induction_on hd_mem ?_
          (fun _ _ hx hy => by rw [mul_add]; exact Ideal.add_mem _ hx hy)
        intro u1 hu1 v1 hv1
        rw [show ((c1 * c2 : ℤ) : RZ) * z * (u1 * v1) =
          u1 * (((c1 * c2 : ℤ) : RZ) * z * v1) by ring]
        have hprod := Ideal.mul_mem_mul hu1 (hc12_mem v1 hv1)
        rwa [← Ideal.mul_assoc, Ideal.mul_comm (ptZ hd.1 hd.2) (Ideal.span {xEl}),
          Ideal.mul_assoc] at hprod
      refine ⟨c1 * c2 * d_hd, fun hdvd => ?_, cancel_xEl xEl hxEl_ne _ _ (by
        convert hmul_mem using 1; push_cast; ring)⟩
      rcases hp_int_prime.dvd_or_dvd hdvd with h12 | h3
      · exact (hp_int_prime.dvd_or_dvd h12).elim hc1 hc2
      · exact hgcd_not_dvd hd.1 hd.2 hhd h3
  have hprod_N_sat : ∀ (L : List (ℤ × ℤ)), (∀ ab ∈ L, ab.2 ^ 2 = (curvePoly45 ℤ).eval ab.1) →
      ∀ (N : ℕ), N ≠ 0 → ∀ z : RZ, (N : RZ) * z ∈ (L.map fun ab => ptZ ab.1 ab.2).prod →
      ∃ c : ℤ, ¬ ((p : ℤ) ∣ c) ∧ (c : RZ) * z ∈ (L.map fun ab => ptZ ab.1 ab.2).prod := by
    intro L hL N; induction N using Nat.strong_induction_on with
    | h N ih =>
      intro hN z hz
      by_cases hpd : p ∣ N
      · rcases hpd with ⟨M, rfl⟩
        have hM_ne : M ≠ 0 := fun h0 => hN (by simp [h0])
        have hM_lt : M < p * M := by nlinarith [hp_prime.one_lt, Nat.pos_of_ne_zero hM_ne]
        rcases hprod_p_sat L hL ((M : RZ) * z) (by convert hz using 1; push_cast; ring) with
          ⟨c1, hc1, hcz⟩
        rcases ih M hM_lt hM_ne ((c1 : RZ) * z) (by convert hcz using 1; ring) with ⟨c2, hc2, hcz2⟩
        exact ⟨c2 * c1, fun hd => (hp_int_prime.dvd_or_dvd hd).elim hc2 hc1,
          by convert hcz2 using 1; push_cast; ring⟩
      · exact ⟨(N : ℤ), fun hd => hpd (Int.natCast_dvd_natCast.mp hd), by simpa using hz⟩
  have hstrip_p : ∀ z : RZ, z ≠ 0 → ∃ (k : ℕ) (z0 : RZ), z = (p : RZ) ^ k * z0 ∧ redP z0 ≠ 0 := by
    let mu : RZ → ℕ := fun w =>
      (∑ n ∈ w.re.support, (w.re.coeff n).natAbs) + (∑ n ∈ w.im.support, (w.im.coeff n).natAbs)
    have hmu_pos : ∀ w : RZ, w ≠ 0 → 0 < mu w := fun w hw => by
      by_contra h0; have hsum0 : mu w = 0 := by omega
      have h0p : ∀ q : Polynomial ℤ, ∑ n ∈ q.support, (q.coeff n).natAbs = 0 → q = 0 := by
        intro q hq; ext n; by_cases hm : n ∈ q.support
        · exact Int.natAbs_eq_zero.mp (Finset.sum_eq_zero_iff.mp hq n hm)
        · exact Polynomial.notMem_support_iff.mp hm
      exact hw (QuadraticAlgebra.ext (h0p _ (by dsimp only [mu] at hsum0; omega))
        (h0p _ (by dsimp only [mu] at hsum0; omega)))
    have hmu_mul : ∀ w : RZ, mu ((p : RZ) * w) = p * mu w := fun w => by
      have hpoly : ∀ f : Polynomial ℤ,
          ∑ n ∈ (Polynomial.C (p : ℤ) * f).support, ((Polynomial.C (p : ℤ) * f).coeff n).natAbs =
          p * ∑ n ∈ f.support, (f.coeff n).natAbs := fun f => by
        have hsupp : (Polynomial.C (p : ℤ) * f).support = f.support := by
          ext n; simp [Polynomial.mem_support_iff, hp_prime.ne_zero]
        rw [hsupp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Polynomial.coeff_C_mul, Int.natAbs_mul, Int.natAbs_natCast]
      have hre : ((p : RZ) * w).re = Polynomial.C (p : ℤ) * w.re := by
        change Polynomial.C (p : ℤ) * w.re + curvePoly45 ℤ * 0 * w.im = _; simp
      have him : ((p : RZ) * w).im = Polynomial.C (p : ℤ) * w.im := by
        change Polynomial.C (p : ℤ) * w.im + 0 * w.re + 0 * 0 * w.im = _; simp
      dsimp only [mu]; rw [hre, him, hpoly, hpoly, mul_add]
    have hstrong : ∀ B : ℕ, ∀ z : RZ, mu z ≤ B → z ≠ 0 →
        ∃ (k : ℕ) (z0 : RZ), z = (p : RZ) ^ k * z0 ∧ redP z0 ≠ 0 := by
      intro B; induction B using Nat.strong_induction_on with
      | h B ih =>
        intro z hzB hzne
        by_cases hred : redP z = 0
        · rcases (hredP_ker z).mp hred with ⟨w, rfl⟩
          have hw_ne : w ≠ 0 := fun h0 => hzne (by simp [h0])
          have hmu_w : mu w < mu ((p : RZ) * w) := by
            rw [hmu_mul]; nlinarith [hp_prime.one_lt, hmu_pos w hw_ne]
          rcases ih (mu w) (lt_of_lt_of_le hmu_w hzB) w le_rfl hw_ne with ⟨k, z0, hw_eq, hz0⟩
          exact ⟨k + 1, z0, by rw [hw_eq, pow_succ']; ring, hz0⟩
        · exact ⟨0, z, by simp, hred⟩
    intro z hzne; exact hstrong (mu z) z le_rfl hzne
  have hmem_mt : ∀ {xi mi : ℤ} {ab : ℤ × ℤ},
      ab ∈ mkTerm xi mi → ab.1 = xi ∧ (ab.2 = 5 ∨ ab.2 = -5) := fun h => by
    dsimp only [mkTerm] at h; split_ifs at h <;>
      (rw [List.mem_replicate] at h; rcases h with ⟨_, rfl⟩; simp)
  let L : List (ℤ × ℤ) :=
    (u, 5 * Z) :: (mkTerm (-2) (m 0) ++ mkTerm (-1) (m 1) ++ mkTerm 0 (m 2) ++ mkTerm 1 (m 3))
  have hL_on_curve : ∀ ab ∈ L, ab.2 ^ 2 = (curvePoly45 ℤ).eval ab.1 := fun ab hab => by
    have h5sq : ∀ x ∈ ([-2, -1, 0, 1] : List ℤ), ∀ s : ℤ, s = 5 ∨ s = -5 →
        s ^ 2 = (curvePoly45 ℤ).eval x := fun x hx s hs => by
      rw [evalF_eq]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num
    simp only [L, List.mem_cons, List.mem_append] at hab
    rcases hab with rfl | (((h0 | h1) | h2') | h3)
    · rw [evalF_eq]; linarith
    · rcases hmem_mt h0 with ⟨h1', h2''⟩; rw [h1']; exact h5sq _ (by simp) _ h2''
    · rcases hmem_mt h1 with ⟨h1', h2''⟩; rw [h1']; exact h5sq _ (by simp) _ h2''
    · rcases hmem_mt h2' with ⟨h1', h2''⟩; rw [h1']; exact h5sq _ (by simp) _ h2''
    · rcases hmem_mt h3 with ⟨h1', h2''⟩; rw [h1']; exact h5sq _ (by simp) _ h2''
  have hL_valid : ∀ {k : Type} [Field k] (f : ℤ →+* k),
      (2 * f (5 * Z) ≠ 0 ∨ (curvePoly45 k).derivative.eval (f u) ≠ 0) → (2 * f 5 ≠ 0) →
      ∀ ab ∈ L, (f ab.2) ^ 2 = (curvePoly45 k).eval (f ab.1) ∧
        (2 * f ab.2 ≠ 0 ∨ (curvePoly45 k).derivative.eval (f ab.1) ≠ 0) := by
    intro k _ f hsm h25 ab hab; constructor
    · simpa [evalF_eq] using congrArg f (hL_on_curve ab hab)
    · have h2mt : ∀ {xi mi : ℤ}, ab ∈ mkTerm xi mi → 2 * f ab.2 ≠ 0 := fun hm => by
        rcases (hmem_mt hm).2 with h5 | h5 <;> rw [h5] <;> simpa [map_neg] using h25
      simp only [L, List.mem_cons, List.mem_append] at hab
      rcases hab with rfl | (((h0 | h1) | h2') | h3)
      · exact hsm
      · exact Or.inl (h2mt h0)
      · exact Or.inl (h2mt h1)
      · exact Or.inl (h2mt h2')
      · exact Or.inl (h2mt h3)
  have hsumQ_zero : (L.map (evalPt (Int.castRingHom ℚ))).sum = 0 := by
    have hev : ∀ ab hy0 hs0, evalPt (Int.castRingHom ℚ) ab =
        j45Point ((Int.castRingHom ℚ) ab.1) ((Int.castRingHom ℚ) ab.2) hy0 hs0 :=
      fun ab h1 h2 => by dsimp only [evalPt]; rw [dif_pos ⟨h1, h2⟩]
    simp only [L, List.map_cons, List.map_append, List.sum_cons, List.sum_append]
    rw [hev (u, 5 * Z) (by simpa using hy) (by simpa using hsmooth)]
    rw [mkTerm_sum (Int.castRingHom ℚ) (-2) (m 0)
      (by simp [curvePoly45, polyF45]; norm_num) (Or.inl (by norm_num))]
    rw [mkTerm_sum (Int.castRingHom ℚ) (-1) (m 1)
      (by simp [curvePoly45, polyF45]; norm_num) (Or.inl (by norm_num))]
    rw [mkTerm_sum (Int.castRingHom ℚ) 0 (m 2)
      (by simp [curvePoly45, polyF45]; norm_num) (Or.inl (by norm_num))]
    rw [mkTerm_sum (Int.castRingHom ℚ) 1 (m 3)
      (by simp [curvePoly45, polyF45]; norm_num) (Or.inl (by norm_num))]
    have hpt' : j45Point ((Int.castRingHom ℚ) u) ((Int.castRingHom ℚ) (5 * Z))
        (by simpa using hy) (by simpa using hsmooth) =
        m 0 • P1_45 + m 1 • P2_45 + m 2 • P3_45 + m 3 • P4_45 := by
      have hcast_pt : j45Point ((Int.castRingHom ℚ) u) ((Int.castRingHom ℚ) (5 * Z))
          (by simpa using hy) (by simpa using hsmooth) =
          j45Point (u : ℚ) (5 * (Z : ℚ)) hy hsmooth := by congr 1; simp
      rw [hcast_pt, hpt]; rfl
    change j45Point ((Int.castRingHom ℚ) u) ((Int.castRingHom ℚ) (5 * Z)) _ _ +
      (((-(m 0 • P1_45) + -(m 1 • P2_45)) + -(m 2 • P3_45)) + -(m 3 • P4_45)) = 0
    rw [hpt']; abel
  rcases (list_zero_iff (Int.castRingHom ℚ) L
    (hL_valid (Int.castRingHom ℚ) (by simpa using hsmooth) (by norm_num))).mp hsumQ_zero with
    ⟨α, hα_ne, hα_eq⟩
  set A : Ideal RZ := (L.map fun ab => ptZ ab.1 ab.2).prod
  have hmapA_Q : Ideal.map ιQ A = Ideal.span {α} := by rw [← hα_eq]; exact ideal_map_prod _ L
  rcases coord_clear_Q α with ⟨Nα, α1, hNα_ne, hα1_eq⟩
  have hα1_ne : α1 ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hα1_eq
    have hNα_q : (Nα : CoordRing45 ℚ) ≠ 0 := by
      rw [natCast_coord]; intro h0'
      exact hNα_ne (by simpa using congrArg (fun z : CoordRing45 ℚ => z.re.coeff 0) h0')
    exact (mul_eq_zero.mp hα1_eq).elim hNα_q hα_ne
  rcases hstrip_p α1 hα1_ne with ⟨kα, α0, hα1_p, hred_α0_ne⟩
  have hnat_unit : ∀ M : ℕ, M ≠ 0 → IsUnit (M : CoordRing45 ℚ) := fun M hM =>
    ⟨⟨(M : CoordRing45 ℚ), ⟨Polynomial.C (M : ℚ)⁻¹, 0⟩,
      by rw [natCast_coord, mul_comm]; exact inv_C_mul_coord (Nat.cast_ne_zero.mpr hM),
      by rw [natCast_coord]; exact inv_C_mul_coord (Nat.cast_ne_zero.mpr hM)⟩, rfl⟩
  have hspan_α0 : Ideal.span {ιQ α0} = Ideal.span {α} := by
    have hmul_eq : (Nα : CoordRing45 ℚ) * α = ((p ^ kα : ℕ) : CoordRing45 ℚ) * ιQ α0 := by
      rw [hα1_eq, hα1_p, map_mul, map_pow, map_natCast, Nat.cast_pow]
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      rcases hnat_unit (p ^ kα) (pow_ne_zero _ hp_prime.ne_zero) with ⟨u1, hu1⟩
      refine ⟨(u1⁻¹ : (CoordRing45 ℚ)ˣ) * (Nα : CoordRing45 ℚ), ?_⟩
      calc ιQ α0 = (u1⁻¹ : (CoordRing45 ℚ)ˣ) * ((u1 : CoordRing45 ℚ) * ιQ α0) := by
            rw [← mul_assoc]; simp
        _ = (u1⁻¹ : (CoordRing45 ℚ)ˣ) * ((Nα : CoordRing45 ℚ) * α) := by rw [hu1, ← hmul_eq]
        _ = α * ((u1⁻¹ : (CoordRing45 ℚ)ˣ) * (Nα : CoordRing45 ℚ)) := by ring
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      rcases hnat_unit Nα hNα_ne with ⟨u2, hu2⟩
      refine ⟨(u2⁻¹ : (CoordRing45 ℚ)ˣ) * ((p ^ kα : ℕ) : CoordRing45 ℚ), ?_⟩
      calc α = (u2⁻¹ : (CoordRing45 ℚ)ˣ) * ((u2 : CoordRing45 ℚ) * α) := by rw [← mul_assoc]; simp
        _ = (u2⁻¹ : (CoordRing45 ℚ)ˣ) * (((p ^ kα : ℕ) : CoordRing45 ℚ) * ιQ α0) := by
            rw [hu2, hmul_eq]
        _ = ιQ α0 * ((u2⁻¹ : (CoordRing45 ℚ)ˣ) * ((p ^ kα : ℕ) : CoordRing45 ℚ)) := by ring
  rw [← hspan_α0] at hmapA_Q
  have hmapA_p_span : Ideal.map redP A = Ideal.span {redP α0} := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]; intro z hz
      rcases Ideal.mem_span_singleton.mp (hmapA_Q ▸ Ideal.mem_map_of_mem ιQ hz) with ⟨β, hβ⟩
      rcases coord_clear_Q β with ⟨Nβ, βZ, hNβ_ne, hβZ⟩
      have hNz : (Nβ : RZ) * z = βZ * α0 := hιQ_inj (by
        rw [map_mul, map_natCast, hβ, map_mul, ← hβZ]; ring)
      have hcancel_p : ∀ M : ℕ, M ≠ 0 → ∀ β' : RZ, (M : RZ) * z = β' * α0 →
          redP z ∈ Ideal.span {redP α0} := by
        intro M; induction M using Nat.strong_induction_on with
        | h M ih =>
          intro hM β' hMz
          by_cases hpd : p ∣ M
          · rcases hpd with ⟨M', rfl⟩
            have hM'_ne : M' ≠ 0 := fun h0 => hM (by simp [h0])
            have hred0 : redP β' * redP α0 = 0 := by
              rw [← map_mul, ← hMz, Nat.cast_mul, mul_assoc, map_mul, map_natCast,
                natCast_coord, ZMod.natCast_self, map_zero]
              change (0 : CoordRing45 (ZMod p)) * _ = 0; rw [zero_mul]
            rcases (hredP_ker β').mp ((mul_eq_zero.mp hred0).resolve_right hred_α0_ne) with
              ⟨β'', rfl⟩
            have hp_ne_RZ : (p : RZ) ≠ 0 := fun h0 => by
              have h1 := congrArg ιQ h0; rw [map_natCast, map_zero, natCast_coord] at h1
              exact hp_prime.ne_zero
                (by simpa using congrArg (fun w : CoordRing45 ℚ => w.re.coeff 0) h1)
            have hM'z : (M' : RZ) * z = β'' * α0 := mul_left_cancel₀ hp_ne_RZ (by
              calc (p : RZ) * ((M' : RZ) * z) = ((p * M' : ℕ) : RZ) * z := by push_cast; ring
                _ = (p : RZ) * β'' * α0 := hMz
                _ = (p : RZ) * (β'' * α0) := by ring)
            exact ih M' (by nlinarith [hp_prime.one_lt, Nat.pos_of_ne_zero hM'_ne]) hM'_ne β'' hM'z
          · have hMp_ne : (M : ZMod p) ≠ 0 := fun h0 => hpd ((ZMod.natCast_eq_zero_iff M p).mp h0)
            rw [Ideal.mem_span_singleton]
            refine ⟨⟨Polynomial.C (M : ZMod p)⁻¹, 0⟩ * redP β', ?_⟩
            have hred_eq : redP ((M : RZ) * z) = redP (β' * α0) := congrArg redP hMz
            rw [map_mul, map_natCast, map_mul] at hred_eq
            have hMinv : (⟨Polynomial.C (M : ZMod p)⁻¹, 0⟩ : CoordRing45 (ZMod p)) *
                (M : CoordRing45 (ZMod p)) = 1 := by
              rw [natCast_coord]; exact inv_C_mul_coord hMp_ne
            calc redP z = 1 * redP z := (one_mul _).symm
              _ = (⟨Polynomial.C (M : ZMod p)⁻¹, 0⟩ : CoordRing45 (ZMod p)) *
                  ((M : CoordRing45 (ZMod p)) * redP z) := by rw [← mul_assoc, hMinv]
              _ = redP α0 * (⟨Polynomial.C (M : ZMod p)⁻¹, 0⟩ * redP β') := by rw [hred_eq]; ring
      exact hcancel_p Nβ hNβ_ne βZ hNz
    · rw [Ideal.span_singleton_le_iff_mem]
      have hα0_in : ιQ α0 ∈ Ideal.map ιQ A := hmapA_Q.symm ▸ Ideal.subset_span (Set.mem_singleton _)
      have hclear_mem : ∀ x ∈ Ideal.map ιQ A,
          ∃ (N : ℕ) (xZ : RZ), N ≠ 0 ∧ (N : CoordRing45 ℚ) * x = ιQ xZ ∧ xZ ∈ A := by
        intro x hx
        refine Submodule.span_induction ?_ ⟨1, 0, one_ne_zero, by simp, A.zero_mem⟩
          (fun _ _ _ _ hx' hy' => by
            rcases hx' with ⟨N1, xZ, hN1, hx1, hxA⟩
            rcases hy' with ⟨N2, yZ, hN2, hy1, hyA⟩
            refine ⟨N1 * N2, (N2 : RZ) * xZ + (N1 : RZ) * yZ, mul_ne_zero hN1 hN2, ?_,
              A.add_mem (A.mul_mem_left _ hxA) (A.mul_mem_left _ hyA)⟩
            rw [map_add, map_mul, map_mul, map_natCast, map_natCast, ← hx1, ← hy1, Nat.cast_mul]
            ring)
          (fun r x _ hx' => by
            rcases hx' with ⟨N1, xZ, hN1, hx1, hxA⟩
            rcases coord_clear_Q r with ⟨N2, rZ, hN2, hr1⟩
            refine ⟨N1 * N2, rZ * xZ, mul_ne_zero hN1 hN2, ?_, A.mul_mem_left _ hxA⟩
            rw [map_mul, ← hr1, ← hx1, Nat.cast_mul]
            change ((N1 : CoordRing45 ℚ) * (N2 : CoordRing45 ℚ)) * (r * x) = _; ring) hx
        rintro _ ⟨a, ha, rfl⟩; exact ⟨1, a, one_ne_zero, by simp, ha⟩
      rcases hclear_mem (ιQ α0) hα0_in with ⟨N0, z0, hN0_ne, hN0_eq, hz0A⟩
      have hN0α : (N0 : RZ) * α0 ∈ A := by
        have hN0_rz : (N0 : RZ) * α0 = z0 := hιQ_inj (by rw [map_mul, map_natCast]; exact hN0_eq)
        rw [hN0_rz]; exact hz0A
      rcases hprod_N_sat L hL_on_curve N0 hN0_ne α0 hN0α with ⟨c, hc_ndvd, hcα⟩
      have hcp_ne : (c : ZMod p) ≠ 0 := fun h0 =>
        hc_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
      have hc_red : (c : CoordRing45 (ZMod p)) * redP α0 ∈ Ideal.map redP A := by
        have := Ideal.mem_map_of_mem redP hcα; rwa [map_mul, map_intCast] at this
      have hmul := Ideal.mul_mem_left _
        (⟨Polynomial.C (c : ZMod p)⁻¹, 0⟩ : CoordRing45 (ZMod p)) hc_red
      rwa [← mul_assoc, show (⟨Polynomial.C (c : ZMod p)⁻¹, 0⟩ : CoordRing45 (ZMod p)) *
        (c : CoordRing45 (ZMod p)) = 1 from by rw [intCast_coord]; exact inv_C_mul_coord hcp_ne,
        one_mul] at hmul
  have hsumP_zero : (L.map (evalPt (Int.castRingHom (ZMod p)))).sum = 0 :=
    (list_zero_iff (Int.castRingHom (ZMod p)) L
      (hL_valid (Int.castRingHom (ZMod p)) (by simpa using hs_p)
        (by simpa using mul_ne_zero h2 h5p))).mpr
      ⟨redP α0, hred_α0_ne, (ideal_map_prod (Int.castRingHom (ZMod p)) L).symm.trans hmapA_p_span⟩
  have hevP : ∀ ab hy0 hs0, evalPt (Int.castRingHom (ZMod p)) ab =
      j45Point ((Int.castRingHom (ZMod p)) ab.1) ((Int.castRingHom (ZMod p)) ab.2) hy0 hs0 :=
    fun ab h1 h2 => by dsimp only [evalPt]; rw [dif_pos ⟨h1, h2⟩]
  simp only [L, List.map_cons, List.map_append, List.sum_cons, List.sum_append] at hsumP_zero
  rw [hevP (u, 5 * Z) (by simpa using hy_p) (by simpa using hs_p)] at hsumP_zero
  rw [mkTerm_sum (Int.castRingHom (ZMod p)) (-2) (m 0) (by simp [curvePoly45, polyF45]; ring)
    (Or.inl (by simpa using mul_ne_zero h2 h5p))] at hsumP_zero
  rw [mkTerm_sum (Int.castRingHom (ZMod p)) (-1) (m 1) (by simp [curvePoly45, polyF45]; ring)
    (Or.inl (by simpa using mul_ne_zero h2 h5p))] at hsumP_zero
  rw [mkTerm_sum (Int.castRingHom (ZMod p)) 0 (m 2) (by simp [curvePoly45, polyF45]; ring)
    (Or.inl (by simpa using mul_ne_zero h2 h5p))] at hsumP_zero
  rw [mkTerm_sum (Int.castRingHom (ZMod p)) 1 (m 3) (by simp [curvePoly45, polyF45]; ring)
    (Or.inl (by simpa using mul_ne_zero h2 h5p))] at hsumP_zero
  have hsumP_clean : j45Point (u : ZMod p) (5 * (Z : ZMod p)) hy_p hs_p +
      (((-(m 0 • sieve45BasisModP p h2 0) + -(m 1 • sieve45BasisModP p h2 1)) +
        -(m 2 • sieve45BasisModP p h2 2)) + -(m 3 • sieve45BasisModP p h2 3)) = 0 := by
    convert hsumP_zero using 1
    congr 1
    · congr 1; simp
    · simp only [sieve45BasisModP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue, map_neg, map_ofNat, map_zero, map_one]
  exact eq_of_sub_eq_zero (by rw [← hsumP_clean]; abel)

end SingmastersConjecture

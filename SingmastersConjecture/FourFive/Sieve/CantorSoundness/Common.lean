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
# Mordell–Weil Sieve Cantor Soundness: Shared Definitions and Helpers
-/

@[expose] public section

namespace SingmastersConjecture

/-- Monic numerator polynomial `a(X)` of a concrete `Sieve45Div` reduced modulo `q`. -/
noncomputable def s45DivA (q : ℕ) (d : Sieve45Div) : Polynomial (ZMod q) := match d with
  | some none => 1
  | some (some (Sum.inl (u0, _))) => Polynomial.X - Polynomial.C (u0 : ZMod q)
  | some (some (Sum.inr (u1, u0, _, _))) =>
    Polynomial.X ^ 2 + Polynomial.C (u1 : ZMod q) * Polynomial.X + Polynomial.C (u0 : ZMod q)
  | none => 1

/-- Remainder polynomial `b(X)` of a concrete `Sieve45Div` reduced modulo `q`. -/
noncomputable def s45DivB (q : ℕ) (d : Sieve45Div) : Polynomial (ZMod q) := match d with
  | some none => 0
  | some (some (Sum.inl (_, v0))) => Polynomial.C (v0 : ZMod q)
  | some (some (Sum.inr (_, _, v1, v0))) =>
    Polynomial.C (v1 : ZMod q) * Polynomial.X + Polynomial.C (v0 : ZMod q)
  | none => 0

/-- Validity invariant for a concrete `Sieve45Div` over `ZMod q`. -/
def s45Valid (q : ℕ) (d : Sieve45Div) : Prop := match d with
  | some none => True
  | some (some (Sum.inl (u0, v0))) =>
    u0 < q ∧ v0 < q ∧ s45DivA q (s45Deg1 u0 v0) ∣ curvePoly45 (ZMod q) -
      (s45DivB q (s45Deg1 u0 v0)) ^ 2
  | some (some (Sum.inr (u1, u0, v1, v0))) =>
    u1 < q ∧ u0 < q ∧ v1 < q ∧ v0 < q ∧
      s45DivA q (s45Deg2 u1 u0 v1 v0) ∣ curvePoly45 (ZMod q) -
        (s45DivB q (s45Deg2 u1 u0 v1 v0)) ^ 2
  | none => False

/-- Evaluation of a dense little-endian `ℕ`-coefficient list as a polynomial over `ZMod p`. -/
noncomputable def s45PEval (p : ℕ) : List ℕ → Polynomial (ZMod p) :=
  List.foldr (fun c acc => Polynomial.C (c : ZMod p) + Polynomial.X * acc) 0

/-- Galois conjugation on the coordinate ring `CoordRing45 (ZMod q)`. -/
noncomputable def s45ConjRing (q : ℕ) [Fact q.Prime] :
    CoordRing45 (ZMod q) ≃+* CoordRing45 (ZMod q) where
  toFun x := ⟨x.re, -x.im⟩
  invFun x := ⟨x.re, -x.im⟩
  left_inv x := by apply QuadraticAlgebra.ext <;> simp
  right_inv x := by apply QuadraticAlgebra.ext <;> simp
  map_mul' x y := by
    apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;>
      ring
  map_add' x y := by
    apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add];
      ring

theorem s45ConjRing_apply (q : ℕ) [Fact q.Prime] (x : CoordRing45 (ZMod q)) :
    s45ConjRing q x = ⟨x.re, -x.im⟩ := rfl

theorem s45_deg2_monic {q : ℕ} [Fact q.Prime] (u1 u0 : ZMod q) :
    (Polynomial.X ^ 2 + Polynomial.C u1 * Polynomial.X + Polynomial.C u0).Monic := by
  rw [add_assoc]; exact Polynomial.monic_X_pow_add (by compute_degree!)

theorem s45_deg2_natDeg {q : ℕ} [Fact q.Prime] (u1 u0 : ZMod q) :
    (Polynomial.X ^ 2 + Polynomial.C u1 * Polynomial.X + Polynomial.C u0).natDegree = 2 := by
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by compute_degree!)]; simp

theorem s45_deg1_lt2 {q : ℕ} [Fact q.Prime] (v1 v0 : ZMod q) :
    (Polynomial.C v1 * Polynomial.X + Polynomial.C v0).natDegree < 2 := by compute_degree!

theorem s45_divA_monic (q : ℕ) [Fact q.Prime] (d : Sieve45Div) : (s45DivA q d).Monic := by
  rcases d with _ | (_ | (⟨_, _⟩ | ⟨_, _, _, _⟩)) <;>
    first | exact Polynomial.monic_one | exact Polynomial.monic_X_sub_C _ | exact s45_deg2_monic _ _

theorem s45_divA_ne (q : ℕ) [Fact q.Prime] (d : Sieve45Div) : s45DivA q d ≠ 0 :=
  (s45_divA_monic q d).ne_zero

theorem s45_valid_dvd (q : ℕ) (d : Sieve45Div) (hd : s45Valid q d) :
    s45DivA q d ∣ curvePoly45 (ZMod q) - (s45DivB q d) ^ 2 := by
  rcases d with _ | (_ | (⟨_, _⟩ | ⟨_, _, _, _⟩)) <;>
    first | exact False.elim hd | exact one_dvd _ | exact hd.2.2 | exact hd.2.2.2.2

theorem s45_divA_deg (q : ℕ) [Fact q.Prime] (d : Sieve45Div) : (s45DivA q d).natDegree ≤ 2 := by
  rcases d with _ | (_ | (⟨_, _⟩ | ⟨_, _, _, _⟩))
  · simp [s45DivA]
  · simp [s45DivA]
  · dsimp only [s45DivA]; rw [Polynomial.natDegree_X_sub_C]; omega
  · exact le_of_eq (s45_deg2_natDeg _ _)

theorem s45_divB_lt (q : ℕ) [Fact q.Prime] (d : Sieve45Div) :
    (s45DivA q d = 1 ∧ s45DivB q d = 0) ∨ (s45DivB q d).natDegree < (s45DivA q d).natDegree := by
  rcases d with _ | (_ | (⟨_, _⟩ | ⟨_, _, _, _⟩))
  · left; exact ⟨rfl, rfl⟩
  · left; exact ⟨rfl, rfl⟩
  · right; dsimp only [s45DivA, s45DivB]; rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_C]
    omega
  · right; dsimp only [s45DivA, s45DivB]; rw [s45_deg2_natDeg]; exact s45_deg1_lt2 _ _

theorem s45_degF (p : ℕ) [Fact p.Prime] [h5 : Fact ((5 : ZMod p) ≠ 0)] :
    (curvePoly45 (ZMod p)).natDegree = 5 := by
  have heq : curvePoly45 (ZMod p) = Polynomial.C (5 : ZMod p) * Polynomial.X ^ 5 +
      (-(25 : Polynomial (ZMod p)) * Polynomial.X ^ 3 + 20 * Polynomial.X + 25) := by
    simp only [curvePoly45, polyF45, Polynomial.C_ofNat]; ring
  rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt, Polynomial.natDegree_C_mul h5.out,
    Polynomial.natDegree_X_pow]
  rw [Polynomial.natDegree_C_mul h5.out, Polynomial.natDegree_X_pow]; compute_degree!

theorem s45_curvePoly_ne (p : ℕ) [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] :
    curvePoly45 (ZMod p) ≠ 0 := fun h0 => by
  have := s45_degF p; rw [h0, Polynomial.natDegree_zero] at this; omega

theorem s45_fNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : sieve45FNat n k = k n := by cases n <;> rfl

theorem s45_ne_of_beq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := fun heq => by
  subst heq; rw [Nat.beq_refl] at h; cases h

theorem s45_beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem s45_natCast_sub {p a b : ℕ} (h : b ≤ a) :
    (((a - b) % p : ℕ) : ZMod p) = (a : ZMod p) - b := by
  rw [ZMod.natCast_mod, Nat.cast_sub h]

theorem s45_natCast_neg_mod (p : ℕ) (hp : 0 < p) (n : ℕ) :
    (((p - n % p) % p : ℕ) : ZMod p) = -(n : ZMod p) := by
  rw [s45_natCast_sub (le_of_lt (Nat.mod_lt n hp)), ZMod.natCast_self, ZMod.natCast_mod, zero_sub]

theorem s45_ideal_swap4 {R : Type} [CommRing R] (A B C D : Ideal R) :
    (A * B) * (C * D) = (A * C) * (B * D) := by
  rw [mul_assoc, ← mul_assoc B C D, mul_comm B C, mul_assoc C B D, ← mul_assoc]

theorem s45_master_eq_gen {R : Type} [CommRing R] [IsDomain R] (σ : R ≃+* R)
    (J K : Ideal R) (x : R) (hxne : x ≠ 0) (hJK : J ≤ K)
    (hJJ : J * Ideal.map σ J = Ideal.span {x}) (hKK : K * Ideal.map σ K = Ideal.span {x}) :
    J = K := by
  refine le_antisymm hJK fun k hk => ?_
  have hspan : Ideal.span {x} * J = Submodule.map (LinearMap.mulLeft _ x) J := by
    apply le_antisymm
    · rw [Ideal.mul_le]; intro a ha b hb; rcases Ideal.mem_span_singleton.mp ha with ⟨q, rfl⟩
      exact ⟨q * b, Ideal.mul_mem_left J q hb, by dsimp; ring⟩
    · rintro _ ⟨b, hb, rfl⟩
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) hb
  have hsub : Ideal.span {x} * K ≤ Ideal.span {x} * J := by
    calc Ideal.span {x} * K = J * (K * Ideal.map σ J) := by rw [← hJJ, mul_assoc, mul_comm _ K]
      _ ≤ J * (K * Ideal.map σ K) :=
        Ideal.mul_mono_right (Ideal.mul_mono_right (Ideal.map_mono hJK))
      _ = Ideal.span {x} * J := by rw [hKK, mul_comm]
  have hw := hsub (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) hk)
  rw [hspan] at hw; rcases hw with ⟨b, hb, hxb⟩
  exact (mul_left_cancel₀ hxne hxb) ▸ hb

theorem s45_conj_mum (q : ℕ) [Fact q.Prime] (a b : Polynomial (ZMod q)) :
    Ideal.map (s45ConjRing q) (j45MumfordIdeal a b) = j45MumfordIdeal a (-b) := by
  dsimp only [j45MumfordIdeal]
  rw [Ideal.map_span, Set.image_pair,
    show s45ConjRing q ⟨a, 0⟩ = ⟨a, 0⟩ from
      QuadraticAlgebra.ext (by simp [s45ConjRing_apply]) (by simp [s45ConjRing_apply]),
    show s45ConjRing q ⟨-b, 1⟩ = -⟨-(-b), 1⟩ from
      QuadraticAlgebra.ext (by simp [s45ConjRing_apply]) (by simp [s45ConjRing_apply])]
  apply le_antisymm <;> rw [Ideal.span_le] <;> rintro _ (rfl | rfl)
  · exact Ideal.subset_span (Set.mem_insert _ _)
  · rw [SetLike.mem_coe, Submodule.neg_mem_iff]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · exact Ideal.subset_span (Set.mem_insert _ _)
  · rw [SetLike.mem_coe, ← Submodule.neg_mem_iff]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

theorem s45_master_eq (p : ℕ) [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    (J K : Ideal (CoordRing45 (ZMod p))) (x : CoordRing45 (ZMod p))
    (hxne : x ≠ 0) (hJK : J ≤ K)
    (hJJ : J * Ideal.map (s45ConjRing p) J = Ideal.span {x})
    (hKK : K * Ideal.map (s45ConjRing p) K = Ideal.span {x}) : J = K :=
  s45_master_eq_gen (s45ConjRing p) J K x hxne hJK hJJ hKK

theorem s45_mem_mum {q : ℕ} [Fact q.Prime] {A B u v : Polynomial (ZMod q)}
    {z : CoordRing45 (ZMod q)} (hz : z = ⟨u, 0⟩ * ⟨A, 0⟩ + ⟨v, 0⟩ * ⟨-B, 1⟩) :
    z ∈ j45MumfordIdeal A B := by
  rw [hz, j45MumfordIdeal]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

theorem s45_re_zero_ne {q : ℕ} [Fact q.Prime] {a : Polynomial (ZMod q)} (ha : a ≠ 0) :
    (⟨a, 0⟩ : CoordRing45 (ZMod q)) ≠ 0 :=
  fun h0 => ha (by simpa [QuadraticAlgebra.re_zero] using congrArg QuadraticAlgebra.re h0)

theorem s45_span_re_mul {q : ℕ} [Fact q.Prime] (a b : Polynomial (ZMod q)) :
    (Ideal.span {(⟨a, 0⟩ : CoordRing45 (ZMod q))}) * Ideal.span {⟨b, 0⟩} =
      Ideal.span {⟨a * b, 0⟩} := by
  rw [Ideal.span_singleton_mul_span_singleton]; congr 2; apply QuadraticAlgebra.ext <;> simp

end SingmastersConjecture

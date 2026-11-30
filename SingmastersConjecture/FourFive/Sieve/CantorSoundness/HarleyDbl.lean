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
# Mordell–Weil sieve Cantor soundness: Harley doubling (Pillar 6)

Proves `sieve45_cantor_harley_dbl` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
/-- Mordell–Weil sieve Cantor soundness: Harley doubling (Pillar 6). -/
theorem sieve45_cantor_harley_dbl (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (valid : Sieve45Div → Prop) (toJ : Sieve45Div → J45 (ZMod p))
    (toClass : ∀ (a b : Polynomial (ZMod p)), a ≠ 0 →
      a ∣ curvePoly45 (ZMod p) - b ^ 2 → J45 (ZMod p))
    (hv_iff : ∀ d, valid d ↔ match d with
      | some none => True
      | some (some (Sum.inl (u0, v0))) => u0 < p ∧ v0 < p ∧
          (Polynomial.X - Polynomial.C (u0 : ZMod p)) ∣ curvePoly45 (ZMod p) -
            (Polynomial.C (v0 : ZMod p)) ^ 2
      | some (some (Sum.inr (u1, u0, v1, v0))) => u1 < p ∧ u0 < p ∧ v1 < p ∧ v0 < p ∧
          (Polynomial.X ^ 2 + Polynomial.C (u1 : ZMod p) * Polynomial.X +
            Polynomial.C (u0 : ZMod p)) ∣
            curvePoly45 (ZMod p) - (Polynomial.C (v1 : ZMod p) * Polynomial.X +
              Polynomial.C (v0 : ZMod p)) ^ 2
      | none => False)
    (htoJ0 : ∀ h1 hd, toJ s45Zero = toClass 1 0 h1 hd)
    (htoJ1 : ∀ u0 v0 (_ : u0 < p) (_ : v0 < p) ha hd,
      toJ (s45Deg1 u0 v0) = toClass (Polynomial.X -
        Polynomial.C (u0 : ZMod p)) (Polynomial.C (v0 : ZMod p)) ha hd)
    (htoJ2 : ∀ u1 u0 v1 v0 (_ : u1 < p) (_ : u0 < p) (_ : v1 < p) (_ : v0 < p) ha hd,
      toJ (s45Deg2 u1 u0 v1 v0) =
        toClass (Polynomial.X ^ 2 + Polynomial.C (u1 : ZMod p) * Polynomial.X +
          Polynomial.C (u0 : ZMod p))
          (Polynomial.C (v1 : ZMod p) * Polynomial.X + Polynomial.C (v0 : ZMod p)) ha hd)
    (hMulConj : ∀ a b, a ∣ curvePoly45 (ZMod p) - b ^ 2 →
      j45MumfordIdeal a b * j45MumfordIdeal a (-b) = Ideal.span {⟨a, 0⟩})
    (hPart2 : ∀ (u11 u10 u21 u20 v11 v10 v21 v20 r s1p s0p winv : Nat),
      valid (s45Deg2 u11 u10 v11 v10) → valid (s45Deg2 u21 u20 v21 v20) →
      (((r * s1p % p) * winv) % p) = 1 →
      let a1 := Polynomial.X ^ 2 + Polynomial.C (u11 : ZMod p) * Polynomial.X +
          Polynomial.C (u10 : ZMod p)
      let b1 := Polynomial.C (v11 : ZMod p) * Polynomial.X + Polynomial.C (v10 : ZMod p)
      let a2 := Polynomial.X ^ 2 + Polynomial.C (u21 : ZMod p) * Polynomial.X +
          Polynomial.C (u20 : ZMod p)
      let b2 := Polynomial.C (v21 : ZMod p) * Polynomial.X + Polynomial.C (v20 : ZMod p)
      let y := b2 + a2 * (Polynomial.C ((((winv * s1p % p) * s1p) % p : Nat) : ZMod p) *
          Polynomial.X +
        Polynomial.C ((((winv * s1p % p) * s0p) % p : Nat) : ZMod p))
      a1 * a2 ∣ curvePoly45 (ZMod p) - y ^ 2 →
      j45MumfordIdeal a1 b1 * j45MumfordIdeal a2 b2 = j45MumfordIdeal (a1 * a2) y →
      let res := sieve45HarleyPart2 p u11 u10 u21 u20 v21 v20 r s1p s0p winv
      valid (s45Div2ToDiv res) ∧
      toJ (s45Div2ToDiv res) = toJ (s45Deg2 u11 u10 v11 v10) + toJ (s45Deg2 u21 u20 v21 v20)) :
    ∀ d winv, valid (s45Div2ToDiv d) →
      (sieve45HarleyDblWit p d winv).1 ≠ p →
      valid (s45Div2ToDiv (sieve45HarleyDblWit p d winv)) ∧
      toJ (s45Div2ToDiv (sieve45HarleyDblWit p d winv)) = toJ (s45Div2ToDiv d) +
        toJ (s45Div2ToDiv d) :=
  by
  have _ := h2
  have _ := htoJ0
  have _ := htoJ1
  have _ := htoJ2
  have s45_deg2_monic {q : ℕ} [Fact q.Prime] (u1 u0 : ZMod q) :
      (Polynomial.X ^ 2 + Polynomial.C u1 * Polynomial.X + Polynomial.C u0).Monic := by
    rw [add_assoc]; exact Polynomial.monic_X_pow_add (by compute_degree!)
  have s45_deg2_natDeg {q : ℕ} [Fact q.Prime] (u1 u0 : ZMod q) :
      (Polynomial.X ^ 2 + Polynomial.C u1 * Polynomial.X + Polynomial.C u0).natDegree = 2 := by
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by compute_degree!)]; simp
  have s45_deg1_lt2 {q : ℕ} [Fact q.Prime] (v1 v0 : ZMod q) :
      (Polynomial.C v1 * Polynomial.X + Polynomial.C v0).natDegree < 2 := by compute_degree!
  have s45_deg3_lt4 {q : ℕ} [Fact q.Prime] (c3 c2 c1 c0 : ZMod q) :
      (Polynomial.C c3 * Polynomial.X ^ 3 + Polynomial.C c2 * Polynomial.X ^ 2 +
        Polynomial.C c1 * Polynomial.X + Polynomial.C c0).natDegree < 4 := by compute_degree!
  have s45_fNat_eq {α : Type} (n : Nat) (k : Nat → α) : sieve45FNat n k = k n := by cases n <;> rfl
  have s45_ne_of_beq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := by
    intro heq; subst heq; rw [Nat.beq_refl] at h; cases h
  have s45_beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
    cases hb : Nat.beq a b with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hb) h
  let s45DivA (q : ℕ) (d : Sieve45Div) : Polynomial (ZMod q) := match d with
    | some none => 1
    | some (some (Sum.inl (u0, _))) => Polynomial.X - Polynomial.C (u0 : ZMod q)
    | some (some (Sum.inr (u1, u0, _, _))) =>
      Polynomial.X ^ 2 + Polynomial.C (u1 : ZMod q) * Polynomial.X + Polynomial.C (u0 : ZMod q)
    | none => 1
  let s45DivB (q : ℕ) (d : Sieve45Div) : Polynomial (ZMod q) := match d with
    | some none => 0
    | some (some (Sum.inl (_, v0))) => Polynomial.C (v0 : ZMod q)
    | some (some (Sum.inr (_, _, v1, v0))) =>
      Polynomial.C (v1 : ZMod q) * Polynomial.X + Polynomial.C (v0 : ZMod q)
    | none => 0
  let s45Valid (q : ℕ) (d : Sieve45Div) : Prop := match d with
    | some none => True
    | some (some (Sum.inl (u0, v0))) =>
      u0 < q ∧ v0 < q ∧ s45DivA q (s45Deg1 u0 v0) ∣ curvePoly45 (ZMod q) -
        (s45DivB q (s45Deg1 u0 v0)) ^ 2
    | some (some (Sum.inr (u1, u0, v1, v0))) => u1 < q ∧ u0 < q ∧ v1 < q ∧ v0 < q ∧
        s45DivA q (s45Deg2 u1 u0 v1 v0) ∣ curvePoly45 (ZMod q) -
          (s45DivB q (s45Deg2 u1 u0 v1 v0)) ^ 2
    | none => False
  have s45_divA_monic (q : ℕ) [Fact q.Prime] (d : Sieve45Div) : (s45DivA q d).Monic := by
    rcases d with _ | (_ | (⟨_, _⟩ | ⟨_, _, _, _⟩))
    · exact Polynomial.monic_one
    · exact Polynomial.monic_one
    · exact Polynomial.monic_X_sub_C _
    · exact s45_deg2_monic _ _
  have s45_divA_ne (q : ℕ) [Fact q.Prime] (d : Sieve45Div) : s45DivA q d ≠ 0 :=
      (s45_divA_monic q d).ne_zero
  have s45_valid_dvd (q : ℕ) (d : Sieve45Div) (hd : s45Valid q d) :
      s45DivA q d ∣ curvePoly45 (ZMod q) - (s45DivB q d) ^ 2 := by
    rcases d with _ | (_ | (⟨_, _⟩ | ⟨_, _, _, _⟩))
    · exact False.elim hd
    · exact one_dvd _
    · exact hd.2.2
    · exact hd.2.2.2.2
  let s45MumIdeal {q : ℕ} [Fact q.Prime] (a b : Polynomial (ZMod q)) : Ideal (CoordRing45 (ZMod q))
      :=
    j45MumfordIdeal a b
  let s45Frac (q : ℕ) [Fact q.Prime] :=
    FractionalIdeal (nonZeroDivisors (CoordRing45 (ZMod q))) (FractionRing (CoordRing45 (ZMod q)))
  have s45_ideal_swap4 {R : Type} [CommRing R] (A B C D : Ideal R) :
      (A * B) * (C * D) = (A * C) * (B * D) := by
    rw [mul_assoc, ← mul_assoc B C D, mul_comm B C, mul_assoc C B D, ← mul_assoc]
  have s45_ideal_mul_assoc {R : Type} [CommRing R] (A B C : Ideal R) :
      A * B * C = A * (B * C) := mul_assoc A B C
  have s45_ideal_mul_comm {R : Type} [CommRing R] (A B : Ideal R) :
      A * B = B * A := mul_comm A B
  have s45_master_eq_gen {R : Type} [CommRing R] [IsDomain R]
      (σ : R ≃+* R) (J K : Ideal R) (x : R)
      (hxne : x ≠ 0) (hJK : J ≤ K)
      (hJJ : J * Ideal.map σ J = Ideal.span {x})
      (hKK : K * Ideal.map σ K = Ideal.span {x}) : J = K := by
    have hcancel : ∀ (I : Ideal R) (w : R), x * w ∈ Ideal.span {x} * I → w ∈ I := by
      intro I w hw
      have hspan : Ideal.span {x} * I = Submodule.map (LinearMap.mulLeft _ x) I := by
        apply le_antisymm
        · rw [Ideal.mul_le]; intro a ha b hb
          rcases Ideal.mem_span_singleton.mp ha with ⟨q, rfl⟩
          exact ⟨q * b, Ideal.mul_mem_left I q hb, by dsimp; ring⟩
        · rintro _ ⟨b, hb, rfl⟩
          exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) hb
      rw [hspan] at hw
      rcases hw with ⟨b, hb, hxb⟩
      exact (mul_left_cancel₀ hxne hxb) ▸ hb
    apply le_antisymm hJK
    intro k hk
    apply hcancel J k
    have hconj_le : Ideal.map σ J ≤ Ideal.map σ K := Ideal.map_mono hJK
    have h1 : x * k ∈ Ideal.span {x} * K :=
      Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) hk
    have h2' : Ideal.span {x} * K ≤ Ideal.span {x} * J := by
      calc Ideal.span {x} * K = (J * Ideal.map σ J) * K := by rw [hJJ]
        _ = J * (K * Ideal.map σ J) := by rw [mul_assoc, mul_comm (Ideal.map σ J) K]
        _ ≤ J * (K * Ideal.map σ K) := Ideal.mul_mono_right (Ideal.mul_mono_right hconj_le)
        _ = J * Ideal.span {x} := by rw [hKK]
        _ = Ideal.span {x} * J := mul_comm _ _
    exact h2' h1
  obtain ⟨s45ConjRing, s45ConjRing_apply⟩ :
      ∃ e : CoordRing45 (ZMod p) ≃+* CoordRing45 (ZMod p),
        ∀ x : CoordRing45 (ZMod p), e x = ⟨x.re, -x.im⟩ := by
    refine ⟨{
      toFun := fun x => ⟨x.re, -x.im⟩
      invFun := fun x => ⟨x.re, -x.im⟩
      left_inv := fun x => by apply QuadraticAlgebra.ext <;> simp
      right_inv := fun x => by apply QuadraticAlgebra.ext <;> simp
      map_mul' := fun x y => by
          apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_mul,
            QuadraticAlgebra.im_mul]; ring
      map_add' := fun x y => by
          apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_add,
            QuadraticAlgebra.im_add]; ring
    }, fun _ => rfl⟩
  have s45_conj_mum (a b : Polynomial (ZMod p)) :
      Ideal.map s45ConjRing (s45MumIdeal a b) = s45MumIdeal a (-b) := by
    apply le_antisymm
    · dsimp only [s45MumIdeal, j45MumfordIdeal]
      rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
      rintro x (rfl | rfl)
      · change s45ConjRing ⟨a, 0⟩ ∈ Ideal.span {⟨a, 0⟩, ⟨-(-b), 1⟩}
        rw [s45ConjRing_apply]; simp only [neg_zero]
        exact Ideal.subset_span (Set.mem_insert _ _)
      · change s45ConjRing ⟨-b, 1⟩ ∈ Ideal.span {⟨a, 0⟩, ⟨-(-b), 1⟩}
        have h1 : s45ConjRing ⟨-b, 1⟩ = (-1 : CoordRing45 (ZMod p)) * ⟨-(-b), 1⟩ := by
          rw [s45ConjRing_apply]; apply QuadraticAlgebra.ext <;> simp
        rw [h1]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _
            (Set.mem_singleton _)))
    · dsimp only [s45MumIdeal, j45MumfordIdeal]
      rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · have h1 : (⟨a, 0⟩ : CoordRing45 (ZMod p)) = s45ConjRing ⟨a, 0⟩ := by
          rw [s45ConjRing_apply]; apply QuadraticAlgebra.ext <;> simp
        have hmem : s45ConjRing ⟨a, 0⟩ ∈ Ideal.map s45ConjRing (Ideal.span {(⟨a,
            0⟩ : CoordRing45 (ZMod p)), ⟨-b, 1⟩}) :=
          Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert _ _))
        rwa [← h1] at hmem
      · have h1 : (⟨-(-b), 1⟩ : CoordRing45 (ZMod p)) = (-1 : CoordRing45 (ZMod p)) *
          s45ConjRing ⟨-b, 1⟩ := by
          rw [s45ConjRing_apply]; apply QuadraticAlgebra.ext <;> simp
        have hmem : (-1 : CoordRing45 (ZMod p)) * s45ConjRing ⟨-b, 1⟩ ∈
            Ideal.map s45ConjRing (Ideal.span {(⟨a, 0⟩ : CoordRing45 (ZMod p)), ⟨-b, 1⟩}) :=
          Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _
            (Set.mem_singleton _))))
        rwa [← h1] at hmem
  have s45_master_eq (J K : Ideal (CoordRing45 (ZMod p)))
      (x : CoordRing45 (ZMod p)) (hxne : x ≠ 0) (hJK : J ≤ K)
      (hJJ : J * Ideal.map s45ConjRing J = Ideal.span {x})
      (hKK : K * Ideal.map s45ConjRing K = Ideal.span {x}) : J = K :=
    s45_master_eq_gen s45ConjRing J K x hxne hJK hJJ hKK
  have hs45Valid_iff : ∀ d, valid d ↔ s45Valid p d := hv_iff
  let s45ToJ (d : Sieve45Div) : J45 (ZMod p) := toJ d
  have s45_mum_mul_conj : ∀ a b, a ∣ curvePoly45 (ZMod p) - b ^ 2 →
      s45MumIdeal a b * s45MumIdeal a (-b) = Ideal.span {⟨a, 0⟩} := hMulConj
  have s45_harleyPart2_sound (u11 u10 u21 u20 v11 v10 v21 v20 r s1p s0p winv : Nat)
      (hv1 : s45Valid p (s45Deg2 u11 u10 v11 v10)) (hv2 : s45Valid p (s45Deg2 u21 u20 v21 v20))
      (hwinv : (((r * s1p % p) * winv) % p) = 1)
      (ha12 : s45DivA p (s45Deg2 u11 u10 v11 v10) * s45DivA p (s45Deg2 u21 u20 v21 v20) ∣
        curvePoly45 (ZMod p) - (s45DivB p (s45Deg2 u21 u20 v21 v20) +
          s45DivA p (s45Deg2 u21 u20 v21 v20) *
            (Polynomial.C ((((winv * s1p % p) * s1p) % p : Nat) : ZMod p) * Polynomial.X +
             Polynomial.C ((((winv * s1p % p) * s0p) % p : Nat) : ZMod p))) ^ 2)
      (hcomp : s45MumIdeal (s45DivA p (s45Deg2 u11 u10 v11 v10)) (s45DivB p (s45Deg2 u11 u10 v11
        v10)) *
          s45MumIdeal (s45DivA p (s45Deg2 u21 u20 v21 v20)) (s45DivB p (s45Deg2 u21 u20 v21 v20)) =
        s45MumIdeal (s45DivA p (s45Deg2 u11 u10 v11 v10) * s45DivA p (s45Deg2 u21 u20 v21 v20))
          (s45DivB p (s45Deg2 u21 u20 v21 v20) + s45DivA p (s45Deg2 u21 u20 v21 v20) *
            (Polynomial.C ((((winv * s1p % p) * s1p) % p : Nat) : ZMod p) * Polynomial.X +
             Polynomial.C ((((winv * s1p % p) * s0p) % p : Nat) : ZMod p)))) :
      s45Valid p (s45Div2ToDiv (sieve45HarleyPart2 p u11 u10 u21 u20 v21 v20 r s1p s0p winv)) ∧
      s45ToJ (s45Div2ToDiv (sieve45HarleyPart2 p u11 u10 u21 u20 v21 v20 r s1p s0p winv)) =
        s45ToJ (s45Deg2 u11 u10 v11 v10) + s45ToJ (s45Deg2 u21 u20 v21 v20) := by
    rcases hPart2 u11 u10 u21 u20 v11 v10 v21 v20 r s1p s0p winv
      ((hs45Valid_iff _).mpr hv1) ((hs45Valid_iff _).mpr hv2) hwinv ha12 hcomp with ⟨hv_res, hJ_res⟩
    exact ⟨(hs45Valid_iff _).mp hv_res, hJ_res⟩
  have s45_harleyDblWit_sound
      (d : Sieve45Div2) (winv : Nat)
      (hv : s45Valid p (s45Div2ToDiv d))
      (hne : (sieve45HarleyDblWit p d winv).1 ≠ p) :
      s45Valid p (s45Div2ToDiv (sieve45HarleyDblWit p d winv)) ∧
      s45ToJ (s45Div2ToDiv (sieve45HarleyDblWit p d winv)) =
        s45ToJ (s45Div2ToDiv d) + s45ToJ (s45Div2ToDiv d) := by
    have hp_pos : 0 < p := hp.1.pos
    rcases d with ⟨u1, u0, v1, v0⟩
    revert hne
    unfold sieve45HarleyDblWit
    have hu1_ne : Nat.beq u1 p = false := s45_beq_false_of_ne (ne_of_lt hv.1)
    rw [hu1_ne]; dsimp only
    set u1_2 := (u1 * u1) % p with hu1_2_def; rw [s45_fNat_eq]; try dsimp -zeta only
    set k1 := (15 * u1_2 + p - (10 * u0) % p + p -
        25 % p) % p with hk1_def; rw [s45_fNat_eq]; try dsimp -zeta only
    set k0 := (20 * u1 * u0 + 25 * u1 + 2 * p - (v1 * v1) % p - (5 * u1_2 % p *
        u1) % p) % p with hk0_def; rw [s45_fNat_eq]; try dsimp -zeta only
    set z0 := (2 * (v0 + p - (u1 *
        v1) % p)) % p with hz0_def; rw [s45_fNat_eq]; try dsimp -zeta only
    set z1 := (p - (2 * v1) % p) % p with hz1_def; rw [s45_fNat_eq]; try dsimp -zeta only
    set r := (4 * (v0 * v0 + u0 * (v1 * v1 % p) + p - (u1 * v0 % p *
        v1) % p)) % p with hr_def; rw [s45_fNat_eq]; try dsimp -zeta only
    set t := (k1 * z1) % p with ht_def; rw [s45_fNat_eq]; try dsimp -zeta only
    set s1p := (k1 * z0 + k0 * z1 + p - (t *
        u1) % p) % p with hs1p_def; rw [s45_fNat_eq]; try dsimp -zeta only
    set s0p := (k0 * z0 + p - (t *
        u0) % p) % p with hs0p_def; rw [s45_fNat_eq]; try dsimp -zeta only
    clear_value u1_2 k1 k0 z0 z1 r t s1p s0p
    cases hok : Nat.beq ((r * s1p % p * winv) % p) 1 with
    | false => intro hne; exact absurd rfl hne
    | true =>
      intro _
      have hwinv := Nat.eq_of_beq_eq_true hok
      have hu1_2_z : (u1_2 : ZMod p) = (u1 : ZMod p) ^ 2 := by
        rw [hu1_2_def]; simp [ZMod.natCast_mod, sq]
      have hk1 : (k1 : ZMod p) = 15 * (u1 : ZMod p) ^ 2 - 10 * u0 - 25 := by
        have hle1 : (10 * u0) % p ≤ 15 * u1_2 + p := by have := Nat.mod_lt (10 * u0) hp_pos; omega
        have hle2 : 25 % p ≤ 15 * u1_2 + p - (10 * u0) % p + p := by
          have := Nat.mod_lt 25 hp_pos; omega
        rw [hk1_def]
        simp only [ZMod.natCast_mod, Nat.cast_sub hle2, Nat.cast_add, Nat.cast_sub hle1,
          Nat.cast_mul, ZMod.natCast_self, hu1_2_z, Nat.cast_ofNat]
        ring
      have hk0 : (k0 : ZMod p) = 20 * (u1 : ZMod p) * u0 + 25 * u1 - (v1 : ZMod p) ^ 2 -
          5 * (u1 : ZMod p) ^ 3 := by
        have hle1 : (v1 * v1) % p ≤ 20 * u1 * u0 + 25 * u1 + 2 * p := by
          have := Nat.mod_lt (v1 * v1) hp_pos; omega
        have hle2 : (5 * u1_2 % p * u1) % p ≤ 20 * u1 * u0 + 25 * u1 + 2 * p - (v1 * v1) % p := by
          have h1 := Nat.mod_lt (v1 * v1) hp_pos
          have h2' := Nat.mod_lt (5 * u1_2 % p * u1) hp_pos; omega
        rw [hk0_def]
        simp only [ZMod.natCast_mod, Nat.cast_sub hle2, Nat.cast_sub hle1, Nat.cast_add,
          Nat.cast_mul, ZMod.natCast_self, hu1_2_z, Nat.cast_ofNat]
        ring
      have hz0 : (z0 : ZMod p) = 2 * ((v0 : ZMod p) - u1 * v1) := by
        have hle : (u1 * v1) % p ≤ v0 + p := by have := Nat.mod_lt (u1 * v1) hp_pos; omega
        rw [hz0_def]
        simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_add,
            ZMod.natCast_self, Nat.cast_ofNat]; ring
      have hz1 : (z1 : ZMod p) = -2 * (v1 : ZMod p) := by
        have hle : (2 * v1) % p ≤ p := le_of_lt (Nat.mod_lt _ hp_pos)
        rw [hz1_def]
        simp only [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_mul, ZMod.natCast_self,
            Nat.cast_ofNat]; ring
      have hr : (r : ZMod p) = 4 * ((v0 : ZMod p) ^ 2 + u0 * v1 ^ 2 - u1 * v0 * v1) := by
        have hle : (u1 * v0 % p * v1) % p ≤ v0 * v0 + u0 * (v1 * v1 % p) + p := by
          have := Nat.mod_lt (u1 * v0 % p * v1) hp_pos; omega
        rw [hr_def]
        simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_add,
            ZMod.natCast_self, Nat.cast_ofNat]; ring
      have ht : (t : ZMod p) = (k1 : ZMod p) * z1 := by rw [ht_def]; simp [ZMod.natCast_mod]
      have hs1p : (s1p : ZMod p) = (k1 : ZMod p) * z0 + k0 * z1 - t * u1 := by
        have hle : (t * u1) % p ≤ k1 * z0 + k0 * z1 + p := by
          have := Nat.mod_lt (t * u1) hp_pos; omega
        rw [hs1p_def]
        simp only [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul,
            ZMod.natCast_self]; ring
      have hs0p : (s0p : ZMod p) = (k0 : ZMod p) * z0 - t * u0 := by
        have hle : (t * u0) % p ≤ k0 * z0 + p := by have := Nat.mod_lt (t * u0) hp_pos; omega
        rw [hs0p_def]
        simp only [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul,
            ZMod.natCast_self]; ring
      have hwinv_z : (r : ZMod p) * s1p * winv = 1 := by
        have := congrArg (Nat.cast : ℕ → ZMod p) hwinv; simpa [ZMod.natCast_mod,
            Nat.cast_mul] using this
      set rinv : ZMod p := (winv : ZMod p) * s1p
      have hrinv_eq : (r : ZMod p) * rinv = 1 := by linear_combination hwinv_z
      set a := s45DivA p (s45Deg2 u1 u0 v1 v0)
      set b := s45DivB p (s45Deg2 u1 u0 v1 v0)
      set s1 : ZMod p := ((((winv * s1p % p) * s1p) % p : Nat) : ZMod p)
      set s0 : ZMod p := ((((winv * s1p % p) * s0p) % p : Nat) : ZMod p)
      set y := b + a * (Polynomial.C s1 * Polynomial.X + Polynomial.C s0)
      rcases hv.2.2.2.2 with ⟨Q, hQ⟩
      set Qexp : Polynomial (ZMod p) :=
        (5 * Polynomial.X - Polynomial.C (10 * (u1 : ZMod p))) * a +
        (Polynomial.C (k1 : ZMod p) * Polynomial.X + Polynomial.C (k0 : ZMod p))
      have hQ_eq : Q = Qexp := by
        have hdiff_dvd : a ∣ (curvePoly45 (ZMod p) - b ^ 2) - a * Qexp := ⟨Q - Qexp, by
            linear_combination hQ⟩
        have hdiff_deg : ((curvePoly45 (ZMod p) - b ^ 2) - a * Qexp).natDegree < 2 := by
          have hexp : (curvePoly45 (ZMod p) - b ^ 2) - a * Qexp =
              Polynomial.C (20 - 2 * (v1 : ZMod p) * v0 - (k1 : ZMod p) * u0 - k0 * u1 -
                5 * u0 ^ 2 +
                20 * u1 ^ 2 * u0) * Polynomial.X +
              Polynomial.C (25 - (v0 : ZMod p) ^ 2 - (k0 : ZMod p) * u0 + 10 * u1 * u0 ^ 2) := by
            dsimp only [Qexp, a, b, s45DivA, s45DivB, curvePoly45, polyF45]
            rw [hk1, hk0]; simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]; ring
          rw [hexp]; exact s45_deg1_lt2 _ _
        have ha_deg : a.natDegree = 2 := s45_deg2_natDeg _ _
        have hdiff0 : (curvePoly45 (ZMod p) - b ^ 2) - a * Qexp = 0 := by
          by_contra hne0; have := Polynomial.natDegree_le_of_dvd hdiff_dvd hne0; omega
        exact mul_left_cancel₀ (s45_divA_ne p (s45Deg2 u1 u0 v1 v0)) (by
            linear_combination -hQ + hdiff0)
      have ha_dvd_rem : a ∣ Q - 2 * b * (Polynomial.C s1 * Polynomial.X + Polynomial.C s0) := by
        have hs1_cast : s1 = rinv * s1p := by simp [s1, rinv, ZMod.natCast_mod, Nat.cast_mul]
        have hs0_cast : s0 = rinv * s0p := by simp [s0, rinv, ZMod.natCast_mod, Nat.cast_mul]
        have hbez_2b : (2 * b) * (Polynomial.C (z1 : ZMod p) * Polynomial.X +
            Polynomial.C (z0 : ZMod p)) +
            Polynomial.C (4 * (v1 : ZMod p) ^ 2) * a = Polynomial.C (r : ZMod p) := by
          dsimp only [a, b, s45DivA, s45DivB]; rw [hz0, hz1, hr]
          simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]; ring
        have hs_mod : Polynomial.C (s1p : ZMod p) * Polynomial.X + Polynomial.C (s0p : ZMod p) =
            (Polynomial.C (k1 : ZMod p) * Polynomial.X + Polynomial.C (k0 : ZMod p)) *
              (Polynomial.C (z1 : ZMod p) * Polynomial.X + Polynomial.C (z0 : ZMod p)) -
            Polynomial.C (t : ZMod p) * a := by
          dsimp only [a, s45DivA]; rw [hs1p, hs0p, ht]; simp only [map_add, map_sub, map_mul]; ring
        refine ⟨(5 * Polynomial.X - Polynomial.C (10 * (u1 : ZMod p))) +
          Polynomial.C rinv * (Polynomial.C (4 * (v1 : ZMod p) ^ 2) * (Polynomial.C (k1 : ZMod p) *
            Polynomial.X + Polynomial.C (k0 : ZMod p)) +
            2 * b * Polynomial.C (t : ZMod p)), ?_⟩
        rw [hQ_eq]; dsimp only [Qexp]
        have hs_eq : Polynomial.C s1 * Polynomial.X + Polynomial.C s0 =
            Polynomial.C rinv * (Polynomial.C (s1p : ZMod p) * Polynomial.X +
              Polynomial.C (s0p : ZMod p)) := by
          rw [hs1_cast, hs0_cast]; simp only [map_mul]; ring
        rw [hs_eq, hs_mod]
        have hr1 : Polynomial.C rinv * Polynomial.C (r : ZMod p) = 1 := by
          rw [← map_mul, mul_comm, hrinv_eq, map_one]
        linear_combination -(Polynomial.C (k1 : ZMod p) * Polynomial.X +
          Polynomial.C (k0 : ZMod p)) *
          (Polynomial.C rinv * hbez_2b + hr1)
      have haa_dvd_Fy2 : a * a ∣ curvePoly45 (ZMod p) - y ^ 2 := by
        rcases ha_dvd_rem with ⟨qrem, hqrem⟩
        exact ⟨qrem - (Polynomial.C s1 * Polynomial.X + Polynomial.C s0) ^ 2, by
            dsimp only [y]; linear_combination hQ + a * hqrem⟩
      have hcomp_id : s45MumIdeal a b * s45MumIdeal a b = s45MumIdeal (a * a) y := by
        have hle : s45MumIdeal a b * s45MumIdeal a b ≤ s45MumIdeal (a * a) y := by
          simp only [s45MumIdeal, j45MumfordIdeal, Ideal.span_mul_span, Ideal.span_le]
          rintro z ⟨x, hx, w, hw, rfl⟩
          dsimp -zeta only
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hw
          rcases hx with rfl | rfl <;> rcases hw with rfl | rfl
          · have : (⟨a, 0⟩ : CoordRing45 (ZMod p)) * ⟨a, 0⟩ = ⟨a * a, 0⟩ := by
              apply QuadraticAlgebra.ext <;> simp
            rw [this]; exact Ideal.subset_span (Set.mem_insert _ _)
          · have : (⟨a, 0⟩ : CoordRing45 (ZMod p)) * ⟨-b, 1⟩ =
                ⟨Polynomial.C s1 * Polynomial.X + Polynomial.C s0, 0⟩ * ⟨a * a, 0⟩ + ⟨a, 0⟩ * ⟨-y,
                  1⟩ := by
              apply QuadraticAlgebra.ext
              · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, mul_zero,
                  add_zero, mul_one]
                dsimp only [y]; ring
              · simp
            rw [this]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span
                (Set.mem_insert _ _)))
              (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton
                _))))
          · have : (⟨-b, 1⟩ : CoordRing45 (ZMod p)) * ⟨a, 0⟩ =
                ⟨Polynomial.C s1 * Polynomial.X + Polynomial.C s0, 0⟩ * ⟨a * a, 0⟩ + ⟨a, 0⟩ * ⟨-y,
                  1⟩ := by
              apply QuadraticAlgebra.ext
              · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, mul_zero,
                  add_zero, mul_one, neg_mul]
                dsimp only [y]; ring
              · simp
            rw [this]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span
                (Set.mem_insert _ _)))
              (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton
                _))))
          · rcases haa_dvd_Fy2 with ⟨caa, hcaa⟩
            have : (⟨-b, 1⟩ : CoordRing45 (ZMod p)) * ⟨-b, 1⟩ =
                ⟨caa + (Polynomial.C s1 * Polynomial.X + Polynomial.C s0) ^ 2, 0⟩ * ⟨a * a, 0⟩ +
                ⟨-(2 * b), 0⟩ * ⟨-y, 1⟩ := by
              apply QuadraticAlgebra.ext
              · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, mul_zero,
                  add_zero, mul_one, neg_mul]
                dsimp only [y] at hcaa ⊢; linear_combination hcaa
              · simp; ring
            rw [this]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span
                (Set.mem_insert _ _)))
              (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton
                _))))
        apply s45_master_eq _ _ ⟨a * a, 0⟩
          (fun h0 => mul_ne_zero (s45_divA_ne p (s45Deg2 u1 u0 v1 v0)) (s45_divA_ne p (s45Deg2 u1 u0
            v1 v0))
            (by simpa [QuadraticAlgebra.re_zero] using congrArg QuadraticAlgebra.re h0)) hle
        · rw [Ideal.map_mul, s45_conj_mum]
          calc _ = (s45MumIdeal a b * s45MumIdeal a (-b)) * (s45MumIdeal a b *
              s45MumIdeal a (-b)) := s45_ideal_swap4 _ _ _ _
            _ = Ideal.span {⟨a, 0⟩} * Ideal.span {⟨a, 0⟩} := by rw [s45_mum_mul_conj a b hv.2.2.2.2]
            _ = Ideal.span {⟨a * a, 0⟩} := by
              rw [Ideal.span_singleton_mul_span_singleton]; congr 1; congr 1; apply
                  QuadraticAlgebra.ext <;> simp
        · rw [s45_conj_mum]; exact s45_mum_mul_conj (a * a) y haa_dvd_Fy2
      exact s45_harleyPart2_sound u1 u0 u1 u0 v1 v0 v1 v0 r s1p s0p winv hv hv hwinv haa_dvd_Fy2
          hcomp_id
  intro d winv hv hne
  rcases s45_harleyDblWit_sound d winv ((hs45Valid_iff _).mp hv) hne with ⟨hv_res, hJ_res⟩
  exact ⟨(hs45Valid_iff _).mpr hv_res, hJ_res⟩

end SingmastersConjecture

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
# Mordell–Weil Sieve Cantor Soundness: MumfordInj (Pillar 6)

Proves `sieve45_cantor_mumford_inj`.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
/-- Cantor soundness component `sieve45_cantor_mumford_inj`. -/
theorem sieve45_cantor_mumford_inj (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (toClass : ∀ (a b : Polynomial (ZMod p)), a ≠ 0 →
      a ∣ curvePoly45 (ZMod p) - b ^ 2 → J45 (ZMod p))
    (hMulConj : ∀ a b, a ∣ curvePoly45 (ZMod p) - b ^ 2 →
      j45MumfordIdeal a b * j45MumfordIdeal a (-b) = Ideal.span {⟨a, 0⟩})
    (hNeg : ∀ a b ha hd1 hd2, toClass a (-b) ha hd2 = -(toClass a b ha hd1))
    (hMul2 : ∀ (a1 b1 a2 b2 : Polynomial (ZMod p))
        (ha1 : a1 ≠ 0) (hd1 : a1 ∣ curvePoly45 (ZMod p) - b1 ^ 2)
        (ha2 : a2 ≠ 0) (hd2 : a2 ∣ curvePoly45 (ZMod p) - b2 ^ 2),
        toClass a1 b1 ha1 hd1 + toClass a2 b2 ha2 hd2 = 0 ↔
          ∃ z : CoordRing45 (ZMod p), z ≠ 0 ∧
            j45MumfordIdeal a1 b1 * j45MumfordIdeal a2 b2 = Ideal.span {z}) :
    ∀ (a1 b1 a2 b2 : Polynomial (ZMod p))
        (ha1 : a1 ≠ 0) (hd1 : a1 ∣ curvePoly45 (ZMod p) - b1 ^ 2)
        (ha2 : a2 ≠ 0) (hd2 : a2 ∣ curvePoly45 (ZMod p) - b2 ^ 2),
        a1.Monic → a2.Monic → a1.natDegree ≤ 2 → a2.natDegree ≤ 2 →
        ((a1 = 1 ∧ b1 = 0) ∨ b1.natDegree < a1.natDegree) →
        ((a2 = 1 ∧ b2 = 0) ∨ b2.natDegree < a2.natDegree) →
        toClass a1 b1 ha1 hd1 = toClass a2 b2 ha2 hd2 →
        a1 = a2 ∧ b1 = b2 :=
  by
  have _ := hp
  have _ := h2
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
      map_mul' := fun x y => by apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul]; ring
      map_add' := fun x y => by apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_add,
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
  let s45MumClass (a b : Polynomial (ZMod p)) (ha : a ≠ 0) (hd : a ∣ curvePoly45 (ZMod p) -
      b ^ 2) : J45 (ZMod p) :=
    toClass a b ha hd
  have s45_mum_mul_conj : ∀ a b, a ∣ curvePoly45 (ZMod p) - b ^ 2 →
      s45MumIdeal a b * s45MumIdeal a (-b) = Ideal.span {⟨a, 0⟩} := hMulConj
  have s45_mumClass_neg : ∀ a b ha hd1 hd2,
      s45MumClass a (-b) ha hd2 = -s45MumClass a b ha hd1 := hNeg
  have s45_degF (p : ℕ) [Fact p.Prime] [h5 : Fact ((5 : ZMod p) ≠ 0)] :
      (curvePoly45 (ZMod p)).natDegree = 5 := by
    have hX5 : ((5 : Polynomial (ZMod p)) * Polynomial.X ^ 5).natDegree = 5 := by
      rw [show (5 : Polynomial (ZMod p)) = Polynomial.C (5 : ZMod p) from rfl,
        Polynomial.natDegree_C_mul h5.out, Polynomial.natDegree_X_pow]
    have hlow : (-(25 : Polynomial (ZMod p)) * Polynomial.X ^ 3 + 20 * Polynomial.X +
        25).natDegree < 5 := by
      compute_degree!
    have heq : curvePoly45 (ZMod p) =
        (5 : Polynomial (ZMod p)) * Polynomial.X ^ 5 +
        (-(25 : Polynomial (ZMod p)) * Polynomial.X ^ 3 + 20 * Polynomial.X + 25) := by
      simp only [curvePoly45, polyF45]; ring
    rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)]; exact hX5
  have s45_mum_inj
      (a1 b1 a2 b2 : Polynomial (ZMod p))
      (ha1 : a1 ≠ 0) (hd1 : a1 ∣ curvePoly45 (ZMod p) - b1 ^ 2)
      (ha2 : a2 ≠ 0) (hd2 : a2 ∣ curvePoly45 (ZMod p) - b2 ^ 2)
      (hm1 : a1.Monic) (hm2 : a2.Monic) (hdeg1 : a1.natDegree ≤ 2) (hdeg2 : a2.natDegree ≤ 2)
      (hb1 : (a1 = 1 ∧ b1 = 0) ∨ b1.natDegree < a1.natDegree)
      (hb2 : (a2 = 1 ∧ b2 = 0) ∨ b2.natDegree < a2.natDegree)
      (heq : s45MumClass a1 b1 ha1 hd1 = s45MumClass a2 b2 ha2 hd2) :
      a1 = a2 ∧ b1 = b2 := by
    have hdegF := s45_degF p
    have hFne : curvePoly45 (ZMod p) ≠ 0 := fun h0 => by
      rw [h0, Polynomial.natDegree_zero] at hdegF; omega
    have hd2_neg : a2 ∣ curvePoly45 (ZMod p) - (-b2) ^ 2 := by simpa [neg_sq] using hd2
    have hzero : s45MumClass a1 b1 ha1 hd1 + s45MumClass a2 (-b2) ha2 hd2_neg = 0 := by
      rw [s45_mumClass_neg a2 b2 ha2 hd2 hd2_neg, heq, add_neg_cancel]
    rcases (hMul2 a1 b1 a2 (-b2) ha1 hd1 ha2 hd2_neg).mp hzero with ⟨z, hz_ne, hz_eq⟩
    have hnorm_eq : Ideal.span {(⟨a1 * a2, 0⟩ : CoordRing45 (ZMod p))} =
        Ideal.span {(⟨z.re ^ 2 - curvePoly45 (ZMod p) * z.im ^ 2, 0⟩ : CoordRing45 (ZMod p))} := by
      have hconj_z : s45MumIdeal a1 (-b1) * s45MumIdeal a2 b2 = Ideal.span {s45ConjRing z} := by
        have h1 := congrArg (Ideal.map (s45ConjRing)) hz_eq
        rw [Ideal.map_mul, s45_conj_mum, s45_conj_mum, neg_neg, Ideal.map_span,
            Set.image_singleton] at h1
        exact h1
      have hmul := congrArg₂ (· * ·) hz_eq hconj_z
      have hlhs : (s45MumIdeal a1 b1 * s45MumIdeal a2 (-b2)) * (s45MumIdeal a1 (-b1) *
          s45MumIdeal a2 b2) =
          Ideal.span {(⟨a1 * a2, 0⟩ : CoordRing45 (ZMod p))} := by
        calc _ = (s45MumIdeal a1 b1 * s45MumIdeal a1 (-b1)) * (s45MumIdeal a2 (-b2) *
            s45MumIdeal a2 b2) := s45_ideal_swap4 _ _ _ _
          _ = Ideal.span {⟨a1, 0⟩} * Ideal.span {⟨a2, 0⟩} := by
                rw [s45_mum_mul_conj a1 b1 hd1, s45_ideal_mul_comm (s45MumIdeal a2 (-b2)),
                  s45_mum_mul_conj a2 b2 hd2]
          _ = Ideal.span {⟨a1 * a2, 0⟩} := by
                rw [Ideal.span_singleton_mul_span_singleton]; congr 1; congr 1; apply
                    QuadraticAlgebra.ext <;> simp
      have hrhs : Ideal.span {z} * Ideal.span {s45ConjRing z} =
          Ideal.span {(⟨z.re ^ 2 - curvePoly45 (ZMod p) * z.im ^ 2, 0⟩ : CoordRing45 (ZMod p))} :=
            by
        rw [Ideal.span_singleton_mul_span_singleton]
        congr 1; congr 1; apply QuadraticAlgebra.ext
        · rw [s45ConjRing_apply]; simp [QuadraticAlgebra.re_mul, sq]; ring
        · rw [s45ConjRing_apply]; simp [QuadraticAlgebra.im_mul]; ring
      rw [hlhs, hrhs] at hmul; exact hmul
    have hassoc : ∃ c : ZMod p, c ≠ 0 ∧ z.re ^ 2 - curvePoly45 (ZMod p) * z.im ^ 2 =
        Polynomial.C c * (a1 * a2) := by
      have h1 : (⟨z.re ^ 2 - curvePoly45 (ZMod p) * z.im ^ 2, 0⟩ : CoordRing45 (ZMod p)) ∈
          Ideal.span {(⟨a1 * a2, 0⟩ : CoordRing45 (ZMod p))} :=
            hnorm_eq ▸ Ideal.subset_span (Set.mem_singleton _)
      have h2' : (⟨a1 * a2, 0⟩ : CoordRing45 (ZMod p)) ∈
          Ideal.span {(⟨z.re ^ 2 - curvePoly45 (ZMod p) * z.im ^ 2, 0⟩ : CoordRing45 (ZMod p))} :=
        hnorm_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
      rcases Ideal.mem_span_singleton.mp h1 with ⟨q1, hq1⟩
      rcases Ideal.mem_span_singleton.mp h2' with ⟨q2, hq2⟩
      have hre1 : z.re ^ 2 - curvePoly45 (ZMod p) * z.im ^ 2 = a1 * a2 * q1.re := by
        simpa [QuadraticAlgebra.re_mul] using congrArg QuadraticAlgebra.re hq1
      have hre2 : a1 * a2 = (z.re ^ 2 - curvePoly45 (ZMod p) * z.im ^ 2) * q2.re := by
        simpa [QuadraticAlgebra.re_mul] using congrArg QuadraticAlgebra.re hq2
      have ha12_ne : a1 * a2 ≠ 0 := mul_ne_zero ha1 ha2
      have hq12 : q1.re * q2.re = 1 := mul_left_cancel₀ ha12_ne (by
        calc a1 * a2 * (q1.re * q2.re) = (a1 * a2 * q1.re) * q2.re := by ring
          _ = a1 * a2 * 1 := by rw [← hre1, ← hre2, mul_one])
      have hq1_ne : q1.re ≠ 0 := fun h0 => by rw [h0, zero_mul] at hq12; exact zero_ne_one hq12
      have hq2_ne : q2.re ≠ 0 := fun h0 => by rw [h0, mul_zero] at hq12; exact zero_ne_one hq12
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
      have hterm2_deg : (curvePoly45 (ZMod p) * z.im ^ 2).natDegree = 5 + 2 * z.im.natDegree := by
        rw [Polynomial.natDegree_mul hFne (pow_ne_zero 2 hq0), Polynomial.natDegree_pow, hdegF]
      have hdiff_deg : (z.re ^ 2 - curvePoly45 (ZMod p) * z.im ^ 2).natDegree ≥ 5 := by
        by_cases hre0 : z.re = 0
        · rw [hre0, zero_pow (by norm_num), zero_sub, Polynomial.natDegree_neg, hterm2_deg]; omega
        · have hterm1_deg : (z.re ^ 2).natDegree = 2 * z.re.natDegree :=
            Polynomial.natDegree_pow _ _
          have hne_deg : (z.re ^ 2).natDegree ≠ (curvePoly45 (ZMod p) * z.im ^ 2).natDegree := by
            omega
          rw [sub_eq_add_neg]
          rcases lt_or_gt_of_ne hne_deg with hlt | hgt
          · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt
                (by rwa [Polynomial.natDegree_neg]),
              Polynomial.natDegree_neg, hterm2_deg]; omega
          · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
                (by rwa [Polynomial.natDegree_neg])]; omega
      rw [hnorm_poly] at hdiff_deg; omega
    have hz_eq_re : z = ⟨z.re, 0⟩ := QuadraticAlgebra.ext rfl hzim0
    have hzre_ne : z.re ≠ 0 := fun h0 => hz_ne (QuadraticAlgebra.ext h0 hzim0)
    have hz_dvd_a1 : z.re ∣ a1 := by
      have hmem : (⟨a1, 0⟩ : CoordRing45 (ZMod p)) * ⟨- -b2, 1⟩ ∈ Ideal.span {z} :=
        hz_eq ▸ Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      rcases Ideal.mem_span_singleton.mp hmem with ⟨q, hq⟩
      rw [hz_eq_re] at hq
      have him := congrArg QuadraticAlgebra.im hq
      simp only [QuadraticAlgebra.im_mul, mul_one, zero_mul, add_zero] at him
      exact ⟨q.im, him⟩
    have hz_dvd_a2 : z.re ∣ a2 := by
      have hmem : (⟨-b1, 1⟩ : CoordRing45 (ZMod p)) * ⟨a2, 0⟩ ∈ Ideal.span {z} :=
        hz_eq ▸ Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton
          _)))
          (Ideal.subset_span (Set.mem_insert _ _))
      rcases Ideal.mem_span_singleton.mp hmem with ⟨q, hq⟩
      rw [hz_eq_re] at hq
      have him := congrArg QuadraticAlgebra.im hq
      simp only [QuadraticAlgebra.im_mul, one_mul, mul_zero, zero_mul, add_zero, zero_add] at him
      exact ⟨q.im, him⟩
    have hdeg_z1 : z.re.natDegree ≤ a1.natDegree := Polynomial.natDegree_le_of_dvd hz_dvd_a1 ha1
    have hdeg_z2 : z.re.natDegree ≤ a2.natDegree := Polynomial.natDegree_le_of_dvd hz_dvd_a2 ha2
    have hdeg_sum : 2 * z.re.natDegree = a1.natDegree + a2.natDegree := by
      rw [hzim0, zero_pow (by norm_num), mul_zero, sub_zero] at hnorm_poly
      have := congrArg Polynomial.natDegree hnorm_poly
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_C_mul hc_ne,
          Polynomial.natDegree_mul ha1 ha2] at this
      exact this
    rcases hz_dvd_a1 with ⟨u1, hu1⟩
    rcases hz_dvd_a2 with ⟨u2, hu2⟩
    have hu1_ne : u1 ≠ 0 := fun h0 => ha1 (by rw [hu1, h0, mul_zero])
    have hu2_ne : u2 ≠ 0 := fun h0 => ha2 (by rw [hu2, h0, mul_zero])
    have hu1_deg : u1.natDegree = 0 := by
      have :=
          congrArg Polynomial.natDegree hu1; rw [Polynomial.natDegree_mul hzre_ne hu1_ne] at this;
          omega
    have hu2_deg : u2.natDegree = 0 := by
      have :=
          congrArg Polynomial.natDegree hu2; rw [Polynomial.natDegree_mul hzre_ne hu2_ne] at this;
          omega
    have ha1_eq_a2 : a1 = a2 := by
      have hlc1 := congrArg Polynomial.leadingCoeff hu1
      have hlc2 := congrArg Polynomial.leadingCoeff hu2
      rw [hm1.leadingCoeff, Polynomial.leadingCoeff_mul] at hlc1
      rw [hm2.leadingCoeff, Polynomial.leadingCoeff_mul] at hlc2
      have hlc_u : u1.leadingCoeff = u2.leadingCoeff :=
        mul_left_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hzre_ne) (hlc1.symm.trans hlc2)
      have hu_eq : u1 = u2 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hu1_deg,
            Polynomial.eq_C_of_natDegree_eq_zero hu2_deg]
        rw [Polynomial.leadingCoeff, hu1_deg, Polynomial.leadingCoeff, hu2_deg] at hlc_u
        rw [hlc_u]
      rw [hu1, hu2, hu_eq]
    subst ha1_eq_a2
    refine ⟨rfl, ?_⟩
    have ha1_dvd_diff : a1 ∣ b2 - b1 := by
      have hmem : (⟨-b1, 1⟩ : CoordRing45 (ZMod p)) * ⟨- -b2, 1⟩ ∈ Ideal.span {z} :=
        hz_eq ▸ Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton
          _)))
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      rcases Ideal.mem_span_singleton.mp hmem with ⟨q, hq⟩
      rw [hz_eq_re] at hq
      have him := congrArg QuadraticAlgebra.im hq
      simp only [QuadraticAlgebra.im_mul, one_mul, mul_one, zero_mul, add_zero, neg_neg] at him
      have hz_dvd : z.re ∣ b2 - b1 := ⟨q.im, by linear_combination him⟩
      set c0u : ZMod p := u1.coeff 0
      have hu1_c : u1 = Polynomial.C c0u := Polynomial.eq_C_of_natDegree_eq_zero hu1_deg
      have hu1_cne : c0u ≠ 0 := fun h0 => hu1_ne (by rw [hu1_c, h0, map_zero])
      rcases hz_dvd with ⟨r, hr⟩
      refine ⟨Polynomial.C c0u⁻¹ * r, ?_⟩
      rw [hu1, hu1_c]; calc b2 - b1 = z.re * r := hr
        _ = z.re * (Polynomial.C c0u * Polynomial.C c0u⁻¹) * r := by
              rw [← map_mul, mul_inv_cancel₀ hu1_cne, map_one, mul_one]
        _ = z.re * Polynomial.C c0u * (Polynomial.C c0u⁻¹ * r) := by ring
    rcases hb1 with ⟨rfl, rfl⟩ | hlt1
    · rcases hb2 with ⟨_, rfl⟩ | hlt2
      · rfl
      · simp at hlt2
    · rcases hb2 with ⟨rfl, _⟩ | hlt2
      · simp at hlt1
      · by_contra hne
        have hsub_ne : b2 - b1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
        have hle := Polynomial.natDegree_le_of_dvd ha1_dvd_diff hsub_ne
        have hlt : (b2 - b1).natDegree < a1.natDegree :=
            lt_of_le_of_lt (Polynomial.natDegree_sub_le b2 b1) (max_lt hlt2 hlt1)
        omega
  exact s45_mum_inj

end SingmastersConjecture

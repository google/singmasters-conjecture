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
# Mordell–Weil Sieve Cantor Soundness: MumfordCompRed (Pillar 6)

Proves `sieve45_cantor_mumford_comp_red`.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
/-- Cantor soundness component `sieve45_cantor_mumford_comp_red`. -/
theorem sieve45_cantor_mumford_comp_red (p : ℕ) (hp : Sieve45GoodPrime p)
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
            j45MumfordIdeal a1 b1 * j45MumfordIdeal a2 b2 = Ideal.span {z})
    (hMul3 : ∀ (a1 b1 a2 b2 a3 b3 : Polynomial (ZMod p))
        (ha1 : a1 ≠ 0) (hd1 : a1 ∣ curvePoly45 (ZMod p) - b1 ^ 2)
        (ha2 : a2 ≠ 0) (hd2 : a2 ∣ curvePoly45 (ZMod p) - b2 ^ 2)
        (ha3 : a3 ≠ 0) (hd3 : a3 ∣ curvePoly45 (ZMod p) - b3 ^ 2)
        (z : CoordRing45 (ZMod p)), z ≠ 0 →
        j45MumfordIdeal a1 b1 * j45MumfordIdeal a2 b2 * j45MumfordIdeal a3 b3 = Ideal.span {z} →
        toClass a1 b1 ha1 hd1 + toClass a2 b2 ha2 hd2 + toClass a3 b3 ha3 hd3 = 0) :
    (∀ (a1 b1 a2 b2 d a1' a2' b12' s1 s2 s3 braw qb a b : Polynomial (ZMod p)),
        ∀ (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (_ : d ≠ 0)
          (hd1 : a1 ∣ curvePoly45 (ZMod p) - b1 ^ 2)
          (hd2 : a2 ∣ curvePoly45 (ZMod p) - b2 ^ 2),
        s1 * a1 + s2 * a2 + s3 * (b1 + b2) = d →
        d * a1' = a1 → d * a2' = a2 → d * b12' = b1 + b2 → a = a1' * a2' →
        d * braw = s1 * a1 * b2 + s2 * a2 * b1 + s3 * (b1 * b2 + curvePoly45 (ZMod p)) →
        qb * a + b = braw →
        ∃ (ha : a ≠ 0) (hdvd : a ∣ curvePoly45 (ZMod p) - b ^ 2),
          toClass a b ha hdvd = toClass a1 b1 ha1 hd1 +
            toClass a2 b2 ha2 hd2) ∧ (∀ (a b ap qb2 bp : Polynomial (ZMod p)) (c : ZMod p),
        ∀ (_ : c ≠ 0) (ha : a ≠ 0) (hap : ap ≠ 0),
        a * (Polynomial.C c * ap) = curvePoly45 (ZMod p) - b ^ 2 →
        qb2 * ap + bp = -b →
        ∃ (hd1 : a ∣ curvePoly45 (ZMod p) - b ^ 2)
          (hd2 : ap ∣ curvePoly45 (ZMod p) - bp ^ 2),
          toClass ap bp hap hd2 = toClass a b ha hd1) :=
  by
  have _ := hp
  have _ := h2
  have hgen : ∀ {k : Type} [Field k] [Fact ((5 : k) ≠ 0)]
      (toClass : ∀ (a b : Polynomial k), a ≠ 0 →
        a ∣ curvePoly45 k - b ^ 2 → J45 k)
      (hMulConj : ∀ a b, a ∣ curvePoly45 k - b ^ 2 →
        j45MumfordIdeal a b * j45MumfordIdeal a (-b) = Ideal.span {⟨a, 0⟩})
      (hNeg : ∀ a b ha hd1 hd2, toClass a (-b) ha hd2 = -(toClass a b ha hd1))
      (hMul2 : ∀ (a1 b1 a2 b2 : Polynomial k)
        (ha1 : a1 ≠ 0) (hd1 : a1 ∣ curvePoly45 k - b1 ^ 2)
        (ha2 : a2 ≠ 0) (hd2 : a2 ∣ curvePoly45 k - b2 ^ 2),
        toClass a1 b1 ha1 hd1 + toClass a2 b2 ha2 hd2 = 0 ↔
          ∃ z : CoordRing45 k, z ≠ 0 ∧
            j45MumfordIdeal a1 b1 * j45MumfordIdeal a2 b2 = Ideal.span {z})
      (hMul3 : ∀ (a1 b1 a2 b2 a3 b3 : Polynomial k)
        (ha1 : a1 ≠ 0) (hd1 : a1 ∣ curvePoly45 k - b1 ^ 2)
        (ha2 : a2 ≠ 0) (hd2 : a2 ∣ curvePoly45 k - b2 ^ 2)
        (ha3 : a3 ≠ 0) (hd3 : a3 ∣ curvePoly45 k - b3 ^ 2)
        (z : CoordRing45 k), z ≠ 0 →
        j45MumfordIdeal a1 b1 * j45MumfordIdeal a2 b2 * j45MumfordIdeal a3 b3 = Ideal.span {z} →
        toClass a1 b1 ha1 hd1 + toClass a2 b2 ha2 hd2 + toClass a3 b3 ha3 hd3 = 0),
      (∀ (a1 b1 a2 b2 d a1' a2' b12' s1 s2 s3 braw qb a b : Polynomial k),
        ∀ (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (_ : d ≠ 0)
          (hd1 : a1 ∣ curvePoly45 k - b1 ^ 2)
          (hd2 : a2 ∣ curvePoly45 k - b2 ^ 2),
        s1 * a1 + s2 * a2 + s3 * (b1 + b2) = d →
        d * a1' = a1 → d * a2' = a2 → d * b12' = b1 + b2 → a = a1' * a2' →
        d * braw = s1 * a1 * b2 + s2 * a2 * b1 + s3 * (b1 * b2 + curvePoly45 k) →
        qb * a + b = braw →
        ∃ (ha : a ≠ 0) (hdvd : a ∣ curvePoly45 k - b ^ 2),
          toClass a b ha hdvd = toClass a1 b1 ha1 hd1 +
            toClass a2 b2 ha2 hd2) ∧ (∀ (a b ap qb2 bp : Polynomial k) (c : k),
        ∀ (_ : c ≠ 0) (ha : a ≠ 0) (hap : ap ≠ 0),
        a * (Polynomial.C c * ap) = curvePoly45 k - b ^ 2 →
        qb2 * ap + bp = -b →
        ∃ (hd1 : a ∣ curvePoly45 k - b ^ 2)
          (hd2 : ap ∣ curvePoly45 k - bp ^ 2),
          toClass ap bp hap hd2 = toClass a b ha hd1) := by
    intro k _ _ toClass hMulConj hNeg hMul2 hMul3
    let s45MumIdeal (a b : Polynomial k) : Ideal (CoordRing45 k) := j45MumfordIdeal a b
    have s45_ideal_swap4 {R : Type} [CommRing R] (A B C D : Ideal R) :
        (A * B) * (C * D) = (A * C) * (B * D) := by
      rw [mul_assoc, ← mul_assoc B C D, mul_comm B C, mul_assoc C B D, ← mul_assoc]
    have s45_ideal_mul_assoc {R : Type} [CommRing R] (A B C : Ideal R) :
        A * B * C = A * (B * C) := mul_assoc A B C
    have s45_ideal_mul_comm {R : Type} [CommRing R] (A B : Ideal R) :
        A * B = B * A := mul_comm A B
    have s45_master_eq_gen {R : Type} [CommRing R] [IsDomain R]
        (σ : R →+* R) (J K : Ideal R) (x : R)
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
      intro z hz
      apply hcancel J z
      have hconj_le : Ideal.map σ J ≤ Ideal.map σ K := Ideal.map_mono hJK
      have h1 : x * z ∈ Ideal.span {x} * K :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) hz
      have h2' : Ideal.span {x} * K ≤ Ideal.span {x} * J := by
        calc Ideal.span {x} * K = (J * Ideal.map σ J) * K := by rw [hJJ]
          _ = J * (K * Ideal.map σ J) := by rw [mul_assoc, mul_comm (Ideal.map σ J) K]
          _ ≤ J * (K * Ideal.map σ K) := Ideal.mul_mono_right (Ideal.mul_mono_right hconj_le)
          _ = J * Ideal.span {x} := by rw [hKK]
          _ = Ideal.span {x} * J := mul_comm _ _
      exact h2' h1
    let s45ConjRing : CoordRing45 k →+* CoordRing45 k :=
      { toFun := fun w => ⟨w.re, -w.im⟩
        map_one' := by
          apply QuadraticAlgebra.ext
          · simp only [QuadraticAlgebra.re_one]
          · simp only [QuadraticAlgebra.im_one, neg_zero]
        map_mul' := fun x y => by
          apply QuadraticAlgebra.ext
          · simp only [QuadraticAlgebra.re_mul]; ring
          · simp only [QuadraticAlgebra.im_mul]; ring
        map_zero' := by
          apply QuadraticAlgebra.ext
          · simp only [QuadraticAlgebra.re_zero]
          · simp only [QuadraticAlgebra.im_zero, neg_zero]
        map_add' := fun x y => by
          apply QuadraticAlgebra.ext
          · simp only [QuadraticAlgebra.re_add]
          · simp only [QuadraticAlgebra.im_add]; ring }
    have s45ConjRing_apply : ∀ x : CoordRing45 k, s45ConjRing x = ⟨x.re, -x.im⟩ := fun _ => rfl
    have hσ_re0 : ∀ p0 : Polynomial k, s45ConjRing ⟨p0, 0⟩ = ⟨p0, 0⟩ := fun _ =>
      QuadraticAlgebra.ext rfl neg_zero
    have s45_conj_mum (a b : Polynomial k) :
        Ideal.map s45ConjRing (s45MumIdeal a b) = s45MumIdeal a (-b) := by
      dsimp only [s45MumIdeal]
      rw [j45MumfordIdeal, j45MumfordIdeal, Ideal.map_span]
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨w, hw, rfl⟩
        rcases hw with rfl | rfl
        · rw [hσ_re0 a]; exact Ideal.subset_span (Set.mem_insert _ _)
        · have h2 : s45ConjRing ⟨-b, 1⟩ = -⟨-(-b), 1⟩ := by
            apply QuadraticAlgebra.ext
            · simp only [s45ConjRing, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
                QuadraticAlgebra.re_neg, neg_neg]
            · simp only [s45ConjRing, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
                QuadraticAlgebra.im_neg]
          rw [h2]
          exact neg_mem (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      · rw [Ideal.span_le]
        intro w hw
        rcases hw with rfl | rfl
        · exact Ideal.subset_span ⟨⟨a, 0⟩, Set.mem_insert _ _, hσ_re0 a⟩
        · have h2 : (⟨-(-b), 1⟩ : CoordRing45 k) = -(s45ConjRing ⟨-b, 1⟩) := by
            apply QuadraticAlgebra.ext
            · simp only [s45ConjRing, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
                QuadraticAlgebra.re_neg]
            · simp only [s45ConjRing, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
                QuadraticAlgebra.im_neg, neg_neg]
          rw [h2]
          exact neg_mem (Ideal.subset_span
            ⟨⟨-b, 1⟩, Set.mem_insert_of_mem _ (Set.mem_singleton _), rfl⟩)
    have s45_master_eq (J K : Ideal (CoordRing45 k))
        (x : CoordRing45 k) (hxne : x ≠ 0) (hJK : J ≤ K)
        (hJJ : J * Ideal.map s45ConjRing J = Ideal.span {x})
        (hKK : K * Ideal.map s45ConjRing K = Ideal.span {x}) : J = K :=
      s45_master_eq_gen s45ConjRing J K x hxne hJK hJJ hKK
    let s45MumClass (a b : Polynomial k) (ha : a ≠ 0) (hd : a ∣ curvePoly45 k - b ^ 2) : J45 k :=
      toClass a b ha hd
    have s45_mum_mul_conj : ∀ a b, a ∣ curvePoly45 k - b ^ 2 →
        s45MumIdeal a b * s45MumIdeal a (-b) = Ideal.span {⟨a, 0⟩} := hMulConj
    have s45_mumClass_neg : ∀ a b ha hd1 hd2,
        s45MumClass a (-b) ha hd2 = -s45MumClass a b ha hd1 := hNeg
    have s45_comp_sound
        (a1 b1 a2 b2 d a1' a2' b12' s1 s2 s3 braw qb a b : Polynomial k)
        (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (hd : d ≠ 0)
        (hd1 : a1 ∣ curvePoly45 k - b1 ^ 2) (hd2 : a2 ∣ curvePoly45 k - b2 ^ 2)
        (hbez : s1 * a1 + s2 * a2 + s3 * (b1 + b2) = d)
        (ha1' : d * a1' = a1) (ha2' : d * a2' = a2) (hb12' : d * b12' = b1 + b2) (ha_eq : a =
          a1' * a2')
        (hbraw : d * braw = s1 * a1 * b2 + s2 * a2 * b1 + s3 * (b1 * b2 + curvePoly45 k))
        (hqb : qb * a + b = braw) :
        ∃ (ha : a ≠ 0) (hdvd : a ∣ curvePoly45 k - b ^ 2),
          s45MumClass a b ha hdvd =
            s45MumClass a1 b1 ha1 hd1 + s45MumClass a2 b2 ha2 hd2 := by
      rcases hd1 with ⟨c1, hc1⟩
      rcases hd2 with ⟨c2, hc2⟩
      have ha1'_ne : a1' ≠ 0 := fun h0 => ha1 (by rw [← ha1', h0, mul_zero])
      have ha2'_ne : a2' ≠ 0 := fun h0 => ha2 (by rw [← ha2', h0, mul_zero])
      have ha_ne : a ≠ 0 := by rw [ha_eq]; exact mul_ne_zero ha1'_ne ha2'_ne
      have hda_eq : d ^ 2 * a = a1 * a2 := by
        rw [ha_eq]; linear_combination a1' * d * ha2' + a2 * ha1'
      have ha1'_dvd_b1 : a1' ∣ b - b1 := by
        refine ⟨s1 * (b2 - b1) + s3 * c1 - qb * a2', ?_⟩
        apply mul_left_cancel₀ hd
        calc d * (b - b1) = a1 * (s1 * (b2 - b1) + s3 * c1) - d * (qb * a) := by
              have h1 : d * (braw - b1) = s1 * a1 * (b2 - b1) + s3 * (curvePoly45 k - b1 ^ 2) := by
                linear_combination hbraw + b1 * hbez
              rw [hc1] at h1; linear_combination h1 + d * hqb
          _ = d * (a1' * (s1 * (b2 - b1) + s3 * c1 - qb * a2')) := by
              rw [ha_eq]; linear_combination -(s1 * (b2 - b1) + s3 * c1) * ha1'
      have ha2'_dvd_b2 : a2' ∣ b - b2 := by
        refine ⟨s2 * (b1 - b2) + s3 * c2 - qb * a1', ?_⟩
        apply mul_left_cancel₀ hd
        calc d * (b - b2) = a2 * (s2 * (b1 - b2) + s3 * c2) - d * (qb * a) := by
              have h1 : d * (braw - b2) = s2 * a2 * (b1 - b2) + s3 * (curvePoly45 k - b2 ^ 2) := by
                linear_combination hbraw + b2 * hbez
              rw [hc2] at h1; linear_combination h1 + d * hqb
          _ = d * (a2' * (s2 * (b1 - b2) + s3 * c2 - qb * a1')) := by
              rw [ha_eq]; linear_combination -(s2 * (b1 - b2) + s3 * c2) * ha2'
      have hq3_d : (b1 * b2 + curvePoly45 k) - (b1 + b2) * b =
          d * a * (s1 * c2 + s2 * c1 + b12' * qb) := by
        apply mul_left_cancel₀ hd
        have h0 : d * (b1 * b2 + curvePoly45 k) - (b1 + b2) * (d * braw) =
            s1 * a1 * (curvePoly45 k - b2 ^ 2) + s2 * a2 * (curvePoly45 k - b1 ^ 2) := by
          linear_combination (b1 * b2 + curvePoly45 k) * (-hbez) - (b1 + b2) * hbraw
        rw [hc1, hc2] at h0
        linear_combination h0 - (b1 + b2) * d * hqb - (s1 * c2 + s2 * c1) * hda_eq -
          d * qb * a * hb12'
      have ha_dvd_Fb2 : a ∣ curvePoly45 k - b ^ 2 := by
        rcases ha1'_dvd_b1 with ⟨q1, hq1⟩
        rcases ha2'_dvd_b2 with ⟨q2, hq2⟩
        refine ⟨d * (s1 * c2 + s2 * c1 + b12' * qb) - q1 * q2, ?_⟩
        have hprod : (b - b1) * (b - b2) = a * (q1 * q2) := by rw [hq1, hq2, ha_eq]; ring
        linear_combination hq3_d - hprod
      have hle : s45MumIdeal a1 b1 * s45MumIdeal a2 b2 ≤ Ideal.span {⟨d, 0⟩} * s45MumIdeal a b := by
        dsimp only [s45MumIdeal, j45MumfordIdeal]; rw [Ideal.span_mul_span]
        rw [Ideal.span_le]
        rintro z ⟨x, hx, y, hy, rfl⟩
        dsimp only
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · have : (⟨a1, 0⟩ : CoordRing45 k) * ⟨a2, 0⟩ = (⟨d, 0⟩ * ⟨d, 0⟩) * ⟨a, 0⟩ := by
            apply QuadraticAlgebra.ext
            · simp only [QuadraticAlgebra.re_mul, mul_zero, add_zero]; linear_combination -hda_eq
            · simp
          rw [this, mul_assoc]; exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        · rcases ha2'_dvd_b2 with ⟨q2, hq2⟩
          have : (⟨a1, 0⟩ : CoordRing45 k) * ⟨-b2, 1⟩ =
              ⟨d, 0⟩ * (⟨q2, 0⟩ * ⟨a, 0⟩ + ⟨a1', 0⟩ * ⟨-b, 1⟩) := by
            apply QuadraticAlgebra.ext
            · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, mul_zero, zero_mul,
                add_zero, mul_one]
              rw [ha_eq]; linear_combination b2 * ha1' + d * a1' * hq2
            · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add, mul_zero, zero_mul,
                add_zero, mul_one]
              linear_combination -ha1'
          rw [this]; exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
            (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
              (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton
                _)))))
        · rcases ha1'_dvd_b1 with ⟨q1, hq1⟩
          have : (⟨-b1, 1⟩ : CoordRing45 k) * ⟨a2, 0⟩ =
              ⟨d, 0⟩ * (⟨q1, 0⟩ * ⟨a, 0⟩ + ⟨a2', 0⟩ * ⟨-b, 1⟩) := by
            apply QuadraticAlgebra.ext
            · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, mul_zero, zero_mul,
                add_zero, mul_one, neg_mul]
              rw [ha_eq]; linear_combination b1 * ha2' + d * a2' * hq1
            · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add, mul_zero, zero_mul,
                add_zero, mul_one, one_mul]
              linear_combination -ha2'
          rw [this]; exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
            (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
              (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton
                _)))))
        · have : (⟨-b1, 1⟩ : CoordRing45 k) * ⟨-b2, 1⟩ =
              ⟨d, 0⟩ * (⟨s1 * c2 + s2 * c1 + b12' * qb, 0⟩ * ⟨a, 0⟩ + ⟨-b12', 0⟩ * ⟨-b, 1⟩) := by
            apply QuadraticAlgebra.ext
            · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, mul_zero, zero_mul,
                add_zero, mul_one, neg_mul]
              linear_combination hq3_d - b * hb12'
            · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add, mul_zero, zero_mul,
                add_zero, mul_one, one_mul]
              linear_combination hb12'
          rw [this]; exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
            (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
              (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton
                _)))))
      have hid_eq : s45MumIdeal a1 b1 * s45MumIdeal a2 b2 = Ideal.span {⟨d,
          0⟩} * s45MumIdeal a b := by
        apply s45_master_eq _ _ ⟨a1 * a2, 0⟩
          (fun h0 => mul_ne_zero ha1 ha2 <| by
            simpa [QuadraticAlgebra.re_zero] using congrArg QuadraticAlgebra.re h0) hle
        · rw [Ideal.map_mul, s45_conj_mum, s45_conj_mum]
          calc _ = (s45MumIdeal a1 b1 * s45MumIdeal a1 (-b1)) * (s45MumIdeal a2 b2 *
              s45MumIdeal a2 (-b2)) := s45_ideal_swap4 _ _ _ _
            _ = Ideal.span {⟨a1, 0⟩} * Ideal.span {⟨a2, 0⟩} := by
                  rw [s45_mum_mul_conj a1 b1 ⟨c1, hc1⟩, s45_mum_mul_conj a2 b2 ⟨c2, hc2⟩]
            _ = Ideal.span {⟨a1 * a2, 0⟩} := by
              rw [Ideal.span_singleton_mul_span_singleton]; apply congrArg (fun w : CoordRing45 k =>
              Ideal.span {w}); apply QuadraticAlgebra.ext <;> simp
        · rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, s45_conj_mum]
          have hcd : s45ConjRing ⟨d, 0⟩ = ⟨d, 0⟩ := by
            rw [s45ConjRing_apply]; apply QuadraticAlgebra.ext <;> simp
          rw [hcd]
          calc _ = (Ideal.span {⟨d, 0⟩} * Ideal.span {⟨d, 0⟩}) * (s45MumIdeal a b *
              s45MumIdeal a (-b)) := s45_ideal_swap4 _ _ _ _
            _ = Ideal.span {⟨d, 0⟩} * Ideal.span {⟨d, 0⟩} * Ideal.span {⟨a, 0⟩} := by
              rw [s45_mum_mul_conj a b ha_dvd_Fb2]
            _ = Ideal.span {⟨a1 * a2, 0⟩} := by
                  rw [Ideal.span_singleton_mul_span_singleton,
                      Ideal.span_singleton_mul_span_singleton]
                  apply congrArg (fun w : CoordRing45 k => Ideal.span {w}); apply
                    QuadraticAlgebra.ext
                  · simp only [QuadraticAlgebra.re_mul, mul_zero, add_zero]; rw [← sq]; exact hda_eq
                  · simp
      refine ⟨ha_ne, ha_dvd_Fb2, ?_⟩
      symm
      have hzero : s45MumClass a1 b1 ha1 ⟨c1, hc1⟩ + s45MumClass a2 b2 ha2 ⟨c2, hc2⟩ +
          s45MumClass a (-b) ha_ne (by simpa [neg_sq] using ha_dvd_Fb2) = 0 := by
        apply hMul3 a1 b1 a2 b2 a (-b) ha1 ⟨c1, hc1⟩ ha2 ⟨c2,
          hc2⟩ ha_ne (by simpa [neg_sq] using ha_dvd_Fb2)
          ⟨d * a,
            0⟩ (fun h0 => mul_ne_zero hd ha_ne <| by
              simpa [QuadraticAlgebra.re_zero] using congrArg QuadraticAlgebra.re h0)
        change s45MumIdeal a1 b1 * s45MumIdeal a2 b2 * s45MumIdeal a (-b) = _
        rw [hid_eq, s45_ideal_mul_assoc, s45_mum_mul_conj a b ha_dvd_Fb2,
            Ideal.span_singleton_mul_span_singleton]
        apply congrArg (fun w : CoordRing45 k => Ideal.span {w}); apply QuadraticAlgebra.ext <;>
          simp
      rw [s45_mumClass_neg a b ha_ne ha_dvd_Fb2] at hzero
      exact eq_of_sub_eq_zero (by rw [← hzero]; abel)
    have s45_red_sound
        (a b ap qb2 bp : Polynomial k) (c : k)
        (hc : c ≠ 0) (ha : a ≠ 0) (hap : ap ≠ 0)
        (hF : a * (Polynomial.C c * ap) = curvePoly45 k - b ^ 2)
        (hbp : qb2 * ap + bp = -b) :
        ∃ (hd1 : a ∣ curvePoly45 k - b ^ 2) (hd2 : ap ∣ curvePoly45 k - bp ^ 2),
          s45MumClass ap bp hap hd2 = s45MumClass a b ha hd1 := by
      have hd1 : a ∣ curvePoly45 k - b ^ 2 := ⟨Polynomial.C c * ap, hF.symm⟩
      have hd2 : ap ∣ curvePoly45 k - bp ^ 2 := ⟨Polynomial.C c * a + qb2 * (bp - b),
          by linear_combination -hF - (bp - b) * hbp⟩
      have hle : s45MumIdeal a b * s45MumIdeal ap (-bp) ≤ Ideal.span {⟨-b, 1⟩} := by
        dsimp only [s45MumIdeal, j45MumfordIdeal]; rw [Ideal.span_mul_span, Ideal.span_le]
        rintro z ⟨x, hx, y, hy, rfl⟩; dsimp only
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rw [SetLike.mem_coe, Ideal.mem_span_singleton]
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · refine ⟨⟨Polynomial.C c⁻¹ * b, Polynomial.C c⁻¹⟩, ?_⟩
          apply QuadraticAlgebra.ext
          · simp only [QuadraticAlgebra.re_mul, mul_zero, add_zero, neg_mul, mul_one]
            have hcc : Polynomial.C c⁻¹ * Polynomial.C c = 1 := by
              rw [← map_mul, inv_mul_cancel₀ hc, map_one]
            calc a * ap = Polynomial.C c⁻¹ * (a * (Polynomial.C c * ap)) := by
                  rw [mul_left_comm a, ← mul_assoc, hcc, one_mul]
              _ = Polynomial.C c⁻¹ * (curvePoly45 k - b ^ 2) := by rw [hF]
              _ = -(b * (Polynomial.C c⁻¹ * b)) + curvePoly45 k * Polynomial.C c⁻¹ := by ring
          · simp; ring
        · refine ⟨⟨a - qb2 * (Polynomial.C c⁻¹ * b), -(qb2 * Polynomial.C c⁻¹)⟩, ?_⟩
          apply QuadraticAlgebra.ext
          · simp only [QuadraticAlgebra.re_mul, mul_zero, add_zero, mul_one, neg_mul, neg_neg]
            have hcc : Polynomial.C c⁻¹ * Polynomial.C c = 1 := by
              rw [← map_mul, inv_mul_cancel₀ hc, map_one]
            have h1 : Polynomial.C c⁻¹ * (curvePoly45 k - b ^ 2) = a * ap := by
              rw [← hF, mul_left_comm a, ← mul_assoc, hcc, one_mul]
            linear_combination a * hbp + qb2 * h1
          · simp only [QuadraticAlgebra.im_mul, mul_zero, add_zero, mul_one, one_mul, neg_mul]; ring
        · exact ⟨⟨ap, 0⟩, rfl⟩
        · exact ⟨⟨- -bp, 1⟩, rfl⟩
      have hid_eq : s45MumIdeal a b * s45MumIdeal ap (-bp) = Ideal.span {⟨-b, 1⟩} := by
        apply s45_master_eq _ _ ⟨a * ap, 0⟩
          (fun h0 => mul_ne_zero ha hap <| by
            simpa [QuadraticAlgebra.re_zero] using congrArg QuadraticAlgebra.re h0) hle
        · rw [Ideal.map_mul, s45_conj_mum, s45_conj_mum, neg_neg]
          calc _ = (s45MumIdeal a b * s45MumIdeal a (-b)) * (s45MumIdeal ap (-bp) *
              s45MumIdeal ap bp) := s45_ideal_swap4 _ _ _ _
            _ = Ideal.span {⟨a, 0⟩} * Ideal.span {⟨ap, 0⟩} := by
                  rw [s45_mum_mul_conj a b hd1, s45_ideal_mul_comm (s45MumIdeal ap (-bp)),
                    s45_mum_mul_conj ap bp hd2]
            _ = Ideal.span {⟨a * ap, 0⟩} := by
              rw [Ideal.span_singleton_mul_span_singleton]; apply congrArg (fun w : CoordRing45 k =>
              Ideal.span {w}); apply QuadraticAlgebra.ext <;> simp
        · rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_mul_span_singleton]
          have hmul_b : (⟨-b, 1⟩ : CoordRing45 k) * s45ConjRing ⟨-b, 1⟩ =
              ⟨Polynomial.C (-c), 0⟩ * ⟨a * ap, 0⟩ := by
            have hcb : s45ConjRing ⟨-b, 1⟩ = ⟨-b, -1⟩ := s45ConjRing_apply _
            rw [hcb]
            apply QuadraticAlgebra.ext
            · simp only [QuadraticAlgebra.re_mul, mul_zero, add_zero, neg_mul, mul_neg, neg_neg,
                mul_one, map_neg]
              linear_combination hF
            · simp only [QuadraticAlgebra.im_mul, mul_zero, zero_mul, add_zero, mul_neg,
                neg_neg, one_mul, mul_one, add_neg_cancel]
          rw [hmul_b]
          have hunit : IsUnit (⟨Polynomial.C (-c), 0⟩ : CoordRing45 k) :=
            ⟨⟨⟨Polynomial.C (-c), 0⟩, ⟨Polynomial.C (-c)⁻¹, 0⟩,
              QuadraticAlgebra.ext
                (by simp only [QuadraticAlgebra.re_mul, mul_zero, add_zero,
                  QuadraticAlgebra.re_one, ← map_mul, mul_inv_cancel₀ (neg_ne_zero.mpr hc),
                  map_one])
                (by simp only [QuadraticAlgebra.im_mul, mul_zero, zero_mul, add_zero,
                  QuadraticAlgebra.im_one]),
              QuadraticAlgebra.ext
                (by simp only [QuadraticAlgebra.re_mul, mul_zero, add_zero,
                  QuadraticAlgebra.re_one, ← map_mul, inv_mul_cancel₀ (neg_ne_zero.mpr hc),
                  map_one])
                (by simp only [QuadraticAlgebra.im_mul, mul_zero, zero_mul, add_zero,
                  QuadraticAlgebra.im_one])⟩, rfl⟩
          exact Ideal.span_singleton_mul_left_unit hunit ⟨a * ap, 0⟩
      refine ⟨hd1, hd2, ?_⟩
      have hzero : s45MumClass a b ha hd1 +
          s45MumClass ap (-bp) hap (by simpa [neg_sq] using hd2) = 0 :=
        (hMul2 a b ap (-bp) ha hd1 hap (by simpa [neg_sq] using hd2)).mpr
          ⟨⟨-b, 1⟩,
            fun h0 => (one_ne_zero : (1 : Polynomial k) ≠ 0) <| by
              simpa [QuadraticAlgebra.im_zero] using congrArg QuadraticAlgebra.im h0, hid_eq⟩
      rw [s45_mumClass_neg ap bp hap hd2] at hzero
      exact (eq_of_sub_eq_zero (by rw [← hzero]; abel)).symm
    exact ⟨s45_comp_sound, s45_red_sound⟩
  exact hgen toClass hMulConj hNeg hMul2 hMul3

end SingmastersConjecture

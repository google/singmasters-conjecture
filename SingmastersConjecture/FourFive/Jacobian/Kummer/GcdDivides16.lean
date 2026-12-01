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
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Defs

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 1000000 in
-- Large degree-8 Nullstellensatz polynomial ring identity.
theorem j45_kummer_gcd_divides_16_away_from_29_1009 (k : Fin 4 → ℤ)
    (hprim : IsPrimTuple45 k) (hk : rkummerQuartic45 k = 0) :
    ¬ (32 ∣ rkummerGcd45 (rkummerDelta45 k)) ∧
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 29 → p ≠ 1009 →
      ¬ (p ∣ rkummerGcd45 (rkummerDelta45 k)) := by
  have hdvd_elem (m : ℕ) (hm : m ∣ rkummerGcd45 (rkummerDelta45 k)) :
      (m : ℤ) ∣ rkummerDelta1_45 k ∧ (m : ℤ) ∣ rkummerDelta2_45 k ∧
      (m : ℤ) ∣ rkummerDelta3_45 k ∧ (m : ℤ) ∣ rkummerDelta4_45 k := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Int.ofNat_dvd_left.mpr
    · exact hm.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
    · exact hm.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
    · exact hm.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
    · exact hm.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
  have hnot_all_dvd (p : ℕ) (hp : p.Prime)
      (h0 : (k 0 : ZMod p) = 0) (h1 : (k 1 : ZMod p) = 0)
      (h2 : (k 2 : ZMod p) = 0) (h3 : (k 3 : ZMod p) = 0) : False := by
    have hd : ∀ i : Fin 4, p ∣ (k i).natAbs := fun i => by
      apply Int.ofNat_dvd_left.mp
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      fin_cases i <;> assumption
    have hg : p ∣ rkummerGcd45 k :=
      Nat.dvd_gcd (Nat.dvd_gcd (hd 0) (hd 1)) (Nat.dvd_gcd (hd 2) (hd 3))
    rw [hprim] at hg; exact hp.not_dvd_one hg
  refine ⟨?_, ?_⟩
  · intro hdvd32
    rcases hdvd_elem 32 hdvd32 with ⟨hd1, -, -, hd4⟩
    set k1 : ℤ := k 0; set k2 : ℤ := k 1; set k3 : ℤ := k 2; set k4 : ℤ := k 3
    have hv2 : (fun i : Fin 4 => (k i : ZMod 2)) =
        ![(k1 : ZMod 2), (k2 : ZMod 2), (k3 : ZMod 2), (k4 : ZMod 2)] := by
      ext i; fin_cases i <;> rfl
    have hz4 : rkummerDelta4R45 ![(k1 : ZMod 2), (k2 : ZMod 2), (k3 : ZMod 2), (k4 : ZMod 2)] =
        0 := by
      rw [← hv2]
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (dvd_trans (by norm_num) hd4)
      dsimp only [rkummerDelta4_45, rkummerDelta4R45] at h ⊢; push_cast at h; exact h
    have hzq : rkummerQuarticR45 ![(k1 : ZMod 2), (k2 : ZMod 2), (k3 : ZMod 2), (k4 : ZMod 2)] =
        0 := by
      rw [← hv2]
      have h : ((rkummerQuartic45 k : ℤ) : ZMod 2) = 0 := by rw [hk, Int.cast_zero]
      dsimp only [rkummerQuartic45, rkummerQuarticR45] at h ⊢; push_cast at h; exact h
    let R1 : ℤ :=
      62 * k1 ^ 4 + 16 * k1 ^ 3 * k2 + 50 * k1 ^ 3 * k3 - 10 * k1 ^ 3 * k4 +
      25 * k1 ^ 2 * k2 ^ 2 + 10 * k1 ^ 2 * k2 * k3 - 20 * k1 ^ 2 * k2 * k4 +
      10 * k1 ^ 2 * k3 ^ 2 - 4 * k1 ^ 2 * k3 * k4 - 10 * k1 * k2 ^ 2 * k3 -
      2 * k1 * k2 ^ 2 * k4 - 4 * k1 * k2 * k3 ^ 2 + 2 * k1 * k3 ^ 2 * k4 +
      2 * k2 ^ 4 + 2 * k2 ^ 3 * k3 - 2 * k2 * k3 ^ 3 + k3 ^ 3 * k4
    have hR1 : rkummerDelta1_45 k =
        4 * (k1 ^ 4 + k2 ^ 4 + (k1 * k4 - k2 * k3) * (k3 ^ 2 + k4 ^ 2) + 2 * R1) := by
      dsimp only [rkummerDelta1_45, R1, k1, k2, k3, k4]; ring
    have hd1_2 : (2 : ℤ) ∣ k1 ^ 4 + k2 ^ 4 + (k1 * k4 - k2 * k3) * (k3 ^ 2 + k4 ^ 2) := by
      rw [hR1] at hd1; rcases hd1 with ⟨m, hm⟩
      exact ⟨4 * m - R1, by norm_cast at hm; omega⟩
    have hz1 : (k1 : ZMod 2) ^ 4 + (k2 : ZMod 2) ^ 4 +
        ((k1 : ZMod 2) * (k4 : ZMod 2) - (k2 : ZMod 2) * (k3 : ZMod 2)) *
          ((k3 : ZMod 2) ^ 2 + (k4 : ZMod 2) ^ 2) = 0 := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hd1_2
      push_cast at h; exact h
    have hdec : ∀ a b c d : ZMod 2,
        rkummerDelta4R45 ![a, b, c, d] = 0 → rkummerQuarticR45 ![a, b, c, d] = 0 →
        a ^ 4 + b ^ 4 + (a * d - b * c) * (c ^ 2 + d ^ 2) = 0 →
        (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨ (a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 0) := by decide
    rcases hdec _ _ _ _ hz4 hzq hz1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact hnot_all_dvd 2 Nat.prime_two h1 h2 h3 h4
    · have ha : (2 : ℤ) ∣ k1 - 1 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by push_cast; rw [h1]; decide)
      have hb : (2 : ℤ) ∣ k2 - 1 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by push_cast; rw [h2]; decide)
      rcases ha with ⟨a, ha⟩; rcases hb with ⟨b, hb⟩
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd k3 2).mp h3 with ⟨c, hc⟩
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd k4 2).mp h4 with ⟨d, hd⟩
      let Q2 : ℤ :=
        250 * a ^ 4 + 64 * a ^ 3 * b + 200 * a ^ 3 * c - 40 * a ^ 3 * d + 532 * a ^ 3 +
        100 * a ^ 2 * b ^ 2 + 40 * a ^ 2 * b * c - 80 * a ^ 2 * b * d + 196 * a ^ 2 * b +
        40 * a ^ 2 * c ^ 2 - 16 * a ^ 2 * c * d + 320 * a ^ 2 * c - 100 * a ^ 2 * d + 448 * a ^ 2 -
        40 * a * b ^ 2 * c - 8 * a * b ^ 2 * d + 100 * a * b ^ 2 - 16 * a * b * c ^ 2 -
        88 * a * b * d + 148 * a * b + 10 * a * c ^ 2 * d + 32 * a * c ^ 2 - 16 * a * c * d +
        160 * a * c + 2 * a * d ^ 3 - 72 * a * d + 174 * a + 10 * b ^ 4 + 8 * b ^ 3 * c +
        20 * b ^ 3 - 8 * b ^ 2 * c - 4 * b ^ 2 * d + 40 * b ^ 2 - 10 * b * c ^ 3 - 8 * b * c ^ 2 -
        2 * b * c * d ^ 2 - 4 * b * c - 24 * b * d + 38 * b + 4 * c ^ 3 * d - 5 * c ^ 3 +
        5 * c ^ 2 * d + 6 * c ^ 2 - c * d ^ 2 - 4 * c * d + 26 * c + d ^ 3 - 16 * d + 26
      have hmod32 : rkummerDelta1_45 k = 16 + 32 * Q2 := by
        dsimp only [rkummerDelta1_45, Q2]
        rw [show k 0 = 2 * a + 1 by omega, show k 1 = 2 * b + 1 by omega,
          show k 2 = 2 * c by omega, show k 3 = 2 * d by omega]; ring
      rw [hmod32] at hd1; rcases hd1 with ⟨m, hm⟩; omega
  · intro p hp hp2 hp29 hp1009 hdvd
    rcases hdvd_elem p hdvd with ⟨hd1_dvd, hd2_dvd, hd3_dvd, hd4_dvd⟩
    have hnull (k1 k2 k3 k4 : ℤ) :
        let v := ![k1, k2, k3, k4]
        let B1 : ℤ :=
          -2481192 * k1^4 - 536560 * k1^3 * k2 + 1686648 * k1^3 * k3 - 1098784 * k1^3 * k4 +
          2009472 * k1^2 * k2^2 + 1342544 * k1^2 * k2 * k3 - 455240 * k1^2 * k2 * k4 -
          358440 * k1^2 * k3^2 - 852560 * k1^2 * k3 * k4 - 79372 * k1^2 * k4^2 +
          324048 * k1 * k2^3 + 495256 * k1 * k2^2 * k3 - 371520 * k1 * k2^2 * k4 +
          443560 * k1 * k2 * k3^2 - 332888 * k1 * k2 * k3 * k4 + 56648 * k1 * k2 * k4^2 -
          15588 * k1 * k3^3 + 74256 * k1 * k3^2 * k4 + 45564 * k1 * k3 * k4^2 + 33160 * k1 * k4^3 +
          176792 * k2^4 + 216560 * k2^3 * k3 - 73032 * k2^3 * k4 + 90268 * k2^2 * k3^2 -
          97792 * k2^2 * k3 * k4 + 3360 * k2^2 * k4^2 - 124416 * k2 * k3^3 - 9876 * k2 * k3^2 * k4 -
          33160 * k2 * k3 * k4^2 - 1988 * k2 * k4^3 + 38699 * k3^4 + 33780 * k3^3 * k4 -
          1838 * k3^2 * k4^2 + 6508 * k3 * k4^3 + 687 * k4^4
        let A11 : ℤ :=
          -284360 * k1^4 - 64880 * k1^3 * k2 + 201196 * k1^3 * k3 - 51044 * k1^3 * k4 +
          259744 * k1^2 * k2^2 + 210348 * k1^2 * k2 * k3 - 55780 * k1^2 * k2 * k4 -
          12630 * k1^2 * k3^2 - 58080 * k1^2 * k3 * k4 + 15066 * k1^2 * k4^2 +
          100128 * k1 * k2^3 + 71500 * k1 * k2^2 * k3 - 26860 * k1 * k2^2 * k4 +
          58600 * k1 * k2 * k3^2 - 78896 * k1 * k2 * k3 * k4 + 4424 * k1 * k2 * k4^2 -
          29266 * k1 * k3^3 + 6280 * k1 * k3^2 * k4 + 23650 * k1 * k3 * k4^2 + 960 * k1 * k4^3 +
          2080 * k2^4 + 32340 * k2^3 * k3 + 956 * k2^3 * k4 + 3806 * k2^2 * k3^2 -
          12712 * k2^2 * k3 * k4 - 8290 * k2^2 * k4^2 - 7296 * k2 * k3^3 + 830 * k2 * k3^2 * k4 +
          2520 * k2 * k3 * k4^2 + 634 * k2 * k4^3 - 2910 * k3^4 + 2990 * k3^3 * k4 +
          1934 * k3^2 * k4^2 - 1102 * k3 * k4^3 + 130 * k4^4
        let A12 : ℤ :=
          59546 * k1^4 + 43592 * k1^3 * k2 - 71990 * k1^3 * k3 + 52890 * k1^3 * k4 -
          47644 * k1^2 * k2^2 - 31150 * k1^2 * k2 * k3 + 17810 * k1^2 * k2 * k4 +
          10755 * k1^2 * k3^2 + 45672 * k1^2 * k3 * k4 + 1689 * k1^2 * k4^2 -
          3040 * k1 * k2^3 - 7422 * k1 * k2^2 * k3 + 4286 * k1 * k2^2 * k4 -
          20828 * k1 * k2 * k3^2 + 10164 * k1 * k2 * k3 * k4 - 1820 * k1 * k2 * k4^2 -
          5579 * k1 * k3^3 - 450 * k1 * k3^2 * k4 - 2213 * k1 * k3 * k4^2 - 634 * k1 * k4^3 -
          4018 * k2^4 - 9986 * k2^3 * k3 + 330 * k2^3 * k4 - 305 * k2^2 * k3^2 +
          4540 * k2^2 * k3 * k4 + 497 * k2^2 * k4^2 + 4690 * k2 * k3^3 + 605 * k2 * k3^2 * k4 +
          634 * k2 * k3 * k4^2 - 105 * k2 * k4^3 - 2609 * k3^4 - 893 * k3^3 * k4 +
          205 * k3^2 * k4^2 - 75 * k3 * k4^3 - 53 * k4^4
        let A13 : ℤ :=
          -97530 * k1^4 - 7136 * k1^3 * k2 + 49740 * k1^3 * k3 - 24590 * k1^3 * k4 +
          85060 * k1^2 * k2^2 + 72410 * k1^2 * k2 * k3 - 8796 * k1^2 * k2 * k4 -
          15419 * k1^2 * k3^2 - 15940 * k1^2 * k3 * k4 + 2140 * k1^2 * k4^2 +
          28880 * k1 * k2^3 + 19892 * k1 * k2^2 * k3 - 13002 * k1 * k2^2 * k4 +
          16128 * k1 * k2 * k3^2 - 18750 * k1 * k2 * k3 * k4 + 40 * k1 * k2 * k4^2 -
          9515 * k1 * k3^3 + 4690 * k1 * k3^2 * k4 + 5383 * k1 * k3 * k4^2 + 802 * k1 * k4^3 -
          54 * k2^4 + 9318 * k2^3 * k3 + 300 * k2^3 * k4 + 2140 * k2^2 * k3^2 -
          1160 * k2^2 * k3 * k4 - 1627 * k2^2 * k4^2 - 3570 * k2 * k3^3 - 79 * k2 * k3^2 * k4 -
          1522 * k2 * k3 * k4^2 + 75 * k2 * k4^3 - 470 * k3^4 + 1364 * k3^3 * k4 +
          535 * k3^2 * k4^2 + 46 * k4^4
        let A14 : ℤ :=
          50744 * k1^4 - 17660 * k1^3 * k2 - 20952 * k1^3 * k3 + 5252 * k1^3 * k4 -
          30608 * k1^2 * k2^2 - 9652 * k1^2 * k2 * k3 - 7144 * k1^2 * k2 * k4 -
          5211 * k1^2 * k3^2 - 3760 * k1^2 * k3 * k4 - 232 * k1^2 * k4^2 -
          4404 * k1 * k2^3 - 14128 * k1 * k2^2 * k3 + 4200 * k1 * k2^2 * k4 +
          8960 * k1 * k2 * k3^2 - 2398 * k1 * k2 * k3 * k4 + 736 * k1 * k2 * k4^2 +
          3942 * k1 * k3^3 - 1128 * k1 * k3^2 * k4 + 768 * k1 * k3 * k4^2 - 520 * k1 * k4^3 -
          2600 * k2^4 + 40 * k2^3 * k3 + 2688 * k2^3 * k4 - 1912 * k2^2 * k3^2 +
          736 * k2^2 * k3 * k4 - 267 * k2^2 * k4^2 + 1128 * k2 * k3^3 - 2646 * k2 * k3^2 * k4 +
          520 * k2 * k3 * k4^2 + 212 * k2 * k4^3 + 793 * k3^4 - 120 * k3^3 * k4 +
          212 * k3^2 * k4^2 - 184 * k3 * k4^3
        54308416 * k1 ^ 8 = B1 * rkummerQuartic45 v + A11 * rkummerDelta1_45 v +
          A12 * rkummerDelta2_45 v + A13 * rkummerDelta3_45 v + A14 * rkummerDelta4_45 v := by
      dsimp only [rkummerQuartic45, rkummerDelta1_45, rkummerDelta2_45, rkummerDelta3_45,
        rkummerDelta4_45]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hndvd_q (q : ℕ) (hq : q.Prime) (hne : p ≠ q) : ¬ (p ∣ q) := fun h =>
      hne ((Nat.dvd_prime hq).mp h |>.resolve_left hp.ne_one)
    have hk0 : (p : ℤ) ∣ k 0 := by
      have hid := hnull (k 0) (k 1) (k 2) (k 3)
      dsimp only at hid
      rw [show ![k 0, k 1, k 2, k 3] = k by ext i; fin_cases i <;> rfl] at hid
      have hrhs : (p : ℤ) ∣ (54308416 : ℤ) * (k 0) ^ 8 := by
        rw [hid, hk, mul_zero, zero_add]
        exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right hd1_dvd _)
          (dvd_mul_of_dvd_right hd2_dvd _)) (dvd_mul_of_dvd_right hd3_dvd _))
          (dvd_mul_of_dvd_right hd4_dvd _)
      have hnat : p ∣ 54308416 * (k 0).natAbs ^ 8 := by
        simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.ofNat_dvd_left.mp hrhs
      have hC : ¬ (p ∣ 54308416) := by
        rw [show 54308416 = 2 ^ 6 * 29 ^ 2 * 1009 by norm_num]
        intro h
        rcases hp.dvd_mul.mp h with h1 | h1009
        · rcases hp.dvd_mul.mp h1 with h2 | h29
          · exact hndvd_q 2 Nat.prime_two hp2 (hp.dvd_of_dvd_pow h2)
          · exact hndvd_q 29 (by norm_num) hp29 (hp.dvd_of_dvd_pow h29)
        · exact hndvd_q 1009 (by norm_num) hp1009 h1009
      exact Int.ofNat_dvd_left.mpr (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hnat).resolve_left hC))
    have : Fact p.Prime := ⟨hp⟩
    set x1 : ZMod p := (k 0 : ZMod p); set x2 : ZMod p := (k 1 : ZMod p)
    set x3 : ZMod p := (k 2 : ZMod p); set x4 : ZMod p := (k 3 : ZMod p)
    have hvp : (fun i : Fin 4 => (k i : ZMod p)) = ![x1, x2, x3, x4] := by
      ext i; fin_cases i <;> rfl
    have hx1 : x1 = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (k 0) p).mpr hk0
    have hd1_z : rkummerDelta1R45 ![x1, x2, x3, x4] = 0 := by
      rw [← hvp]
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd1_dvd
      dsimp only [rkummerDelta1_45, rkummerDelta1R45] at h ⊢; push_cast at h; exact h
    have hd4_z : rkummerDelta4R45 ![x1, x2, x3, x4] = 0 := by
      rw [← hvp]
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd4_dvd
      dsimp only [rkummerDelta4_45, rkummerDelta4R45] at h ⊢; push_cast at h; exact h
    have hk_z : rkummerQuarticR45 ![x1, x2, x3, x4] = 0 := by
      rw [← hvp]
      have h : ((rkummerQuartic45 k : ℤ) : ZMod p) = 0 := by rw [hk, Int.cast_zero]
      dsimp only [rkummerQuartic45, rkummerQuarticR45] at h ⊢; push_cast at h; exact h
    have hconic_eq : x2 * x4 = x3 ^ 2 := by
      have hsq : (x2 * x4 - x3 ^ 2) ^ 2 = 0 := by
        dsimp only [rkummerQuarticR45] at hk_z
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hx1] at hk_z
        linear_combination hk_z
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    by_cases hx2 : x2 = 0
    · have hx3 : x3 = 0 := sq_eq_zero_iff.mp (by rw [← hconic_eq, hx2, zero_mul])
      have hx4 : x4 = 0 := by
        dsimp only [rkummerDelta4R45] at hd4_z
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          hx1, hx2, hx3] at hd4_z
        have h4 : (x4 ^ 2) ^ 2 = 0 := by linear_combination hd4_z
        exact sq_eq_zero_iff.mp (sq_eq_zero_iff.mp h4)
      exact hnot_all_dvd p hp hx1 hx2 hx3 hx4
    · set u : ZMod p := x3 / x2
      have hx3_eq : x3 = x2 * u := (mul_div_cancel₀ _ hx2).symm
      have hx4_eq : x4 = x2 * u ^ 2 :=
        mul_left_cancel₀ hx2 (by rw [hconic_eq, hx3_eq]; ring)
      have h4ne : (4 : ZMod p) ≠ 0 := fun h0 =>
        hndvd_q 2 Nat.prime_two hp2 (hp.dvd_of_dvd_pow
          (show p ∣ 2 ^ 2 from by simpa using (ZMod.natCast_eq_zero_iff 4 p).mp h0))
      have hfu : u ^ 5 - 5 * u ^ 3 + 4 * u + 5 = 0 := by
        dsimp only [rkummerDelta1R45] at hd1_z
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          hx1, hx3_eq, hx4_eq] at hd1_z
        have hfac : x2 ^ 4 * 4 * (u ^ 5 - 5 * u ^ 3 + 4 * u + 5) = 0 := by linear_combination hd1_z
        exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (pow_ne_zero 4 hx2) h4ne)
      have hfdu : 5 * u ^ 4 - 15 * u ^ 2 + 4 = 0 := by
        dsimp only [rkummerDelta4R45] at hd4_z
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          hx1, hx3_eq, hx4_eq] at hd4_z
        have hfac : x2 ^ 4 * (5 * u ^ 4 - 15 * u ^ 2 + 4) ^ 2 = 0 := by
          linear_combination hd4_z + x2 ^ 4 * (24 * u ^ 3 - 40 * u) * hfu
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 4 hx2))
      have h29261 : (29261 : ZMod p) = 0 := by
        linear_combination (3650 * u ^ 3 + 2500 * u ^ 2 - 4400 * u + 5625) * hfu +
          (-730 * u ^ 4 - 500 * u ^ 3 + 2340 * u ^ 2 - 125 * u + 284) * hfdu
      have hdvd29261 : p ∣ 29 * 1009 := by
        rw [show 29 * 1009 = 29261 by norm_num]
        exact (ZMod.natCast_eq_zero_iff 29261 p).mp h29261
      rcases hp.dvd_mul.mp hdvd29261 with h29 | h1009
      · exact hndvd_q 29 (by norm_num) hp29 h29
      · exact hndvd_q 1009 (by norm_num) hp1009 h1009

end SingmastersConjecture

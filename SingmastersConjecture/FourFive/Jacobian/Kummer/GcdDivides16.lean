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
-- Ported proof from LEMMA proof graph.
theorem j45_kummer_gcd_divides_16_away_from_29_1009 (k : Fin 4 → ℤ)
    (hprim : IsPrimTuple45 k) (hk : rkummerQuartic45 k = 0) :
    ¬ (32 ∣ rkummerGcd45 (rkummerDelta45 k)) ∧
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 29 → p ≠ 1009 →
      ¬ (p ∣ rkummerGcd45 (rkummerDelta45 k)) :=
by
  have hdvd_elem : ∀ (m : ℕ), m ∣ rkummerGcd45 (rkummerDelta45 k) →
      (m : ℤ) ∣ rkummerDelta1_45 k ∧ (m : ℤ) ∣ rkummerDelta2_45 k ∧
      (m : ℤ) ∣ rkummerDelta3_45 k ∧ (m : ℤ) ∣ rkummerDelta4_45 k := by
    intro m hm
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Int.ofNat_dvd_left.mpr
    · exact dvd_trans hm (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
    · exact dvd_trans hm (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    · exact dvd_trans hm (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    · exact dvd_trans hm (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  refine ⟨?_, ?_⟩
  · intro hdvd32
    rcases hdvd_elem 32 hdvd32 with ⟨hd1, -, -, hd4⟩
    set k1 : ℤ := k 0
    set k2 : ℤ := k 1
    set k3 : ℤ := k 2
    set k4 : ℤ := k 3
    let R4 : ℤ :=
      1136 * k1 ^ 4 + 800 * k1 ^ 3 * k2 + 560 * k1 ^ 3 * k3 - 500 * k1 ^ 3 * k4 +
      280 * k1 ^ 2 * k2 ^ 2 + 660 * k1 ^ 2 * k2 * k3 - 96 * k1 ^ 2 * k2 * k4 +
      96 * k1 ^ 2 * k3 ^ 2 - 200 * k1 ^ 2 * k3 * k4 + 20 * k1 ^ 2 * k4 ^ 2 -
      100 * k1 * k2 ^ 2 * k4 + 100 * k1 * k2 * k3 ^ 2 - 40 * k1 * k2 * k3 * k4 +
      20 * k1 * k2 * k4 ^ 2 + 40 * k1 * k3 ^ 3 - 20 * k1 * k3 ^ 2 * k4 +
      8 * k2 ^ 4 + 100 * k2 ^ 3 * k3 + 20 * k2 ^ 2 * k3 ^ 2 - 40 * k2 ^ 2 * k3 * k4 -
      20 * k2 * k3 ^ 3 - 24 * k2 * k3 ^ 2 * k4 + 8 * k3 ^ 4 + 5 * k3 ^ 2 * k4 ^ 2
    have hR4_eq : rkummerDelta4_45 k = k3 ^ 4 + k4 ^ 4 + 2 * R4 := by
      dsimp only [rkummerDelta4_45, R4, k1, k2, k3, k4]; ring
    have hd4_2 : (2 : ℤ) ∣ k3 ^ 4 + k4 ^ 4 := by
      have h2 : (2 : ℤ) ∣ rkummerDelta4_45 k := dvd_trans (by norm_num) hd4
      rw [hR4_eq] at h2
      exact (Int.dvd_add_left ⟨R4, rfl⟩).mp h2
    have h34_z2 : (k3 : ZMod 2) = (k4 : ZMod 2) := by
      have hz : ((k3 ^ 4 + k4 ^ 4 : ℤ) : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hd4_2
      push_cast at hz
      have hdec : ∀ x y : ZMod 2, x ^ 4 + y ^ 4 = 0 → x = y := by decide
      exact hdec (k3 : ZMod 2) (k4 : ZMod 2) hz
    let R1 : ℤ :=
      62 * k1 ^ 4 + 16 * k1 ^ 3 * k2 + 50 * k1 ^ 3 * k3 - 10 * k1 ^ 3 * k4 +
      25 * k1 ^ 2 * k2 ^ 2 + 10 * k1 ^ 2 * k2 * k3 - 20 * k1 ^ 2 * k2 * k4 +
      10 * k1 ^ 2 * k3 ^ 2 - 4 * k1 ^ 2 * k3 * k4 - 10 * k1 * k2 ^ 2 * k3 -
      2 * k1 * k2 ^ 2 * k4 - 4 * k1 * k2 * k3 ^ 2 + 2 * k1 * k3 ^ 2 * k4 +
      2 * k2 ^ 4 + 2 * k2 ^ 3 * k3 - 2 * k2 * k3 ^ 3 + k3 ^ 3 * k4
    have hR1_eq : rkummerDelta1_45 k =
        4 * (k1 ^ 4 + k2 ^ 4 + (k1 * k4 - k2 * k3) * (k3 ^ 2 + k4 ^ 2) + 2 * R1) := by
      dsimp only [rkummerDelta1_45, R1, k1, k2, k3, k4]; ring
    have hd1_2 : (2 : ℤ) ∣ k1 ^ 4 + k2 ^ 4 + (k1 * k4 - k2 * k3) * (k3 ^ 2 + k4 ^ 2) := by
      rw [hR1_eq] at hd1
      have h8 : (8 : ℤ) ∣ k1 ^ 4 + k2 ^ 4 + (k1 * k4 - k2 * k3) * (k3 ^ 2 + k4 ^ 2) + 2 * R1 := by
        rcases hd1 with ⟨m, hm⟩
        refine ⟨m, by omega⟩
      have h2 : (2 : ℤ) ∣ k1 ^ 4 + k2 ^ 4 + (k1 * k4 - k2 * k3) * (k3 ^ 2 + k4 ^ 2) + 2 * R1 :=
        dvd_trans (by norm_num) h8
      exact (Int.dvd_add_left ⟨R1, rfl⟩).mp h2
    have h12_z2 : (k1 : ZMod 2) = (k2 : ZMod 2) := by
      have hz : ((k1 ^ 4 + k2 ^ 4 + (k1 * k4 - k2 * k3) * (k3 ^ 2 + k4 ^ 2) : ℤ) : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hd1_2
      push_cast at hz
      rw [h34_z2] at hz
      have hsum0 : (k4 : ZMod 2) ^ 2 + (k4 : ZMod 2) ^ 2 = 0 := by
        have hdec : ∀ w : ZMod 2, w ^ 2 + w ^ 2 = 0 := by decide
        exact hdec (k4 : ZMod 2)
      rw [hsum0, mul_zero, add_zero] at hz
      have hdec2 : ∀ x y : ZMod 2, x ^ 4 + y ^ 4 = 0 → x = y := by decide
      exact hdec2 (k1 : ZMod 2) (k2 : ZMod 2) hz
    let RK : ℤ :=
      8 * k1 ^ 4 + 50 * k1 ^ 3 * k2 + 20 * k1 ^ 3 * k3 - 10 * k1 ^ 3 * k4 +
      10 * k1 ^ 2 * k2 * k3 - 4 * k1 ^ 2 * k2 * k4 + 16 * k1 ^ 2 * k3 ^ 2 -
      10 * k1 * k2 ^ 3 - 8 * k1 * k2 ^ 2 * k3 + 5 * k1 * k2 * k3 * k4 +
      5 * k1 * k3 ^ 3 - 2 * k1 * k3 * k4 ^ 2 - k2 * k3 ^ 2 * k4
    have hRK_eq : rkummerQuartic45 k = k1 ^ 2 * k3 ^ 2 + k2 ^ 2 * k4 ^ 2 + k3 ^ 4 + 2 * RK := by
      dsimp only [rkummerQuartic45, RK, k1, k2, k3, k4]; ring
    have hk_2 : (2 : ℤ) ∣ k1 ^ 2 * k3 ^ 2 + k2 ^ 2 * k4 ^ 2 + k3 ^ 4 := by
      have h2 : (2 : ℤ) ∣ rkummerQuartic45 k := by rw [hk]; exact dvd_zero 2
      rw [hRK_eq] at h2
      exact (Int.dvd_add_left ⟨RK, rfl⟩).mp h2
    have hk4_z2 : (k4 : ZMod 2) = 0 := by
      have hz : ((k1 ^ 2 * k3 ^ 2 + k2 ^ 2 * k4 ^ 2 + k3 ^ 4 : ℤ) : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hk_2
      push_cast at hz
      rw [h12_z2, h34_z2] at hz
      have hdec : ∀ x y : ZMod 2, x ^ 2 * y ^ 2 + x ^ 2 * y ^ 2 + y ^ 4 = 0 → y = 0 := by decide
      exact hdec (k2 : ZMod 2) (k4 : ZMod 2) hz
    have hk3_z2 : (k3 : ZMod 2) = 0 := by rw [h34_z2, hk4_z2]
    have hk1_ne0 : (k1 : ZMod 2) ≠ 0 := by
      intro h0
      have hk2_z2 : (k2 : ZMod 2) = 0 := by rw [← h12_z2, h0]
      have hdvd2 : ∀ i : Fin 4, 2 ∣ (k i).natAbs := by
        intro i
        apply Int.ofNat_dvd_left.mp
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        fin_cases i
        · exact h0
        · exact hk2_z2
        · exact hk3_z2
        · exact hk4_z2
      have hg2 : 2 ∣ rkummerGcd45 k :=
        Nat.dvd_gcd (Nat.dvd_gcd (hdvd2 0) (hdvd2 1)) (Nat.dvd_gcd (hdvd2 2) (hdvd2 3))
      rw [hprim] at hg2
      exact absurd hg2 (by decide)
    have hk1_z2 : (k1 : ZMod 2) = 1 := by
      have hdec : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      exact hdec _ hk1_ne0
    have hk2_z2 : (k2 : ZMod 2) = 1 := by rw [← h12_z2, hk1_z2]
    have ha_dvd : (2 : ℤ) ∣ k1 - 1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
      push_cast; rw [hk1_z2]; decide
    have hb_dvd : (2 : ℤ) ∣ k2 - 1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
      push_cast; rw [hk2_z2]; decide
    have hc_dvd : (2 : ℤ) ∣ k3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hk3_z2
    have hd_dvd : (2 : ℤ) ∣ k4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hk4_z2
    rcases ha_dvd with ⟨a, ha⟩
    rcases hb_dvd with ⟨b, hb⟩
    rcases hc_dvd with ⟨c, hc⟩
    rcases hd_dvd with ⟨d, hd⟩
    have hk1_eq : k1 = 2 * a + 1 := by linarith
    have hk2_eq : k2 = 2 * b + 1 := by linarith
    have hk3_eq : k3 = 2 * c := by linarith
    have hk4_eq : k4 = 2 * d := by linarith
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
      dsimp only [rkummerDelta1_45]
      rw [show k 0 = k1 from rfl, show k 1 = k2 from rfl, show k 2 = k3 from rfl, show k 3 =
          k4 from rfl]
      rw [hk1_eq, hk2_eq, hk3_eq, hk4_eq]
      dsimp only [Q2]
      ring
    rw [hmod32] at hd1
    rcases hd1 with ⟨m, hm⟩
    omega
  · intro p hp hp2 hp29 hp1009 hdvd
    rcases hdvd_elem p hdvd with ⟨hd1_dvd, hd2_dvd, hd3_dvd, hd4_dvd⟩
    have hnull : ∀ k1 k2 k3 k4 : ℤ,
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
        54308416 * k1 ^ 8 =
          B1 * rkummerQuartic45 v + A11 * rkummerDelta1_45 v +
          A12 * rkummerDelta2_45 v + A13 * rkummerDelta3_45 v + A14 * rkummerDelta4_45 v := by
      intro k1 k2 k3 k4
      dsimp only [rkummerQuartic45, rkummerDelta1_45, rkummerDelta2_45, rkummerDelta3_45,
        rkummerDelta4_45]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hk0 : (p : ℤ) ∣ k 0 := by
      have hk_vec : ![k 0, k 1, k 2, k 3] = k := by
        ext i
        fin_cases i <;> rfl
      have hid := hnull (k 0) (k 1) (k 2) (k 3)
      dsimp only at hid
      rw [hk_vec] at hid
      have h_rhs_dvd : (p : ℤ) ∣ (54308416 : ℤ) * (k 0) ^ 8 := by
        rw [hid, hk, mul_zero, zero_add]
        exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right hd1_dvd _)
          (dvd_mul_of_dvd_right hd2_dvd _)) (dvd_mul_of_dvd_right hd3_dvd _))
          (dvd_mul_of_dvd_right hd4_dvd _)
      have hnat_dvd : p ∣ 54308416 * (k 0).natAbs ^ 8 := by
        have h1 := Int.ofNat_dvd_left.mp h_rhs_dvd
        simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
      have hp_ndvd_C : ¬ (p ∣ 54308416) := by
        rw [show 54308416 = 2 ^ 6 * 29 ^ 2 * 1009 by norm_num]
        intro h
        rcases hp.dvd_mul.mp h with h1 | h1009
        · rcases hp.dvd_mul.mp h1 with h2 | h29
          · exact hp2 ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h2) |>.resolve_left
              hp.ne_one)
          · exact hp29 ((Nat.dvd_prime (by norm_num)).mp (hp.dvd_of_dvd_pow h29) |>.resolve_left
              hp.ne_one)
        · exact hp1009 ((Nat.dvd_prime (by norm_num)).mp h1009 |>.resolve_left hp.ne_one)
      exact Int.ofNat_dvd_left.mpr (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hnat_dvd).resolve_left
          hp_ndvd_C))
    have : Fact p.Prime := ⟨hp⟩
    set x1 : ZMod p := (k 0 : ZMod p)
    set x2 : ZMod p := (k 1 : ZMod p)
    set x3 : ZMod p := (k 2 : ZMod p)
    set x4 : ZMod p := (k 3 : ZMod p)
    have hx1 : x1 = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (k 0) p).mpr hk0
    have hd1_z : (rkummerDelta1_45 k : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd1_dvd
    have hd4_z : (rkummerDelta4_45 k : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd4_dvd
    have hk_z : (rkummerQuartic45 k : ZMod p) = 0 := by rw [hk, Int.cast_zero]
    have hconic : (x2 * x4 - x3 ^ 2) ^ 2 = 0 := by
      have hq : x2 ^ 2 * x4 ^ 2 - 2 * x2 * x3 ^ 2 * x4 + x3 ^ 4 = 0 := by
        have hcast : ((rkummerQuartic45 k : ℤ) : ZMod p) =
            16 * x1 ^ 4 + 100 * x1 ^ 3 * x2 + 40 * x1 ^ 3 * x3 - 20 * x1 ^ 3 * x4 +
            20 * x1 ^ 2 * x2 * x3 - 8 * x1 ^ 2 * x2 * x4 + 33 * x1 ^ 2 * x3 ^ 2 -
            20 * x1 * x2 ^ 3 - 16 * x1 * x2 ^ 2 * x3 + 10 * x1 * x2 * x3 * x4 +
            10 * x1 * x3 ^ 3 - 4 * x1 * x3 * x4 ^ 2 + x2 ^ 2 * x4 ^ 2 -
            2 * x2 * x3 ^ 2 * x4 + x3 ^ 4 := by
          dsimp only [rkummerQuartic45, x1, x2, x3, x4]; push_cast; rfl
        rw [hk_z, hx1] at hcast
        linear_combination -hcast
      linear_combination hq
    have hconic_eq : x2 * x4 = x3 ^ 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hconic)
    by_cases hx2 : x2 = 0
    · have hx3 : x3 = 0 := by
        have h3sq : x3 ^ 2 = 0 := by rw [← hconic_eq, hx2, zero_mul]
        exact sq_eq_zero_iff.mp h3sq
      have hx4 : x4 = 0 := by
        have hcast : ((rkummerDelta4_45 k : ℤ) : ZMod p) = x4 ^ 4 := by
          have hce : ((rkummerDelta4_45 k : ℤ) : ZMod p) =
              2272 * x1 ^ 4 + 1600 * x1 ^ 3 * x2 + 1120 * x1 ^ 3 * x3 - 1000 * x1 ^ 3 * x4 +
              560 * x1 ^ 2 * x2 ^ 2 + 1320 * x1 ^ 2 * x2 * x3 - 192 * x1 ^ 2 * x2 * x4 +
              192 * x1 ^ 2 * x3 ^ 2 - 400 * x1 ^ 2 * x3 * x4 + 40 * x1 ^ 2 * x4 ^ 2 -
              200 * x1 * x2 ^ 2 * x4 + 200 * x1 * x2 * x3 ^ 2 - 80 * x1 * x2 * x3 * x4 +
              40 * x1 * x2 * x4 ^ 2 + 80 * x1 * x3 ^ 3 - 40 * x1 * x3 ^ 2 * x4 +
              16 * x2 ^ 4 + 200 * x2 ^ 3 * x3 + 40 * x2 ^ 2 * x3 ^ 2 -
              80 * x2 ^ 2 * x3 * x4 - 40 * x2 * x3 ^ 3 - 48 * x2 * x3 ^ 2 * x4 +
              17 * x3 ^ 4 + 10 * x3 ^ 2 * x4 ^ 2 + x4 ^ 4 := by
            dsimp only [rkummerDelta4_45, x1, x2, x3, x4]; push_cast; rfl
          rw [hce, hx1, hx2, hx3]
          ring
        rw [hd4_z] at hcast
        have h4sq : (x4 ^ 2) ^ 2 = 0 := by linear_combination -hcast
        exact sq_eq_zero_iff.mp (sq_eq_zero_iff.mp h4sq)
      have hdvd_p : ∀ i : Fin 4, p ∣ (k i).natAbs := by
        intro i
        apply Int.ofNat_dvd_left.mp
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        fin_cases i
        · exact hx1
        · exact hx2
        · exact hx3
        · exact hx4
      have hg_p : p ∣ rkummerGcd45 k :=
        Nat.dvd_gcd (Nat.dvd_gcd (hdvd_p 0) (hdvd_p 1)) (Nat.dvd_gcd (hdvd_p 2) (hdvd_p 3))
      rw [hprim] at hg_p
      exact hp.not_dvd_one hg_p
    · set u : ZMod p := x3 / x2
      have hx3_eq : x3 = x2 * u := by
        dsimp only [u]
        rw [mul_div_cancel₀ _ hx2]
      have hx4_eq : x4 = x2 * u ^ 2 := by
        apply mul_left_cancel₀ hx2
        rw [hconic_eq, hx3_eq]
        ring
      have h4ne : (4 : ZMod p) ≠ 0 := by
        intro h0
        have hdvd4 : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp h0
        have hdvd2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from by simpa using hdvd4)
        exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd2 |>.resolve_left hp.ne_one)
      have hfu : u ^ 5 - 5 * u ^ 3 + 4 * u + 5 = 0 := by
        have hcast : ((rkummerDelta1_45 k : ℤ) : ZMod p) =
            x2 ^ 4 * 4 * (u ^ 5 - 5 * u ^ 3 + 4 * u + 5) := by
          have hce : ((rkummerDelta1_45 k : ℤ) : ZMod p) =
              500 * x1 ^ 4 + 128 * x1 ^ 3 * x2 + 400 * x1 ^ 3 * x3 - 80 * x1 ^ 3 * x4 +
              200 * x1 ^ 2 * x2 ^ 2 + 80 * x1 ^ 2 * x2 * x3 - 160 * x1 ^ 2 * x2 * x4 +
              80 * x1 ^ 2 * x3 ^ 2 - 32 * x1 ^ 2 * x3 * x4 - 80 * x1 * x2 ^ 2 * x3 -
              16 * x1 * x2 ^ 2 * x4 - 32 * x1 * x2 * x3 ^ 2 + 20 * x1 * x3 ^ 2 * x4 +
              4 * x1 * x4 ^ 3 + 20 * x2 ^ 4 + 16 * x2 ^ 3 * x3 - 20 * x2 * x3 ^ 3 -
              4 * x2 * x3 * x4 ^ 2 + 8 * x3 ^ 3 * x4 := by
            dsimp only [rkummerDelta1_45, x1, x2, x3, x4]; push_cast; rfl
          rw [hce, hx1, hx3_eq, hx4_eq]
          ring
        rw [hd1_z] at hcast
        have hx24 : x2 ^ 4 * 4 ≠ 0 := mul_ne_zero (pow_ne_zero 4 hx2) h4ne
        exact (mul_eq_zero.mp hcast.symm).resolve_left hx24
      have hfdu : 5 * u ^ 4 - 15 * u ^ 2 + 4 = 0 := by
        have hcast : ((rkummerDelta4_45 k : ℤ) : ZMod p) =
            x2 ^ 4 * ((5 * u ^ 4 - 15 * u ^ 2 + 4) ^ 2 -
              (24 * u ^ 3 - 40 * u) * (u ^ 5 - 5 * u ^ 3 + 4 * u + 5)) := by
          have hce : ((rkummerDelta4_45 k : ℤ) : ZMod p) =
              2272 * x1 ^ 4 + 1600 * x1 ^ 3 * x2 + 1120 * x1 ^ 3 * x3 - 1000 * x1 ^ 3 * x4 +
              560 * x1 ^ 2 * x2 ^ 2 + 1320 * x1 ^ 2 * x2 * x3 - 192 * x1 ^ 2 * x2 * x4 +
              192 * x1 ^ 2 * x3 ^ 2 - 400 * x1 ^ 2 * x3 * x4 + 40 * x1 ^ 2 * x4 ^ 2 -
              200 * x1 * x2 ^ 2 * x4 + 200 * x1 * x2 * x3 ^ 2 - 80 * x1 * x2 * x3 * x4 +
              40 * x1 * x2 * x4 ^ 2 + 80 * x1 * x3 ^ 3 - 40 * x1 * x3 ^ 2 * x4 +
              16 * x2 ^ 4 + 200 * x2 ^ 3 * x3 + 40 * x2 ^ 2 * x3 ^ 2 -
              80 * x2 ^ 2 * x3 * x4 - 40 * x2 * x3 ^ 3 - 48 * x2 * x3 ^ 2 * x4 +
              17 * x3 ^ 4 + 10 * x3 ^ 2 * x4 ^ 2 + x4 ^ 4 := by
            dsimp only [rkummerDelta4_45, x1, x2, x3, x4]; push_cast; rfl
          rw [hce, hx1, hx3_eq, hx4_eq]
          ring
        rw [hd4_z, hfu, mul_zero, sub_zero] at hcast
        have hsq : (5 * u ^ 4 - 15 * u ^ 2 + 4) ^ 2 = 0 :=
          (mul_eq_zero.mp hcast.symm).resolve_left (pow_ne_zero 4 hx2)
        exact sq_eq_zero_iff.mp hsq
      have h29261 : (29261 : ZMod p) = 0 := by
        have hid : (29261 : ZMod p) =
            (3650 * u ^ 3 + 2500 * u ^ 2 - 4400 * u + 5625) * (u ^ 5 - 5 * u ^ 3 + 4 * u + 5) +
            (-730 * u ^ 4 - 500 * u ^ 3 + 2340 * u ^ 2 - 125 * u + 284) * (5 * u ^ 4 - 15 * u ^ 2 +
              4) := by
          ring
        rw [hid, hfu, hfdu, mul_zero, mul_zero, add_zero]
      have hdvd29261 : p ∣ 29 * 1009 := by
        rw [show 29 * 1009 = 29261 by norm_num]
        exact (ZMod.natCast_eq_zero_iff 29261 p).mp h29261
      rcases hp.dvd_mul.mp hdvd29261 with h29 | h1009
      · exact hp29 ((Nat.dvd_prime (by norm_num)).mp h29 |>.resolve_left hp.ne_one)
      · exact hp1009 ((Nat.dvd_prime (by norm_num)).mp h1009 |>.resolve_left hp.ne_one)

end SingmastersConjecture

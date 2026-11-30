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
public import SingmastersConjecture.FourFive.KummerFastDefs
public import SingmastersConjecture.FourFive.Jacobian.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Defs
public import SingmastersConjecture.FourFive.Jacobian.FiniteCerts.Defs

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 1000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_kummer_box8_double2_lower_bound :
    ∀ t ∈ box8Sols45, 162789 ≤
  rkummerInfNorm45 (rkummerPrimDouble45^[2] t) :=
by
  have h_cert :
      ∀ (t t₁ : Fin 4 → ℤ) (g₁ : ℕ) (w₀ w₁ w₂ w₃ d₀ d₃ : ℤ) (G : ℕ) (u v : ℤ),
        (0 < g₁ ∧
         rkummerDelta1_45 t = (g₁ : ℤ) * t₁ 0 ∧
         rkummerDelta2_45 t = (g₁ : ℤ) * t₁ 1 ∧
         rkummerDelta3_45 t = (g₁ : ℤ) * t₁ 2 ∧
         rkummerDelta4_45 t = (g₁ : ℤ) * t₁ 3 ∧
         w₀ * t₁ 0 + w₁ * t₁ 1 + w₂ * t₁ 2 + w₃ * t₁ 3 = 1 ∧
         rkummerDelta1_45 t₁ = d₀ ∧
         rkummerDelta4_45 t₁ = d₃ ∧
         0 < G ∧
         u * d₀ + v * d₃ = (G : ℤ) ∧
         162789 * G ≤ d₃.natAbs) →
        162789 ≤ rkummerInfNorm45 (rkummerPrimDouble45^[2] t) := by
    rintro t t₁ g₁ w₀ w₁ w₂ w₃ d₀ d₃ G u v
      ⟨hg₁, hs0, hs1, hs2, hs3, hbez1, hd0, hd3, hG, hbez2, hbound⟩
    have hstep1 : rkummerPrimDouble45 t = t₁ := by
      have hgcd_t1 : rkummerGcd45 t₁ = 1 := by
        set c := rkummerGcd45 t₁
        have hc0 : (c : ℤ) ∣ t₁ 0 :=
          Int.ofNat_dvd_left.mpr (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        have hc1 : (c : ℤ) ∣ t₁ 1 :=
          Int.ofNat_dvd_left.mpr (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
        have hc2 : (c : ℤ) ∣ t₁ 2 :=
          Int.ofNat_dvd_left.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
        have hc3 : (c : ℤ) ∣ t₁ 3 :=
          Int.ofNat_dvd_left.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
        have hcdvd1 : (c : ℤ) ∣ ((1 : ℕ) : ℤ) := by
          simpa [hbez1] using dvd_add
            (dvd_add (dvd_add (dvd_mul_of_dvd_right hc0 w₀) (dvd_mul_of_dvd_right hc1 w₁))
              (dvd_mul_of_dvd_right hc2 w₂))
            (dvd_mul_of_dvd_right hc3 w₃)
        exact Nat.dvd_one.mp (Int.ofNat_dvd.mp hcdvd1)
      have hgcd_d : rkummerGcd45 (rkummerDelta45 t) = g₁ := by
        change Nat.gcd (Nat.gcd (rkummerDelta1_45 t).natAbs (rkummerDelta2_45 t).natAbs)
          (Nat.gcd (rkummerDelta3_45 t).natAbs (rkummerDelta4_45 t).natAbs) = g₁
        rw [hs0, hs1, hs2, hs3, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul,
          Int.natAbs_natCast, Nat.gcd_mul_left, Nat.gcd_mul_left, Nat.gcd_mul_left]
        change g₁ * rkummerGcd45 t₁ = g₁
        rw [hgcd_t1, mul_one]
      have hgne : g₁ ≠ 0 := Nat.ne_of_gt hg₁
      have hgzne : (g₁ : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hgne
      simp only [rkummerPrimDouble45, hgcd_d, hgne, ↓reduceIte]
      funext i
      fin_cases i
      · change rkummerDelta1_45 t / (g₁ : ℤ) = t₁ 0
        rw [hs0, Int.mul_ediv_cancel_left _ hgzne]
      · change rkummerDelta2_45 t / (g₁ : ℤ) = t₁ 1
        rw [hs1, Int.mul_ediv_cancel_left _ hgzne]
      · change rkummerDelta3_45 t / (g₁ : ℤ) = t₁ 2
        rw [hs2, Int.mul_ediv_cancel_left _ hgzne]
      · change rkummerDelta4_45 t / (g₁ : ℤ) = t₁ 3
        rw [hs3, Int.mul_ediv_cancel_left _ hgzne]
    rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one, hstep1]
    set d := rkummerDelta45 t₁
    set g := rkummerGcd45 d
    have hd0_eq : d 0 = d₀ := hd0
    have hd3_eq : d 3 = d₃ := hd3
    have hg_d0 : g ∣ d₀.natAbs := by
      rw [← hd0_eq]
      exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hg_d3 : g ∣ d₃.natAbs := by
      rw [← hd3_eq]
      exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    have hgG : g ∣ G := by
      have hzdvd : (g : ℤ) ∣ (G : ℤ) := by
        rw [← hbez2]
        exact dvd_add (dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mpr hg_d0) u)
          (dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mpr hg_d3) v)
      exact Int.ofNat_dvd.mp hzdvd
    have hgne : g ≠ 0 := by
      intro hg0
      rw [hg0, zero_dvd_iff] at hgG
      omega
    have hgpos : 0 < g := Nat.pos_of_ne_zero hgne
    have hg_le_G : g ≤ G := Nat.le_of_dvd hG hgG
    have hmul_abs : g * (d₃ / (g : ℤ)).natAbs = d₃.natAbs := by
      have h1 : (g : ℤ) * (d₃ / (g : ℤ)) = d₃ :=
        Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr hg_d3)
      have h2 := congrArg Int.natAbs h1
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h2
      exact h2
    have hmul_le : g * 162789 ≤ g * (d₃ / (g : ℤ)).natAbs := by
      calc g * 162789 = 162789 * g := mul_comm g 162789
        _ ≤ 162789 * G := Nat.mul_le_mul_left 162789 hg_le_G
        _ ≤ d₃.natAbs := hbound
        _ = g * (d₃ / (g : ℤ)).natAbs := hmul_abs.symm
    have hB_le : 162789 ≤ (d₃ / (g : ℤ)).natAbs := Nat.le_of_mul_le_mul_left hmul_le hgpos
    have hcoord : rkummerPrimDouble45 t₁ 3 = d₃ / (g : ℤ) := by
      change (if g = 0 then (0 : Fin 4 → ℤ) else fun i => d i / (g : ℤ)) 3 = d₃ / (g : ℤ)
      simp only [hgne, ↓reduceIte, hd3_eq]
    rw [← hcoord] at hB_le
    exact le_trans hB_le (le_trans (le_max_right _ _) (le_max_right _ _))
  intro t ht
  simp only [box8Sols45, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h_cert _ ![5, 0, 0, 4] 4 1 0 0 (-1) 273780 936256 4 57797 (-16901) (by decide)
  · exact h_cert _ ![5, 10, 5, 29] 4 0 3 0 (-1) 10580 651156 4 34835 (-566) (by decide)
  · exact h_cert _ ![5, -10, 5, -11] 4 0 1 0 (-1) 598580 1674516 4 (-129031) 46124 (by decide)
  · exact h_cert _ ![5, 20, 20, 4] 4 1 0 0 (-1) 3152180 69224256 4 2452709 (-111686) (by decide)
  · exact h_cert _ ![5, -20, 20,
      284] 4 57 0 0 (-1) 627872180 6333246336 4 91185701 (-9040066) (by decide)
  · exact h_cert _ ![6560, 6560, 1640,
      27961] 1 0 0 (-1381) 81 234944713750451840 698454029852169441 1 (-85456730744304397)
      28745781804737441 (by decide)
  · exact h_cert _ ![3680, -3680, 920,
      -15559] 1 0 0 (-2689) (-159) 23528170696411520 1130669243692379361 1 (-84425442772984723)
      1756814594333601 (by decide)
  · exact h_cert _ ![5, 5, -30, 6] 16 (-1) 0 0 1 1971920 10467296 16 (-276747) 52136 (by decide)
  · exact h_cert _ ![5, 5, -30, 26] 16 (-5) 0 0 1 23120 14962976 16 (-10355) 16 (by decide)
  · exact h_cert _ ![5, 45, 70,
      126] 16 (-25) 0 0 1 10195920 (-179478624) 48 897629 50993 (by decide)
  · exact h_cert _ ![5, 45, 70,
      346] 16 (-69) 0 0 1 111959120 14036354656 16 (-323384181) 2579431 (by decide)
  · exact h_cert _ ![45, 25, -250,
      46] 16 (-1) 0 0 1 5589830480 35376343456 16 (-218475519) 34521406 (by decide)
  · exact h_cert _ ![45, 100, 0,
      24] 4 5 (-2) 0 (-1) 8143840820 31707167776 4 (-2806430963) 720818939 (by decide)
  · exact h_cert _ ![125, -50, -455,
      -11] 4 0 (-2) 0 9 9232104500 (-116098609484) 4 (-12778449404) (-1016136031) (by decide)
  · exact h_cert _ ![245, 240, -380,
      1024] 4 (-163) 0 0 39 28911928820 1417350119776 4 73888327149 (-1507216901) (by decide)
  · exact h_cert _ ![180, 400, 0,
      1281] 1 0 253 0 (-79) 41539789520 938690939521 1 392345941248 (-17362442879) (by decide)
  · exact h_cert _ ![405, -110, -1295,
      -131] 4 0 25 0 (-21) 450102005780 (-7584477160204) 28 93816400402 5567549233 (by decide)
  · exact h_cert _ ![245, -40, 420,
      1064] 4 5 4 0 (-1) 6182252968820 (-4924535298784) 4 (-486212101379) (-610389818501) (by
      decide)
  · exact h_cert _ ![0, 400, -620,
      961] 1 0 382 0 (-159) 867611168000 6195745601441 1 (-2286743941363) 320220472161 (by decide)
  · exact h_cert _ ![405, -515, 330,
      -2034] 16 0 391 0 (-99) 1827052890320 218034241690336 16 6272710802747 (-52563186009) (by
      decide)
  · exact h_cert _ ![405, 565, 30,
      5526] 16 0 (-401) 0 41 179299163514320 945146771106976 16 (-24681557045249) 4682217267971 (by
      decide)
  · exact h_cert _ ![2000, -800, -2220,
      -2959] 1 830 0 0 561 2069920657800000 32472890588657761 1 12993855608939577 (-828267815456159)
      (by decide)
  · exact h_cert _ ![63845, -162350, 55125,
      126229] 4 0 0 34648 (-15131) 40623118604925757540820 (-117254838824964871977644) 4
      481992638665580700206 166987088323421908239 (by decide)
  · exact h_cert _ ![1805, 8725, -750,
      17866] 16 (-2039) 0 0 206 96408092959799120 (-27149664504484064) 16 (-361677117642101)
      (-1284310573094299) (by decide)
  · exact h_cert _ ![68445, 39100, -115000,
      234064] 4 57797 0 0 (-16901) 153309366894217696820 3704475087964785157216 4
      (-249099866746534769179) 10308975484385351124 (by decide)
  · exact h_cert _ ![188180, 343640, -5820,
      1326281] 1 0 25 1704 1 38912871751901532176720 1420655769706907897091521 1
      97389320196329470650705 (-2667569588364453704719) (by decide)

end SingmastersConjecture

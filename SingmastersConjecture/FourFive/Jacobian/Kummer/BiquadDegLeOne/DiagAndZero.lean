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
theorem j45_biquad_diag_and_zero (h_mum : J45MumfordRep ℚ)
    (h_quartic : ∀ D : J45 ℚ, rkummerQuartic45 (rkummerMap45 h_mum D) = 0)
    (h_zero : ∀ D : J45 ℚ,
      (rkummerMap45 h_mum D = ![0, 0, 0, 1] ∨ rkummerMap45 h_mum D = -![0, 0, 0, 1]) ↔ D = 0)
    (h_neg : ∀ D : J45 ℚ, rkummerMap45 h_mum (-D) = rkummerMap45 h_mum D)
    (h_dup : ∀ D : J45 ℚ,
      rkummerMap45 h_mum ((2 : ℕ) • D) = rkummerPrimDouble45 (rkummerMap45 h_mum D) ∨
      rkummerMap45 h_mum ((2 : ℕ) • D) = -rkummerPrimDouble45 (rkummerMap45 h_mum D))
    (D₁ D₂ : J45 ℚ)
    (hcase : D₁ = 0 ∨ D₂ = 0 ∨ D₁ = D₂ ∨ D₁ = -D₂) :
    ∃ lam : ℚ, ∀ i j : Fin 4,
      ((rkummerMap45 h_mum (D₁ + D₂) i : ℚ) * (rkummerMap45 h_mum (D₁ - D₂) j : ℚ) +
       (rkummerMap45 h_mum (D₁ + D₂) j : ℚ) * (rkummerMap45 h_mum (D₁ - D₂) i : ℚ)) =
        2 * lam * rkummerBiquad45 i j
          (fun t => (rkummerMap45 h_mum D₁ t : ℚ))
          (fun t => (rkummerMap45 h_mum D₂ t : ℚ)) :=
by
  have hSym_symm : ∀ (X Y : Fin 4 → ℚ) (a b c d : Fin 4),
      rkummerSymPair45 Y X a b c d = rkummerSymPair45 X Y a b c d := by
    intro X Y a b c d
    simp only [rkummerSymPair45]
    ring
  have hDiag_symm : ∀ (X Y : Fin 4 → ℚ) (a b : Fin 4),
      rkummerDiagPair45 Y X a b = rkummerDiagPair45 X Y a b := by
    intro X Y a b
    simp only [rkummerDiagPair45]
    ring
  have hbiquad_symm : ∀ (i j : Fin 4) (X Y : Fin 4 → ℚ),
      rkummerBiquad45 i j Y X = rkummerBiquad45 i j X Y := by
    intro i j X Y
    fin_cases i <;> fin_cases j <;>
      simp only [rkummerBiquad45, rkummerB11_45, rkummerB12_45, rkummerB13_45, rkummerB14_45,
        rkummerB22_45, rkummerB23_45, rkummerB24_45, rkummerB33_45, rkummerB34_45, rkummerB44_45,
        hSym_symm, hDiag_symm]
  have hSym_neg_right : ∀ (X Y : Fin 4 → ℚ) (a b c d : Fin 4),
      rkummerSymPair45 X (-Y) a b c d = rkummerSymPair45 X Y a b c d := by
    intro X Y a b c d
    simp only [rkummerSymPair45, Pi.neg_apply]
    ring
  have hDiag_neg_right : ∀ (X Y : Fin 4 → ℚ) (a b : Fin 4),
      rkummerDiagPair45 X (-Y) a b = rkummerDiagPair45 X Y a b := by
    intro X Y a b
    simp only [rkummerDiagPair45, Pi.neg_apply]
    ring
  have hbiquad_neg_right : ∀ (i j : Fin 4) (X Y : Fin 4 → ℚ),
      rkummerBiquad45 i j X (-Y) = rkummerBiquad45 i j X Y := by
    intro i j X Y
    fin_cases i <;> fin_cases j <;>
      simp only [rkummerBiquad45, rkummerB11_45, rkummerB12_45, rkummerB13_45, rkummerB14_45,
        rkummerB22_45, rkummerB23_45, rkummerB24_45, rkummerB33_45, rkummerB34_45, rkummerB44_45,
        hSym_neg_right, hDiag_neg_right]
  let e3Q : Fin 4 → ℚ := ![0, 0, 0, 1]
  have he3Q_0 : e3Q 0 = 0 := by simp [e3Q]
  have he3Q_1 : e3Q 1 = 0 := by simp [e3Q]
  have he3Q_2 : e3Q 2 = 0 := by simp [e3Q]
  have he3Q_3 : e3Q 3 = 1 := by simp [e3Q]
  have hbiquad_zero_point : ∀ (i j : Fin 4) (X : Fin 4 → ℚ),
      rkummerBiquad45 i j X e3Q = X i * X j := by
    intro i j X
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
      dsimp only [rkummerBiquad45, rkummerB11_45, rkummerB12_45, rkummerB13_45, rkummerB14_45,
        rkummerB22_45, rkummerB23_45, rkummerB24_45, rkummerB33_45, rkummerB34_45, rkummerB44_45,
        rkummerSymPair45, rkummerDiagPair45] <;>
      simp only [he3Q_0, he3Q_1, he3Q_2, he3Q_3] <;>
      ring
  have hb11_diag : ∀ k : Fin 4 → ℚ, rkummerB11_45 k k = 0 := fun k => by
    dsimp only [rkummerB11_45, rkummerSymPair45, rkummerDiagPair45]; ring
  have hb12_diag : ∀ k : Fin 4 → ℚ, rkummerB12_45 k k = 0 := fun k => by
    dsimp only [rkummerB12_45, rkummerSymPair45, rkummerDiagPair45]; ring
  have hb13_diag : ∀ k : Fin 4 → ℚ, rkummerB13_45 k k = -rkummerQuarticR45 k := fun k => by
    dsimp only [rkummerB13_45, rkummerQuarticR45, rkummerSymPair45, rkummerDiagPair45]; ring
  have hb22_diag : ∀ k : Fin 4 → ℚ, rkummerB22_45 k k = 2 * rkummerQuarticR45 k := fun k => by
    dsimp only [rkummerB22_45, rkummerQuarticR45, rkummerSymPair45, rkummerDiagPair45]; ring
  have hb23_diag : ∀ k : Fin 4 → ℚ, rkummerB23_45 k k = 0 := fun k => by
    dsimp only [rkummerB23_45, rkummerSymPair45, rkummerDiagPair45]; ring
  have hb33_diag : ∀ k : Fin 4 → ℚ, rkummerB33_45 k k = 0 := fun k => by
    dsimp only [rkummerB33_45, rkummerSymPair45, rkummerDiagPair45]; ring
  have hb14_diag : ∀ k : Fin 4 → ℚ, 2 * rkummerB14_45 k k = rkummerDelta1R45 k := fun k => by
    dsimp only [rkummerB14_45, rkummerDelta1R45, rkummerSymPair45, rkummerDiagPair45]; ring
  have hb24_diag : ∀ k : Fin 4 → ℚ,
      2 * rkummerB24_45 k k = rkummerDelta2R45 k - 10 * rkummerQuarticR45 k := fun k => by
    dsimp only [rkummerB24_45, rkummerDelta2R45, rkummerQuarticR45,
      rkummerSymPair45, rkummerDiagPair45]; ring
  have hb34_diag : ∀ k : Fin 4 → ℚ, 2 * rkummerB34_45 k k = rkummerDelta3R45 k := fun k => by
    dsimp only [rkummerB34_45, rkummerDelta3R45, rkummerSymPair45, rkummerDiagPair45]; ring
  have hb44_diag : ∀ k : Fin 4 → ℚ, rkummerB44_45 k k = rkummerDelta4R45 k := fun k => by
    dsimp only [rkummerB44_45, rkummerDelta4R45, rkummerSymPair45, rkummerDiagPair45]; ring
  have hquartic_cast : ∀ k : Fin 4 → ℤ,
      rkummerQuarticR45 (fun t => (k t : ℚ)) = ((rkummerQuartic45 k : ℤ) : ℚ) := by
    intro k
    dsimp only [rkummerQuarticR45, rkummerQuartic45]
    push_cast
    rfl
  have hdelta1_cast : ∀ k : Fin 4 → ℤ,
      rkummerDelta1R45 (fun t => (k t : ℚ)) = ((rkummerDelta1_45 k : ℤ) : ℚ) := by
    intro k; dsimp only [rkummerDelta1R45, rkummerDelta1_45]; push_cast; rfl
  have hdelta2_cast : ∀ k : Fin 4 → ℤ,
      rkummerDelta2R45 (fun t => (k t : ℚ)) = ((rkummerDelta2_45 k : ℤ) : ℚ) := by
    intro k; dsimp only [rkummerDelta2R45, rkummerDelta2_45]; push_cast; rfl
  have hdelta3_cast : ∀ k : Fin 4 → ℤ,
      rkummerDelta3R45 (fun t => (k t : ℚ)) = ((rkummerDelta3_45 k : ℤ) : ℚ) := by
    intro k; dsimp only [rkummerDelta3R45, rkummerDelta3_45]; push_cast; rfl
  have hdelta4_cast : ∀ k : Fin 4 → ℤ,
      rkummerDelta4R45 (fun t => (k t : ℚ)) = ((rkummerDelta4_45 k : ℤ) : ℚ) := by
    intro k; dsimp only [rkummerDelta4R45, rkummerDelta4_45]; push_cast; rfl
  have hdiag_vec_id : ∀ (k : Fin 4 → ℤ), rkummerQuartic45 k = 0 →
      ∀ i j : Fin 4,
        ((rkummerDelta45 k i : ℚ) * e3Q j + (rkummerDelta45 k j : ℚ) * e3Q i) =
          2 * rkummerBiquad45 i j (fun t => (k t : ℚ)) (fun t => (k t : ℚ)) := by
    intro k hkQ i j
    set kQ : Fin 4 → ℚ := fun t => (k t : ℚ)
    have hKQ : rkummerQuarticR45 kQ = 0 := by
      rw [hquartic_cast, hkQ, Int.cast_zero]
    have hd0 : (rkummerDelta45 k 0 : ℚ) = rkummerDelta1R45 kQ := by
      change ((rkummerDelta1_45 k : ℤ) : ℚ) = rkummerDelta1R45 kQ
      exact (hdelta1_cast k).symm
    have hd1 : (rkummerDelta45 k 1 : ℚ) = rkummerDelta2R45 kQ := by
      change ((rkummerDelta2_45 k : ℤ) : ℚ) = rkummerDelta2R45 kQ
      exact (hdelta2_cast k).symm
    have hd2 : (rkummerDelta45 k 2 : ℚ) = rkummerDelta3R45 kQ := by
      change ((rkummerDelta3_45 k : ℤ) : ℚ) = rkummerDelta3R45 kQ
      exact (hdelta3_cast k).symm
    have hd3 : (rkummerDelta45 k 3 : ℚ) = rkummerDelta4R45 kQ := by
      change ((rkummerDelta4_45 k : ℤ) : ℚ) = rkummerDelta4R45 kQ
      exact (hdelta4_cast k).symm
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
      dsimp only [rkummerBiquad45] <;>
      simp only [he3Q_0, he3Q_1, he3Q_2, he3Q_3, hd0, hd1, hd2, hd3]
    · rw [hb11_diag]; ring
    · rw [hb12_diag]; ring
    · rw [hb13_diag, hKQ]; ring
    · rw [← hb14_diag]; ring
    · rw [hb12_diag]; ring
    · rw [hb22_diag, hKQ]; ring
    · rw [hb23_diag]; ring
    · have := hb24_diag kQ; rw [hKQ, mul_zero, sub_zero] at this; rw [← this]; ring
    · rw [hb13_diag, hKQ]; ring
    · rw [hb23_diag]; ring
    · rw [hb33_diag]; ring
    · rw [← hb34_diag]; ring
    · rw [← hb14_diag]; ring
    · have := hb24_diag kQ; rw [hKQ, mul_zero, sub_zero] at this; rw [← this]; ring
    · rw [← hb34_diag]; ring
    · rw [hb44_diag]; ring
  let Target : J45 ℚ → J45 ℚ → Prop := fun A B =>
    ∃ lam : ℚ, ∀ i j : Fin 4,
      ((rkummerMap45 h_mum (A + B) i : ℚ) * (rkummerMap45 h_mum (A - B) j : ℚ) +
       (rkummerMap45 h_mum (A + B) j : ℚ) * (rkummerMap45 h_mum (A - B) i : ℚ)) =
        2 * lam * rkummerBiquad45 i j
          (fun t => (rkummerMap45 h_mum A t : ℚ))
          (fun t => (rkummerMap45 h_mum B t : ℚ))
  have htarget_symm : ∀ A B : J45 ℚ, Target B A → Target A B := by
    rintro A B ⟨lam, hlam⟩
    refine ⟨lam, fun i j => ?_⟩
    have hadd : A + B = B + A := add_comm A B
    have hsub : A - B = -(B - A) := (neg_sub B A).symm
    rw [hadd, hsub, h_neg (B - A), hbiquad_symm i j]
    exact hlam i j
  have htarget_neg_right : ∀ A B : J45 ℚ, Target A (-B) → Target A B := by
    rintro A B ⟨lam, hlam⟩
    refine ⟨lam, fun i j => ?_⟩
    have hadd : A + (-B) = A - B := (sub_eq_add_neg A B).symm
    have hsub : A - (-B) = A + B := sub_neg_eq_add A B
    have h := hlam i j
    rw [hadd, hsub, h_neg B] at h
    rw [← h]
    ring
  have htarget_zero_right : ∀ A : J45 ℚ, Target A 0 := by
    intro A
    refine ⟨1, fun i j => ?_⟩
    rw [add_zero, sub_zero]
    have h0fun : (fun t => (rkummerMap45 h_mum 0 t : ℚ)) = e3Q ∨
        (fun t => (rkummerMap45 h_mum 0 t : ℚ)) = -e3Q := by
      rcases (h_zero 0).mpr rfl with h | h
      · left; ext t; rw [h]; fin_cases t <;> simp [e3Q]
      · right; ext t; rw [h]; fin_cases t <;> simp [e3Q]
    rcases h0fun with h0 | h0
    · rw [h0, hbiquad_zero_point]; ring
    · rw [h0, hbiquad_neg_right, hbiquad_zero_point]; ring
  have htarget_diag : ∀ D : J45 ℚ, Target D D := by
    intro D
    set k : Fin 4 → ℤ := rkummerMap45 h_mum D
    set d : Fin 4 → ℤ := rkummerDelta45 k
    set g : ℕ := rkummerGcd45 d
    have hD_sub : D - D = 0 := sub_self D
    have hD_add : D + D = (2 : ℕ) • D := (two_nsmul D).symm
    have hw_sign : ∃ σw : ℚ, ∀ t : Fin 4,
        (rkummerMap45 h_mum (D - D) t : ℚ) = σw * e3Q t := by
      rw [hD_sub]
      rcases (h_zero 0).mpr rfl with h | h
      · refine ⟨1, fun t => ?_⟩
        rw [h, one_mul]; fin_cases t <;> simp [e3Q]
      · refine ⟨-1, fun t => ?_⟩
        rw [h]; fin_cases t <;> simp [e3Q]
    rcases hw_sign with ⟨σw, hw⟩
    have hz_sign : ∃ σz : ℚ, ∀ t : Fin 4,
        (rkummerMap45 h_mum (D + D) t : ℚ) = σz * (rkummerPrimDouble45 k t : ℚ) := by
      rw [hD_add]
      rcases h_dup D with h | h
      · refine ⟨1, fun t => ?_⟩
        rw [h, one_mul]
      · refine ⟨-1, fun t => ?_⟩
        rw [h, Pi.neg_apply, Int.cast_neg]; ring
    rcases hz_sign with ⟨σz, hz⟩
    by_cases hg0 : g = 0
    · refine ⟨0, fun i j => ?_⟩
      have hprim0 : rkummerPrimDouble45 k = 0 := by
        simp only [rkummerPrimDouble45]
        change (if g = 0 then (0 : Fin 4 → ℤ) else _) = 0
        rw [if_pos hg0]
      rw [hz i, hz j, hprim0]
      simp
    · have hg_dvd : ∀ t : Fin 4, (g : ℤ) ∣ d t := by
        intro t
        apply Int.ofNat_dvd_left.mpr
        dsimp only [g, rkummerGcd45]
        fin_cases t
        · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
        · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
        · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
        · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      have hg_neQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg0
      have hprim_eq : ∀ t : Fin 4,
          (rkummerPrimDouble45 k t : ℚ) = (d t : ℚ) / (g : ℚ) := by
        intro t
        have hdef : rkummerPrimDouble45 k t = d t / (g : ℤ) := by
          simp only [rkummerPrimDouble45]
          change (if g = 0 then (0 : Fin 4 → ℤ) else fun i => d i / (g : ℤ)) t = _
          rw [if_neg hg0]
        have hmulZ : (g : ℤ) * (d t / (g : ℤ)) = d t := Int.mul_ediv_cancel' (hg_dvd t)
        have hmulQ : (g : ℚ) * (rkummerPrimDouble45 k t : ℚ) = (d t : ℚ) := by
          rw [hdef]
          exact_mod_cast hmulZ
        exact (eq_div_iff hg_neQ).mpr (by linarith only [hmulQ])
      refine ⟨(σz * σw) / (g : ℚ), fun i j => ?_⟩
      rw [hz i, hz j, hprim_eq i, hprim_eq j, hw i, hw j]
      have hid := hdiag_vec_id k (h_quartic D) i j
      dsimp only [d]
      calc (σz * ((rkummerDelta45 k i : ℚ) / (g : ℚ))) * (σw * e3Q j) +
            (σz * ((rkummerDelta45 k j : ℚ) / (g : ℚ))) * (σw * e3Q i)
          = ((σz * σw) / (g : ℚ)) *
              ((rkummerDelta45 k i : ℚ) * e3Q j + (rkummerDelta45 k j : ℚ) * e3Q i) := by ring
        _ = ((σz * σw) / (g : ℚ)) *
              (2 * rkummerBiquad45 i j (fun t => (k t : ℚ)) (fun t => (k t : ℚ))) := by rw [hid]
        _ = 2 * ((σz * σw) / (g : ℚ)) *
              rkummerBiquad45 i j (fun t => (k t : ℚ)) (fun t => (k t : ℚ)) := by ring
  rcases hcase with h1 | h2 | h3 | h4
  · rw [h1]
    exact htarget_symm 0 D₂ (htarget_zero_right D₂)
  · rw [h2]
    exact htarget_zero_right D₁
  · rw [h3]
    exact htarget_diag D₂
  · rw [h4]
    exact htarget_neg_right (-D₂) D₂ (htarget_diag (-D₂))

end SingmastersConjecture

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
-- Primitive scaling uniqueness and compatibility with quartic Kummer duplication.
theorem j45_kummer_scale_prim_equiv :
    (∀ v : Fin 4 → ℚ, v ≠ 0 →
      IsPrimTuple45 (rkummerScaleInt45 v) ∧
      ∃ α : ℚ, 0 < α ∧ ∀ i : Fin 4, (rkummerScaleInt45 v i : ℚ) = α * v i) ∧
    (∀ (v₁ v₂ : Fin 4 → ℚ) (c : ℚ), v₁ ≠ 0 → c ≠ 0 → (∀ i : Fin 4, v₁ i = c * v₂ i) →
      rkummerScaleInt45 v₁ = rkummerScaleInt45 v₂ ∨
      rkummerScaleInt45 v₁ = -rkummerScaleInt45 v₂) ∧
    (∀ v : Fin 4 → ℚ, v ≠ 0 → rkummerDeltaR45 v ≠ 0 →
      rkummerPrimDouble45 (rkummerScaleInt45 v) = rkummerScaleInt45 (rkummerDeltaR45 v) ∨
      rkummerPrimDouble45 (rkummerScaleInt45 v) = -rkummerScaleInt45 (rkummerDeltaR45 v)) := by
  have h_prim_div : ∀ w : Fin 4 → ℤ, w ≠ 0 →
      let g := rkummerGcd45 w
      let k : Fin 4 → ℤ := fun i => w i / (g : ℤ)
      0 < g ∧ IsPrimTuple45 k ∧ ∀ i : Fin 4, (g : ℤ) * k i = w i := by
    intro w hw; dsimp only; set g := rkummerGcd45 w; set k : Fin 4 → ℤ := fun i => w i / (g : ℤ)
    have hg_pos : 0 < g := Nat.pos_of_ne_zero fun hg0 => by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
      have h12 := Nat.eq_zero_of_gcd_eq_zero_left hg0
      have h34 := Nat.eq_zero_of_gcd_eq_zero_right hg0
      have h0 : (w i₀).natAbs = 0 := by
        fin_cases i₀
        · exact Nat.eq_zero_of_gcd_eq_zero_left h12
        · exact Nat.eq_zero_of_gcd_eq_zero_right h12
        · exact Nat.eq_zero_of_gcd_eq_zero_left h34
        · exact Nat.eq_zero_of_gcd_eq_zero_right h34
      exact Int.natAbs_eq_zero.not.mpr hi₀ h0
    have hmul : ∀ i : Fin 4, (g : ℤ) * k i = w i := fun i =>
      Int.mul_ediv_cancel' <| Int.ofNat_dvd_left.mpr (by
        fin_cases i
        · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
        · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
        · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
        · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
    have hnat : ∀ i : Fin 4, g * (k i).natAbs = (w i).natAbs := fun i => by
      rw [← Int.natAbs_natCast g, ← Int.natAbs_mul, hmul i]
    refine ⟨hg_pos, Nat.mul_left_cancel hg_pos ?_, hmul⟩
    simp only [rkummerGcd45, ← Nat.gcd_mul_left, hnat, mul_one]; rfl
  have h_prim_uniq : ∀ (k₁ k₂ : Fin 4 → ℤ) (r : ℚ),
      IsPrimTuple45 k₁ → IsPrimTuple45 k₂ → r ≠ 0 →
      (∀ i : Fin 4, (k₁ i : ℚ) = r * (k₂ i : ℚ)) → k₁ = k₂ ∨ k₁ = -k₂ := by
    intro k₁ k₂ r hk₁ hk₂ _ hprop; set a := r.num; set b := r.den
    have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_pos r).ne'
    have hz : ∀ i : Fin 4, (b : ℤ) * k₁ i = a * k₂ i := fun i => by
      have hi := hprop i; rw [← Rat.num_div_den r] at hi
      exact_mod_cast (show (b : ℚ) * (k₁ i : ℚ) = (a : ℚ) * (k₂ i : ℚ) by
        dsimp only [a, b]; rw [hi]; field_simp)
    have hnat : ∀ i : Fin 4, b * (k₁ i).natAbs = a.natAbs * (k₂ i).natAbs := fun i => by
      rw [← Int.natAbs_natCast b, ← Int.natAbs_mul, hz i, Int.natAbs_mul]
    have hb_eq_a : b = a.natAbs := by
      calc b = b * rkummerGcd45 k₁ := by rw [hk₁, mul_one]
        _ = a.natAbs * rkummerGcd45 k₂ := by simp only [rkummerGcd45, ← Nat.gcd_mul_left, hnat]
        _ = a.natAbs := by rw [hk₂, mul_one]
    have hb1 : b = 1 := by
      calc b = Nat.gcd a.natAbs b := by rw [← hb_eq_a, Nat.gcd_self]
        _ = 1 := r.reduced.gcd_eq_one
    rcases Int.natAbs_eq_iff.mp (hb_eq_a.symm.trans hb1) with ha | ha
    · left; funext i; simpa [hb1, ha] using hz i
    · right; funext i; simpa [hb1, ha] using hz i
  have h_part1 : ∀ v : Fin 4 → ℚ, v ≠ 0 →
      IsPrimTuple45 (rkummerScaleInt45 v) ∧
      ∃ α : ℚ, 0 < α ∧ ∀ i : Fin 4, (rkummerScaleInt45 v i : ℚ) = α * v i := by
    intro v hv
    set L : ℕ := (v 0).den * (v 1).den * (v 2).den * (v 3).den
    set w : Fin 4 → ℤ := fun i => (v i).num * ((L / (v i).den : ℕ) : ℤ)
    set g : ℕ := rkummerGcd45 w
    have hL_pos : 0 < L :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)) (Rat.den_pos _))
        (Rat.den_pos _)
    have hw_eq : ∀ i : Fin 4, (w i : ℚ) = (L : ℚ) * v i := fun i => by
      have hdvd : (v i).den ∣ L := by
        fin_cases i
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
        · exact dvd_mul_left _ _
      have hdi : ((v i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_pos _).ne'
      have hdm : ((L / (v i).den : ℕ) : ℚ) * ((v i).den : ℚ) = (L : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      apply mul_right_cancel₀ hdi
      dsimp only [w]
      rw [Int.cast_mul, Int.cast_natCast, mul_assoc, hdm, ← Rat.mul_den_eq_num]; ring
    have hw_ne : w ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
      exact Function.ne_iff.mpr ⟨i₀, fun h0 => mul_ne_zero (Nat.cast_ne_zero.mpr hL_pos.ne') hi₀
        (by rw [← hw_eq i₀, h0, Pi.zero_apply, Int.cast_zero])⟩
    rcases h_prim_div w hw_ne with ⟨hg_pos, hprim, hmul⟩
    rw [show rkummerScaleInt45 v = fun i => w i / (g : ℤ) from if_neg hg_pos.ne']
    refine ⟨hprim, (L : ℚ) / g, div_pos (Nat.cast_pos.mpr hL_pos) (Nat.cast_pos.mpr hg_pos),
      fun i => ?_⟩
    have hg_ne : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hq : (g : ℚ) * ((w i / (g : ℤ) : ℤ) : ℚ) = (L : ℚ) * v i := by
      rw [← hw_eq i, ← Int.cast_natCast g, ← Int.cast_mul]; exact congrArg Int.cast (hmul i)
    field_simp; linarith only [hq]
  refine ⟨h_part1, ?_, ?_⟩
  · intro v₁ v₂ c hv₁ hc hscale
    have hv₂ : v₂ ≠ 0 := fun h0 => hv₁ (funext fun i => by simp [hscale i, h0])
    rcases h_part1 v₁ hv₁ with ⟨hp1, α₁, hα₁, he1⟩
    rcases h_part1 v₂ hv₂ with ⟨hp2, α₂, hα₂, he2⟩
    refine h_prim_uniq _ _ ((α₁ * c) / α₂) hp1 hp2
      (div_ne_zero (mul_ne_zero hα₁.ne' hc) hα₂.ne') fun i => ?_
    rw [he1 i, hscale i, he2 i]; have := hα₂.ne'; field_simp
  · intro v hv hdv
    set k := rkummerScaleInt45 v; rcases h_part1 v hv with ⟨_, α, hα, he⟩
    set d := rkummerDelta45 k
    have hd_eq : ∀ i : Fin 4, (d i : ℚ) = α ^ 4 * rkummerDeltaR45 v i := fun i => by
      fin_cases i
      · change (rkummerDelta1_45 k : ℚ) = α ^ 4 * rkummerDelta1R45 v
        dsimp only [rkummerDelta1_45, rkummerDelta1R45]; push_cast; simp only [k, he]; ring
      · change (rkummerDelta2_45 k : ℚ) = α ^ 4 * rkummerDelta2R45 v
        dsimp only [rkummerDelta2_45, rkummerDelta2R45]; push_cast; simp only [k, he]; ring
      · change (rkummerDelta3_45 k : ℚ) = α ^ 4 * rkummerDelta3R45 v
        dsimp only [rkummerDelta3_45, rkummerDelta3R45]; push_cast; simp only [k, he]; ring
      · change (rkummerDelta4_45 k : ℚ) = α ^ 4 * rkummerDelta4R45 v
        dsimp only [rkummerDelta4_45, rkummerDelta4R45]; push_cast; simp only [k, he]; ring
    have hd_ne : d ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hdv
      exact Function.ne_iff.mpr ⟨i₀, fun h0 => mul_ne_zero (pow_ne_zero 4 hα.ne') hi₀
        (by rw [← hd_eq i₀, h0, Pi.zero_apply, Int.cast_zero])⟩
    rcases h_prim_div d hd_ne with ⟨hgd, hprim_p, hmul_p⟩
    set gd := rkummerGcd45 d
    rw [show rkummerPrimDouble45 k = fun i => d i / (gd : ℤ) from if_neg hgd.ne']
    rcases h_part1 (rkummerDeltaR45 v) hdv with ⟨hprim_q, β, hβ, hβe⟩
    have hgd_ne : (gd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hgd.ne'
    refine h_prim_uniq _ _ (α ^ 4 / ((gd : ℚ) * β)) hprim_p hprim_q
      (div_ne_zero (pow_ne_zero 4 hα.ne') (mul_ne_zero hgd_ne hβ.ne')) fun i => ?_
    have hz : (gd : ℚ) * ((d i / (gd : ℤ) : ℤ) : ℚ) = α ^ 4 * rkummerDeltaR45 v i := by
      rw [← hd_eq i, ← Int.cast_natCast gd, ← Int.cast_mul]; exact congrArg Int.cast (hmul_p i)
    rw [hβe i]; have := hβ.ne'; apply mul_left_cancel₀ hgd_ne; rw [hz]; field_simp

end SingmastersConjecture

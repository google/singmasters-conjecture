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
theorem j45_kummer_scale_prim_equiv :
    (∀ v : Fin 4 → ℚ, v ≠ 0 →
      IsPrimTuple45 (rkummerScaleInt45 v) ∧
      ∃ α : ℚ, 0 < α ∧ ∀ i : Fin 4, (rkummerScaleInt45 v i : ℚ) = α * v i) ∧
    (∀ (v₁ v₂ : Fin 4 → ℚ) (c : ℚ), v₁ ≠ 0 → c ≠ 0 → (∀ i : Fin 4, v₁ i = c * v₂ i) →
      rkummerScaleInt45 v₁ = rkummerScaleInt45 v₂ ∨
      rkummerScaleInt45 v₁ = -rkummerScaleInt45 v₂) ∧
    (∀ v : Fin 4 → ℚ, v ≠ 0 → rkummerDeltaR45 v ≠ 0 →
      rkummerPrimDouble45 (rkummerScaleInt45 v) = rkummerScaleInt45 (rkummerDeltaR45 v) ∨
      rkummerPrimDouble45 (rkummerScaleInt45 v) = -rkummerScaleInt45 (rkummerDeltaR45 v)) :=
by
  have h_prim_div : ∀ w : Fin 4 → ℤ, w ≠ 0 →
      let g := rkummerGcd45 w
      let k : Fin 4 → ℤ := fun i => w i / (g : ℤ)
      0 < g ∧ IsPrimTuple45 k ∧ ∀ i : Fin 4, (g : ℤ) * k i = w i := by
    intro w hw
    dsimp only
    set g : ℕ := rkummerGcd45 w
    set k : Fin 4 → ℤ := fun i => w i / (g : ℤ)
    have hg_ne : g ≠ 0 := by
      intro hg0
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
      have hi₀_abs : (w i₀).natAbs ≠ 0 := Int.natAbs_eq_zero.not.mpr hi₀
      have hg_unfold : Nat.gcd (Nat.gcd (w 0).natAbs (w 1).natAbs)
          (Nat.gcd (w 2).natAbs (w 3).natAbs) = 0 := hg0
      have h12 : Nat.gcd (w 0).natAbs (w 1).natAbs = 0 :=
        Nat.eq_zero_of_gcd_eq_zero_left hg_unfold
      have h34 : Nat.gcd (w 2).natAbs (w 3).natAbs = 0 :=
        Nat.eq_zero_of_gcd_eq_zero_right hg_unfold
      have h0 : (w 0).natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_left h12
      have h1 : (w 1).natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_right h12
      have h2 : (w 2).natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_left h34
      have h3 : (w 3).natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_right h34
      match i₀ with
      | 0 => exact hi₀_abs h0
      | 1 => exact hi₀_abs h1
      | 2 => exact hi₀_abs h2
      | 3 => exact hi₀_abs h3
    have hg_pos : 0 < g := Nat.pos_of_ne_zero hg_ne
    have hg_dvd : ∀ i : Fin 4, (g : ℤ) ∣ w i := by
      intro i
      apply Int.ofNat_dvd_left.mpr
      fin_cases i
      · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    have hmul_eq : ∀ i : Fin 4, (g : ℤ) * k i = w i := fun i =>
      Int.mul_ediv_cancel' (hg_dvd i)
    have hprim : IsPrimTuple45 k := by
      have hnat : ∀ i : Fin 4, g * (k i).natAbs = (w i).natAbs := fun i => by
        calc g * (k i).natAbs = (g : ℤ).natAbs * (k i).natAbs := by rw [Int.natAbs_natCast]
          _ = ((g : ℤ) * k i).natAbs := (Int.natAbs_mul _ _).symm
          _ = (w i).natAbs := by rw [hmul_eq i]
      have hgcd : g * rkummerGcd45 k = g * 1 := by
        calc g * rkummerGcd45 k
            = rkummerGcd45 w := by
                simp only [rkummerGcd45, ← Nat.gcd_mul_left, hnat]
          _ = g * 1 := (mul_one g).symm
      exact Nat.mul_left_cancel hg_pos hgcd
    exact ⟨hg_pos, hprim, hmul_eq⟩
  have h_prim_uniq : ∀ (k₁ k₂ : Fin 4 → ℤ) (r : ℚ),
      IsPrimTuple45 k₁ → IsPrimTuple45 k₂ → r ≠ 0 →
      (∀ i : Fin 4, (k₁ i : ℚ) = r * (k₂ i : ℚ)) →
      k₁ = k₂ ∨ k₁ = -k₂ := by
    intro k₁ k₂ r hk₁ hk₂ hr_ne hprop
    set a : ℤ := r.num
    set b : ℕ := r.den
    have ha_ne : a ≠ 0 := Rat.num_ne_zero.mpr hr_ne
    have hb_pos : 0 < b := Rat.den_pos r
    have hb_q_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
    have hcop : Nat.Coprime a.natAbs b := r.reduced
    have hr_eq : r = (a : ℚ) / (b : ℚ) := (Rat.num_div_den r).symm
    have hz_eq : ∀ i : Fin 4, (b : ℤ) * k₁ i = a * k₂ i := by
      intro i
      have hi := hprop i
      rw [hr_eq] at hi
      have hq : (b : ℚ) * (k₁ i : ℚ) = (a : ℚ) * (k₂ i : ℚ) := by
        rw [hi]
        field_simp
      exact_mod_cast hq
    have hnat_eq : ∀ i : Fin 4, b * (k₁ i).natAbs = a.natAbs * (k₂ i).natAbs := by
      intro i
      calc b * (k₁ i).natAbs = (b : ℤ).natAbs * (k₁ i).natAbs := by rw [Int.natAbs_natCast]
        _ = ((b : ℤ) * k₁ i).natAbs := (Int.natAbs_mul _ _).symm
        _ = (a * k₂ i).natAbs := by rw [hz_eq i]
        _ = a.natAbs * (k₂ i).natAbs := Int.natAbs_mul _ _
    have hb_eq_a : b = a.natAbs := by
      calc b = b * 1 := (mul_one b).symm
        _ = b * rkummerGcd45 k₁ := by rw [hk₁]
        _ = Nat.gcd (Nat.gcd (b * (k₁ 0).natAbs) (b * (k₁ 1).natAbs))
              (Nat.gcd (b * (k₁ 2).natAbs) (b * (k₁ 3).natAbs)) := by
            simp only [rkummerGcd45, Nat.gcd_mul_left]
        _ = Nat.gcd (Nat.gcd (a.natAbs * (k₂ 0).natAbs) (a.natAbs * (k₂ 1).natAbs))
              (Nat.gcd (a.natAbs * (k₂ 2).natAbs) (a.natAbs * (k₂ 3).natAbs)) := by
            simp only [hnat_eq]
        _ = a.natAbs * rkummerGcd45 k₂ := by
            simp only [rkummerGcd45, Nat.gcd_mul_left]
        _ = a.natAbs * 1 := by rw [hk₂]
        _ = a.natAbs := mul_one _
    have hb_eq1 : b = 1 := by
      calc b = Nat.gcd b b := (Nat.gcd_self b).symm
        _ = Nat.gcd a.natAbs b := by rw [← hb_eq_a]
        _ = 1 := hcop.gcd_eq_one
    have ha_abs1 : a.natAbs = 1 := hb_eq_a.symm.trans hb_eq1
    have ha_pm : a = 1 ∨ a = -1 := by
      simpa using Int.natAbs_eq_iff.mp ha_abs1
    rcases ha_pm with ha1 | ham1
    · left
      funext i
      have hi := hz_eq i
      rw [hb_eq1, ha1, Nat.cast_one, one_mul, one_mul] at hi
      exact hi
    · right
      funext i
      have hi := hz_eq i
      rw [hb_eq1, ham1, Nat.cast_one, one_mul, neg_one_mul] at hi
      exact hi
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
    have hL_q_ne : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
    have hdvd_L : ∀ i : Fin 4, (v i).den ∣ L := by
      intro i
      fin_cases i
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      · exact dvd_mul_left _ _
    have hw_eq : ∀ i : Fin 4, (w i : ℚ) = (L : ℚ) * v i := by
      intro i
      have hdi_pos : 0 < (v i).den := Rat.den_pos (v i)
      have hdi_ne : ((v i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdi_pos.ne'
      have hdiv_mul : ((L / (v i).den : ℕ) : ℚ) * ((v i).den : ℚ) = (L : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel (hdvd_L i)
      have hnum : v i * ((v i).den : ℚ) = ((v i).num : ℚ) := Rat.mul_den_eq_num (v i)
      apply mul_right_cancel₀ hdi_ne
      calc (w i : ℚ) * ((v i).den : ℚ)
          = ((v i).num : ℚ) * (((L / (v i).den : ℕ) : ℚ) * ((v i).den : ℚ)) := by
              dsimp only [w]; rw [Int.cast_mul, Int.cast_natCast, mul_assoc]
        _ = ((v i).num : ℚ) * (L : ℚ) := by rw [hdiv_mul]
        _ = (v i * ((v i).den : ℚ)) * (L : ℚ) := by rw [hnum]
        _ = ((L : ℚ) * v i) * ((v i).den : ℚ) := by ring
    have hw_ne : w ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
      simp only [Pi.zero_apply] at hi₀
      apply Function.ne_iff.mpr
      refine ⟨i₀, ?_⟩
      intro hw0
      simp only [Pi.zero_apply] at hw0
      have hq0 : (w i₀ : ℚ) = 0 := by rw [hw0, Int.cast_zero]
      rw [hw_eq i₀] at hq0
      exact (mul_ne_zero hL_q_ne hi₀) hq0
    rcases h_prim_div w hw_ne with ⟨hg_pos, hprim_k, hmul_k⟩
    have hscale_eq : rkummerScaleInt45 v = fun i => w i / (g : ℤ) := by
      change (if g = 0 then 0 else fun i => w i / (g : ℤ)) = fun i => w i / (g : ℤ)
      exact if_neg hg_pos.ne'
    rw [hscale_eq]
    refine ⟨hprim_k, (L : ℚ) / (g : ℚ), ?_, ?_⟩
    · exact div_pos (Nat.cast_pos.mpr hL_pos) (Nat.cast_pos.mpr hg_pos)
    · intro i
      have hg_q_ne : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
      have hq_mul : (g : ℚ) * ((w i / (g : ℤ) : ℤ) : ℚ) = (L : ℚ) * v i := by
        have hz : (g : ℚ) * ((w i / (g : ℤ) : ℤ) : ℚ) = (w i : ℚ) := by
          rw [← Int.cast_natCast g, ← Int.cast_mul]
          exact congrArg (Int.cast : ℤ → ℚ) (hmul_k i)
        rw [hz, hw_eq i]
      calc ((w i / (g : ℤ) : ℤ) : ℚ)
          = ((g : ℚ) * ((w i / (g : ℤ) : ℤ) : ℚ)) / (g : ℚ) := by field_simp
        _ = ((L : ℚ) * v i) / (g : ℚ) := by rw [hq_mul]
        _ = ((L : ℚ) / (g : ℚ)) * v i := by ring
  have h_part2 : ∀ (v₁ v₂ : Fin 4 → ℚ) (c : ℚ), v₁ ≠ 0 → c ≠ 0 → (∀ i : Fin 4, v₁ i = c * v₂ i) →
      rkummerScaleInt45 v₁ = rkummerScaleInt45 v₂ ∨
      rkummerScaleInt45 v₁ = -rkummerScaleInt45 v₂ := by
    intro v₁ v₂ c hv₁ hc hscale
    have hv₂ : v₂ ≠ 0 := by
      intro hv2_0
      apply hv₁
      funext i
      rw [hscale i, hv2_0, Pi.zero_apply, mul_zero]
    rcases h_part1 v₁ hv₁ with ⟨hprim1, α₁, hα₁_pos, hα₁_eq⟩
    rcases h_part1 v₂ hv₂ with ⟨hprim2, α₂, hα₂_pos, hα₂_eq⟩
    have hr_ne : (α₁ * c) / α₂ ≠ 0 :=
      div_ne_zero (mul_ne_zero hα₁_pos.ne' hc) hα₂_pos.ne'
    have hprop : ∀ i : Fin 4,
        (rkummerScaleInt45 v₁ i : ℚ) = ((α₁ * c) / α₂) * (rkummerScaleInt45 v₂ i : ℚ) := by
      intro i
      rw [hα₁_eq i, hscale i, hα₂_eq i]
      have hα₂_ne : α₂ ≠ 0 := hα₂_pos.ne'
      field_simp
    exact h_prim_uniq (rkummerScaleInt45 v₁) (rkummerScaleInt45 v₂) ((α₁ * c) / α₂)
      hprim1 hprim2 hr_ne hprop
  have h_part3 : ∀ v : Fin 4 → ℚ, v ≠ 0 → rkummerDeltaR45 v ≠ 0 →
      rkummerPrimDouble45 (rkummerScaleInt45 v) = rkummerScaleInt45 (rkummerDeltaR45 v) ∨
      rkummerPrimDouble45 (rkummerScaleInt45 v) = -rkummerScaleInt45 (rkummerDeltaR45 v) := by
    intro v hv hdv
    set k : Fin 4 → ℤ := rkummerScaleInt45 v
    rcases h_part1 v hv with ⟨_, α, hα_pos, hα_eq⟩
    set d : Fin 4 → ℤ := rkummerDelta45 k
    have hd0_val : d 0 = rkummerDelta1_45 k := by simp [d, rkummerDelta45]
    have hd1_val : d 1 = rkummerDelta2_45 k := by simp [d, rkummerDelta45]
    have hd2_val : d 2 = rkummerDelta3_45 k := by simp [d, rkummerDelta45]
    have hd3_val : d 3 = rkummerDelta4_45 k := by simp [d, rkummerDelta45]
    have hdr0_val : ∀ u : Fin 4 → ℚ, rkummerDeltaR45 u 0 = rkummerDelta1R45 u := fun u => by
      simp [rkummerDeltaR45]
    have hdr1_val : ∀ u : Fin 4 → ℚ, rkummerDeltaR45 u 1 = rkummerDelta2R45 u := fun u => by
      simp [rkummerDeltaR45]
    have hdr2_val : ∀ u : Fin 4 → ℚ, rkummerDeltaR45 u 2 = rkummerDelta3R45 u := fun u => by
      simp [rkummerDeltaR45]
    have hdr3_val : ∀ u : Fin 4 → ℚ, rkummerDeltaR45 u 3 = rkummerDelta4R45 u := fun u => by
      simp [rkummerDeltaR45]
    have hcast_delta : ∀ i : Fin 4, (d i : ℚ) = rkummerDeltaR45 (fun t => (k t : ℚ)) i := by
      intro i
      have hd0 : (d 0 : ℚ) = rkummerDeltaR45 (fun t => (k t : ℚ)) 0 := by
        rw [hd0_val, hdr0_val]; dsimp only [rkummerDelta1_45, rkummerDelta1R45]; push_cast; rfl
      have hd1 : (d 1 : ℚ) = rkummerDeltaR45 (fun t => (k t : ℚ)) 1 := by
        rw [hd1_val, hdr1_val]; dsimp only [rkummerDelta2_45, rkummerDelta2R45]; push_cast; rfl
      have hd2 : (d 2 : ℚ) = rkummerDeltaR45 (fun t => (k t : ℚ)) 2 := by
        rw [hd2_val, hdr2_val]; dsimp only [rkummerDelta3_45, rkummerDelta3R45]; push_cast; rfl
      have hd3 : (d 3 : ℚ) = rkummerDeltaR45 (fun t => (k t : ℚ)) 3 := by
        rw [hd3_val, hdr3_val]; dsimp only [rkummerDelta4_45, rkummerDelta4R45]; push_cast; rfl
      fin_cases i <;> first | exact hd0 | exact hd1 | exact hd2 | exact hd3
    have hhom_delta : ∀ i : Fin 4, rkummerDeltaR45 (fun t => α * v t) i =
        α ^ 4 * rkummerDeltaR45 v i := by
      intro i
      have hh0 : rkummerDeltaR45 (fun t => α * v t) 0 = α ^ 4 * rkummerDeltaR45 v 0 := by
        rw [hdr0_val, hdr0_val]; dsimp only [rkummerDelta1R45]; ring
      have hh1 : rkummerDeltaR45 (fun t => α * v t) 1 = α ^ 4 * rkummerDeltaR45 v 1 := by
        rw [hdr1_val, hdr1_val]; dsimp only [rkummerDelta2R45]; ring
      have hh2 : rkummerDeltaR45 (fun t => α * v t) 2 = α ^ 4 * rkummerDeltaR45 v 2 := by
        rw [hdr2_val, hdr2_val]; dsimp only [rkummerDelta3R45]; ring
      have hh3 : rkummerDeltaR45 (fun t => α * v t) 3 = α ^ 4 * rkummerDeltaR45 v 3 := by
        rw [hdr3_val, hdr3_val]; dsimp only [rkummerDelta4R45]; ring
      fin_cases i <;> first | exact hh0 | exact hh1 | exact hh2 | exact hh3
    have hd_eq : ∀ i : Fin 4, (d i : ℚ) = α ^ 4 * rkummerDeltaR45 v i := by
      intro i
      have hk_fun : (fun t => (k t : ℚ)) = (fun t => α * v t) := funext hα_eq
      rw [hcast_delta i, hk_fun, hhom_delta i]
    have hd_ne : d ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hdv
      simp only [Pi.zero_apply] at hi₀
      apply Function.ne_iff.mpr
      refine ⟨i₀, ?_⟩
      intro hd0
      simp only [Pi.zero_apply] at hd0
      have hq0 : (d i₀ : ℚ) = 0 := by rw [hd0, Int.cast_zero]
      rw [hd_eq i₀] at hq0
      exact (mul_ne_zero (pow_ne_zero 4 hα_pos.ne') hi₀) hq0
    rcases h_prim_div d hd_ne with ⟨hgd_pos, hprim_p, hmul_p⟩
    set gd : ℕ := rkummerGcd45 d
    have hp_eq : rkummerPrimDouble45 k = fun i => d i / (gd : ℤ) := by
      change (if gd = 0 then 0 else fun i => d i / (gd : ℤ)) = fun i => d i / (gd : ℤ)
      exact if_neg hgd_pos.ne'
    rw [hp_eq]
    rcases h_part1 (rkummerDeltaR45 v) hdv with ⟨hprim_q, β, hβ_pos, hβ_eq⟩
    set r : ℚ := α ^ 4 / ((gd : ℚ) * β)
    have hgd_q_ne : (gd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hgd_pos.ne'
    have hr_ne : r ≠ 0 := div_ne_zero (pow_ne_zero 4 hα_pos.ne') (mul_ne_zero hgd_q_ne hβ_pos.ne')
    have hprop : ∀ i : Fin 4, ((d i / (gd : ℤ) : ℤ) : ℚ) =
        r * (rkummerScaleInt45 (rkummerDeltaR45 v) i : ℚ) := by
      intro i
      have hz : (gd : ℚ) * ((d i / (gd : ℤ) : ℤ) : ℚ) = (d i : ℚ) := by
        rw [← Int.cast_natCast gd, ← Int.cast_mul]
        exact congrArg (Int.cast : ℤ → ℚ) (hmul_p i)
      have hdi : (gd : ℚ) * ((d i / (gd : ℤ) : ℤ) : ℚ) = α ^ 4 * rkummerDeltaR45 v i := by
        rw [hz, hd_eq i]
      rw [hβ_eq i]
      have hβ_ne : β ≠ 0 := hβ_pos.ne'
      apply mul_left_cancel₀ hgd_q_ne
      calc (gd : ℚ) * ((d i / (gd : ℤ) : ℤ) : ℚ)
          = α ^ 4 * rkummerDeltaR45 v i := hdi
        _ = (gd : ℚ) * (r * (β * rkummerDeltaR45 v i)) := by
            dsimp only [r]; field_simp
    exact h_prim_uniq (fun i => d i / (gd : ℤ)) (rkummerScaleInt45 (rkummerDeltaR45 v)) r
      hprim_p hprim_q hr_ne hprop
  exact ⟨h_part1, h_part2, h_part3⟩

end SingmastersConjecture

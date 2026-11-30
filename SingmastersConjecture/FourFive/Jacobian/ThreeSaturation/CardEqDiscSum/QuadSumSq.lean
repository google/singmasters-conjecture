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
public import SingmastersConjecture.FourFive.Jacobian.LocDefs

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 1000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_quad_sum_sq_card (q : ℕ) [Fact q.Prime] (h2 : (2 : ZMod q) ≠ 0)
    (d : ZMod q) (hd : ¬ IsSquare d) (α₀ α₁ : ZMod q) :
    Fintype.card { c : ZMod q × ZMod q // c.1 ^ 2 + d * c.2 ^ 2 = α₀ ∧ 2 * c.1 * c.2 = α₁ } =
      if α₀ = 0 ∧ α₁ = 0 then 1
      else if (α₀ ^ 2 - d * α₁ ^ 2) ^ (q / 2) = 1 then 2
      else 0 :=
by
  have hq_prime : q.Prime := Fact.out
  have hq_ne2 : q ≠ 2 := by
    intro h
    subst h
    exact h2 (ZMod.natCast_self 2)
  have hrc : ringChar (ZMod q) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hq_ne2
  have hcard : Fintype.card (ZMod q) = q := ZMod.card q
  have h2div : 2 * (q / 2) = q - 1 := by
    rcases hq_prime.eq_two_or_odd with h | h
    · exact absurd h hq_ne2
    · omega
  have heuler : ∀ {x : ZMod q}, x ≠ 0 → (IsSquare x ↔ x ^ (q / 2) = 1) := by
    intro x hx
    simpa only [hcard] using FiniteField.isSquare_iff hrc hx
  have hpow_sq : ∀ {x : ZMod q}, x ≠ 0 → x ^ (q / 2) = 1 ∨ x ^ (q / 2) = -1 := by
    intro x hx
    rw [← sq_eq_one_iff, ← pow_mul, mul_comm, h2div]
    exact ZMod.pow_card_sub_one_eq_one hx
  have hd_ne : d ≠ 0 := by
    rintro rfl
    exact hd ⟨0, by simp⟩
  have hd_pow : d ^ (q / 2) = -1 :=
    (hpow_sq hd_ne).resolve_left (fun h => hd ((heuler hd_ne).mpr h))
  have haniso : ∀ r s : ZMod q, r ^ 2 - d * s ^ 2 = 0 → r = 0 ∧ s = 0 := by
    intro r s hrs
    have hs : s = 0 := by
      by_contra hs0
      apply hd
      refine ⟨r / s, ?_⟩
      field_simp [hs0]
      linear_combination -hrs
    subst hs
    have hr2 : r ^ 2 = 0 := by simpa using hrs
    exact ⟨sq_eq_zero_iff.mp hr2, rfl⟩
  by_cases hα : α₀ = 0 ∧ α₁ = 0
  · rw [if_pos hα]
    rcases hα with ⟨rfl, rfl⟩
    have huniq : ∀ s : { c : ZMod q × ZMod q // c.1 ^ 2 + d * c.2 ^ 2 = 0 ∧ 2 * c.1 * c.2 = 0 },
        s.1 = (0, 0) := by
      rintro ⟨⟨c₀, c₁⟩, hc1, hc2⟩
      have hsq0 : (c₀ ^ 2 - d * c₁ ^ 2) ^ 2 = 0 := by
        have hid : (c₀ ^ 2 - d * c₁ ^ 2) ^ 2 =
            (c₀ ^ 2 + d * c₁ ^ 2) ^ 2 - d * (2 * c₀ * c₁) ^ 2 := by ring
        rw [hid, hc1, hc2]
        ring
      have hdiff0 : c₀ ^ 2 - d * c₁ ^ 2 = 0 := sq_eq_zero_iff.mp hsq0
      rcases haniso c₀ c₁ hdiff0 with ⟨rfl, rfl⟩
      rfl
    let eUnit : { c : ZMod q × ZMod q // c.1 ^ 2 + d * c.2 ^ 2 = 0 ∧ 2 * c.1 * c.2 = 0 } ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨(0, 0), by ring, by ring⟩
        left_inv := fun s => Subtype.ext (huniq s).symm
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr eUnit, Fintype.card_unit]
  · rw [if_neg hα]
    set N : ZMod q := α₀ ^ 2 - d * α₁ ^ 2
    have hN_ne : N ≠ 0 := fun h0 => hα (haniso α₀ α₁ h0)
    by_cases hN : N ^ (q / 2) = 1
    · rw [if_pos hN]
      obtain ⟨r, hr⟩ := (heuler hN_ne).mpr hN
      have hr_sq : r ^ 2 = N := by rw [sq, ← hr]
      have hex : ∃ c₀ c₁ : ZMod q, c₀ ^ 2 + d * c₁ ^ 2 = α₀ ∧ 2 * c₀ * c₁ = α₁ := by
        by_cases hα₁ : α₁ = 0
        · have hα₀ : α₀ ≠ 0 := fun h0 => hα ⟨h0, hα₁⟩
          rcases hpow_sq hα₀ with hsq | hnsq
          · obtain ⟨c₀, hc₀⟩ := (heuler hα₀).mpr hsq
            refine ⟨c₀, 0, ?_, ?_⟩
            · rw [sq, ← hc₀]; ring
            · rw [hα₁]; ring
          · have hdiv_ne : α₀ / d ≠ 0 := div_ne_zero hα₀ hd_ne
            have hdiv_pow : (α₀ / d) ^ (q / 2) = 1 := by
              rw [div_pow, hnsq, hd_pow, div_self (neg_ne_zero.mpr one_ne_zero)]
            obtain ⟨c₁, hc₁⟩ := (heuler hdiv_ne).mpr hdiv_pow
            refine ⟨0, c₁, ?_, ?_⟩
            · rw [zero_pow (by norm_num), zero_add, sq, ← hc₁, mul_div_cancel₀ _ hd_ne]
            · rw [hα₁]; ring
        · set tp : ZMod q := (α₀ + r) / 2
          set tm : ZMod q := (α₀ - r) / 2
          have hprod : tp * tm = d * (α₁ / 2) ^ 2 := by
            simp only [tp, tm]
            field_simp [h2]
            linear_combination -hr_sq
          have ha12_ne : α₁ / 2 ≠ 0 := div_ne_zero hα₁ h2
          have hprod_ne : tp * tm ≠ 0 := by
            rw [hprod]
            exact mul_ne_zero hd_ne (pow_ne_zero 2 ha12_ne)
          have htp_ne : tp ≠ 0 := left_ne_zero_of_mul hprod_ne
          have htm_ne : tm ≠ 0 := right_ne_zero_of_mul hprod_ne
          have hprod_pow : tp ^ (q / 2) * tm ^ (q / 2) = -1 := by
            rw [← mul_pow, hprod, mul_pow, hd_pow, ← pow_mul, h2div,
              ZMod.pow_card_sub_one_eq_one ha12_ne, mul_one]
          have hex_t : ∃ t : ZMod q, t ≠ 0 ∧ t ^ (q / 2) = 1 ∧ t + d * (α₁ / 2) ^ 2 / t = α₀ := by
            rcases hpow_sq htp_ne with htp1 | htpn
            · refine ⟨tp, htp_ne, htp1, ?_⟩
              rw [← hprod, mul_div_cancel_left₀ _ htp_ne]
              simp only [tp, tm]
              field_simp [h2]
              ring
            · have htm1 : tm ^ (q / 2) = 1 := by
                rw [htpn] at hprod_pow
                linear_combination -hprod_pow
              refine ⟨tm, htm_ne, htm1, ?_⟩
              rw [← hprod, mul_div_cancel_right₀ _ htm_ne]
              simp only [tp, tm]
              field_simp [h2]
              ring
          obtain ⟨t, ht_ne, ht_pow, ht_sum⟩ := hex_t
          obtain ⟨c₀, hc₀⟩ := (heuler ht_ne).mpr ht_pow
          have hc₀_sq : c₀ ^ 2 = t := by rw [sq, ← hc₀]
          have hc₀_ne : c₀ ≠ 0 := fun h0 => ht_ne (by rw [← hc₀_sq, h0, zero_pow (by norm_num)])
          have h2c₀_ne : 2 * c₀ ≠ 0 := mul_ne_zero h2 hc₀_ne
          refine ⟨c₀, α₁ / (2 * c₀), ?_, mul_div_cancel₀ _ h2c₀_ne⟩
          have hterm : d * (α₁ / (2 * c₀)) ^ 2 = d * (α₁ / 2) ^ 2 / t := by
            rw [← hc₀_sq]
            field_simp [h2, hc₀_ne]
          rw [hterm, hc₀_sq, ht_sum]
      obtain ⟨c₀, c₁, hc1, hc2⟩ := hex
      have hc_ne_neg : (c₀, c₁) ≠ (-c₀, -c₁) := by
        intro heq
        have h0 : c₀ = -c₀ := congrArg Prod.fst heq
        have h1 : c₁ = -c₁ := congrArg Prod.snd heq
        have hc₀0 : c₀ = 0 := by
          have : 2 * c₀ = 0 := by linear_combination h0
          exact (mul_eq_zero.mp this).resolve_left h2
        have hc₁0 : c₁ = 0 := by
          have : 2 * c₁ = 0 := by linear_combination h1
          exact (mul_eq_zero.mp this).resolve_left h2
        apply hα
        rw [hc₀0, hc₁0] at hc1 hc2
        exact ⟨by linear_combination -hc1, by linear_combination -hc2⟩
      have hsol_cases : ∀ s : { c : ZMod q × ZMod q // c.1 ^ 2 + d * c.2 ^ 2 = α₀ ∧ 2 * c.1 * c.2 =
          α₁ },
          s.1 = (c₀, c₁) ∨ s.1 = (-c₀, -c₁) := by
        rintro ⟨⟨x₀, x₁⟩, hx1, hx2⟩
        set u₀ := x₀ - c₀
        set u₁ := x₁ - c₁
        set v₀ := x₀ + c₀
        set v₁ := x₁ + c₁
        have hrel1 : u₀ * v₀ + d * u₁ * v₁ = 0 := by
          simp only [u₀, u₁, v₀, v₁]
          linear_combination hx1 - hc1
        have hrel2 : u₀ * v₁ + u₁ * v₀ = 0 := by
          simp only [u₀, u₁, v₀, v₁]
          linear_combination hx2 - hc2
        have hmul0 : (u₀ ^ 2 - d * u₁ ^ 2) * (v₀ ^ 2 - d * v₁ ^ 2) = 0 := by
          have hid : (u₀ ^ 2 - d * u₁ ^ 2) * (v₀ ^ 2 - d * v₁ ^ 2) =
              (u₀ * v₀ + d * u₁ * v₁) ^ 2 - d * (u₀ * v₁ + u₁ * v₀) ^ 2 := by ring
          rw [hid, hrel1, hrel2]
          ring
        rcases mul_eq_zero.mp hmul0 with hu | hv
        · rcases haniso u₀ u₁ hu with ⟨hu0, hu1⟩
          left
          exact Prod.ext (sub_eq_zero.mp hu0) (sub_eq_zero.mp hu1)
        · rcases haniso v₀ v₁ hv with ⟨hv0, hv1⟩
          right
          exact Prod.ext (eq_neg_of_add_eq_zero_left hv0) (eq_neg_of_add_eq_zero_left hv1)
      let eBool : { c : ZMod q × ZMod q // c.1 ^ 2 + d * c.2 ^ 2 = α₀ ∧ 2 * c.1 * c.2 =
          α₁ } ≃ Bool :=
        { toFun := fun s => decide (s.1 = (c₀, c₁))
          invFun := fun b =>
            if b then ⟨(c₀, c₁), hc1, hc2⟩
            else ⟨(-c₀, -c₁), by linear_combination hc1, by linear_combination hc2⟩
          left_inv := fun s => by
            dsimp only
            rcases hsol_cases s with hpos | hneg
            · simp only [hpos, decide_true, ite_true]
              exact Subtype.ext hpos.symm
            · have hne : s.1 ≠ (c₀, c₁) := by rw [hneg]; exact hc_ne_neg.symm
              simp only [decide_eq_false hne, Bool.false_eq_true, ite_false]
              exact Subtype.ext hneg.symm
          right_inv := fun b => by
            cases b
            · simp only [Bool.false_eq_true, ite_false, decide_eq_false hc_ne_neg.symm]
            · simp only [ite_true, decide_true] }
      rw [Fintype.card_congr eBool, Fintype.card_bool]
    · rw [if_neg hN]
      have : IsEmpty { c : ZMod q × ZMod q // c.1 ^ 2 + d * c.2 ^ 2 = α₀ ∧ 2 * c.1 * c.2 = α₁ } :=
        ⟨fun ⟨⟨c₀, c₁⟩, hc1, hc2⟩ => by
          have hsqN : IsSquare N := by
            refine ⟨c₀ ^ 2 - d * c₁ ^ 2, ?_⟩
            simp only [N]
            rw [← hc1, ← hc2]
            ring
          exact hN ((heuler hN_ne).mp hsqN)⟩
      exact Fintype.card_eq_zero

end SingmastersConjecture

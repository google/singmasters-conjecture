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

set_option maxHeartbeats 2000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_deg2_disc_split_card (q : ℕ) [Fact q.Prime] (h2 : (2 : ZMod q) ≠ 0) :
    Fintype.card { t : ZMod q × ZMod q × ZMod q × ZMod q //
      t.1 ^ 2 - 4 * t.2.1 ≠ 0 ∧ IsSquare (t.1 ^ 2 - 4 * t.2.1) ∧
      t.2.2.1 ^ 2 * t.1 + 2 * t.2.2.1 * t.2.2.2 =
        5 * t.1 ^ 4 - 15 * t.1 ^ 2 * t.2.1 - 25 * t.1 ^ 2 + 5 * t.2.1 ^ 2 + 25 * t.2.1 + 20 ∧
      t.2.2.2 ^ 2 - t.2.2.1 ^ 2 * t.2.1 =
        -5 * t.1 ^ 3 * t.2.1 + 10 * t.1 * t.2.1 ^ 2 + 25 * t.1 * t.2.1 + 25 } =
      ∑ u₁ : Fin q, ∑ u₂ : Fin q,
        if u₁ < u₂ then mumfordN1_45 q (u₁.val : ZMod q) *
          mumfordN1_45 q (u₂.val : ZMod q) else 0 :=
by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hchar : ringChar (ZMod q) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    intro hq2
    apply h2
    subst hq2
    rfl
  have hcard_sq : ∀ a : ZMod q,
      Fintype.card { y : ZMod q // y ^ 2 = a } =
        if a = 0 then 1 else if a ^ (q / 2) = 1 then 2 else 0 := by
    intro a
    by_cases ha0 : a = 0
    · rw [if_pos ha0]
      let e0 : { y : ZMod q // y ^ 2 = a } ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => ⟨0, by rw [ha0]; simp⟩
          left_inv := fun ⟨y,
            hy⟩ => Subtype.ext (by rw [ha0] at hy; exact (sq_eq_zero_iff.mp hy).symm)
          right_inv := fun _ => rfl }
      exact (Fintype.card_congr e0).trans Fintype.card_unique
    · rw [if_neg ha0]
      by_cases hpow : a ^ (q / 2) = 1
      · rw [if_pos hpow]
        have hsq : IsSquare a :=
          (FiniteField.isSquare_iff hchar ha0).mpr (by rw [ZMod.card]; exact hpow)
        rcases hsq with ⟨r, hr⟩
        have hr2 : r ^ 2 = a := by rw [sq, ← hr]
        have hr_ne : r ≠ 0 := by intro h0; apply ha0; rw [hr, h0, mul_zero]
        have hr_neg : r ≠ -r := by
          intro h
          apply mul_ne_zero h2 hr_ne
          linear_combination h
        let e2 : { y : ZMod q // y ^ 2 = a } ≃ Bool :=
          { toFun := fun y => decide (y.1 = r)
            invFun := fun b => if b then ⟨r, hr2⟩ else ⟨-r, by rw [neg_sq]; exact hr2⟩
            left_inv := fun ⟨y, hy⟩ => by
              have hfac : (y - r) * (y + r) = 0 := by linear_combination hy - hr2
              rcases mul_eq_zero.mp hfac with h1 | h1
              · have hyr : y = r := sub_eq_zero.mp h1
                simp [hyr]
              · have hyr : y = -r := eq_neg_of_add_eq_zero_left h1
                simp [hyr, hr_neg.symm]
            right_inv := fun b => by
              cases b
              · simp [hr_neg.symm]
              · simp }
        exact (Fintype.card_congr e2).trans Fintype.card_bool
      · rw [if_neg hpow]
        have hnsq : ¬ IsSquare a := by
          intro h
          apply hpow
          have := (FiniteField.isSquare_iff hchar ha0).mp h
          rwa [ZMod.card] at this
        have : IsEmpty { y : ZMod q // y ^ 2 = a } :=
          ⟨fun ⟨y, hy⟩ => hnsq ⟨y, by rw [← sq]; exact hy.symm⟩⟩
        exact Fintype.card_eq_zero
  have heval_rem : ∀ (r₁ r₂ b₁ b₀ : ZMod q),
      let s₁ := r₁ + r₂
      let s₂ := r₁ * r₂
      let rem₁ := (5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20) -
        (b₁ ^ 2 * s₁ + 2 * b₁ * b₀)
      let rem₀ := (-5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25) -
        (b₀ ^ 2 - b₁ ^ 2 * s₂)
      evalF45Mod q r₁ - (b₁ * r₁ + b₀) ^ 2 = rem₁ * r₁ + rem₀ ∧
      evalF45Mod q r₂ - (b₁ * r₂ + b₀) ^ 2 = rem₁ * r₂ + rem₀ := by
    intro r₁ r₂ b₁ b₀
    refine ⟨?_, ?_⟩ <;> (dsimp only [evalF45Mod]; ring)
  let Base := { p : Fin q × Fin q // p.1 < p.2 }
  let Target := Σ p : Base,
    { y₁ : ZMod q // y₁ ^ 2 = evalF45Mod q (p.1.1.val : ZMod q) } ×
    { y₂ : ZMod q // y₂ ^ 2 = evalF45Mod q (p.1.2.val : ZMod q) }
  let Src := { t : ZMod q × ZMod q × ZMod q × ZMod q //
    t.1 ^ 2 - 4 * t.2.1 ≠ 0 ∧ IsSquare (t.1 ^ 2 - 4 * t.2.1) ∧
    t.2.2.1 ^ 2 * t.1 + 2 * t.2.2.1 * t.2.2.2 =
      5 * t.1 ^ 4 - 15 * t.1 ^ 2 * t.2.1 - 25 * t.1 ^ 2 + 5 * t.2.1 ^ 2 + 25 * t.2.1 + 20 ∧
    t.2.2.2 ^ 2 - t.2.2.1 ^ 2 * t.2.1 =
      -5 * t.1 ^ 3 * t.2.1 + 10 * t.1 * t.2.1 ^ 2 + 25 * t.1 * t.2.1 + 25 }
  have hpair_ne : ∀ p : Base, ((p.1.1.val : ZMod q) ≠ (p.1.2.val : ZMod q)) := by
    intro ⟨⟨u₁, u₂⟩, hlt⟩ h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_cast_of_lt u₁.isLt, ZMod.val_cast_of_lt u₂.isLt] at hv
    exact (ne_of_lt hlt) (Fin.ext hv)
  let toBase : ∀ (s₁ s₂ : ZMod q), s₁ ^ 2 - 4 * s₂ ≠ 0 → IsSquare (s₁ ^ 2 - 4 * s₂) → Base :=
    fun s₁ s₂ hΔ hsq =>
      let w := Classical.choose hsq
      let a := (s₁ - w) / 2
      let b := (s₁ + w) / 2
      let fa : Fin q := ⟨a.val, ZMod.val_lt a⟩
      let fb : Fin q := ⟨b.val, ZMod.val_lt b⟩
      if hlt : fa < fb then ⟨(fa, fb), hlt⟩
      else ⟨(fb, fa), by
        have hw_mul : s₁ ^ 2 - 4 * s₂ = w * w := Classical.choose_spec hsq
        have hw_ne : w ≠ 0 := fun h0 => hΔ (by rw [hw_mul, h0, mul_zero])
        have hsub : b - a = w := by dsimp only [a, b]; field_simp [h2]; ring
        have hab_ne : a ≠ b := fun h => hw_ne (by rw [← hsub, h, sub_self])
        have hfab_ne : fa ≠ fb := fun h => hab_ne (by
          have hval : a.val = b.val := congrArg Fin.val h
          rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, hval])
        exact (lt_or_gt_of_ne hfab_ne).resolve_left hlt⟩
  have htoBase_vieta : ∀ (s₁ s₂ : ZMod q) (hΔ : s₁ ^ 2 - 4 * s₂ ≠ 0)
      (hsq : IsSquare (s₁ ^ 2 - 4 * s₂)),
      let p := toBase s₁ s₂ hΔ hsq
      (p.1.1.val : ZMod q) + (p.1.2.val : ZMod q) = s₁ ∧
      (p.1.1.val : ZMod q) * (p.1.2.val : ZMod q) = s₂ := by
    intro s₁ s₂ hΔ hsq
    let w := Classical.choose hsq
    have hw_mul : s₁ ^ 2 - 4 * s₂ = w * w := Classical.choose_spec hsq
    have hw : w ^ 2 = s₁ ^ 2 - 4 * s₂ := by rw [sq, ← hw_mul]
    let a := (s₁ - w) / 2
    let b := (s₁ + w) / 2
    have hab_add : a + b = s₁ := by dsimp only [a, b]; field_simp [h2]; ring
    have hab_mul : a * b = s₂ := by dsimp only [a, b]; field_simp [h2]; linear_combination -hw
    let fa : Fin q := ⟨a.val, ZMod.val_lt a⟩
    let fb : Fin q := ⟨b.val, ZMod.val_lt b⟩
    dsimp only [toBase]
    split_ifs with hlt
    · simp only [ZMod.natCast_zmod_val]
      exact ⟨hab_add, hab_mul⟩
    · simp only [ZMod.natCast_zmod_val]
      exact ⟨by rw [add_comm]; exact hab_add, by rw [mul_comm]; exact hab_mul⟩
  have htoBase_inv : ∀ (p : Base)
      (hΔ : ((p.1.1.val : ZMod q) + (p.1.2.val : ZMod q)) ^ 2 -
        4 * ((p.1.1.val : ZMod q) * (p.1.2.val : ZMod q)) ≠ 0)
      (hsq : IsSquare (((p.1.1.val : ZMod q) + (p.1.2.val : ZMod q)) ^ 2 -
        4 * ((p.1.1.val : ZMod q) * (p.1.2.val : ZMod q)))),
      toBase ((p.1.1.val : ZMod q) + (p.1.2.val : ZMod q))
        ((p.1.1.val : ZMod q) * (p.1.2.val : ZMod q)) hΔ hsq = p := by
    rintro ⟨⟨u₁, u₂⟩, hlt⟩ hΔ hsq
    let r₁ : ZMod q := (u₁.val : ZMod q)
    let r₂ : ZMod q := (u₂.val : ZMod q)
    let w := Classical.choose hsq
    have hw_mul : (r₁ + r₂) ^ 2 - 4 * (r₁ * r₂) = w * w := Classical.choose_spec hsq
    have hw_sq : w ^ 2 = (r₁ - r₂) ^ 2 := by rw [sq, ← hw_mul]; ring
    have hfac : (w - (r₁ - r₂)) * (w + (r₁ - r₂)) = 0 := by linear_combination hw_sq
    dsimp only [toBase]
    rcases mul_eq_zero.mp hfac with hw1 | hw2
    · have hw_eq : w = r₁ - r₂ := sub_eq_zero.mp hw1
      have ha : (r₁ + r₂ - w) / 2 = r₂ := by rw [hw_eq]; field_simp [h2]; ring
      have hb : (r₁ + r₂ + w) / 2 = r₁ := by rw [hw_eq]; field_simp [h2]; ring
      have hfa : (⟨((r₁ + r₂ - w) / 2).val, ZMod.val_lt _⟩ : Fin q) = u₂ := by
        apply Fin.ext; dsimp only; rw [ha]; exact ZMod.val_cast_of_lt u₂.isLt
      have hfb : (⟨((r₁ + r₂ + w) / 2).val, ZMod.val_lt _⟩ : Fin q) = u₁ := by
        apply Fin.ext; dsimp only; rw [hb]; exact ZMod.val_cast_of_lt u₁.isLt
      have hnot : ¬ (⟨((r₁ + r₂ - w) / 2).val, ZMod.val_lt _⟩ : Fin q) <
          ⟨((r₁ + r₂ + w) / 2).val, ZMod.val_lt _⟩ := by
        rw [hfa, hfb]; exact not_lt.mpr (le_of_lt hlt)
      rw [dif_neg hnot]
      apply Subtype.ext
      exact Prod.ext hfb hfa
    · have hw_eq : w = -(r₁ - r₂) := eq_neg_of_add_eq_zero_left hw2
      have ha : (r₁ + r₂ - w) / 2 = r₁ := by rw [hw_eq]; field_simp [h2]; ring
      have hb : (r₁ + r₂ + w) / 2 = r₂ := by rw [hw_eq]; field_simp [h2]; ring
      have hfa : (⟨((r₁ + r₂ - w) / 2).val, ZMod.val_lt _⟩ : Fin q) = u₁ := by
        apply Fin.ext; dsimp only; rw [ha]; exact ZMod.val_cast_of_lt u₁.isLt
      have hfb : (⟨((r₁ + r₂ + w) / 2).val, ZMod.val_lt _⟩ : Fin q) = u₂ := by
        apply Fin.ext; dsimp only; rw [hb]; exact ZMod.val_cast_of_lt u₂.isLt
      have hyes : (⟨((r₁ + r₂ - w) / 2).val, ZMod.val_lt _⟩ : Fin q) <
          ⟨((r₁ + r₂ + w) / 2).val, ZMod.val_lt _⟩ := by
        rw [hfa, hfb]; exact hlt
      rw [dif_pos hyes]
      apply Subtype.ext
      exact Prod.ext hfa hfb
  let e : Src ≃ Target :=
    { toFun := fun ⟨⟨s₁, s₂, b₁, b₀⟩, hΔ, hsq, heq1, heq2⟩ =>
        let p := toBase s₁ s₂ hΔ hsq
        let hv := htoBase_vieta s₁ s₂ hΔ hsq
        let r₁ : ZMod q := (p.1.1.val : ZMod q)
        let r₂ : ZMod q := (p.1.2.val : ZMod q)
        ⟨p,
          ⟨b₁ * r₁ + b₀, by
            have hrem := (heval_rem r₁ r₂ b₁ b₀).1
            rw [hv.1, hv.2] at hrem
            linear_combination -hrem + r₁ * heq1 + heq2⟩,
          ⟨b₁ * r₂ + b₀, by
            have hrem := (heval_rem r₁ r₂ b₁ b₀).2
            rw [hv.1, hv.2] at hrem
            linear_combination -hrem + r₂ * heq1 + heq2⟩⟩
      invFun := fun ⟨p, ⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ =>
        let r₁ : ZMod q := (p.1.1.val : ZMod q)
        let r₂ : ZMod q := (p.1.2.val : ZMod q)
        let s₁ := r₁ + r₂
        let s₂ := r₁ * r₂
        let b₁ := (y₁ - y₂) / (r₁ - r₂)
        let b₀ := (r₁ * y₂ - r₂ * y₁) / (r₁ - r₂)
        have hdiff : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr (hpair_ne p)
        have hdisc : s₁ ^ 2 - 4 * s₂ = (r₁ - r₂) ^ 2 := by dsimp only [s₁, s₂]; ring
        have hb₁ : b₁ * r₁ + b₀ = y₁ := by dsimp only [b₁, b₀]; field_simp [hdiff]; ring
        have hb₂ : b₁ * r₂ + b₀ = y₂ := by dsimp only [b₁, b₀]; field_simp [hdiff]; ring
        have hrem12 := heval_rem r₁ r₂ b₁ b₀
        have h1 : ((5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20) -
            (b₁ ^ 2 * s₁ + 2 * b₁ * b₀)) * r₁ +
            ((-5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25) -
            (b₀ ^ 2 - b₁ ^ 2 * s₂)) = 0 := by
          have := hrem12.1
          rw [hb₁, hy₁, sub_self] at this
          exact this.symm
        have h2' : ((5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20) -
            (b₁ ^ 2 * s₁ + 2 * b₁ * b₀)) * r₂ +
            ((-5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25) -
            (b₀ ^ 2 - b₁ ^ 2 * s₂)) = 0 := by
          have := hrem12.2
          rw [hb₂, hy₂, sub_self] at this
          exact this.symm
        have hrem1 : (5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20) -
            (b₁ ^ 2 * s₁ + 2 * b₁ * b₀) = 0 := by
          have hmul : ((5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20) -
              (b₁ ^ 2 * s₁ + 2 * b₁ * b₀)) * (r₁ - r₂) = 0 := by
            linear_combination h1 - h2'
          exact (mul_eq_zero.mp hmul).resolve_right hdiff
        have hrem0 : (-5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25) -
            (b₀ ^ 2 - b₁ ^ 2 * s₂) = 0 := by
          linear_combination h1 - r₁ * hrem1
        ⟨(s₁, s₂, b₁, b₀),
          by rw [hdisc]; exact pow_ne_zero 2 hdiff,
          by rw [hdisc]; exact ⟨r₁ - r₂, sq _⟩,
          by linear_combination -hrem1,
          by linear_combination -hrem0⟩
      left_inv := fun ⟨⟨s₁, s₂, b₁, b₀⟩, hΔ, hsq, heq1, heq2⟩ => by
        apply Subtype.ext
        dsimp only
        have hv := htoBase_vieta s₁ s₂ hΔ hsq
        have hcalc : ∀ r₁ r₂ : ZMod q, r₁ - r₂ ≠ 0 →
            ((b₁ * r₁ + b₀) - (b₁ * r₂ + b₀)) / (r₁ - r₂) = b₁ ∧
            (r₁ * (b₁ * r₂ + b₀) - r₂ * (b₁ * r₁ + b₀)) / (r₁ - r₂) = b₀ := by
          intro r₁ r₂ hr
          exact ⟨by field_simp [hr]; ring, by field_simp [hr]; ring⟩
        have hc := hcalc _ _ (sub_ne_zero.mpr (hpair_ne (toBase s₁ s₂ hΔ hsq)))
        exact Prod.ext hv.1 (Prod.ext hv.2 (Prod.ext hc.1 hc.2))
      right_inv := fun ⟨p, ⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ => by
        dsimp only
        have hsigma_eq : ∀ (p' : Base) (hp : p' = p) (a₁ a₂ b₁ b₂ : ZMod q)
            (ha₁ : a₁ ^ 2 = evalF45Mod q (p'.1.1.val : ZMod q))
            (ha₂ : a₂ ^ 2 = evalF45Mod q (p'.1.2.val : ZMod q))
            (hb₁ : b₁ ^ 2 = evalF45Mod q (p.1.1.val : ZMod q))
            (hb₂ : b₂ ^ 2 = evalF45Mod q (p.1.2.val : ZMod q)),
            a₁ = b₁ → a₂ = b₂ →
            (⟨p', ⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩ : Target) = ⟨p, ⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩ := by
          rintro _ rfl _ _ _ _ _ _ _ _ rfl rfl; rfl
        have hdiff : (p.1.1.val : ZMod q) - (p.1.2.val : ZMod q) ≠ 0 :=
          sub_ne_zero.mpr (hpair_ne p)
        have hp_eq := htoBase_inv p
          (by
            have hdisc : ((p.1.1.val : ZMod q) + (p.1.2.val : ZMod q)) ^ 2 -
                4 * ((p.1.1.val : ZMod q) * (p.1.2.val : ZMod q)) =
                ((p.1.1.val : ZMod q) - (p.1.2.val : ZMod q)) ^ 2 := by ring
            rw [hdisc]; exact pow_ne_zero 2 hdiff)
          (by
            have hdisc : ((p.1.1.val : ZMod q) + (p.1.2.val : ZMod q)) ^ 2 -
                4 * ((p.1.1.val : ZMod q) * (p.1.2.val : ZMod q)) =
                ((p.1.1.val : ZMod q) - (p.1.2.val : ZMod q)) ^ 2 := by ring
            rw [hdisc]; exact ⟨(p.1.1.val : ZMod q) - (p.1.2.val : ZMod q), sq _⟩)
        refine hsigma_eq _ hp_eq _ _ _ _ _ _ _ _ ?_ ?_
        · rw [hp_eq]; field_simp [hdiff]; ring
        · rw [hp_eq]; field_simp [hdiff]; ring }
  change Fintype.card Src = _
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hfiber : ∀ p : Base,
      Fintype.card ({ y₁ : ZMod q // y₁ ^ 2 = evalF45Mod q (p.1.1.val : ZMod q) } ×
        { y₂ : ZMod q // y₂ ^ 2 = evalF45Mod q (p.1.2.val : ZMod q) }) =
      mumfordN1_45 q (p.1.1.val : ZMod q) * mumfordN1_45 q (p.1.2.val : ZMod q) := by
    intro p
    rw [Fintype.card_prod, hcard_sq, hcard_sq]
    rfl
  simp_rw [hfiber]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun p : Fin q × Fin q => p.1 < p.2))
    (by intro p; simp)
    (fun p => mumfordN1_45 q (p.1.val : ZMod q) * mumfordN1_45 q (p.2.val : ZMod q))]
  rw [Finset.sum_filter, Fintype.sum_prod_type]

end SingmastersConjecture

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
public import SingmastersConjecture.FourFive.Sieve.Defs

/-!
# Mordell–Weil Sieve Combinatorial Soundness (Pillar 6)

Proves `sieve45_comb_soundness`: soundness of the BST, M1-tree, walk, and M2 certificate
checkers used across Stages 1, 2A, and 2B.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
/-- Soundness of the pure-`ℕ` Mordell–Weil sieve combinatorial checkers. -/
theorem sieve45_comb_soundness : Sieve45CombSound :=
  by
  have sieve45_fNat_eq {α : Type} (n : Nat) (k : Nat → α) : sieve45FNat n k = k n := by
    cases n <;> rfl
  have sieve45_fDiv2_eq {α : Type} (d : Sieve45Div2) (k : Sieve45Div2 → α) :
      sieve45FDiv2 d k = k d := by
    rcases d with ⟨u1, u0, v1, v0⟩
    simp only [sieve45FDiv2, sieve45_fNat_eq]
  have sieve45_ne_of_beq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := by
    intro heq; subst heq; rw [Nat.beq_refl] at h; cases h
  have sieve45_beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
    cases hb : Nat.beq a b with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true hb) h
  have sieve45_div2Eq_eq (a b : Sieve45Div2) (h : sieve45Div2Eq a b = true) : a = b := by
    rcases a with ⟨a1, a0, b1, b0⟩
    rcases b with ⟨c1, c0, d1, d0⟩
    simp only [sieve45Div2Eq] at h
    cases h1 : Nat.beq a1 c1 <;> rw [h1] at h
    · cases h
    · cases h2 : Nat.beq a0 c0 <;> rw [h2] at h
      · cases h
      · cases h3 : Nat.beq b1 d1 <;> rw [h3] at h
        · cases h
        · rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2,
            Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h]
  have sieve45_divEq_eq (a b : Sieve45Div) (h : sieve45DivEq a b = true) : a = b := by
    rcases a with _ | (_ | (⟨a0, b0⟩ | a2)) <;> rcases b with _ | (_ | (⟨c0, d0⟩ | b2)) <;>
      simp only [sieve45DivEq] at h <;> try cases h
    · rfl
    · rfl
    · cases h1 : Nat.beq a0 c0 <;> rw [h1] at h
      · cases h
      · rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h]
    · rw [sieve45_div2Eq_eq _ _ h]
  have sieve45_canonical_ne_invalid (p : ℕ) (d : Sieve45Div)
      (h : sieve45DivCanonical p d = true) : d ≠ s45Invalid := by
    intro h0; rw [h0] at h; cases h
  have sieve45_add_invalid (p : ℕ) (x y : Sieve45Div) (h : x = s45Invalid ∨ y = s45Invalid) :
      sieve45Add p x y = s45Invalid := by
    rcases h with rfl | rfl
    · rfl
    · rcases x with _ | (_ | (_ | _)) <;> rfl
  have sieve45_neg_invalid (p : ℕ) (x : Sieve45Div) (h : x = s45Invalid) :
      sieve45DivNeg p x = s45Invalid := by
    subst h; rfl
  have sieve45_harleyWit_sentinel (p : ℕ) (d g : Sieve45Div2) (w : Nat)
      (h : d.1 = p) : (sieve45HarleyWit p d g w).1 = p := by
    simp [sieve45HarleyWit, h]
  have sieve45_step2_sentinel (p : ℕ) (g : Sieve45Div2) (b : Nat) (d : Sieve45Div2)
      (h : d.1 = p) : (sieve45Step2 p g b d).1 = p := by
    simp only [sieve45Step2, sieve45_fNat_eq, sieve45_fDiv2_eq]
    exact sieve45_harleyWit_sentinel p _ _ _ (sieve45_harleyWit_sentinel p _ _ _ h)
  have sieve45_step4_sentinel (p : ℕ) (g : Sieve45Div2) (b : Nat) (d : Sieve45Div2)
      (h : d.1 = p) : (sieve45Step4 p g b d).1 = p := by
    simp only [sieve45Step4, sieve45_fNat_eq, sieve45_fDiv2_eq]
    exact sieve45_step2_sentinel p _ _ _ (sieve45_step2_sentinel p _ _ _ h)
  have sieve45_step8_sentinel (p : ℕ) (g : Sieve45Div2) (b : Nat) (d : Sieve45Div2)
      (h : d.1 = p) : (sieve45Step8 p g b d).1 = p := by
    simp only [sieve45Step8, sieve45_fNat_eq, sieve45_fDiv2_eq]
    exact sieve45_step4_sentinel p _ _ _ (sieve45_step4_sentinel p _ _ _ h)
  have sieve45_step16_sentinel (p : ℕ) (g : Sieve45Div2) (b : Nat) (d : Sieve45Div2)
      (h : d.1 = p) : (sieve45Step16 p g b d).1 = p := by
    simp only [sieve45Step16, sieve45_fNat_eq, sieve45_fDiv2_eq]
    exact sieve45_step8_sentinel p _ _ _ (sieve45_step8_sentinel p _ _ _ h)
  have sieve45_evalBlkTree_sentinel (p : ℕ) (g : Sieve45Div2) (t : Sieve45BlkTree) (d : Sieve45Div2)
      (h : d.1 = p) : (sieve45EvalBlkTree p g t d).1 = p := by
    induction t generalizing d with
    | nil => exact h
    | cons hd rest ih =>
      rcases hd with ⟨tag, b⟩
      simp only [sieve45EvalBlkTree, sieve45_fDiv2_eq]
      apply ih
      match tag with
      | 0 => exact sieve45_step16_sentinel p g b d h
      | 1 => exact sieve45_step8_sentinel p g b d h
      | 2 => exact sieve45_step4_sentinel p g b d h
      | 3 => exact sieve45_step2_sentinel p g b d h
      | n + 4 => exact sieve45_harleyWit_sentinel p d g b h
  have sieve45_deg2_ne_point (p : ℕ) [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
      (h2 : (2 : ZMod p) ≠ 0) (valid : Sieve45Div → Prop) (toJ : Sieve45Div →
        J45 (ZMod p)) (hM : Sieve45ArithModel p h2 valid toJ) (d : Sieve45Div2)
      (hd : valid (s45Div2ToDiv d)) :
      ∀ (x y : ZMod p) (hy : y ^ 2 = (curvePoly45 (ZMod p)).eval x)
        (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod p)).derivative.eval x ≠ 0),
        j45Point x y hy hs ≠ toJ (s45Div2ToDiv d) := by
    intro x y hy hs heq
    rw [← hM.2.2.2.1 x y hy hs] at heq
    have h1 := hM.2.2.2.2.2.1 (s45Deg1 x.val y.val) (s45Div2ToDiv d) (hM.2.2.1 x y hy) hd heq
    cases h1
  have sieve45_evalBlkTree_sound (p : ℕ) [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
      (h2 : (2 : ZMod p) ≠ 0) (valid : Sieve45Div → Prop) (toJ : Sieve45Div →
        J45 (ZMod p)) (hM : Sieve45ArithModel p h2 valid toJ)
      (g d : Sieve45Div2) (t : Sieve45BlkTree)
      (hg : valid (s45Div2ToDiv g)) (hd : valid (s45Div2ToDiv d))
      (hne : (sieve45EvalBlkTree p g t d).1 ≠ p) :
      valid (s45Div2ToDiv (sieve45EvalBlkTree p g t d)) ∧
      toJ (s45Div2ToDiv (sieve45EvalBlkTree p g t d)) =
        toJ (s45Div2ToDiv d) + (sieve45BlkTreeLen t : ℤ) • toJ (s45Div2ToDiv g) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ sieve45BlkTreeLen t →
        ∀ (x y : ZMod p) (hy : y ^ 2 = (curvePoly45 (ZMod p)).eval x)
          (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod p)).derivative.eval x ≠ 0),
          j45Point x y hy hs ≠ toJ (s45Div2ToDiv d) + (k : ℤ) • toJ (s45Div2ToDiv g) := by
    have h1 : ∀ (d0 : Sieve45Div2) (w : Nat), valid (s45Div2ToDiv d0) →
        (sieve45HarleyWit p d0 g w).1 ≠ p →
        valid (s45Div2ToDiv (sieve45HarleyWit p d0 g w)) ∧
        toJ (s45Div2ToDiv (sieve45HarleyWit p d0 g w)) = toJ (s45Div2ToDiv d0) +
          ((1 : ℕ) : ℤ) • toJ (s45Div2ToDiv g) ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ 1 →
          ∀ (x y : ZMod p) (hy : y ^ 2 = (curvePoly45 (ZMod p)).eval x)
            (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod p)).derivative.eval x ≠ 0),
            j45Point x y hy hs ≠ toJ (s45Div2ToDiv d0) + (k : ℤ) • toJ (s45Div2ToDiv g) := by
      intro d0 w hd0 hw
      rcases hM.2.2.2.2.2.2.2.2.2.1 d0 g w hd0 hg hw with ⟨hv, hj⟩
      refine ⟨hv, by simpa using hj, fun k hk1 hk2 x y hy hs => ?_⟩
      have hk : k = 1 := by omega
      subst hk; rw [Nat.cast_one, one_zsmul,
        ← hj]; exact sieve45_deg2_ne_point p h2 valid toJ hM _ hv x y hy hs
    have hcomb : ∀ {n1 n2 : ℕ} {f1 f2 : Sieve45Div2 → Sieve45Div2},
        (∀ d0, d0.1 = p → (f2 d0).1 = p) →
        (∀ d0, valid (s45Div2ToDiv d0) → (f1 d0).1 ≠ p →
          valid (s45Div2ToDiv (f1 d0)) ∧ toJ (s45Div2ToDiv (f1 d0)) =
            toJ (s45Div2ToDiv d0) + (n1 : ℤ) • toJ (s45Div2ToDiv g) ∧
          ∀ k : ℕ, 1 ≤ k → k ≤ n1 → ∀ (x y : ZMod p) hy hs,
            j45Point x y hy hs ≠ toJ (s45Div2ToDiv d0) + (k : ℤ) • toJ (s45Div2ToDiv g)) →
        (∀ d0, valid (s45Div2ToDiv d0) → (f2 d0).1 ≠ p →
          valid (s45Div2ToDiv (f2 d0)) ∧ toJ (s45Div2ToDiv (f2 d0)) =
            toJ (s45Div2ToDiv d0) + (n2 : ℤ) • toJ (s45Div2ToDiv g) ∧
          ∀ k : ℕ, 1 ≤ k → k ≤ n2 → ∀ (x y : ZMod p) hy hs,
            j45Point x y hy hs ≠ toJ (s45Div2ToDiv d0) + (k : ℤ) • toJ (s45Div2ToDiv g)) →
        ∀ d0, valid (s45Div2ToDiv d0) → (f2 (f1 d0)).1 ≠ p →
          valid (s45Div2ToDiv (f2 (f1 d0))) ∧
          toJ (s45Div2ToDiv (f2 (f1 d0))) = toJ (s45Div2ToDiv d0) + ((n1 +
            n2 : ℕ) : ℤ) • toJ (s45Div2ToDiv g) ∧
          ∀ k : ℕ, 1 ≤ k → k ≤ n1 + n2 → ∀ (x y : ZMod p) hy hs,
            j45Point x y hy hs ≠ toJ (s45Div2ToDiv d0) + (k : ℤ) • toJ (s45Div2ToDiv g) := by
      intro n1 n2 f1 f2 hsent hf1 hf2 d0 hd0 hne12
      have hne1 : (f1 d0).1 ≠ p := fun h0 => hne12 (hsent _ h0)
      rcases hf1 d0 hd0 hne1 with ⟨hv1, hj1, hpt1⟩
      rcases hf2 (f1 d0) hv1 hne12 with ⟨hv2, hj2, hpt2⟩
      refine ⟨hv2, ?_, fun k hk1 hk2 x y hy hs => ?_⟩
      · rw [hj2, hj1, Nat.cast_add, add_zsmul, add_assoc]
      · by_cases hle : k ≤ n1
        · exact hpt1 k hk1 hle x y hy hs
        · have h2' := hpt2 (k - n1) (by omega) (by omega) x y hy hs
          have hkeq : (k : ℤ) = (n1 : ℤ) + ((k - n1 : ℕ) : ℤ) := by omega
          rw [hkeq, add_zsmul, ← add_assoc, ← hj1]; exact h2'
    have h2s : ∀ b d0, valid (s45Div2ToDiv d0) → (sieve45Step2 p g b d0).1 ≠ p →
        valid (s45Div2ToDiv (sieve45Step2 p g b d0)) ∧
        toJ (s45Div2ToDiv (sieve45Step2 p g b d0)) = toJ (s45Div2ToDiv d0) +
          ((2 : ℕ) : ℤ) • toJ (s45Div2ToDiv g) ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ∀ (x y : ZMod p) hy hs,
          j45Point x y hy hs ≠ toJ (s45Div2ToDiv d0) + (k : ℤ) • toJ (s45Div2ToDiv g) := by
      intro b d0 hd0 hne0
      simp only [sieve45Step2, sieve45_fNat_eq, sieve45_fDiv2_eq] at hne0 ⊢
      exact hcomb (n1 := 1) (n2 := 1) (fun x hx => sieve45_harleyWit_sentinel p x g _ hx)
        (fun x hx hxn => h1 x _ hx hxn) (fun x hx hxn => h1 x _ hx hxn) d0 hd0 hne0
    have h4s : ∀ b d0, valid (s45Div2ToDiv d0) → (sieve45Step4 p g b d0).1 ≠ p →
        valid (s45Div2ToDiv (sieve45Step4 p g b d0)) ∧
        toJ (s45Div2ToDiv (sieve45Step4 p g b d0)) = toJ (s45Div2ToDiv d0) +
          ((4 : ℕ) : ℤ) • toJ (s45Div2ToDiv g) ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ∀ (x y : ZMod p) hy hs,
          j45Point x y hy hs ≠ toJ (s45Div2ToDiv d0) + (k : ℤ) • toJ (s45Div2ToDiv g) := by
      intro b d0 hd0 hne0
      simp only [sieve45Step4, sieve45_fNat_eq, sieve45_fDiv2_eq] at hne0 ⊢
      exact hcomb (n1 := 2) (n2 := 2) (fun x hx => sieve45_step2_sentinel p g _ x hx)
        (h2s _) (h2s _) d0 hd0 hne0
    have h8s : ∀ b d0, valid (s45Div2ToDiv d0) → (sieve45Step8 p g b d0).1 ≠ p →
        valid (s45Div2ToDiv (sieve45Step8 p g b d0)) ∧
        toJ (s45Div2ToDiv (sieve45Step8 p g b d0)) = toJ (s45Div2ToDiv d0) +
          ((8 : ℕ) : ℤ) • toJ (s45Div2ToDiv g) ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ 8 → ∀ (x y : ZMod p) hy hs,
          j45Point x y hy hs ≠ toJ (s45Div2ToDiv d0) + (k : ℤ) • toJ (s45Div2ToDiv g) := by
      intro b d0 hd0 hne0
      simp only [sieve45Step8, sieve45_fNat_eq, sieve45_fDiv2_eq] at hne0 ⊢
      exact hcomb (n1 := 4) (n2 := 4) (fun x hx => sieve45_step4_sentinel p g _ x hx)
        (h4s _) (h4s _) d0 hd0 hne0
    have h16s : ∀ b d0, valid (s45Div2ToDiv d0) → (sieve45Step16 p g b d0).1 ≠ p →
        valid (s45Div2ToDiv (sieve45Step16 p g b d0)) ∧
        toJ (s45Div2ToDiv (sieve45Step16 p g b d0)) = toJ (s45Div2ToDiv d0) +
          ((16 : ℕ) : ℤ) • toJ (s45Div2ToDiv g) ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ 16 → ∀ (x y : ZMod p) hy hs,
          j45Point x y hy hs ≠ toJ (s45Div2ToDiv d0) + (k : ℤ) • toJ (s45Div2ToDiv g) := by
      intro b d0 hd0 hne0
      simp only [sieve45Step16, sieve45_fNat_eq, sieve45_fDiv2_eq] at hne0 ⊢
      exact hcomb (n1 := 8) (n2 := 8) (fun x hx => sieve45_step8_sentinel p g _ x hx)
        (h8s _) (h8s _) d0 hd0 hne0
    induction t generalizing d with
    | nil =>
      refine ⟨hd, by simp [sieve45EvalBlkTree, sieve45BlkTreeLen],
          fun k hk1 hk2 => by simp [sieve45BlkTreeLen] at hk2; omega⟩
    | cons elem rest ih =>
      rcases elem with ⟨tag, b⟩
      simp only [sieve45EvalBlkTree, sieve45BlkTreeLen, sieve45_fDiv2_eq] at hne ⊢
      match tag with
      | 0 => exact hcomb (n1 := 16) (sieve45_evalBlkTree_sentinel p g rest) (h16s b) ih d hd hne
      | 1 => exact hcomb (n1 := 8) (sieve45_evalBlkTree_sentinel p g rest) (h8s b) ih d hd hne
      | 2 => exact hcomb (n1 := 4) (sieve45_evalBlkTree_sentinel p g rest) (h4s b) ih d hd hne
      | 3 => exact hcomb (n1 := 2) (sieve45_evalBlkTree_sentinel p g rest) (h2s b) ih d hd hne
      | n + 4 =>
        exact hcomb (n1 := 1) (sieve45_evalBlkTree_sentinel p g rest)
          (fun x hx hxn => h1 x b hx hxn) ih d hd hne
  have sieve45_nsmul_sound (p : ℕ) [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
      (h2 : (2 : ZMod p) ≠ 0) (valid : Sieve45Div → Prop) (toJ : Sieve45Div →
        J45 (ZMod p)) (hM : Sieve45ArithModel p h2 valid toJ)
      (n : ℕ) (hn : n < 2 ^ 128) (d : Sieve45Div) (hd : valid d)
      (hne : sieve45Nsmul p n d ≠ s45Invalid) :
      valid (sieve45Nsmul p n d) ∧ toJ (sieve45Nsmul p n d) = (n : ℕ) • toJ d := by
    have haux : ∀ fuel n' b' acc', n' < 2 ^ fuel → valid b' → valid acc' →
        sieve45NsmulAux p fuel n' b' acc' ≠ s45Invalid →
        valid (sieve45NsmulAux p fuel n' b' acc') ∧
        toJ (sieve45NsmulAux p fuel n' b' acc') = toJ acc' + n' • toJ b' := by
      intro fuel; induction fuel with
      | zero =>
        intro n' b' acc' hn' _ hacc _
        have h0 : n' = 0 := by omega
        subst h0; simp [sieve45NsmulAux, hacc]
      | succ f ih =>
        intro n' b' acc' hn' hb hacc hne'
        simp only [sieve45NsmulAux] at hne' ⊢
        cases hn0 : Nat.beq n' 0 with
        | true =>
          have h0 : n' = 0 := Nat.eq_of_beq_eq_true hn0
          subst h0; simp [hacc]
        | false =>
          rw [hn0] at hne'; dsimp only at hne' ⊢
          have haux_inv : ∀ f0 m0 x0 y0, m0 < 2 ^ f0 → m0 ≠ 0 →
              (x0 = s45Invalid ∨ y0 = s45Invalid) → sieve45NsmulAux p f0 m0 x0 y0 = s45Invalid := by
            intro f0; induction f0 with
            | zero => intro m0 _ _ hm0 hmne; omega
            | succ g ihg =>
              intro m0 x0 y0 hm0 hmne hxy
              have hmb : Nat.beq m0 0 = false := sieve45_beq_false_of_ne hmne
              simp only [sieve45NsmulAux, hmb]
              cases hd0 : Nat.beq (m0 / 2) 0 with
              | true =>
                have : m0 = 1 := by have := Nat.eq_of_beq_eq_true hd0; omega
                subst this; exact sieve45_add_invalid p _ _ hxy.symm
              | false =>
                have hm2_ne : m0 / 2 ≠ 0 := sieve45_ne_of_beq_false hd0
                have hm2_lt : m0 / 2 < 2 ^ g := by rw [pow_succ'] at hm0; omega
                apply ihg (m0 / 2) _ _ hm2_lt hm2_ne
                rcases hxy with rfl | rfl
                · left; exact sieve45_add_invalid p _ _ (Or.inl rfl)
                · right; cases Nat.beq (m0 % 2) 1
                  · rfl
                  · exact sieve45_add_invalid p _ _ (Or.inl rfl)
          have hhalf : n' / 2 < 2 ^ f := by rw [pow_succ'] at hn'; omega
          cases hdiv : Nat.beq (n' / 2) 0 with
          | true =>
            rw [hdiv] at hne'; dsimp only at hne' ⊢
            have h1 : n' = 1 := by
              have := Nat.eq_of_beq_eq_true hdiv
              have := sieve45_ne_of_beq_false hn0; omega
            subst h1
            rcases hM.2.2.2.2.2.2.2.2.1 acc' b' hacc hb hne' with ⟨hv, hj⟩
            exact ⟨hv, by simpa using hj⟩
          | false =>
            rw [hdiv] at hne'; dsimp only at hne' ⊢
            have hd_ne : n' / 2 ≠ 0 := sieve45_ne_of_beq_false hdiv
            have hb2_ne : sieve45Add p b' b' ≠ s45Invalid := fun h0 =>
              hne' (haux_inv f (n' / 2) _ _ hhalf hd_ne (Or.inl h0))
            rcases hM.2.2.2.2.2.2.2.2.1 b' b' hb hb hb2_ne with ⟨hvb2, hjb2⟩
            cases hmod : Nat.beq (n' % 2) 1 with
            | true =>
              rw [hmod] at hne'; dsimp only at hne' ⊢
              have hacc_ne : sieve45Add p acc' b' ≠ s45Invalid := fun h0 =>
                hne' (haux_inv f (n' / 2) _ _ hhalf hd_ne (Or.inr h0))
              rcases hM.2.2.2.2.2.2.2.2.1 acc' b' hacc hb hacc_ne with ⟨hv1, hj1⟩
              rcases ih (n' / 2) _ _ hhalf hvb2 hv1 hne' with ⟨hv_res, hj_res⟩
              refine ⟨hv_res, ?_⟩
              have hdiv_eq : n' = 2 * (n' / 2) + 1 := by have := Nat.eq_of_beq_eq_true hmod; omega
              rw [hj_res, hj1, hjb2, ← two_nsmul, ← mul_nsmul', mul_comm (n' / 2) 2]
              conv_rhs => rw [hdiv_eq, add_nsmul, one_nsmul]
              abel
            | false =>
              rw [hmod] at hne'; dsimp only at hne' ⊢
              rcases ih (n' / 2) _ _ hhalf hvb2 hacc hne' with ⟨hv_res, hj_res⟩
              refine ⟨hv_res, ?_⟩
              have hdiv_eq : n' = 2 * (n' / 2) := by have := sieve45_ne_of_beq_false hmod; omega
              rw [hj_res, hjb2, ← two_nsmul, ← mul_nsmul', mul_comm (n' / 2) 2]
              conv_rhs => rw [hdiv_eq]
    rcases haux 128 n d s45Zero hn hd hM.1 hne with ⟨hv, hj⟩
    simp only [sieve45Nsmul]
    exact ⟨hv, by rw [hj, hM.2.1, zero_add]⟩
  have sieve45_zsmul_sound (p : ℕ) [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
      (h2 : (2 : ZMod p) ≠ 0) (valid : Sieve45Div → Prop) (toJ : Sieve45Div →
        J45 (ZMod p)) (hM : Sieve45ArithModel p h2 valid toJ)
      (k : ℤ) (hk : k.natAbs < 2 ^ 128) (d : Sieve45Div) (hd : valid d)
      (hne : sieve45Zsmul p k d ≠ s45Invalid) :
      valid (sieve45Zsmul p k d) ∧ toJ (sieve45Zsmul p k d) = k • toJ d := by
    simp only [sieve45Zsmul] at hne ⊢
    split_ifs at hne ⊢ with h0
    · rcases sieve45_nsmul_sound p h2 valid toJ hM k.natAbs hk d hd hne with ⟨hv, hj⟩
      refine ⟨hv, ?_⟩
      rw [hj, ← natCast_zsmul, Int.natAbs_of_nonneg h0]
    · have hne' : sieve45Nsmul p k.natAbs d ≠ s45Invalid := fun hz =>
        hne (sieve45_neg_invalid p _ hz)
      rcases sieve45_nsmul_sound p h2 valid toJ hM k.natAbs hk d hd hne' with ⟨hv, hj⟩
      rcases hM.2.2.2.2.2.2.2.1 _ hv with ⟨hvn, hjn⟩
      refine ⟨hvn, ?_⟩
      rw [hjn, hj, ← natCast_zsmul, ← neg_zsmul]
      congr 1; omega
  have sieve45_linComb_sound (p : ℕ) [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
      (h2 : (2 : ZMod p) ≠ 0) (valid : Sieve45Div → Prop) (toJ : Sieve45Div →
        J45 (ZMod p)) (hM : Sieve45ArithModel p h2 valid toJ)
      (v0 v1 v2 v3 : ℤ)
      (hv0 : v0.natAbs < 2 ^ 128) (hv1 : v1.natAbs < 2 ^ 128)
      (hv2 : v2.natAbs < 2 ^ 128) (hv3 : v3.natAbs < 2 ^ 128)
      (hne : sieve45LinComb p v0 v1 v2 v3 ≠ s45Invalid) :
      valid (sieve45LinComb p v0 v1 v2 v3) ∧
      toJ (sieve45LinComb p v0 v1 v2 v3) =
        v0 • sieve45BasisModP p h2 0 + v1 • sieve45BasisModP p h2 1 +
        v2 • sieve45BasisModP p h2 2 + v3 • sieve45BasisModP p h2 3 := by
    unfold sieve45LinComb at hne ⊢
    have hl_ne : sieve45Add p (sieve45Zsmul p v0 (sieve45BasisDiv p 0)) (sieve45Zsmul p v1
        (sieve45BasisDiv p 1)) ≠ s45Invalid :=
      fun h => hne (sieve45_add_invalid p _ _ (Or.inl h))
    have hr_ne : sieve45Add p (sieve45Zsmul p v2 (sieve45BasisDiv p 2)) (sieve45Zsmul p v3
        (sieve45BasisDiv p 3)) ≠ s45Invalid :=
      fun h => hne (sieve45_add_invalid p _ _ (Or.inr h))
    have h0_ne : sieve45Zsmul p v0 (sieve45BasisDiv p 0) ≠ s45Invalid :=
      fun h => hl_ne (sieve45_add_invalid p _ _ (Or.inl h))
    have h1_ne : sieve45Zsmul p v1 (sieve45BasisDiv p 1) ≠ s45Invalid :=
      fun h => hl_ne (sieve45_add_invalid p _ _ (Or.inr h))
    have h2_ne : sieve45Zsmul p v2 (sieve45BasisDiv p 2) ≠ s45Invalid :=
      fun h => hr_ne (sieve45_add_invalid p _ _ (Or.inl h))
    have h3_ne : sieve45Zsmul p v3 (sieve45BasisDiv p 3) ≠ s45Invalid :=
      fun h => hr_ne (sieve45_add_invalid p _ _ (Or.inr h))
    rcases sieve45_zsmul_sound p h2 valid toJ hM v0 hv0 _ (hM.2.2.2.2.1 0).1 h0_ne with ⟨hvz0, hjz0⟩
    rcases sieve45_zsmul_sound p h2 valid toJ hM v1 hv1 _ (hM.2.2.2.2.1 1).1 h1_ne with ⟨hvz1, hjz1⟩
    rcases sieve45_zsmul_sound p h2 valid toJ hM v2 hv2 _ (hM.2.2.2.2.1 2).1 h2_ne with ⟨hvz2, hjz2⟩
    rcases sieve45_zsmul_sound p h2 valid toJ hM v3 hv3 _ (hM.2.2.2.2.1 3).1 h3_ne with ⟨hvz3, hjz3⟩
    rcases hM.2.2.2.2.2.2.2.2.1 _ _ hvz0 hvz1 hl_ne with ⟨hvl, hjl⟩
    rcases hM.2.2.2.2.2.2.2.2.1 _ _ hvz2 hvz3 hr_ne with ⟨hvr, hjr⟩
    rcases hM.2.2.2.2.2.2.2.2.1 _ _ hvl hvr hne with ⟨hvf, hjf⟩
    refine ⟨hvf, ?_⟩
    rw [hjf, hjl, hjr, hjz0, hjz1, hjz2, hjz3, (hM.2.2.2.2.1 0).2, (hM.2.2.2.2.1 1).2,
      (hM.2.2.2.2.1 2).2, (hM.2.2.2.2.1 3).2]
    abel
  have sieve45_notVp_sound (p inv5 : ℕ) [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
      (h2 : (2 : ZMod p) ≠ 0) (valid : Sieve45Div → Prop) (toJ : Sieve45Div →
        J45 (ZMod p)) (hM : Sieve45ArithModel p h2 valid toJ)
      (hinv5 : (5 * inv5) % p = 1) (d : Sieve45Div)
      (hd : valid d) (hnot : sieve45NotVp p inv5 d = true) :
      ∀ (x y W : ZMod p) (hy : y ^ 2 = (curvePoly45 (ZMod p)).eval x)
        (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod p)).derivative.eval x ≠ 0),
        j45Point x y hy hs = toJ d → W ^ 2 ≠ 4 * (5 : ZMod p)⁻¹ * y + 5 := by
    intro x y W hy hs heq hW
    rw [← hM.2.2.2.1 x y hy hs] at heq
    have hd_eq : s45Deg1 x.val y.val = d := hM.2.2.2.2.2.1 _ _ (hM.2.2.1 x y hy) hd heq
    subst hd_eq
    simp only [sieve45NotVp, Bool.not_eq_true'] at hnot
    have h5inv : (inv5 : ZMod p) = (5 : ZMod p)⁻¹ := by
      have h1 : (5 : ZMod p) * (inv5 : ZMod p) = 1 := by
        have := congrArg (Nat.cast : ℕ → ZMod p) hinv5
        simpa [ZMod.natCast_mod, Nat.cast_mul] using this
      exact eq_inv_of_mul_eq_one_right h1
    have hcast : (((4 * inv5 % p * y.val + 5) % p : Nat) : ZMod p) = 4 * (5 : ZMod p)⁻¹ * y + 5 :=
        by
      simp [ZMod.natCast_mod, h5inv]
    exact hM.2.2.2.2.2.2.2.2.2.2.1 _ hnot W (by rw [hcast]; exact hW)
  have sieve45_verifyWalk_sound (p inv5 q : ℕ) [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
      (h2 : (2 : ZMod p) ≠ 0) (valid : Sieve45Div → Prop) (toJ : Sieve45Div →
        J45 (ZMod p)) (hM : Sieve45ArithModel p h2 valid toJ)
      (hinv5 : (5 * inv5) % p = 1) (allowed : List Nat)
      (g2 : Sieve45Div2) (hg : valid (s45Div2ToDiv g2))
      (t0 : ℕ) (cur : Sieve45Div) (hcur : valid cur) (segs : List Sieve45WalkSeg)
      (hwalk : sieve45VerifyWalk p inv5 q allowed (s45Div2ToDiv g2) g2 t0 cur segs = true) :
      ∀ k : ℕ, 1 ≤ k → k ≤ sieve45WalkLen segs →
        allowed.any (Nat.beq ((t0 + k) % q)) = false →
        ∀ (x y W : ZMod p) (hy : y ^ 2 = (curvePoly45 (ZMod p)).eval x)
          (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod p)).derivative.eval x ≠ 0),
          j45Point x y hy hs = toJ cur + (k : ℤ) • toJ (s45Div2ToDiv g2) →
          W ^ 2 ≠ 4 * (5 : ZMod p)⁻¹ * y + 5 := by
    induction segs generalizing t0 cur with
    | nil => intro k hk1 hk2; simp [sieve45WalkLen] at hk2; omega
    | cons seg rest ih =>
      intro k hk1 hk2 hna x y W hy hs hpt
      simp only [sieve45WalkLen] at hk2
      rcases seg with ⟨tree, endD⟩ | ⟨isSkip, res⟩
      · simp only [sieve45VerifyWalk, sieve45WalkSegLen] at hwalk hk2
        rcases cur with _ | (_ | (_ | cur2))
        · cases hwalk
        · cases hwalk
        · cases hwalk
        · dsimp only at hwalk
          cases hchk : (Nat.blt endD.1 p && sieve45Div2Eq (sieve45EvalBlkTree p g2 tree cur2) endD)
            with
          | false => rw [hchk] at hwalk; cases hwalk
          | true =>
            rw [hchk] at hwalk
            simp only [Bool.and_eq_true] at hchk
            have hend_eq := sieve45_div2Eq_eq _ _ hchk.2
            have hend_lt : endD.1 < p := Nat.blt_eq.mp hchk.1
            have hne_p : (sieve45EvalBlkTree p g2 tree cur2).1 ≠ p := by
              rw [hend_eq]; exact ne_of_lt hend_lt
            rcases sieve45_evalBlkTree_sound p h2 valid toJ hM g2 cur2 tree hg hcur hne_p with
              ⟨hvend, hjend, hpts⟩
            rw [hend_eq] at hvend hjend
            by_cases hle : k ≤ sieve45BlkTreeLen tree
            · exact absurd hpt (hpts k hk1 hle x y hy hs)
            · have hrest := ih (t0 + sieve45BlkTreeLen tree) (s45Div2ToDiv endD) hvend hwalk
                (k - sieve45BlkTreeLen tree) (by omega) (by omega)
                (by rwa [show t0 + sieve45BlkTreeLen tree + (k - sieve45BlkTreeLen tree) =
                  t0 + k by omega])
              have hkeq : (k : ℤ) = (sieve45BlkTreeLen tree : ℤ) +
                  ((k - sieve45BlkTreeLen tree : ℕ) : ℤ) := by omega
              apply hrest x y W hy hs
              rw [hpt, hkeq, add_zsmul, ← add_assoc, ← hjend]
      · cases isSkip with
        | false =>
          simp only [sieve45VerifyWalk, sieve45WalkSegLen] at hwalk hk2
          cases hchk : (sieve45DivCanonical p res && sieve45DivEq (sieve45Add p cur (s45Div2ToDiv
            g2)) res && sieve45NotVp p inv5 res) with
          | false => rw [hchk] at hwalk; cases hwalk
          | true =>
            rw [hchk] at hwalk
            simp only [Bool.and_eq_true] at hchk
            have hres_eq := sieve45_divEq_eq _ _ hchk.1.2
            have hne_inv : sieve45Add p cur (s45Div2ToDiv g2) ≠ s45Invalid := by
              rw [hres_eq]; exact sieve45_canonical_ne_invalid p res hchk.1.1
            rcases hM.2.2.2.2.2.2.2.2.1 cur (s45Div2ToDiv g2) hcur hg hne_inv with ⟨hvres, hjres⟩
            rw [hres_eq] at hvres hjres
            by_cases hk_one : k = 1
            · subst hk_one; rw [Nat.cast_one, one_zsmul, ← hjres] at hpt
              exact sieve45_notVp_sound p inv5 h2 valid toJ hM hinv5 res hvres hchk.2 x y W hy hs
                  hpt
            · have hrest := ih (t0 + 1) res hvres hwalk (k - 1) (by omega) (by omega)
                (by rwa [show t0 + 1 + (k - 1) = t0 + k by omega])
              have hkeq : (k : ℤ) = 1 + ((k - 1 : ℕ) : ℤ) := by omega
              apply hrest x y W hy hs
              rw [hpt, hkeq, add_zsmul, one_zsmul, ← add_assoc, ← hjres]
        | true =>
          simp only [sieve45VerifyWalk, sieve45WalkSegLen] at hwalk hk2
          cases hchk : (allowed.any (Nat.beq ((t0 +
            1) % q)) && sieve45DivCanonical p res && sieve45DivEq (sieve45Add p cur (s45Div2ToDiv
            g2)) res) with
          | false => rw [hchk] at hwalk; cases hwalk
          | true =>
            rw [hchk] at hwalk
            simp only [Bool.and_eq_true] at hchk
            have hres_eq := sieve45_divEq_eq _ _ hchk.2
            have hne_inv : sieve45Add p cur (s45Div2ToDiv g2) ≠ s45Invalid := by
              rw [hres_eq]; exact sieve45_canonical_ne_invalid p res hchk.1.2
            rcases hM.2.2.2.2.2.2.2.2.1 cur (s45Div2ToDiv g2) hcur hg hne_inv with ⟨hvres, hjres⟩
            rw [hres_eq] at hvres hjres
            by_cases hk_one : k = 1
            · subst hk_one; rw [hchk.1.1] at hna; cases hna
            · have hrest := ih (t0 + 1) res hvres hwalk (k - 1) (by omega) (by omega)
                (by rwa [show t0 + 1 + (k - 1) = t0 + k by omega])
              have hkeq : (k : ℤ) = 1 + ((k - 1 : ℕ) : ℤ) := by omega
              apply hrest x y W hy hs
              rw [hpt, hkeq, add_zsmul, one_zsmul, ← add_assoc, ← hjres]
  have sieve45_m2_setup_sound (p B q_tot c0 c1 c2 c3 : ℕ) (i_gen : Fin 4) (g2 : Sieve45Div2)
      [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
      (valid : Sieve45Div → Prop) (toJ : Sieve45Div →
        J45 (ZMod p)) (hM : Sieve45ArithModel p h2 valid toJ)
      (hB : B < 2 ^ 128) (hqt : q_tot < 2 ^ 128)
      (hc0 : c0 < 2 ^ 128) (hc1 : c1 < 2 ^ 128) (hc2 : c2 < 2 ^ 128) (hc3 : c3 < 2 ^ 128)
      (hchk : sieve45M2SetupCheck p B q_tot c0 c1 c2 c3 i_gen g2 = true) :
      valid (s45Div2ToDiv g2) ∧
      (q_tot : ℤ) • toJ (s45Div2ToDiv g2) = 0 ∧
      (B : ℤ) • sieve45BasisModP p h2 0 = (c0 : ℤ) • toJ (s45Div2ToDiv g2) ∧
      (B : ℤ) • sieve45BasisModP p h2 1 = (c1 : ℤ) • toJ (s45Div2ToDiv g2) ∧
      (B : ℤ) • sieve45BasisModP p h2 2 = (c2 : ℤ) • toJ (s45Div2ToDiv g2) ∧
      (B : ℤ) • sieve45BasisModP p h2 3 = (c3 : ℤ) • toJ (s45Div2ToDiv g2) := by
    simp only [sieve45M2SetupCheck, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨hcan, hgen⟩, hord⟩, hb0⟩, hb1⟩, hb2⟩, hb3⟩
    have hgen_eq := sieve45_divEq_eq _ _ hgen
    have hgen_ne : sieve45Nsmul p B (sieve45BasisDiv p i_gen) ≠ s45Invalid := by
      rw [hgen_eq]; exact sieve45_canonical_ne_invalid p _ hcan
    have hvg : valid (s45Div2ToDiv g2) :=
        hgen_eq ▸ (sieve45_nsmul_sound p h2 valid toJ hM B hB _ (hM.2.2.2.2.1 i_gen).1 hgen_ne).1
    have hord_eq := sieve45_divEq_eq _ _ hord
    have hord_j : (q_tot : ℤ) • toJ (s45Div2ToDiv g2) = 0 := by
      have hne : sieve45Nsmul p q_tot (s45Div2ToDiv g2) ≠ s45Invalid := by
        rw [hord_eq]; intro h; cases h
      have hj := (sieve45_nsmul_sound p h2 valid toJ hM q_tot hqt _ hvg hne).2
      rw [hord_eq, hM.2.1] at hj; rw [natCast_zsmul, ← hj]
    have hbi : ∀ (i : Fin 4) (ci : ℕ), ci < 2 ^ 128 →
        sieve45M2BasisEq p B ci i g2 = true →
        (B : ℤ) • sieve45BasisModP p h2 i = (ci : ℤ) • toJ (s45Div2ToDiv g2) := by
      intro i ci hci hchk_i
      simp only [sieve45M2BasisEq, Bool.and_eq_true] at hchk_i
      have heq := sieve45_divEq_eq _ _ hchk_i.2
      have hrhs_ne : sieve45Nsmul p ci (s45Div2ToDiv g2) ≠ s45Invalid :=
        sieve45_canonical_ne_invalid p _ hchk_i.1
      have hlhs_ne : sieve45Nsmul p B (sieve45BasisDiv p i) ≠ s45Invalid := by
        rw [heq]; exact hrhs_ne
      have hjl := (sieve45_nsmul_sound p h2 valid toJ hM B hB _ (hM.2.2.2.2.1 i).1 hlhs_ne).2
      have hjr := (sieve45_nsmul_sound p h2 valid toJ hM ci hci _ hvg hrhs_ne).2
      rw [heq, hjr, (hM.2.2.2.2.1 i).2] at hjl
      rw [natCast_zsmul, natCast_zsmul, hjl]
    exact ⟨hvg, hord_j, hbi 0 c0 hc0 hb0, hbi 1 c1 hc1 hb1, hbi 2 c2 hc2 hb2, hbi 3 c3 hc3 hb3⟩
  have sieve45_m2_vec_sound (p inv5 B q q_tot c0 c1 c2 c3 : ℕ) (g2 : Sieve45Div2)
      [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
      (valid : Sieve45Div → Prop) (toJ : Sieve45Div →
        J45 (ZMod p)) (hM : Sieve45ArithModel p h2 valid toJ)
      (hinv5 : (5 * inv5) % p = 1) (hq_pos : 0 < q) (hqt_pos : 0 < q_tot) (hq_dvd : q ∣ q_tot)
      (hvg : valid (s45Div2ToDiv g2)) (hord : (q_tot : ℤ) • toJ (s45Div2ToDiv g2) = 0)
      (hb0 : (B : ℤ) • sieve45BasisModP p h2 0 = (c0 : ℤ) • toJ (s45Div2ToDiv g2))
      (hb1 : (B : ℤ) • sieve45BasisModP p h2 1 = (c1 : ℤ) • toJ (s45Div2ToDiv g2))
      (hb2 : (B : ℤ) • sieve45BasisModP p h2 2 = (c2 : ℤ) • toJ (s45Div2ToDiv g2))
      (hb3 : (B : ℤ) • sieve45BasisModP p h2 3 = (c3 : ℤ) • toJ (s45Div2ToDiv g2))
      (m v u : Fin 4 → ℤ) (hmu : m - v = (B : ℤ) • u)
      (hv0 : (v 0).natAbs < 2 ^ 128) (hv1 : (v 1).natAbs < 2 ^ 128)
      (hv2 : (v 2).natAbs < 2 ^ 128) (hv3 : (v 3).natAbs < 2 ^ 128)
      (hpt_ex : ∃ (x y W : ZMod p) (hy : y ^ 2 = (curvePoly45 (ZMod p)).eval x)
        (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod p)).derivative.eval x ≠ 0),
        j45Point x y hy hs =
          m 0 • sieve45BasisModP p h2 0 + m 1 • sieve45BasisModP p h2 1 +
          m 2 • sieve45BasisModP p h2 2 + m 3 • sieve45BasisModP p h2 3 ∧
        W ^ 2 = 4 * (5 : ZMod p)⁻¹ * y + 5)
      (allowed : List Nat) (startD : Sieve45Div) (segs : List Sieve45WalkSeg)
      (hlen : sieve45WalkLen segs = q_tot - 1)
      (hchk : sieve45M2VecCheck p inv5 q allowed g2 (v 0) (v 1) (v 2) (v 3) startD segs = true) :
      allowed.any (Nat.beq (((c0 : ℤ) * u 0 + (c1 : ℤ) * u 1 + (c2 : ℤ) * u 2 +
        (c3 : ℤ) * u 3) % (q : ℤ)).toNat) = true := by
    simp only [sieve45M2VecCheck, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨hcan, hst_eq_b⟩, h0ok⟩, hwalk⟩
    have hst_eq := sieve45_divEq_eq _ _ hst_eq_b
    have hst_ne : sieve45LinComb p (v 0) (v 1) (v 2) (v 3) ≠ s45Invalid := by
      rw [hst_eq]; exact sieve45_canonical_ne_invalid p _ hcan
    rcases sieve45_linComb_sound p h2 valid toJ hM (v 0) (v 1) (v 2) (v 3) hv0 hv1 hv2 hv3 hst_ne
        with ⟨hvs, hjs⟩
    rw [hst_eq] at hvs hjs
    rcases hpt_ex with ⟨x, y, W, hy, hs, hpt, hW⟩
    set L : ℤ := (c0 : ℤ) * u 0 + (c1 : ℤ) * u 1 + (c2 : ℤ) * u 2 + (c3 : ℤ) * u 3
    set k : ℕ := (L % (q_tot : ℤ)).toNat
    have hk_lt : k < q_tot := by
      have h1 : 0 ≤ L % (q_tot : ℤ) := Int.emod_nonneg L (by omega)
      have h2' : L % (q_tot : ℤ) < (q_tot : ℤ) := Int.emod_lt_of_pos L (by omega)
      omega
    have hk_cast : (k : ℤ) = L % (q_tot : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg L (by omega))
    have hL_smul : L • toJ (s45Div2ToDiv g2) = (k : ℤ) • toJ (s45Div2ToDiv g2) := by
      have hdiv : L = (q_tot : ℤ) * (L / (q_tot : ℤ)) + (k : ℤ) := by
        rw [hk_cast]; exact (Int.mul_ediv_add_emod L (q_tot : ℤ)).symm
      conv_lhs => rw [hdiv, add_zsmul, mul_comm (q_tot : ℤ), mul_zsmul, hord, smul_zero, zero_add]
    have hm_eq : ∀ i : Fin 4, m i = v i + (B : ℤ) * u i := fun i => by
      have hi := congrFun hmu i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
      omega
    have hpt_k : j45Point x y hy hs = toJ startD + (k : ℤ) • toJ (s45Div2ToDiv g2) := by
      rw [hpt, hjs, ← hL_smul, hm_eq 0, hm_eq 1, hm_eq 2, hm_eq 3]
      simp only [add_zsmul, mul_comm (B : ℤ), mul_zsmul, hb0, hb1, hb2, hb3]
      dsimp only [L]
      simp only [add_zsmul, mul_comm (c0 : ℤ), mul_comm (c1 : ℤ), mul_comm (c2 : ℤ),
          mul_comm (c3 : ℤ), mul_zsmul]
      abel
    have hk_mod_q : k % q = (L % (q : ℤ)).toNat := by
      have hq_z : (q : ℤ) ∣ (q_tot : ℤ) := Int.natCast_dvd_natCast.mpr hq_dvd
      have hmod_eq : (k : ℤ) % (q : ℤ) = L % (q : ℤ) := by
        rw [hk_cast, Int.emod_emod_of_dvd L hq_z]
      have hnonneg : 0 ≤ L % (q : ℤ) := Int.emod_nonneg L (by omega)
      have hcast : ((k % q : ℕ) : ℤ) = L % (q : ℤ) := by rw [Int.natCast_emod, hmod_eq]
      omega
    rw [← hk_mod_q]
    by_contra hfalse
    rw [Bool.not_eq_true] at hfalse
    by_cases hk0 : k = 0
    · rw [hk0, Nat.zero_mod] at hfalse
      rw [hfalse, Bool.false_or] at h0ok
      rw [hk0, Nat.cast_zero, zero_zsmul, add_zero] at hpt_k
      exact sieve45_notVp_sound p inv5 h2 valid toJ hM hinv5 startD hvs h0ok x y W hy hs hpt_k hW
    · have hno :=
        sieve45_verifyWalk_sound p inv5 q h2 valid toJ hM hinv5 allowed g2 hvg 0 startD hvs segs
        hwalk
        k (by omega) (by omega) (by simpa [Nat.zero_add] using hfalse) x y W hy hs hpt_k
      exact hno hW
  have sieve45_m2_vec_dvd (p inv5 B q q_tot c0 c1 c2 c3 : ℕ) (g2 : Sieve45Div2)
      [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
      (valid : Sieve45Div → Prop) (toJ : Sieve45Div →
        J45 (ZMod p)) (hM : Sieve45ArithModel p h2 valid toJ)
      (hinv5 : (5 * inv5) % p = 1) (hq_pos : 0 < q) (hqt_pos : 0 < q_tot) (hq_dvd : q ∣ q_tot)
      (hvg : valid (s45Div2ToDiv g2)) (hord : (q_tot : ℤ) • toJ (s45Div2ToDiv g2) = 0)
      (hb0 : (B : ℤ) • sieve45BasisModP p h2 0 = (c0 : ℤ) • toJ (s45Div2ToDiv g2))
      (hb1 : (B : ℤ) • sieve45BasisModP p h2 1 = (c1 : ℤ) • toJ (s45Div2ToDiv g2))
      (hb2 : (B : ℤ) • sieve45BasisModP p h2 2 = (c2 : ℤ) • toJ (s45Div2ToDiv g2))
      (hb3 : (B : ℤ) • sieve45BasisModP p h2 3 = (c3 : ℤ) • toJ (s45Div2ToDiv g2))
      (m v u : Fin 4 → ℤ) (hmu : m - v = (B : ℤ) • u)
      (hv0 : (v 0).natAbs < 2 ^ 128) (hv1 : (v 1).natAbs < 2 ^ 128)
      (hv2 : (v 2).natAbs < 2 ^ 128) (hv3 : (v 3).natAbs < 2 ^ 128)
      (hpt_ex : ∃ (x y W : ZMod p) (hy : y ^ 2 = (curvePoly45 (ZMod p)).eval x)
        (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod p)).derivative.eval x ≠ 0),
        j45Point x y hy hs =
          m 0 • sieve45BasisModP p h2 0 + m 1 • sieve45BasisModP p h2 1 +
          m 2 • sieve45BasisModP p h2 2 + m 3 • sieve45BasisModP p h2 3 ∧
        W ^ 2 = 4 * (5 : ZMod p)⁻¹ * y + 5)
      (startD : Sieve45Div) (segs : List Sieve45WalkSeg)
      (hlen : sieve45WalkLen segs = q_tot - 1)
      (hchk : sieve45M2VecCheck p inv5 q [0] g2 (v 0) (v 1) (v 2) (v 3) startD segs = true) :
      (q : ℤ) ∣ ((c0 : ℤ) * u 0 + (c1 : ℤ) * u 1 + (c2 : ℤ) * u 2 + (c3 : ℤ) * u 3) := by
    have hmem :=
        sieve45_m2_vec_sound p inv5 B q q_tot c0 c1 c2 c3 g2 h2 valid toJ hM hinv5 hq_pos hqt_pos
        hq_dvd
      hvg hord hb0 hb1 hb2 hb3 m v u hmu hv0 hv1 hv2 hv3 hpt_ex [0] startD segs hlen hchk
    simp only [List.any_cons, List.any_nil, Bool.or_false] at hmem
    have hzero : (((c0 : ℤ) * u 0 + (c1 : ℤ) * u 1 + (c2 : ℤ) * u 2 +
        (c3 : ℤ) * u 3) % (q : ℤ)).toNat = 0 :=
      Nat.eq_of_beq_eq_true hmem
    have hnonneg : 0 ≤ ((c0 : ℤ) * u 0 + (c1 : ℤ) * u 1 + (c2 : ℤ) * u 2 +
        (c3 : ℤ) * u 3) % (q : ℤ) :=
      Int.emod_nonneg _ (by omega)
    exact Int.dvd_of_emod_eq_zero (by omega)
  have sieve45_divPack_inj (p : ℕ) (d1 d2 : Sieve45Div)
      (h1 : sieve45DivCanonical p d1 = true) (h2 : sieve45DivCanonical p d2 = true)
      (heq : sieve45DivPack p d1 = sieve45DivPack p d2) : d1 = d2 := by
    have hdiv : ∀ a b c d : ℕ, a < p → c < p → a + p * b = c + p * d → a = c ∧ b = d := by
      intro a b c d ha hc h
      have hmod : (a + p * b) % p = (c + p * d) % p := congrArg (· % p) h
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
          Nat.mod_eq_of_lt hc] at hmod
      subst hmod
      have hp_pos : 0 < p := by omega
      exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hp_pos (by omega)⟩
    rcases d1 with _ | (_ | (⟨u0, v0⟩ | ⟨u1, u0, v1, v0⟩))
    · cases h1
    · rcases d2 with _ | (_ | (⟨_, _⟩ | ⟨_, _, _, _⟩))
      · cases h2
      · rfl
      · simp only [sieve45DivPack] at heq; omega
      · simp only [sieve45DivPack] at heq; omega
    · simp only [sieve45DivCanonical, Bool.and_eq_true, Nat.blt_eq] at h1
      rcases d2 with _ | (_ | (⟨u0', v0'⟩ | ⟨u1', u0', v1', v0'⟩))
      · cases h2
      · simp only [sieve45DivPack] at heq; omega
      · simp only [sieve45DivCanonical, Bool.and_eq_true, Nat.blt_eq] at h2
        simp only [sieve45DivPack] at heq
        rcases hdiv u0 v0 u0' v0' h1.1 h2.1 (by omega) with ⟨rfl, rfl⟩; rfl
      · simp only [sieve45DivCanonical, Bool.and_eq_true, Nat.blt_eq] at h2
        simp only [sieve45DivPack] at heq
        have : u0 + p * v0 < p * p := by nlinarith
        omega
    · simp only [sieve45DivCanonical, Bool.and_eq_true, Nat.blt_eq] at h1
      rcases d2 with _ | (_ | (⟨u0', v0'⟩ | ⟨u1', u0', v1', v0'⟩))
      · cases h2
      · simp only [sieve45DivPack] at heq; omega
      · simp only [sieve45DivCanonical, Bool.and_eq_true, Nat.blt_eq] at h2
        simp only [sieve45DivPack] at heq
        have : u0' + p * v0' < p * p := by nlinarith
        omega
      · simp only [sieve45DivCanonical, Bool.and_eq_true, Nat.blt_eq] at h2
        simp only [sieve45DivPack] at heq
        have hsub1 : u1 + p * (u0 + p * (v1 + p * v0)) = u1' + p * (u0' + p * (v1' + p * v0')) :=
            by omega
        rcases hdiv u1 (u0 + p * (v1 + p * v0)) u1' (u0' + p * (v1' +
            p * v0')) h1.1.1.1 h2.1.1.1 hsub1 with ⟨rfl, h'⟩
        rcases hdiv u0 (v1 + p * v0) u0' (v1' + p * v0') h1.1.1.2 h2.1.1.2 h' with ⟨rfl, h''⟩
        rcases hdiv v1 v0 v1' v0' h1.1.2 h2.1.2 h'' with ⟨rfl, rfl⟩
        rfl
  have sieve45_checkM1Tree_sound (p r inv5 : ℕ)
      [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
      (valid : Sieve45Div → Prop) (toJ : Sieve45Div →
        J45 (ZMod p)) (hM : Sieve45ArithModel p h2 valid toJ) (hr : r <
        2 ^ 128) (hinv5 : (5 * inv5) % p = 1)
      (wantIn : Bool) (bst : Sieve45NatBST) (x0 : ℕ) (ytree : Sieve45YTree)
      (hchk : sieve45CheckM1Tree p r inv5 wantIn bst x0 ytree = true) :
      ∀ (x y W : ZMod p) (hy : y ^ 2 = (curvePoly45 (ZMod p)).eval x)
        (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod p)).derivative.eval x ≠ 0),
        x0 ≤ x.val → x.val < x0 + sieve45YTreeLen ytree →
        W ^ 2 = 4 * (5 : ZMod p)⁻¹ * y + 5 →
        ∃ d : Sieve45Div, valid d ∧ toJ d = (r : ℕ) • j45Point x y hy hs ∧
          sieve45BSTMem bst (sieve45DivPack p d) = wantIn := by
    have hone : ∀ xn yn, xn < p → sieve45CheckM1One p r inv5 wantIn bst xn yn = true →
        ∀ (y W : ZMod p) (hy : y ^ 2 = (curvePoly45 (ZMod p)).eval (xn : ZMod p))
          (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod p)).derivative.eval (xn : ZMod p) ≠ 0),
          W ^ 2 = 4 * (5 : ZMod p)⁻¹ * y + 5 →
          ∃ d : Sieve45Div, valid d ∧ toJ d = (r : ℕ) • j45Point (xn : ZMod p) y hy hs ∧
            sieve45BSTMem bst (sieve45DivPack p d) = wantIn := by
      intro xn yn hxn h1 y W hy hs hW
      have h5inv : (inv5 : ZMod p) = (5 : ZMod p)⁻¹ := by
        have hc : (5 : ZMod p) * (inv5 : ZMod p) = 1 := by
          have := congrArg (Nat.cast : ℕ → ZMod p) hinv5; simpa [ZMod.natCast_mod,
              Nat.cast_mul] using this
        exact eq_inv_of_mul_eq_one_right hc
      have hbool_eq : ∀ a b : Bool, sieve45BoolEq a b = true → a = b := by
        intro a b h; cases a <;> cases b <;> first | rfl | cases h
      simp only [sieve45CheckM1One, sieve45_fNat_eq, Nat.blt_eq.mpr hxn] at h1
      set rhs := sieve45EvalF p xn
      have hrhs_z : (rhs : ZMod p) = (curvePoly45 (ZMod p)).eval (xn : ZMod p) :=
          hM.2.2.2.2.2.2.2.2.2.2.2 xn
      cases hr0 : Nat.beq rhs 0 with
      | true =>
        rw [hr0] at h1
        have hy0 : y = 0 := by
          have hrz : (rhs : ZMod p) = 0 := by rw [Nat.eq_of_beq_eq_true hr0]; simp
          rw [← hrhs_z, hrz] at hy; exact sq_eq_zero_iff.mp hy
        subst hy0
        cases hsq5 : sieve45IsSq p (5 % p) with
        | false =>
          have h5z : (((5 % p : Nat) : ZMod p)) = 4 * (5 : ZMod p)⁻¹ * 0 + 5 := by
            simp [ZMod.natCast_mod]
          exact absurd hW (by rw [← h5z]; exact hM.2.2.2.2.2.2.2.2.2.2.1 _ hsq5 W)
        | true =>
          rw [hsq5] at h1
          set d := sieve45Nsmul p r (s45Deg1 xn 0)
          cases hcan : sieve45DivCanonical p d with
          | false => rw [hcan] at h1; cases h1
          | true =>
            rw [hcan] at h1
            have hptv : valid (s45Deg1 xn 0) := by
              have := hM.2.2.1 (xn : ZMod p) 0 hy
              rwa [ZMod.val_natCast_of_lt hxn, ZMod.val_zero] at this
            rcases sieve45_nsmul_sound p h2 valid toJ hM r hr _ hptv (sieve45_canonical_ne_invalid p
                d hcan) with ⟨hvd, hjd⟩
            have hptj : toJ (s45Deg1 xn 0) = j45Point (xn : ZMod p) 0 hy hs := by
              have := hM.2.2.2.1 (xn : ZMod p) 0 hy hs
              rwa [ZMod.val_natCast_of_lt hxn, ZMod.val_zero] at this
            exact ⟨d, hvd, by rw [hjd, hptj], hbool_eq _ _ h1⟩
      | false =>
        rw [hr0] at h1
        cases hy0 : Nat.beq yn 0 with
        | true =>
          rw [hy0, Bool.not_eq_true'] at h1
          exact absurd (hy.trans hrhs_z.symm) (hM.2.2.2.2.2.2.2.2.2.2.1 rhs h1 y)
        | false =>
          rw [hy0] at h1
          cases hychk : (Nat.blt yn p && Nat.beq ((yn * yn) % p) rhs) with
          | false => rw [hychk] at h1; cases h1
          | true =>
            rw [hychk] at h1
            simp only [Bool.and_eq_true] at hychk
            have hyn_lt : yn < p := Nat.blt_eq.mp hychk.1
            have hyn_sq : (yn : ZMod p) ^ 2 = (curvePoly45 (ZMod p)).eval (xn : ZMod p) := by
              rw [← hrhs_z, ← Nat.eq_of_beq_eq_true hychk.2, ZMod.natCast_mod, Nat.cast_mul, sq]
            have hy_cases : y = (yn : ZMod p) ∨ y = -(yn : ZMod p) :=
                sq_eq_sq_iff_eq_or_eq_neg.mp (hy.trans hyn_sq.symm)
            have hpos_cast : (((4 * inv5 % p * yn + 5) % p : Nat) : ZMod p) =
                4 * (5 : ZMod p)⁻¹ * (yn : ZMod p) + 5 := by
              simp [ZMod.natCast_mod, h5inv]
            have hneg_cast : (((4 * inv5 % p * (p - yn) + 5) % p : Nat) : ZMod p) =
                4 * (5 : ZMod p)⁻¹ * (-(yn : ZMod p)) + 5 := by
              simp [ZMod.natCast_mod, h5inv, Nat.cast_sub (le_of_lt hyn_lt)]
            set okPos := sieve45IsSq p ((4 * inv5 % p * yn + 5) % p)
            set okNeg := sieve45IsSq p ((4 * inv5 % p * (p - yn) + 5) % p)
            have hok_or : okPos = true ∨ okNeg = true := by
              rcases hy_cases with rfl | rfl
              · left; by_contra hf; rw [Bool.not_eq_true] at hf
                exact hM.2.2.2.2.2.2.2.2.2.2.1 _ hf W (by rw [hpos_cast]; exact hW)
              · right; by_contra hf; rw [Bool.not_eq_true] at hf
                exact hM.2.2.2.2.2.2.2.2.2.2.1 _ hf W (by rw [hneg_cast]; exact hW)
            have hor_true : (okPos || okNeg) = true := by rcases hok_or with h | h <;> simp [h]
            rw [hor_true] at h1
            set d := sieve45Nsmul p r (s45Deg1 xn yn)
            cases hcan : sieve45DivCanonical p d with
            | false => rw [hcan] at h1; cases h1
            | true =>
              rw [hcan] at h1
              simp only [Bool.and_eq_true] at h1
              have hptv : valid (s45Deg1 xn yn) := by
                have := hM.2.2.1 (xn : ZMod p) (yn : ZMod p) hyn_sq
                rwa [ZMod.val_natCast_of_lt hxn, ZMod.val_natCast_of_lt hyn_lt] at this
              rcases sieve45_nsmul_sound p h2 valid toJ hM r hr _ hptv (sieve45_canonical_ne_invalid
                  p d hcan) with ⟨hvd, hjd⟩
              rcases hy_cases with rfl | rfl
              · have hpos_t : okPos = true := by
                  by_contra hf; rw [Bool.not_eq_true] at hf
                  exact hM.2.2.2.2.2.2.2.2.2.2.1 _ hf W (by rw [hpos_cast]; exact hW)
                have hc1 := h1.1; rw [if_pos hpos_t] at hc1
                have hptj : toJ (s45Deg1 xn yn) = j45Point (xn : ZMod p) (yn : ZMod p) hy hs := by
                  have := hM.2.2.2.1 (xn : ZMod p) (yn : ZMod p) hy hs
                  rwa [ZMod.val_natCast_of_lt hxn, ZMod.val_natCast_of_lt hyn_lt] at this
                exact ⟨d, hvd, by rw [hjd, hptj], hbool_eq _ _ hc1⟩
              · have hneg_t : okNeg = true := by
                  by_contra hf; rw [Bool.not_eq_true] at hf
                  exact hM.2.2.2.2.2.2.2.2.2.2.1 _ hf W (by rw [hneg_cast]; exact hW)
                have hc2 := h1.2; rw [if_pos hneg_t] at hc2
                rcases hM.2.2.2.2.2.2.2.1 d hvd with ⟨hvnd, hjnd⟩
                rcases hM.2.2.2.2.2.2.2.1 (s45Deg1 xn yn) hptv with ⟨hvnpt, hjnpt⟩
                have hneg_pt_eq : sieve45DivNeg p (s45Deg1 xn yn) =
                    s45Deg1 (xn : ZMod p).val (-(yn : ZMod p)).val := by
                  simp only [sieve45DivNeg, ZMod.val_natCast_of_lt hxn]
                  congr 3
                  have hyn_ne0 : yn ≠ 0 := sieve45_ne_of_beq_false hy0
                  have hneg_val : (-(yn : ZMod p)).val = p - yn := by
                    have hne : (yn : ZMod p) ≠ 0 :=
                        fun hz => hyn_ne0 (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff yn
                        p).mp hz) hyn_lt)
                    rw [ZMod.neg_val, if_neg hne, ZMod.val_natCast_of_lt hyn_lt]
                  rw [hneg_val, Nat.mod_eq_of_lt hyn_lt, Nat.mod_eq_of_lt (by omega)]
                have hptj : toJ (sieve45DivNeg p (s45Deg1 xn yn)) =
                    j45Point (xn : ZMod p) (-(yn : ZMod p)) hy hs := by
                  rw [hneg_pt_eq]; exact hM.2.2.2.1 (xn : ZMod p) (-(yn : ZMod p)) hy hs
                have hj_fin : toJ (sieve45DivNeg p d) =
                    (r : ℕ) • j45Point (xn : ZMod p) (-(yn : ZMod p)) hy hs := by
                  rw [hjnd, hjd, ← hptj, hjnpt, smul_neg]
                exact ⟨sieve45DivNeg p d, hvnd, hj_fin, hbool_eq _ _ hc2⟩
    have htree : ∀ (t : Sieve45YTree) (xa : ℕ),
        sieve45CheckM1Tree p r inv5 wantIn bst xa t = true →
        ∀ xn, xa ≤ xn → xn < xa + sieve45YTreeLen t →
          ∃ yn, sieve45CheckM1One p r inv5 wantIn bst xn yn = true := by
      have hk2 : ∀ xa b, sieve45CheckM1_2 p r inv5 wantIn bst xa b = true →
          ∀ xn, xa ≤ xn → xn < xa + 2 → ∃ yn, sieve45CheckM1One p r inv5 wantIn bst xn yn = true :=
            by
        intro xa b h xn hlo hhi; simp only [sieve45CheckM1_2, Bool.and_eq_true] at h
        by_cases hx : xn = xa
        · subst hx; exact ⟨_, h.1⟩
        · have : xn = xa + 1 := by omega
          subst this; exact ⟨_, h.2⟩
      have hk4 : ∀ xa b, sieve45CheckM1_4 p r inv5 wantIn bst xa b = true →
          ∀ xn, xa ≤ xn → xn < xa + 4 → ∃ yn, sieve45CheckM1One p r inv5 wantIn bst xn yn = true :=
            by
        intro xa b h xn hlo hhi; simp only [sieve45CheckM1_4, Bool.and_eq_true] at h
        by_cases hx : xn < xa + 2
        · exact hk2 xa _ h.1 xn hlo hx
        · exact hk2 (xa + 2) _ h.2 xn (by omega) (by omega)
      have hk8 : ∀ xa b, sieve45CheckM1_8 p r inv5 wantIn bst xa b = true →
          ∀ xn, xa ≤ xn → xn < xa + 8 → ∃ yn, sieve45CheckM1One p r inv5 wantIn bst xn yn = true :=
            by
        intro xa b h xn hlo hhi; simp only [sieve45CheckM1_8, Bool.and_eq_true] at h
        by_cases hx : xn < xa + 4
        · exact hk4 xa _ h.1 xn hlo hx
        · exact hk4 (xa + 4) _ h.2 xn (by omega) (by omega)
      have hk16 : ∀ xa b, sieve45CheckM1_16 p r inv5 wantIn bst xa b = true →
          ∀ xn, xa ≤ xn → xn < xa + 16 → ∃ yn, sieve45CheckM1One p r inv5 wantIn bst xn yn =
            true := by
        intro xa b h xn hlo hhi; simp only [sieve45CheckM1_16, Bool.and_eq_true] at h
        by_cases hx : xn < xa + 8
        · exact hk8 xa _ h.1 xn hlo hx
        · exact hk8 (xa + 8) _ h.2 xn (by omega) (by omega)
      intro t; induction t with
      | nil => intro xa _ xn hlo hhi; simp [sieve45YTreeLen] at hhi; omega
      | cons elem rest ih =>
        rcases elem with ⟨is16, val⟩
        cases is16 with
        | true =>
          intro xa h xn hlo hhi
          simp only [sieve45CheckM1Tree, Bool.and_eq_true, sieve45YTreeLen] at h hhi
          by_cases hx : xn < xa + 16
          · exact hk16 xa val h.1 xn hlo hx
          · exact ih (xa + 16) h.2 xn (by omega) (by omega)
        | false =>
          intro xa h xn hlo hhi
          simp only [sieve45CheckM1Tree, Bool.and_eq_true, sieve45YTreeLen] at h hhi
          by_cases hx : xn = xa
          · subst hx; exact ⟨val, h.1⟩
          · exact ih (xa + 1) h.2 xn (by omega) (by omega)
    intro x y W hy hs hlo hhi hW
    rcases htree ytree x0 hchk x.val hlo hhi with ⟨yn, hyn⟩
    have hxc : (x.val : ZMod p) = x := ZMod.natCast_zmod_val x
    have hy' : y ^ 2 = (curvePoly45 (ZMod p)).eval (x.val : ZMod p) := by rwa [hxc]
    have hs' : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod p)).derivative.eval (x.val : ZMod p) ≠ 0 := by
      rwa [hxc]
    rcases hone x.val yn x.val_lt hyn y W hy' hs' hW with ⟨d, hvd, hjd, hmem⟩
    refine ⟨d, hvd, ?_, hmem⟩
    rw [hjd]; congr 1; congr 1
  exact ⟨sieve45_divEq_eq,
     sieve45_canonical_ne_invalid,
     fun p _ _ h2 valid toJ hM n hn d hd hne => sieve45_nsmul_sound p h2 valid toJ hM n hn d hd hne,
     fun p _ _ h2 valid toJ hM k hk d hd hne => sieve45_zsmul_sound p h2 valid toJ hM k hk d hd hne,
     fun p _ _ h2 valid toJ hM v0 v1 v2 v3 h0 h1 h2v h3 hne =>
       sieve45_linComb_sound p h2 valid toJ hM v0 v1 v2 v3 h0 h1 h2v h3 hne,
     fun p B q_tot c0 c1 c2 c3 i_gen g2 _ _ h2 valid toJ hM hB hqt hc0 hc1 hc2 hc3 hchk =>
       sieve45_m2_setup_sound p B q_tot c0 c1 c2 c3 i_gen g2 h2 valid toJ hM hB hqt hc0 hc1 hc2 hc3
         hchk,
     fun p inv5 B q q_tot c0 c1 c2 c3 g2 _ _ h2 valid toJ hM hinv5 hq hqt hdvd hvg hord hb0 hb1 hb2
       hb3 m v u hmu hv0 hv1 hv2 hv3 hpt allowed startD segs hlen hchk =>
       sieve45_m2_vec_sound p inv5 B q q_tot c0 c1 c2 c3 g2 h2 valid toJ hM hinv5 hq hqt hdvd hvg
         hord hb0 hb1 hb2 hb3 m v u hmu hv0 hv1 hv2 hv3 hpt allowed startD segs hlen hchk,
     fun p inv5 B q q_tot c0 c1 c2 c3 g2 _ _ h2 valid toJ hM hinv5 hq hqt hdvd hvg hord hb0 hb1 hb2
       hb3 m v u hmu hv0 hv1 hv2 hv3 hpt startD segs hlen hchk =>
       sieve45_m2_vec_dvd p inv5 B q q_tot c0 c1 c2 c3 g2 h2 valid toJ hM hinv5 hq hqt hdvd hvg hord
         hb0 hb1 hb2 hb3 m v u hmu hv0 hv1 hv2 hv3 hpt startD segs hlen hchk,
     sieve45_divPack_inj,
     fun p r inv5 _ _ h2 valid toJ hM hr hinv5 wantIn bst x0 ytree hchk =>
       sieve45_checkM1Tree_sound p r inv5 h2 valid toJ hM hr hinv5 wantIn bst x0 ytree hchk⟩

end SingmastersConjecture

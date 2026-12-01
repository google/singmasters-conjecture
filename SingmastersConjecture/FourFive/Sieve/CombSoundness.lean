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

private theorem fNat_eq {α : Type} (n : Nat) (k : Nat → α) : sieve45FNat n k = k n := by
  cases n <;> rfl

private theorem fDiv2_eq {α : Type} (d : Sieve45Div2) (k : Sieve45Div2 → α) :
    sieve45FDiv2 d k = k d := by
  rcases d with ⟨_, _, _, _⟩; simp [sieve45FDiv2, fNat_eq]

private theorem ne_of_beq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := fun heq => by
  subst heq; rw [Nat.beq_refl] at h; cases h

private theorem beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

private theorem div2Eq_eq (a b : Sieve45Div2) (h : sieve45Div2Eq a b = true) : a = b := by
  rcases a with ⟨a1, a0, b1, b0⟩; rcases b with ⟨c1, c0, d1, d0⟩
  simp only [sieve45Div2Eq] at h
  cases h1 : Nat.beq a1 c1 <;> rw [h1] at h
  · cases h
  · cases h2 : Nat.beq a0 c0 <;> rw [h2] at h
    · cases h
    · cases h3 : Nat.beq b1 d1 <;> rw [h3] at h
      · cases h
      · rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2,
          Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h]

private theorem divEq_eq (a b : Sieve45Div) (h : sieve45DivEq a b = true) : a = b := by
  rcases a with _ | (_ | (⟨a0, b0⟩ | a2)) <;> rcases b with _ | (_ | (⟨c0, d0⟩ | b2)) <;>
    simp only [sieve45DivEq] at h <;> try cases h
  · rfl
  · rfl
  · cases h1 : Nat.beq a0 c0 <;> rw [h1] at h
    · cases h
    · rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h]
  · rw [div2Eq_eq _ _ h]

private theorem canonical_ne_invalid (p : ℕ) (d : Sieve45Div)
    (h : sieve45DivCanonical p d = true) : d ≠ s45Invalid := fun h0 => by rw [h0] at h; cases h

private theorem add_invalid (p : ℕ) (x y : Sieve45Div) (h : x = s45Invalid ∨ y = s45Invalid) :
    sieve45Add p x y = s45Invalid := by
  rcases h with rfl | rfl
  · rfl
  · rcases x with _ | (_ | (_ | _)) <;> rfl

private theorem inv5_eq_inv {p inv5 : ℕ} [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    (hinv5 : (5 * inv5) % p = 1) : (inv5 : ZMod p) = (5 : ZMod p)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by
    have := congrArg (Nat.cast : ℕ → ZMod p) hinv5; simpa [ZMod.natCast_mod, Nat.cast_mul])

private theorem deg2_ne_point (p : ℕ) [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    (h2 : (2 : ZMod p) ≠ 0) (valid : Sieve45Div → Prop) (toJ : Sieve45Div → J45 (ZMod p))
    (hM : Sieve45ArithModel p h2 valid toJ) (d : Sieve45Div2) (hd : valid (s45Div2ToDiv d))
    (x y : ZMod p) (hy : y ^ 2 = (curvePoly45 (ZMod p)).eval x)
    (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod p)).derivative.eval x ≠ 0) :
    j45Point x y hy hs ≠ toJ (s45Div2ToDiv d) := fun heq => by
  rw [← hM.2.2.2.1 x y hy hs] at heq
  cases hM.2.2.2.2.2.1 (s45Deg1 x.val y.val) (s45Div2ToDiv d) (hM.2.2.1 x y hy) hd heq

private theorem step_sentinel (p : ℕ) (g : Sieve45Div2) :
    (∀ w d, d.1 = p → (sieve45HarleyWit p d g w).1 = p) ∧
    (∀ b d, d.1 = p → (sieve45Step2 p g b d).1 = p) ∧
    (∀ b d, d.1 = p → (sieve45Step4 p g b d).1 = p) ∧
    (∀ b d, d.1 = p → (sieve45Step8 p g b d).1 = p) ∧
    (∀ b d, d.1 = p → (sieve45Step16 p g b d).1 = p) := by
  have hs1 : ∀ w d, d.1 = p → (sieve45HarleyWit p d g w).1 = p := fun _ _ h => by
    simp [sieve45HarleyWit, h]
  have hs2 : ∀ b d, d.1 = p → (sieve45Step2 p g b d).1 = p := fun _ _ h => by
    simp only [sieve45Step2, fNat_eq, fDiv2_eq]; exact hs1 _ _ (hs1 _ _ h)
  have hs4 : ∀ b d, d.1 = p → (sieve45Step4 p g b d).1 = p := fun _ _ h => by
    simp only [sieve45Step4, fNat_eq, fDiv2_eq]; exact hs2 _ _ (hs2 _ _ h)
  have hs8 : ∀ b d, d.1 = p → (sieve45Step8 p g b d).1 = p := fun _ _ h => by
    simp only [sieve45Step8, fNat_eq, fDiv2_eq]; exact hs4 _ _ (hs4 _ _ h)
  have hs16 : ∀ b d, d.1 = p → (sieve45Step16 p g b d).1 = p := fun _ _ h => by
    simp only [sieve45Step16, fNat_eq, fDiv2_eq]; exact hs8 _ _ (hs8 _ _ h)
  exact ⟨hs1, hs2, hs4, hs8, hs16⟩

private theorem evalBlkTree_sentinel (p : ℕ) (g : Sieve45Div2) :
    ∀ (t : Sieve45BlkTree) (d : Sieve45Div2), d.1 = p → (sieve45EvalBlkTree p g t d).1 = p := by
  rcases step_sentinel p g with ⟨hs1, hs2, hs4, hs8, hs16⟩
  intro t; induction t with
  | nil => exact fun _ h => h
  | cons hd rest ih =>
    rintro d h; rcases hd with ⟨tag, b⟩; simp only [sieve45EvalBlkTree, fDiv2_eq]; apply ih
    match tag with
    | 0 => exact hs16 b d h | 1 => exact hs8 b d h | 2 => exact hs4 b d h
    | 3 => exact hs2 b d h | _ + 4 => exact hs1 b d h

private theorem evalBlkTree_sound (p : ℕ) [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    (h2 : (2 : ZMod p) ≠ 0) (valid : Sieve45Div → Prop) (toJ : Sieve45Div → J45 (ZMod p))
    (hM : Sieve45ArithModel p h2 valid toJ) (g d : Sieve45Div2) (t : Sieve45BlkTree)
    (hg : valid (s45Div2ToDiv g)) (hd : valid (s45Div2ToDiv d))
    (hne : (sieve45EvalBlkTree p g t d).1 ≠ p) :
    valid (s45Div2ToDiv (sieve45EvalBlkTree p g t d)) ∧
    toJ (s45Div2ToDiv (sieve45EvalBlkTree p g t d)) =
      toJ (s45Div2ToDiv d) + (sieve45BlkTreeLen t : ℤ) • toJ (s45Div2ToDiv g) ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ sieve45BlkTreeLen t →
      ∀ (x y : ZMod p) (hy : y ^ 2 = (curvePoly45 (ZMod p)).eval x)
        (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod p)).derivative.eval x ≠ 0),
        j45Point x y hy hs ≠ toJ (s45Div2ToDiv d) + (k : ℤ) • toJ (s45Div2ToDiv g) := by
  rcases step_sentinel p g with ⟨hs1, hs2, hs4, hs8, _⟩
  let StepOk (n : ℕ) (f : Sieve45Div2 → Sieve45Div2) : Prop :=
    ∀ d0, valid (s45Div2ToDiv d0) → (f d0).1 ≠ p →
      valid (s45Div2ToDiv (f d0)) ∧
      toJ (s45Div2ToDiv (f d0)) = toJ (s45Div2ToDiv d0) + (n : ℤ) • toJ (s45Div2ToDiv g) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ (x y : ZMod p) hy hs,
        j45Point x y hy hs ≠ toJ (s45Div2ToDiv d0) + (k : ℤ) • toJ (s45Div2ToDiv g)
  have h1 : ∀ w, StepOk 1 (fun d0 => sieve45HarleyWit p d0 g w) := fun w d0 hd0 hw => by
    rcases hM.2.2.2.2.2.2.2.2.2.1 d0 g w hd0 hg hw with ⟨hv, hj⟩
    refine ⟨hv, by simpa using hj, fun k hk1 hk2 x y hy hs => ?_⟩
    obtain rfl : k = 1 := by omega
    rw [Nat.cast_one, one_zsmul, ← hj]; exact deg2_ne_point p h2 valid toJ hM _ hv x y hy hs
  have hcomb : ∀ {n1 n2} {f1 f2}, (∀ d0, d0.1 = p → (f2 d0).1 = p) →
      StepOk n1 f1 → StepOk n2 f2 → StepOk (n1 + n2) (f2 ∘ f1) := by
    intro n1 n2 f1 f2 hsent hf1 hf2 d0 hd0 hne12
    rcases hf1 d0 hd0 (fun h0 => hne12 (hsent _ h0)) with ⟨hv1, hj1, hpt1⟩
    rcases hf2 (f1 d0) hv1 hne12 with ⟨hv2, hj2, hpt2⟩
    refine ⟨hv2, by rw [Function.comp_apply, hj2, hj1, Nat.cast_add, add_zsmul, add_assoc],
      fun k hk1 hk2 x y hy hs => ?_⟩
    by_cases hle : k ≤ n1
    · exact hpt1 k hk1 hle x y hy hs
    · have h2' := hpt2 (k - n1) (by omega) (by omega) x y hy hs
      rw [show (k : ℤ) = (n1 : ℤ) + ((k - n1 : ℕ) : ℤ) by omega, add_zsmul, ← add_assoc, ← hj1]
      exact h2'
  have h2s : ∀ b, StepOk 2 (sieve45Step2 p g b) := fun b d0 hd0 hne0 => by
    simp only [sieve45Step2, fNat_eq, fDiv2_eq] at hne0 ⊢
    exact hcomb (hs1 _) (h1 _) (h1 _) _ hd0 hne0
  have h4s : ∀ b, StepOk 4 (sieve45Step4 p g b) := fun b d0 hd0 hne0 => by
    simp only [sieve45Step4, fNat_eq, fDiv2_eq] at hne0 ⊢
    exact hcomb (hs2 _) (h2s _) (h2s _) _ hd0 hne0
  have h8s : ∀ b, StepOk 8 (sieve45Step8 p g b) := fun b d0 hd0 hne0 => by
    simp only [sieve45Step8, fNat_eq, fDiv2_eq] at hne0 ⊢
    exact hcomb (hs4 _) (h4s _) (h4s _) _ hd0 hne0
  have h16s : ∀ b, StepOk 16 (sieve45Step16 p g b) := fun b d0 hd0 hne0 => by
    simp only [sieve45Step16, fNat_eq, fDiv2_eq] at hne0 ⊢
    exact hcomb (hs8 _) (h8s _) (h8s _) _ hd0 hne0
  revert d hd hne; induction t with
  | nil =>
    exact fun d hd _ => ⟨hd, by simp [sieve45EvalBlkTree, sieve45BlkTreeLen],
      fun k hk1 hk2 => by simp [sieve45BlkTreeLen] at hk2; omega⟩
  | cons elem rest ih =>
    intro d hd hne; rcases elem with ⟨tag, b⟩
    simp only [sieve45EvalBlkTree, sieve45BlkTreeLen, fDiv2_eq] at hne ⊢
    match tag with
    | 0 => exact hcomb (evalBlkTree_sentinel p g rest) (h16s b) ih d hd hne
    | 1 => exact hcomb (evalBlkTree_sentinel p g rest) (h8s b) ih d hd hne
    | 2 => exact hcomb (evalBlkTree_sentinel p g rest) (h4s b) ih d hd hne
    | 3 => exact hcomb (evalBlkTree_sentinel p g rest) (h2s b) ih d hd hne
    | _ + 4 => exact hcomb (evalBlkTree_sentinel p g rest) (h1 b) ih d hd hne

private theorem nsmul_sound (p : ℕ) [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (valid : Sieve45Div → Prop) (toJ : Sieve45Div → J45 (ZMod p))
    (hM : Sieve45ArithModel p h2 valid toJ) (n : ℕ) (hn : n < 2 ^ 128) (d : Sieve45Div)
    (hd : valid d) (hne : sieve45Nsmul p n d ≠ s45Invalid) :
    valid (sieve45Nsmul p n d) ∧ toJ (sieve45Nsmul p n d) = (n : ℕ) • toJ d := by
  have haux_inv : ∀ f0 m0 x0 y0, m0 < 2 ^ f0 → m0 ≠ 0 → (x0 = s45Invalid ∨ y0 = s45Invalid) →
      sieve45NsmulAux p f0 m0 x0 y0 = s45Invalid := by
    intro f0; induction f0 with
    | zero => intro m0 _ _ hm0 hmne; omega
    | succ g ihg =>
      intro m0 x0 y0 hm0 hmne hxy; simp only [sieve45NsmulAux, beq_false_of_ne hmne]
      cases hd0 : Nat.beq (m0 / 2) 0 with
      | true =>
        obtain rfl : m0 = 1 := by have := Nat.eq_of_beq_eq_true hd0; omega
        exact add_invalid p _ _ hxy.symm
      | false =>
        apply ihg (m0 / 2) _ _ (by rw [pow_succ'] at hm0; omega) (ne_of_beq_false hd0)
        rcases hxy with rfl | rfl
        · exact Or.inl (add_invalid p _ _ (Or.inl rfl))
        · cases Nat.beq (m0 % 2) 1
          · exact Or.inr rfl
          · exact Or.inr (add_invalid p _ _ (Or.inl rfl))
  have haux : ∀ fuel n' b' acc', n' < 2 ^ fuel → valid b' → valid acc' →
      sieve45NsmulAux p fuel n' b' acc' ≠ s45Invalid →
      valid (sieve45NsmulAux p fuel n' b' acc') ∧
      toJ (sieve45NsmulAux p fuel n' b' acc') = toJ acc' + n' • toJ b' := by
    intro fuel; induction fuel with
    | zero =>
      intro n' _ acc' hn' _ hacc _; obtain rfl : n' = 0 := by omega
      simp [sieve45NsmulAux, hacc]
    | succ f ih =>
      intro n' b' acc' hn' hb hacc hne'; simp only [sieve45NsmulAux] at hne' ⊢
      cases hn0 : Nat.beq n' 0 with
      | true => obtain rfl := Nat.eq_of_beq_eq_true hn0; simp [hacc]
      | false =>
        rw [hn0] at hne'; dsimp only at hne' ⊢
        have hhalf : n' / 2 < 2 ^ f := by rw [pow_succ'] at hn'; omega
        cases hdiv : Nat.beq (n' / 2) 0 with
        | true =>
          rw [hdiv] at hne'; dsimp only at hne' ⊢
          obtain rfl : n' = 1 := by
            have := Nat.eq_of_beq_eq_true hdiv; have := ne_of_beq_false hn0; omega
          rcases hM.2.2.2.2.2.2.2.2.1 acc' b' hacc hb hne' with ⟨hv, hj⟩
          exact ⟨hv, by simpa using hj⟩
        | false =>
          rw [hdiv] at hne'; dsimp only at hne' ⊢; have hd_ne := ne_of_beq_false hdiv
          have hb2_ne : sieve45Add p b' b' ≠ s45Invalid := fun h0 =>
            hne' (haux_inv f (n' / 2) _ _ hhalf hd_ne (Or.inl h0))
          rcases hM.2.2.2.2.2.2.2.2.1 b' b' hb hb hb2_ne with ⟨hvb2, hjb2⟩
          cases hmod : Nat.beq (n' % 2) 1 with
          | true =>
            rw [hmod] at hne'; dsimp only at hne' ⊢
            rcases hM.2.2.2.2.2.2.2.2.1 acc' b' hacc hb (fun h0 =>
              hne' (haux_inv f (n' / 2) _ _ hhalf hd_ne (Or.inr h0))) with ⟨hv1, hj1⟩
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
            have hdiv_eq : n' = 2 * (n' / 2) := by have := ne_of_beq_false hmod; omega
            rw [hj_res, hjb2, ← two_nsmul, ← mul_nsmul', mul_comm (n' / 2) 2]
            conv_rhs => rw [hdiv_eq]
  rcases haux 128 n d s45Zero hn hd hM.1 hne with ⟨hv, hj⟩
  exact ⟨hv, by simp only [sieve45Nsmul]; rw [hj, hM.2.1, zero_add]⟩

private theorem zsmul_sound (p : ℕ) [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (valid : Sieve45Div → Prop) (toJ : Sieve45Div → J45 (ZMod p))
    (hM : Sieve45ArithModel p h2 valid toJ) (k : ℤ) (hk : k.natAbs < 2 ^ 128) (d : Sieve45Div)
    (hd : valid d) (hne : sieve45Zsmul p k d ≠ s45Invalid) :
    valid (sieve45Zsmul p k d) ∧ toJ (sieve45Zsmul p k d) = k • toJ d := by
  simp only [sieve45Zsmul] at hne ⊢
  split_ifs at hne ⊢ with h0
  · rcases nsmul_sound p h2 valid toJ hM k.natAbs hk d hd hne with ⟨hv, hj⟩
    exact ⟨hv, by rw [hj, ← natCast_zsmul, Int.natAbs_of_nonneg h0]⟩
  · have hne' : sieve45Nsmul p k.natAbs d ≠ s45Invalid := fun hz => hne (by rw [hz]; rfl)
    rcases nsmul_sound p h2 valid toJ hM k.natAbs hk d hd hne' with ⟨hv, hj⟩
    rcases hM.2.2.2.2.2.2.2.1 _ hv with ⟨hvn, hjn⟩
    exact ⟨hvn, by rw [hjn, hj, ← natCast_zsmul, ← neg_zsmul]; congr 1; omega⟩

private theorem linComb_sound (p : ℕ) [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    (h2 : (2 : ZMod p) ≠ 0) (valid : Sieve45Div → Prop) (toJ : Sieve45Div → J45 (ZMod p))
    (hM : Sieve45ArithModel p h2 valid toJ) (v0 v1 v2 v3 : ℤ)
    (hv0 : v0.natAbs < 2 ^ 128) (hv1 : v1.natAbs < 2 ^ 128)
    (hv2 : v2.natAbs < 2 ^ 128) (hv3 : v3.natAbs < 2 ^ 128)
    (hne : sieve45LinComb p v0 v1 v2 v3 ≠ s45Invalid) :
    valid (sieve45LinComb p v0 v1 v2 v3) ∧
    toJ (sieve45LinComb p v0 v1 v2 v3) =
      v0 • sieve45BasisModP p h2 0 + v1 • sieve45BasisModP p h2 1 +
      v2 • sieve45BasisModP p h2 2 + v3 • sieve45BasisModP p h2 3 := by
  unfold sieve45LinComb at hne ⊢
  have hl_ne : sieve45Add p (sieve45Zsmul p v0 (sieve45BasisDiv p 0))
      (sieve45Zsmul p v1 (sieve45BasisDiv p 1)) ≠ s45Invalid := fun h =>
    hne (add_invalid p _ _ (Or.inl h))
  have hr_ne : sieve45Add p (sieve45Zsmul p v2 (sieve45BasisDiv p 2))
      (sieve45Zsmul p v3 (sieve45BasisDiv p 3)) ≠ s45Invalid := fun h =>
    hne (add_invalid p _ _ (Or.inr h))
  rcases zsmul_sound p h2 valid toJ hM v0 hv0 _ (hM.2.2.2.2.1 0).1
    (fun h => hl_ne (add_invalid p _ _ (Or.inl h))) with ⟨hvz0, hjz0⟩
  rcases zsmul_sound p h2 valid toJ hM v1 hv1 _ (hM.2.2.2.2.1 1).1
    (fun h => hl_ne (add_invalid p _ _ (Or.inr h))) with ⟨hvz1, hjz1⟩
  rcases zsmul_sound p h2 valid toJ hM v2 hv2 _ (hM.2.2.2.2.1 2).1
    (fun h => hr_ne (add_invalid p _ _ (Or.inl h))) with ⟨hvz2, hjz2⟩
  rcases zsmul_sound p h2 valid toJ hM v3 hv3 _ (hM.2.2.2.2.1 3).1
    (fun h => hr_ne (add_invalid p _ _ (Or.inr h))) with ⟨hvz3, hjz3⟩
  rcases hM.2.2.2.2.2.2.2.2.1 _ _ hvz0 hvz1 hl_ne with ⟨hvl, hjl⟩
  rcases hM.2.2.2.2.2.2.2.2.1 _ _ hvz2 hvz3 hr_ne with ⟨hvr, hjr⟩
  rcases hM.2.2.2.2.2.2.2.2.1 _ _ hvl hvr hne with ⟨hvf, hjf⟩
  exact ⟨hvf, by
    rw [hjf, hjl, hjr, hjz0, hjz1, hjz2, hjz3, (hM.2.2.2.2.1 0).2, (hM.2.2.2.2.1 1).2,
      (hM.2.2.2.2.1 2).2, (hM.2.2.2.2.1 3).2]; abel⟩

private theorem notVp_sound (p inv5 : ℕ) [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    (h2 : (2 : ZMod p) ≠ 0) (valid : Sieve45Div → Prop) (toJ : Sieve45Div → J45 (ZMod p))
    (hM : Sieve45ArithModel p h2 valid toJ) (hinv5 : (5 * inv5) % p = 1) (d : Sieve45Div)
    (hd : valid d) (hnot : sieve45NotVp p inv5 d = true)
    (x y W : ZMod p) (hy : y ^ 2 = (curvePoly45 (ZMod p)).eval x)
    (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod p)).derivative.eval x ≠ 0)
    (heq : j45Point x y hy hs = toJ d) : W ^ 2 ≠ 4 * (5 : ZMod p)⁻¹ * y + 5 := fun hW => by
  rw [← hM.2.2.2.1 x y hy hs] at heq
  have hd_eq := hM.2.2.2.2.2.1 _ _ (hM.2.2.1 x y hy) hd heq; subst hd_eq
  simp only [sieve45NotVp, Bool.not_eq_true'] at hnot
  exact hM.2.2.2.2.2.2.2.2.2.2.1 _ hnot W (by
    rw [show (((4 * inv5 % p * y.val + 5) % p : Nat) : ZMod p) = 4 * (5 : ZMod p)⁻¹ * y + 5 by
      simp [ZMod.natCast_mod, inv5_eq_inv hinv5]]; exact hW)

private theorem verifyWalk_sound (p inv5 q : ℕ) [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    (h2 : (2 : ZMod p) ≠ 0) (valid : Sieve45Div → Prop) (toJ : Sieve45Div → J45 (ZMod p))
    (hM : Sieve45ArithModel p h2 valid toJ) (hinv5 : (5 * inv5) % p = 1) (allowed : List Nat)
    (g2 : Sieve45Div2) (hg : valid (s45Div2ToDiv g2)) (t0 : ℕ) (cur : Sieve45Div)
    (hcur : valid cur) (segs : List Sieve45WalkSeg)
    (hwalk : sieve45VerifyWalk p inv5 q allowed (s45Div2ToDiv g2) g2 t0 cur segs = true) :
    ∀ k : ℕ, 1 ≤ k → k ≤ sieve45WalkLen segs → allowed.any (Nat.beq ((t0 + k) % q)) = false →
      ∀ (x y W : ZMod p) (hy : y ^ 2 = (curvePoly45 (ZMod p)).eval x)
        (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod p)).derivative.eval x ≠ 0),
        j45Point x y hy hs = toJ cur + (k : ℤ) • toJ (s45Div2ToDiv g2) →
        W ^ 2 ≠ 4 * (5 : ZMod p)⁻¹ * y + 5 := by
  induction segs generalizing t0 cur with
  | nil => intro k hk1 hk2; simp [sieve45WalkLen] at hk2; omega
  | cons seg rest ih =>
    intro k hk1 hk2 hna x y W hy hs hpt; simp only [sieve45WalkLen] at hk2
    rcases seg with ⟨tree, endD⟩ | ⟨isSkip, res⟩
    · simp only [sieve45VerifyWalk, sieve45WalkSegLen] at hwalk hk2
      rcases cur with _ | (_ | (_ | cur2)) <;> try cases hwalk
      dsimp only at hwalk
      cases hchk : (Nat.blt endD.1 p && sieve45Div2Eq (sieve45EvalBlkTree p g2 tree cur2) endD)
      · rw [hchk] at hwalk; cases hwalk
      · rw [hchk] at hwalk; simp only [Bool.and_eq_true] at hchk
        have hend_eq := div2Eq_eq _ _ hchk.2
        rcases evalBlkTree_sound p h2 valid toJ hM g2 cur2 tree hg hcur
          (hend_eq ▸ ne_of_lt (Nat.blt_eq.mp hchk.1)) with ⟨hvend, hjend, hpts⟩
        rw [hend_eq] at hvend hjend
        by_cases hle : k ≤ sieve45BlkTreeLen tree
        · exact absurd hpt (hpts k hk1 hle x y hy hs)
        · have hrest := ih (t0 + sieve45BlkTreeLen tree) (s45Div2ToDiv endD) hvend hwalk
            (k - sieve45BlkTreeLen tree) (by omega) (by omega)
            (by rwa [show t0 + sieve45BlkTreeLen tree + (k - sieve45BlkTreeLen tree) =
              t0 + k by omega]) x y W hy hs
          apply hrest
          rw [hpt, show (k : ℤ) = (sieve45BlkTreeLen tree : ℤ) +
            ((k - sieve45BlkTreeLen tree : ℕ) : ℤ) by omega, add_zsmul, ← add_assoc, ← hjend]
    · simp only [sieve45VerifyWalk, sieve45WalkSegLen] at hwalk hk2
      have h1 : ∃ hvres : valid res, toJ res = toJ cur + toJ (s45Div2ToDiv g2) ∧
          (k = 1 → W ^ 2 ≠ 4 * (5 : ZMod p)⁻¹ * y + 5) ∧
          sieve45VerifyWalk p inv5 q allowed (s45Div2ToDiv g2) g2 (t0 + 1) res rest = true := by
        cases isSkip <;> dsimp only at hwalk
        · cases hchk : (sieve45DivCanonical p res &&
              sieve45DivEq (sieve45Add p cur (s45Div2ToDiv g2)) res &&
              sieve45NotVp p inv5 res)
          · rw [hchk] at hwalk; cases hwalk
          · rw [hchk] at hwalk; simp only [Bool.and_eq_true] at hchk
            have hres_eq := divEq_eq _ _ hchk.1.2
            rcases hM.2.2.2.2.2.2.2.2.1 cur (s45Div2ToDiv g2) hcur hg
              (hres_eq ▸ canonical_ne_invalid p res hchk.1.1) with ⟨hv, hj⟩
            rw [hres_eq] at hv hj
            refine ⟨hv, hj, fun hk1' => ?_, hwalk⟩
            subst hk1'; rw [Nat.cast_one, one_zsmul, ← hj] at hpt
            exact notVp_sound p inv5 h2 valid toJ hM hinv5 res hv hchk.2 x y W hy hs hpt
        · cases hchk : (allowed.any (Nat.beq ((t0 + 1) % q)) && sieve45DivCanonical p res &&
              sieve45DivEq (sieve45Add p cur (s45Div2ToDiv g2)) res)
          · rw [hchk] at hwalk; cases hwalk
          · rw [hchk] at hwalk; simp only [Bool.and_eq_true] at hchk
            have hres_eq := divEq_eq _ _ hchk.2
            rcases hM.2.2.2.2.2.2.2.2.1 cur (s45Div2ToDiv g2) hcur hg
              (hres_eq ▸ canonical_ne_invalid p res hchk.1.2) with ⟨hv, hj⟩
            rw [hres_eq] at hv hj
            refine ⟨hv, hj, fun hk1' => ?_, hwalk⟩; subst hk1'; rw [hchk.1.1] at hna; cases hna
      rcases h1 with ⟨hvres, hjres, hk1_fn, hwalk'⟩
      by_cases hk_one : k = 1
      · exact hk1_fn hk_one
      · have hrest := ih (t0 + 1) res hvres hwalk' (k - 1) (by omega) (by omega)
          (by rwa [show t0 + 1 + (k - 1) = t0 + k by omega]) x y W hy hs
        apply hrest
        rw [hpt, show (k : ℤ) = 1 + ((k - 1 : ℕ) : ℤ) by omega,
          add_zsmul, one_zsmul, ← add_assoc, ← hjres]

private theorem m2_setup_sound (p B q_tot c0 c1 c2 c3 : ℕ) (i_gen : Fin 4) (g2 : Sieve45Div2)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (valid : Sieve45Div → Prop) (toJ : Sieve45Div → J45 (ZMod p))
    (hM : Sieve45ArithModel p h2 valid toJ) (hB : B < 2 ^ 128) (hqt : q_tot < 2 ^ 128)
    (hc0 : c0 < 2 ^ 128) (hc1 : c1 < 2 ^ 128) (hc2 : c2 < 2 ^ 128) (hc3 : c3 < 2 ^ 128)
    (hchk : sieve45M2SetupCheck p B q_tot c0 c1 c2 c3 i_gen g2 = true) :
    valid (s45Div2ToDiv g2) ∧ (q_tot : ℤ) • toJ (s45Div2ToDiv g2) = 0 ∧
    (B : ℤ) • sieve45BasisModP p h2 0 = (c0 : ℤ) • toJ (s45Div2ToDiv g2) ∧
    (B : ℤ) • sieve45BasisModP p h2 1 = (c1 : ℤ) • toJ (s45Div2ToDiv g2) ∧
    (B : ℤ) • sieve45BasisModP p h2 2 = (c2 : ℤ) • toJ (s45Div2ToDiv g2) ∧
    (B : ℤ) • sieve45BasisModP p h2 3 = (c3 : ℤ) • toJ (s45Div2ToDiv g2) := by
  simp only [sieve45M2SetupCheck, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hcan, hgen⟩, hord⟩, hb0⟩, hb1⟩, hb2⟩, hb3⟩
  have hgen_eq := divEq_eq _ _ hgen; have hord_eq := divEq_eq _ _ hord
  have hvg : valid (s45Div2ToDiv g2) := hgen_eq ▸ (nsmul_sound p h2 valid toJ hM B hB _
    (hM.2.2.2.2.1 i_gen).1 (hgen_eq ▸ canonical_ne_invalid p _ hcan)).1
  have hord_j : (q_tot : ℤ) • toJ (s45Div2ToDiv g2) = 0 := by
    have hj := (nsmul_sound p h2 valid toJ hM q_tot hqt _ hvg (by rw [hord_eq]; intro h; cases h)).2
    rw [hord_eq, hM.2.1] at hj; rw [natCast_zsmul, ← hj]
  have hbi : ∀ (i : Fin 4) (ci : ℕ), ci < 2 ^ 128 → sieve45M2BasisEq p B ci i g2 = true →
      (B : ℤ) • sieve45BasisModP p h2 i = (ci : ℤ) • toJ (s45Div2ToDiv g2) := by
    intro i ci hci hchk_i; simp only [sieve45M2BasisEq, Bool.and_eq_true] at hchk_i
    have heq := divEq_eq _ _ hchk_i.2; have hrhs_ne := canonical_ne_invalid p _ hchk_i.1
    have hjl := (nsmul_sound p h2 valid toJ hM B hB _ (hM.2.2.2.2.1 i).1 (heq ▸ hrhs_ne)).2
    have hjr := (nsmul_sound p h2 valid toJ hM ci hci _ hvg hrhs_ne).2
    rw [heq, hjr, (hM.2.2.2.2.1 i).2] at hjl; rw [natCast_zsmul, natCast_zsmul, hjl]
  exact ⟨hvg, hord_j, hbi 0 c0 hc0 hb0, hbi 1 c1 hc1 hb1, hbi 2 c2 hc2 hb2, hbi 3 c3 hc3 hb3⟩

private theorem m2_vec_sound (p inv5 B q q_tot c0 c1 c2 c3 : ℕ) (g2 : Sieve45Div2)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (valid : Sieve45Div → Prop) (toJ : Sieve45Div → J45 (ZMod p))
    (hM : Sieve45ArithModel p h2 valid toJ) (hinv5 : (5 * inv5) % p = 1) (hq_pos : 0 < q)
    (hqt_pos : 0 < q_tot) (hq_dvd : q ∣ q_tot) (hvg : valid (s45Div2ToDiv g2))
    (hord : (q_tot : ℤ) • toJ (s45Div2ToDiv g2) = 0)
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
  have hst_eq := divEq_eq _ _ hst_eq_b
  rcases linComb_sound p h2 valid toJ hM (v 0) (v 1) (v 2) (v 3) hv0 hv1 hv2 hv3
    (hst_eq ▸ canonical_ne_invalid p _ hcan) with ⟨hvs, hjs⟩
  rw [hst_eq] at hvs hjs; rcases hpt_ex with ⟨x, y, W, hy, hs, hpt, hW⟩
  set L : ℤ := (c0 : ℤ) * u 0 + (c1 : ℤ) * u 1 + (c2 : ℤ) * u 2 + (c3 : ℤ) * u 3
  set k : ℕ := (L % (q_tot : ℤ)).toNat
  have hk_lt : k < q_tot := by
    have := Int.emod_nonneg L (by omega : (q_tot : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos L (by omega : (0 : ℤ) < q_tot); omega
  have hk_cast : (k : ℤ) = L % (q_tot : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg L (by omega))
  have hm_eq : ∀ i : Fin 4, m i = v i + (B : ℤ) * u i := fun i => by
    have hi := congrFun hmu i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi; omega
  have hpt_k : j45Point x y hy hs = toJ startD + (k : ℤ) • toJ (s45Div2ToDiv g2) := by
    have hL_smul : L • toJ (s45Div2ToDiv g2) = (k : ℤ) • toJ (s45Div2ToDiv g2) := by
      conv_lhs => rw [show L = (q_tot : ℤ) * (L / (q_tot : ℤ)) + (k : ℤ) by
        rw [hk_cast]; exact (Int.mul_ediv_add_emod L (q_tot : ℤ)).symm, add_zsmul,
        mul_comm (q_tot : ℤ), mul_zsmul, hord, smul_zero, zero_add]
    rw [hpt, hjs, ← hL_smul, hm_eq 0, hm_eq 1, hm_eq 2, hm_eq 3]
    simp only [add_zsmul, mul_comm (B : ℤ), mul_zsmul, hb0, hb1, hb2, hb3]
    dsimp only [L]; simp only [add_zsmul, mul_comm (c0 : ℤ), mul_comm (c1 : ℤ),
      mul_comm (c2 : ℤ), mul_comm (c3 : ℤ), mul_zsmul]; abel
  have hk_mod_q : k % q = (L % (q : ℤ)).toNat := by
    have hcast : ((k % q : ℕ) : ℤ) = L % (q : ℤ) := by
      rw [Int.natCast_emod, hk_cast, Int.emod_emod_of_dvd L (Int.natCast_dvd_natCast.mpr hq_dvd)]
    have := Int.emod_nonneg L (by omega : (q : ℤ) ≠ 0); omega
  rw [← hk_mod_q]; by_contra hfalse; rw [Bool.not_eq_true] at hfalse
  by_cases hk0 : k = 0
  · rw [hk0, Nat.zero_mod] at hfalse; rw [hfalse, Bool.false_or] at h0ok
    rw [hk0, Nat.cast_zero, zero_zsmul, add_zero] at hpt_k
    exact notVp_sound p inv5 h2 valid toJ hM hinv5 startD hvs h0ok x y W hy hs hpt_k hW
  · exact verifyWalk_sound p inv5 q h2 valid toJ hM hinv5 allowed g2 hvg 0 startD hvs segs hwalk
      k (by omega) (by omega) (by simpa [Nat.zero_add] using hfalse) x y W hy hs hpt_k hW

private theorem divPack_inj (p : ℕ) (d1 d2 : Sieve45Div)
    (h1 : sieve45DivCanonical p d1 = true) (h2 : sieve45DivCanonical p d2 = true)
    (heq : sieve45DivPack p d1 = sieve45DivPack p d2) : d1 = d2 := by
  have hdiv : ∀ a b c d : ℕ, a < p → c < p → a + p * b = c + p * d → a = c ∧ b = d := by
    intro a b c d ha hc h
    have hm : a = c := by
      have := congrArg (· % p) h
      rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
        Nat.mod_eq_of_lt hc] at this
    subst hm; exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (by omega)⟩
  rcases d1 with _ | (_ | (⟨u0, v0⟩ | ⟨u1, u0, v1, v0⟩)) <;>
    rcases d2 with _ | (_ | (⟨u0', v0'⟩ | ⟨u1', u0', v1', v0'⟩)) <;>
    simp only [sieve45DivCanonical, Bool.and_eq_true, Nat.blt_eq, sieve45DivPack] at h1 h2 heq <;>
    try (first | contradiction | rfl | omega)
  · rcases hdiv u0 v0 u0' v0' h1.1 h2.1 (by omega) with ⟨rfl, rfl⟩; rfl
  · have : u0 + p * v0 < p * p := by nlinarith
    omega
  · have : u0' + p * v0' < p * p := by nlinarith
    omega
  · rcases hdiv u1 (u0 + p * (v1 + p * v0)) u1' (u0' + p * (v1' + p * v0'))
      h1.1.1.1 h2.1.1.1 (by omega) with ⟨rfl, h'⟩
    rcases hdiv u0 (v1 + p * v0) u0' (v1' + p * v0') h1.1.1.2 h2.1.1.2 h' with ⟨rfl, h''⟩
    rcases hdiv v1 v0 v1' v0' h1.1.2 h2.1.2 h'' with ⟨rfl, rfl⟩; rfl

private theorem checkM1Tree_sound (p r inv5 : ℕ) [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    (h2 : (2 : ZMod p) ≠ 0) (valid : Sieve45Div → Prop) (toJ : Sieve45Div → J45 (ZMod p))
    (hM : Sieve45ArithModel p h2 valid toJ) (hr : r < 2 ^ 128) (hinv5 : (5 * inv5) % p = 1)
    (wantIn : Bool) (bst : Sieve45NatBST) (x0 : ℕ) (ytree : Sieve45YTree)
    (hchk : sieve45CheckM1Tree p r inv5 wantIn bst x0 ytree = true) :
    ∀ (x y W : ZMod p) (hy : y ^ 2 = (curvePoly45 (ZMod p)).eval x)
      (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod p)).derivative.eval x ≠ 0),
      x0 ≤ x.val → x.val < x0 + sieve45YTreeLen ytree → W ^ 2 = 4 * (5 : ZMod p)⁻¹ * y + 5 →
      ∃ d : Sieve45Div, valid d ∧ toJ d = (r : ℕ) • j45Point x y hy hs ∧
        sieve45BSTMem bst (sieve45DivPack p d) = wantIn := by
  have hbool_eq : ∀ a b : Bool, sieve45BoolEq a b = true → a = b := fun a b h => by
    cases a <;> cases b <;> first | rfl | cases h
  have hone : ∀ xn yn, xn < p → sieve45CheckM1One p r inv5 wantIn bst xn yn = true →
      ∀ (y W : ZMod p) (hy : y ^ 2 = (curvePoly45 (ZMod p)).eval (xn : ZMod p))
        (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod p)).derivative.eval (xn : ZMod p) ≠ 0),
        W ^ 2 = 4 * (5 : ZMod p)⁻¹ * y + 5 →
        ∃ d : Sieve45Div, valid d ∧ toJ d = (r : ℕ) • j45Point (xn : ZMod p) y hy hs ∧
          sieve45BSTMem bst (sieve45DivPack p d) = wantIn := by
    intro xn yn hxn h1 y W hy hs hW
    simp only [sieve45CheckM1One, fNat_eq, Nat.blt_eq.mpr hxn] at h1
    set rhs := sieve45EvalF p xn
    have hrhs_z : (rhs : ZMod p) = (curvePoly45 (ZMod p)).eval (xn : ZMod p) :=
      hM.2.2.2.2.2.2.2.2.2.2.2 xn
    have hpt_ok : ∀ vn, vn < p → (vn : ZMod p) = y →
        valid (s45Deg1 xn vn) ∧ toJ (s45Deg1 xn vn) = j45Point (xn : ZMod p) y hy hs := by
      intro vn hvn hye; subst hye
      have hv0 := hM.2.2.1 (xn : ZMod p) (vn : ZMod p) hy
      have hj0 := hM.2.2.2.1 (xn : ZMod p) (vn : ZMod p) hy hs
      rw [ZMod.val_natCast_of_lt hxn, ZMod.val_natCast_of_lt hvn] at hv0 hj0; exact ⟨hv0, hj0⟩
    cases hr0 : Nat.beq rhs 0 with
    | true =>
      rw [hr0] at h1
      have hy0 : y = 0 := by
        rw [← hrhs_z, show (rhs : ZMod p) = 0 by rw [Nat.eq_of_beq_eq_true hr0]; simp] at hy
        exact sq_eq_zero_iff.mp hy
      cases hsq5 : sieve45IsSq p (5 % p) with
      | false =>
        exact absurd hW (by rw [← show ((5 % p : Nat) : ZMod p) = 4 * (5 : ZMod p)⁻¹ * y + 5 by
          simp [hy0, ZMod.natCast_mod]]; exact hM.2.2.2.2.2.2.2.2.2.2.1 _ hsq5 W)
      | true =>
        rw [hsq5] at h1; set d := sieve45Nsmul p r (s45Deg1 xn 0)
        cases hcan : sieve45DivCanonical p d with
        | false => rw [hcan] at h1; cases h1
        | true =>
          rw [hcan] at h1
          rcases hpt_ok 0 (Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hxn; omega))
            (by simp [hy0]) with ⟨hptv, hptj⟩
          rcases nsmul_sound p h2 valid toJ hM r hr _ hptv (canonical_ne_invalid p d hcan) with
            ⟨hvd, hjd⟩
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
          rw [hychk] at h1; simp only [Bool.and_eq_true] at hychk
          have hyn_lt := Nat.blt_eq.mp hychk.1
          have hyn_sq : (yn : ZMod p) ^ 2 = (curvePoly45 (ZMod p)).eval (xn : ZMod p) := by
            rw [← hrhs_z, ← Nat.eq_of_beq_eq_true hychk.2, ZMod.natCast_mod, Nat.cast_mul, sq]
          have hy_cases := sq_eq_sq_iff_eq_or_eq_neg.mp (hy.trans hyn_sq.symm)
          have h5inv := inv5_eq_inv hinv5
          set okPos := sieve45IsSq p ((4 * inv5 % p * yn + 5) % p)
          set okNeg := sieve45IsSq p ((4 * inv5 % p * (p - yn) + 5) % p)
          have hok_pos : y = (yn : ZMod p) → okPos = true := fun hye => by
            subst hye; by_contra hf; rw [Bool.not_eq_true] at hf
            exact hM.2.2.2.2.2.2.2.2.2.2.1 _ hf W (by
              rw [show (((4 * inv5 % p * yn + 5) % p : Nat) : ZMod p) =
                4 * (5 : ZMod p)⁻¹ * (yn : ZMod p) + 5 by simp [ZMod.natCast_mod, h5inv]]; exact hW)
          have hok_neg : y = -(yn : ZMod p) → okNeg = true := fun hye => by
            subst hye; by_contra hf; rw [Bool.not_eq_true] at hf
            exact hM.2.2.2.2.2.2.2.2.2.2.1 _ hf W (by
              rw [show (((4 * inv5 % p * (p - yn) + 5) % p : Nat) : ZMod p) =
                4 * (5 : ZMod p)⁻¹ * (-(yn : ZMod p)) + 5 by
                simp [ZMod.natCast_mod, h5inv, Nat.cast_sub (le_of_lt hyn_lt)]]; exact hW)
          rw [show (okPos || okNeg) = true by
            rcases hy_cases with h | h <;> simp [hok_pos, hok_neg, h]] at h1
          set d := sieve45Nsmul p r (s45Deg1 xn yn)
          cases hcan : sieve45DivCanonical p d with
          | false => rw [hcan] at h1; cases h1
          | true =>
            rw [hcan] at h1; simp only [Bool.and_eq_true] at h1
            have hptv : valid (s45Deg1 xn yn) := by
              have := hM.2.2.1 (xn : ZMod p) (yn : ZMod p) hyn_sq
              rwa [ZMod.val_natCast_of_lt hxn, ZMod.val_natCast_of_lt hyn_lt] at this
            rcases nsmul_sound p h2 valid toJ hM r hr _ hptv (canonical_ne_invalid p d hcan) with
              ⟨hvd, hjd⟩
            rcases hy_cases with rfl | rfl
            · have hc1 := h1.1; rw [if_pos (hok_pos rfl)] at hc1
              exact ⟨d, hvd, by rw [hjd, (hpt_ok yn hyn_lt rfl).2], hbool_eq _ _ hc1⟩
            · have hc2 := h1.2; rw [if_pos (hok_neg rfl)] at hc2
              rcases hM.2.2.2.2.2.2.2.1 d hvd with ⟨hvnd, hjnd⟩
              rcases hM.2.2.2.2.2.2.2.1 (s45Deg1 xn yn) hptv with ⟨_, hjnpt⟩
              have hyn_ne0 := ne_of_beq_false hy0
              have hneg_eq : sieve45DivNeg p (s45Deg1 xn yn) = s45Deg1 xn (p - yn) := by
                simp only [sieve45DivNeg]; congr 3
                rw [Nat.mod_eq_of_lt hyn_lt, Nat.mod_eq_of_lt (by omega)]
              have hptj := (hpt_ok (p - yn) (by omega)
                (by rw [Nat.cast_sub (le_of_lt hyn_lt), ZMod.natCast_self, zero_sub])).2
              have hptj' : toJ (s45Deg1 xn yn) = -j45Point (xn : ZMod p) (-(yn : ZMod p)) hy hs :=
                neg_eq_iff_eq_neg.mp (by rw [← hjnpt, hneg_eq]; exact hptj)
              exact ⟨sieve45DivNeg p d, hvnd, by rw [hjnd, hjd, hptj', smul_neg, neg_neg],
                hbool_eq _ _ hc2⟩
  have htree : ∀ (t : Sieve45YTree) (xa : ℕ), sieve45CheckM1Tree p r inv5 wantIn bst xa t = true →
      ∀ xn, xa ≤ xn → xn < xa + sieve45YTreeLen t →
        ∃ yn, sieve45CheckM1One p r inv5 wantIn bst xn yn = true := by
    have hk_double : ∀ (w : ℕ) (chk1 : ℕ → ℕ → Bool),
        (∀ xa b, chk1 xa b = true → ∀ xn, xa ≤ xn → xn < xa + w →
          ∃ yn, sieve45CheckM1One p r inv5 wantIn bst xn yn = true) →
        ∀ xa b1 b2, (chk1 xa b1 && chk1 (xa + w) b2) = true →
          ∀ xn, xa ≤ xn → xn < xa + (w + w) →
            ∃ yn, sieve45CheckM1One p r inv5 wantIn bst xn yn = true := by
      intro w chk1 h1 xa b1 b2 h xn hlo hhi; simp only [Bool.and_eq_true] at h
      by_cases hx : xn < xa + w
      · exact h1 xa b1 h.1 xn hlo hx
      · exact h1 (xa + w) b2 h.2 xn (by omega) (by omega)
    have hk2 : ∀ xa b, sieve45CheckM1_2 p r inv5 wantIn bst xa b = true →
        ∀ xn, xa ≤ xn → xn < xa + 2 → ∃ yn, sieve45CheckM1One p r inv5 wantIn bst xn yn = true :=
      fun xa b h xn hlo hhi => by
        simp only [sieve45CheckM1_2, Bool.and_eq_true] at h
        by_cases hx : xn = xa
        · subst hx; exact ⟨_, h.1⟩
        · obtain rfl : xn = xa + 1 := by omega
          exact ⟨_, h.2⟩
    have hk4 : ∀ xa b, sieve45CheckM1_4 p r inv5 wantIn bst xa b = true → ∀ xn, xa ≤ xn →
        xn < xa + 4 → ∃ yn, sieve45CheckM1One p r inv5 wantIn bst xn yn = true := fun xa b h => by
      simp only [sieve45CheckM1_4] at h; exact hk_double 2 _ hk2 xa _ _ h
    have hk8 : ∀ xa b, sieve45CheckM1_8 p r inv5 wantIn bst xa b = true → ∀ xn, xa ≤ xn →
        xn < xa + 8 → ∃ yn, sieve45CheckM1One p r inv5 wantIn bst xn yn = true := fun xa b h => by
      simp only [sieve45CheckM1_8] at h; exact hk_double 4 _ hk4 xa _ _ h
    have hk16 : ∀ xa b, sieve45CheckM1_16 p r inv5 wantIn bst xa b = true → ∀ xn, xa ≤ xn →
        xn < xa + 16 → ∃ yn, sieve45CheckM1One p r inv5 wantIn bst xn yn = true :=
      fun xa b h => by simp only [sieve45CheckM1_16] at h; exact hk_double 8 _ hk8 xa _ _ h
    intro t; induction t with
    | nil => intro xa _ xn hlo hhi; simp [sieve45YTreeLen] at hhi; omega
    | cons elem rest ih =>
      rcases elem with ⟨is16, val⟩; intro xa h xn hlo hhi
      cases is16 with
      | true =>
        simp only [sieve45CheckM1Tree, Bool.and_eq_true, sieve45YTreeLen] at h hhi
        by_cases hx : xn < xa + 16
        · exact hk16 xa val h.1 xn hlo hx
        · exact ih (xa + 16) h.2 xn (by omega) (by omega)
      | false =>
        simp only [sieve45CheckM1Tree, Bool.and_eq_true, sieve45YTreeLen] at h hhi
        by_cases hx : xn = xa
        · subst hx; exact ⟨val, h.1⟩
        · exact ih (xa + 1) h.2 xn (by omega) (by omega)
  intro x y W hy hs hlo hhi hW
  rcases htree ytree x0 hchk x.val hlo hhi with ⟨yn, hyn⟩
  have hxc : (x.val : ZMod p) = x := ZMod.natCast_zmod_val x
  rcases hone x.val yn x.val_lt hyn y W (by rwa [hxc]) (by rwa [hxc]) hW with ⟨d, hvd, hjd, hmem⟩
  exact ⟨d, hvd, by rw [hjd]; congr 1; congr 1, hmem⟩

/-- Soundness of the pure-`ℕ` Mordell–Weil sieve combinatorial checkers. -/
theorem sieve45_comb_soundness : Sieve45CombSound :=
  ⟨divEq_eq, canonical_ne_invalid,
   fun p _ _ h2 valid toJ hM n hn d hd hne => nsmul_sound p h2 valid toJ hM n hn d hd hne,
   fun p _ _ h2 valid toJ hM k hk d hd hne => zsmul_sound p h2 valid toJ hM k hk d hd hne,
   fun p _ _ h2 valid toJ hM v0 v1 v2 v3 h0 h1 h2v h3 hne =>
     linComb_sound p h2 valid toJ hM v0 v1 v2 v3 h0 h1 h2v h3 hne,
   fun p B q_tot c0 c1 c2 c3 i_gen g2 _ _ h2 valid toJ hM hB hqt hc0 hc1 hc2 hc3 hchk =>
     m2_setup_sound p B q_tot c0 c1 c2 c3 i_gen g2 h2 valid toJ hM hB hqt hc0 hc1 hc2 hc3 hchk,
   fun p inv5 B q q_tot c0 c1 c2 c3 g2 _ _ h2 valid toJ hM hinv5 hq hqt hdvd hvg hord hb0 hb1 hb2
     hb3 m v u hmu hv0 hv1 hv2 hv3 hpt allowed startD segs hlen hchk =>
     m2_vec_sound p inv5 B q q_tot c0 c1 c2 c3 g2 h2 valid toJ hM hinv5 hq hqt hdvd hvg hord
       hb0 hb1 hb2 hb3 m v u hmu hv0 hv1 hv2 hv3 hpt allowed startD segs hlen hchk,
   fun p inv5 B q q_tot c0 c1 c2 c3 g2 _ _ h2 valid toJ hM hinv5 hq hqt hdvd hvg hord hb0 hb1 hb2
     hb3 m v u hmu hv0 hv1 hv2 hv3 hpt startD segs hlen hchk => by
     have hmem := m2_vec_sound p inv5 B q q_tot c0 c1 c2 c3 g2 h2 valid toJ hM hinv5 hq hqt
       hdvd hvg hord hb0 hb1 hb2 hb3 m v u hmu hv0 hv1 hv2 hv3 hpt [0] startD segs hlen hchk
     simp only [List.any_cons, List.any_nil, Bool.or_false] at hmem
     have := Nat.eq_of_beq_eq_true hmem
     have := Int.emod_nonneg ((c0 : ℤ) * u 0 + (c1 : ℤ) * u 1 + (c2 : ℤ) * u 2 + (c3 : ℤ) * u 3)
       (by omega : (q : ℤ) ≠ 0)
     exact Int.dvd_of_emod_eq_zero (by omega),
   divPack_inj,
   fun p r inv5 _ _ h2 valid toJ hM hr hinv5 wantIn bst x0 ytree hchk =>
     checkM1Tree_sound p r inv5 h2 valid toJ hM hr hinv5 wantIn bst x0 ytree hchk⟩

end SingmastersConjecture

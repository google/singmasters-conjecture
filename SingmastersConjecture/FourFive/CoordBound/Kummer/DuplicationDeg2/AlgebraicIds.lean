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
public import SingmastersConjecture.FourFive.CoordBound.Defs

/-!
# Degree-2 Kummer Duplication Algebraic Identities (Pillar 5)

Proves `kummer45_dup_deg2_algebraic_ids`: the 5 polynomial identities relating the degree-2
Cantor doubling parameters to `kummerDup45` and `kummerQuartic45`.
-/

@[expose] public section

namespace SingmastersConjecture

private abbrev HP1 := List ℤ
private abbrev HP2 := List HP1
private abbrev HP3 := List HP2

private def lAdd {α : Type*} (addS : α → α → α) : List α → List α → List α
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => addS a b :: lAdd addS as bs

private def lScale {α : Type*} (scS : ℤ → α → α) (c : ℤ) : List α → List α
  | [] => []
  | a :: as => scS c a :: lScale scS c as

private def lMul {α : Type*} (addS : α → α → α) (mulS : α → α → α) (z : α) :
    List α → List α → List α
  | [], _ => []
  | _, [] => []
  | a :: as, q => lAdd addS (q.map (mulS a)) (z :: lMul addS mulS z as q)

private def lZero {α : Type*} (zS : α → Bool) : List α → Bool
  | [] => true
  | a :: as => zS a && lZero zS as

private def lEv {α : Type*} (evS : α → ℚ) (x : ℚ) : List α → ℚ
  | [] => 0
  | a :: as => evS a + x * lEv evS x as

private def add1 : HP1 → HP1 → HP1 := lAdd (· + ·)
private def add2 : HP2 → HP2 → HP2 := lAdd add1
private def add3 : HP3 → HP3 → HP3 := lAdd add2
private def scale1 : ℤ → HP1 → HP1 := lScale (· * ·)
private def scale2 : ℤ → HP2 → HP2 := lScale scale1
private def scale3 : ℤ → HP3 → HP3 := lScale scale2
private def sub3 (p q : HP3) : HP3 := add3 p (scale3 (-1) q)
private def mul1 : HP1 → HP1 → HP1 := lMul (· + ·) (· * ·) (0 : ℤ)
private def mul2 : HP2 → HP2 → HP2 := lMul add1 mul1 ([] : HP1)
private def mul3 : HP3 → HP3 → HP3 := lMul add2 mul2 ([] : HP2)
private def zero1 : HP1 → Bool := lZero (fun a => decide (a = 0))
private def zero2 : HP2 → Bool := lZero zero1
private def zero3 : HP3 → Bool := lZero zero2
private def ev1 (s₁ : ℚ) : HP1 → ℚ := lEv (fun a : ℤ => (a : ℚ)) s₁
private def ev2 (s₁ s₂ : ℚ) : HP2 → ℚ := lEv (ev1 s₁) s₂
private def ev3 (s₁ s₂ x₄ : ℚ) : HP3 → ℚ := lEv (ev2 s₁ s₂) x₄

private lemma lEv_add {α : Type*} (addS : α → α → α) (evS : α → ℚ)
    (hadd : ∀ a b, evS (addS a b) = evS a + evS b) (x : ℚ) :
    ∀ p q, lEv evS x (lAdd addS p q) = lEv evS x p + lEv evS x q
  | [], q => by simp [lAdd, lEv]
  | _ :: _, [] => by simp [lAdd, lEv]
  | a :: as, b :: bs => by simp [lAdd, lEv, hadd, lEv_add addS evS hadd x as bs]; ring

private lemma lEv_scale {α : Type*} (scS : ℤ → α → α) (evS : α → ℚ)
    (hsc : ∀ c a, evS (scS c a) = (c : ℚ) * evS a) (x : ℚ) (c : ℤ) :
    ∀ p, lEv evS x (lScale scS c p) = (c : ℚ) * lEv evS x p
  | [] => by simp [lScale, lEv]
  | a :: as => by simp [lScale, lEv, hsc, lEv_scale scS evS hsc x c as]; ring

private lemma lEv_map {α : Type*} (mulS : α → α → α) (evS : α → ℚ)
    (hmul : ∀ a b, evS (mulS a b) = evS a * evS b) (x : ℚ) (a : α) :
    ∀ q, lEv evS x (q.map (mulS a)) = evS a * lEv evS x q
  | [] => by simp [lEv]
  | b :: bs => by simp [lEv, hmul, lEv_map mulS evS hmul x a bs]; ring

private lemma lEv_mul {α : Type*} (addS mulS : α → α → α) (z : α) (evS : α → ℚ)
    (hadd : ∀ a b, evS (addS a b) = evS a + evS b)
    (hmul : ∀ a b, evS (mulS a b) = evS a * evS b) (hz : evS z = 0) (x : ℚ) :
    ∀ p q, lEv evS x (lMul addS mulS z p q) = lEv evS x p * lEv evS x q
  | [], q => by simp [lMul, lEv]
  | _ :: _, [] => by simp [lMul, lEv]
  | a :: as, b :: bs => by
    simp only [lMul, lEv_add addS evS hadd, lEv_map mulS evS hmul, lEv, hz,
      lEv_mul addS mulS z evS hadd hmul hz x as (b :: bs)]
    ring

private lemma lEv_zero {α : Type*} (zS : α → Bool) (evS : α → ℚ)
    (hz : ∀ a, zS a = true → evS a = 0) (x : ℚ) :
    ∀ p, lZero zS p = true → lEv evS x p = 0
  | [], _ => rfl
  | a :: as, h => by
    simp only [lZero, Bool.and_eq_true] at h
    rw [lEv, hz a h.1, lEv_zero zS evS hz x as h.2]; ring

private lemma hev1_add (s₁ : ℚ) : ∀ p q, ev1 s₁ (add1 p q) = ev1 s₁ p + ev1 s₁ q :=
  lEv_add (addS := (· + ·)) (evS := fun a : ℤ => (a : ℚ)) (fun _ _ => by push_cast; rfl) s₁

private lemma hev1_sc (s₁ : ℚ) : ∀ c p, ev1 s₁ (scale1 c p) = (c : ℚ) * ev1 s₁ p :=
  lEv_scale (scS := (· * ·)) (evS := fun a : ℤ => (a : ℚ)) (fun _ _ => by push_cast; rfl) s₁

private lemma hev1_mul (s₁ : ℚ) : ∀ p q, ev1 s₁ (mul1 p q) = ev1 s₁ p * ev1 s₁ q :=
  lEv_mul (addS := (· + ·)) (mulS := (· * ·)) (z := (0 : ℤ)) (evS := fun a : ℤ => (a : ℚ))
    (fun _ _ => by push_cast; rfl) (fun _ _ => by push_cast; rfl) rfl s₁

private lemma hev1_z (s₁ : ℚ) : ∀ p, zero1 p = true → ev1 s₁ p = 0 :=
  lEv_zero (zS := fun a : ℤ => decide (a = 0)) (evS := fun a : ℤ => (a : ℚ))
    (fun a h => by rw [decide_eq_true_eq.mp h]; rfl) s₁

private lemma hev2_add (s₁ s₂ : ℚ) : ∀ p q, ev2 s₁ s₂ (add2 p q) = ev2 s₁ s₂ p + ev2 s₁ s₂ q :=
  lEv_add _ _ (hev1_add s₁) s₂

private lemma hev2_sc (s₁ s₂ : ℚ) : ∀ c p, ev2 s₁ s₂ (scale2 c p) = (c : ℚ) * ev2 s₁ s₂ p :=
  lEv_scale _ _ (hev1_sc s₁) s₂

private lemma hev2_mul (s₁ s₂ : ℚ) : ∀ p q, ev2 s₁ s₂ (mul2 p q) = ev2 s₁ s₂ p * ev2 s₁ s₂ q :=
  lEv_mul _ _ _ _ (hev1_add s₁) (hev1_mul s₁) rfl s₂

private lemma hev2_z (s₁ s₂ : ℚ) : ∀ p, zero2 p = true → ev2 s₁ s₂ p = 0 :=
  lEv_zero _ _ (hev1_z s₁) s₂

private lemma hev3_add (s₁ s₂ x₄ : ℚ) :
    ∀ p q, ev3 s₁ s₂ x₄ (add3 p q) = ev3 s₁ s₂ x₄ p + ev3 s₁ s₂ x₄ q :=
  lEv_add _ _ (hev2_add s₁ s₂) x₄

private lemma hev3_sc (s₁ s₂ x₄ : ℚ) :
    ∀ c p, ev3 s₁ s₂ x₄ (scale3 c p) = (c : ℚ) * ev3 s₁ s₂ x₄ p :=
  lEv_scale _ _ (hev2_sc s₁ s₂) x₄

private lemma hev3_sub (s₁ s₂ x₄ : ℚ) (p q : HP3) :
    ev3 s₁ s₂ x₄ (sub3 p q) = ev3 s₁ s₂ x₄ p - ev3 s₁ s₂ x₄ q := by
  simp only [sub3, hev3_add, hev3_sc, Int.cast_neg, Int.cast_one]; ring

private lemma hev3_mul (s₁ s₂ x₄ : ℚ) :
    ∀ p q, ev3 s₁ s₂ x₄ (mul3 p q) = ev3 s₁ s₂ x₄ p * ev3 s₁ s₂ x₄ q :=
  lEv_mul _ _ _ _ (hev2_add s₁ s₂) (hev2_mul s₁ s₂) rfl x₄

private lemma hev3_z (s₁ s₂ x₄ : ℚ) : ∀ p, zero3 p = true → ev3 s₁ s₂ x₄ p = 0 :=
  lEv_zero _ _ (hev2_z s₁ s₂) x₄

private def hpE1 : HP3 := [[[0,2]]]
private def hpE2 : HP3 := [[[0,0,1],[2]]]
private def hpK : HP3 :=
  [[[16,100,0,-20],[40,20,-16],[33],[10],[1]], [[-20,-8],[0,10],[0,-2]], [[0,0,1],[-4]]]
private def hpD1 : HP3 :=
  [[[500,128,200,0,20],[400,80,-80,16],[80,-32],[0,-20]],
   [[-80,-160,-16],[-32],[20],[8]], [[],[0,-4]], [[4]]]
private def hpD2 : HP3 :=
  [[[720,2320,64,-400],[656,1000,-240,40],[480,160,16],[164],[20]],
   [[-600,-240,40,16],[-80,64],[0,-60]], [[16],[-60],[4]], [[0,4]]]
private def hpD3 : HP3 :=
  [[[-800,-1120,-160,64],[-1320,-128,600],[-600,80,60],[-80,32]],
   [[128,600,0,-40],[80,-120,-16],[-32],[-20]], [[-60,-16]], [[],[4]]]
private def hpD4 : HP3 :=
  [[[2272,1600,560,0,16],[1120,1320,0,200],[192,200,40],[80,-40],[17]],
   [[-1000,-192,-200],[-400,-80,-80],[-40,-48]], [[40,40],[],[10]], [], [[1]]]
private def hpDh : HP3 := [[[10,4],[0,-5],[0,1]], [[0,0,-1],[4]]]
private def hpWq : HP3 :=
  [[[20,0,-12],[58,0,-10],[35,0,2],[6]], [[0,10,0,-2],[0,2]], [[-1]]]
private def hpB20 : HP3 := [[[0,-25,0,5],[0,-5]], [[5]]]
private def hpB11 : HP3 := [[[20],[25,0,-10],[5]], [[0,-5]]]
private def hpB02 : HP3 := [[[25],[],[0,5]], [[],[5]]]
private def hpU3 : HP3 := [[[], [0,3]], [[1]]]
private def hpV3 : HP3 := [[[-5,0,3],[-2]]]
private def hpU2 : HP3 := [[[],[-5,0,-3],[-2]], [[0,-2]]]
private def hpV2 : HP3 := [[[0,5,0,-3],[0,-1]], [[-1]]]
private def hpU1 : HP3 := [[[10],[0,-5,0,2],[0,5]], [[0,0,1],[5]]]
private def hpV1 : HP3 := [[[0,0,-10,0,2],[-5,0,4],[-2]], [[0,3]]]

private def hpPair (ua va ub vb : HP3) : HP3 :=
  add3 (add3 (scale3 2 (mul3 (mul3 ua ub) hpB20))
    (mul3 (add3 (mul3 ua vb) (mul3 va ub)) hpB11))
    (scale3 2 (mul3 (mul3 va vb) hpB02))

private def hpP33 : HP3 := hpPair hpU3 hpV3 hpU3 hpV3
private def hpP32 : HP3 := hpPair hpU3 hpV3 hpU2 hpV2
private def hpP22 : HP3 := hpPair hpU2 hpV2 hpU2 hpV2
private def hpP31 : HP3 := hpPair hpU3 hpV3 hpU1 hpV1
private def hpP21 : HP3 := hpPair hpU2 hpV2 hpU1 hpV1

private def hpZ2 : HP3 :=
  sub3 (sub3 (scale3 10 (mul3 hpDh hpDh)) (scale3 2 hpP32)) (mul3 hpE1 hpP33)

private def hpR : HP3 :=
  add3 (sub3 (sub3 (add3 (sub3 (sub3 (scale3 (-1) (mul3 (mul3 hpE1 hpE2) hpP33))
    (mul3 hpE1 hpP22)) (scale3 5 (mul3 hpE1 hpP33)))
    (scale3 10 (mul3 hpE2 (mul3 hpDh hpDh)))) (scale3 4 (mul3 hpE2 hpP32)))
    (scale3 10 hpP32)) (add3 (scale3 50 (mul3 hpDh hpDh)) (scale3 2 hpP21))

private def hpC1 : HP3 := [[[0,-40]]]
private def hpC2 : HP3 := [[[-100],[-80]]]
private def hpC3 : HP3 := [[[0,100,0,-60],[0,40]], [[-40]]]
private def hpCW : HP3 := [[[0,-25,0,15],[0,-10]]]
private def hpC4 : HP3 := [[[2,0,-5,0,3],[-5,0,1],[-3]], [[0,4]]]

private lemma hid1_chk : zero3 (sub3 (sub3 (scale3 2 hpP33) (scale3 5 hpD1))
    (mul3 hpC1 hpK)) = true := rfl
private lemma hid2_chk : zero3 (sub3 (sub3 (scale3 2 hpZ2) (scale3 5 hpD2))
    (mul3 hpC2 hpK)) = true := rfl
private lemma hid3_chk : zero3 (sub3 (sub3 (scale3 2 (sub3 (sub3 (add3 hpP22 (scale3 2 hpP31))
    (mul3 hpE1 hpZ2)) (mul3 hpE2 hpP33))) (scale3 5 hpD3)) (mul3 hpC3 hpK)) = true := rfl
private lemma hidW_chk : zero3 (sub3 (sub3 (add3 (sub3 (add3 (mul3 hpE1 hpP32) (mul3 hpE2 hpP33))
    hpP31) hpP22) (scale3 5 (mul3 hpDh hpWq))) (mul3 hpCW hpK)) = true := rfl
private lemma hid4_chk : zero3 (sub3 (sub3 (scale3 2 hpR) (scale3 5 (sub3 hpD4 (mul3 hpWq hpWq))))
    (scale3 20 (mul3 hpC4 hpK))) = true := rfl

theorem kummer45_dup_deg2_algebraic_ids (s₁ s₂ b₁ b₀ x₄ : ℚ)
    (hR1 : 2 * b₁ * b₀ =
      5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20 - s₁ * b₁ ^ 2)
    (hR0 : b₀ ^ 2 =
      -5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25 + s₂ * b₁ ^ 2)
    (hb1sq : b₁ ^ 2 = 5 * (x₄ + s₁ * (s₁ ^ 2 - s₂ - 5)))
    (hK : kummerQuartic45 ![1, s₁, s₂, 5 * x₄] = 0) :
    let N_b : ℚ := b₁ ^ 2 * s₂ + b₁ * b₀ * s₁ + b₀ ^ 2
    let D_h : ℚ := 2 * N_b
    let c₃ : ℚ :=
      15 * b₀ * s₁ ^ 2 - 10 * b₀ * s₂ - 25 * b₀ + b₁ ^ 3 - 5 * b₁ * s₁ ^ 3 +
        20 * b₁ * s₁ * s₂ + 25 * b₁ * s₁
    let c₂ : ℚ :=
      -b₀ * b₁ ^ 2 - 10 * b₀ * s₁ ^ 3 - 10 * b₀ * s₁ * s₂ - 2 * b₁ ^ 3 * s₁ +
        10 * b₁ * s₁ ^ 4 - 25 * b₁ * s₁ ^ 2 * s₂ - 50 * b₁ * s₁ ^ 2 -
        10 * b₁ * s₂ ^ 2 - 25 * b₁ * s₂
    let c₁ : ℚ :=
      2 * b₀ ^ 2 * b₁ + 3 * b₀ * b₁ ^ 2 * s₁ - 5 * b₀ * s₁ ^ 4 + 35 * b₀ * s₁ ^ 2 * s₂ +
        25 * b₀ * s₁ ^ 2 - 10 * b₀ * s₂ ^ 2 - 25 * b₀ * s₂ + b₁ ^ 3 * s₁ ^ 2 +
        3 * b₁ ^ 3 * s₂ - 5 * b₁ * s₁ ^ 5 + 25 * b₁ * s₁ ^ 3 + 30 * b₁ * s₁ * s₂ ^ 2 +
        50 * b₁ * s₁ * s₂
    let E₁ : ℚ := 2 * s₁
    let E₂ : ℚ := s₁ ^ 2 + 2 * s₂
    let z₁ : ℚ := c₃ ^ 2
    let z₂ : ℚ := 5 * D_h ^ 2 - 2 * c₃ * c₂ - E₁ * c₃ ^ 2
    let z₃ : ℚ := c₂ ^ 2 + 2 * c₃ * c₁ - E₁ * z₂ - E₂ * c₃ ^ 2
    let W : ℚ := E₁ * c₂ * c₃ + E₂ * c₃ ^ 2 - c₁ * c₃ + c₂ ^ 2
    let rest : ℚ :=
      -E₁ * E₂ * c₃ ^ 2 - E₁ * c₂ ^ 2 - 5 * E₁ * c₃ ^ 2 + 5 * E₂ * D_h ^ 2 -
        4 * E₂ * c₂ * c₃ + 25 * D_h ^ 2 + 2 * c₁ * c₂ - 10 * c₂ * c₃
    let Dh_small : ℚ := -s₁ ^ 2 * x₄ + s₁ * s₂ ^ 2 - 5 * s₁ * s₂ + 4 * s₁ + 4 * s₂ * x₄ + 10
    let W_quot : ℚ :=
      -2 * s₁ ^ 3 * x₄ + 2 * s₁ ^ 2 * s₂ ^ 2 - 10 * s₁ ^ 2 * s₂ - 12 * s₁ ^ 2 +
        2 * s₁ * s₂ * x₄ + 10 * s₁ * x₄ + 6 * s₂ ^ 3 + 35 * s₂ ^ 2 + 58 * s₂ - x₄ ^ 2 + 20
    D_h = 5 * Dh_small ∧
    4 * z₁ = kummerDup45 ![1, s₁, s₂, 5 * x₄] 0 ∧
    4 * z₂ = kummerDup45 ![1, s₁, s₂, 5 * x₄] 1 ∧
    4 * z₃ = kummerDup45 ![1, s₁, s₂, 5 * x₄] 2 ∧
    2 * W = 125 * Dh_small * W_quot ∧
    20 * rest = kummerDup45 ![1, s₁, s₂, 5 * x₄] 3 - 625 * W_quot ^ 2 :=
  by
  intro N_b D_h c₃ c₂ c₁ E₁ E₂ z₁ z₂ z₃ W rest Dh_small W_quot
  let ev := ev3 s₁ s₂ x₄
  have hB20 : b₁ ^ 2 = ev hpB20 := by
    rw [hb1sq]; simp [ev, hpB20, ev3, ev2, ev1, lEv]; ring
  have hB11 : 2 * b₁ * b₀ = ev hpB11 := by
    linear_combination hR1 - s₁ * hb1sq + (by
      simp [ev, hpB11, ev3, ev2, ev1, lEv]; ring :
      5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20 -
        s₁ * (5 * (x₄ + s₁ * (s₁ ^ 2 - s₂ - 5))) = ev hpB11)
  have hB02 : b₀ ^ 2 = ev hpB02 := by
    linear_combination hR0 + s₂ * hb1sq + (by
      simp [ev, hpB02, ev3, ev2, ev1, lEv]; ring :
      -5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25 +
        s₂ * (5 * (x₄ + s₁ * (s₁ ^ 2 - s₂ - 5))) = ev hpB02)
  set c₃s := ev hpU3 * b₁ + ev hpV3 * b₀
  set c₂s := ev hpU2 * b₁ + ev hpV2 * b₀
  set c₁s := ev hpU1 * b₁ + ev hpV1 * b₀
  have hc3 : c₃ = 5 * c₃s := by
    dsimp only [c₃, c₃s, ev, hpU3, hpV3, ev3, ev2, ev1, lEv]
    push_cast; linear_combination b₁ * hb1sq
  have hc2 : c₂ = 5 * c₂s := by
    dsimp only [c₂, c₂s, ev, hpU2, hpV2, ev3, ev2, ev1, lEv]
    push_cast; linear_combination -(b₀ + 2 * b₁ * s₁) * hb1sq
  have hc1 : c₁ = 5 * c₁s := by
    dsimp only [c₁, c₁s, ev, hpU1, hpV1, ev3, ev2, ev1, lEv]
    push_cast; linear_combination 2 * b₁ * hR0 + (3 * b₀ * s₁ + b₁ * s₁ ^ 2 + 5 * b₁ * s₂) * hb1sq
  have hDh_ev : Dh_small = ev hpDh := by
    dsimp only [Dh_small, ev, hpDh, ev3, ev2, ev1, lEv]; push_cast; ring
  have hWq_ev : W_quot = ev hpWq := by
    dsimp only [W_quot, ev, hpWq, ev3, ev2, ev1, lEv]; push_cast; ring
  have hE1_ev : E₁ = ev hpE1 := by
    dsimp only [E₁, ev, hpE1, ev3, ev2, ev1, lEv]; push_cast; ring
  have hE2_ev : E₂ = ev hpE2 := by
    dsimp only [E₂, ev, hpE2, ev3, ev2, ev1, lEv]; push_cast; ring
  have hDh : D_h = 5 * Dh_small := by
    dsimp only [D_h, N_b, Dh_small]
    linear_combination s₁ * hR1 + 2 * hR0 + (4 * s₂ - s₁ ^ 2) * hb1sq
  have hmul_b : ∀ ua va ub vb : HP3,
      2 * (ev ua * b₁ + ev va * b₀) * (ev ub * b₁ + ev vb * b₀) = ev (hpPair ua va ub vb) := by
    intro ua va ub vb
    simp only [hpPair, ev, hev3_add, hev3_sc, hev3_mul, Int.cast_ofNat]
    linear_combination 2 * ev ua * ev ub * hB20 +
      (ev ua * ev vb + ev va * ev ub) * hB11 + 2 * ev va * ev vb * hB02
  have hp33 : 2 * c₃s ^ 2 = ev hpP33 := by rw [sq, ← mul_assoc]; exact hmul_b hpU3 hpV3 hpU3 hpV3
  have hp32 : 2 * c₃s * c₂s = ev hpP32 := hmul_b hpU3 hpV3 hpU2 hpV2
  have hp22 : 2 * c₂s ^ 2 = ev hpP22 := by rw [sq, ← mul_assoc]; exact hmul_b hpU2 hpV2 hpU2 hpV2
  have hp31 : 2 * c₃s * c₁s = ev hpP31 := hmul_b hpU3 hpV3 hpU1 hpV1
  have hp21 : 2 * c₂s * c₁s = ev hpP21 := hmul_b hpU2 hpV2 hpU1 hpV1
  have hK_br : kummerQuartic45 ![1, s₁, s₂, 5 * x₄] = 25 * ev hpK := by
    simp only [kummerQuartic45, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    dsimp only [ev, hpK, ev3, ev2, ev1, lEv]; push_cast; ring
  have hKr : ev hpK = 0 := by linarith only [hK, hK_br]
  have hD1_br : kummerDup45 ![1, s₁, s₂, 5 * x₄] 0 = 125 * ev hpD1 := by
    simp only [kummerDup45, kummerBiquad45, kummerM14_45, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    dsimp only [ev, hpD1, ev3, ev2, ev1, lEv]; push_cast; ring
  have hD2_br : kummerDup45 ![1, s₁, s₂, 5 * x₄] 1 =
      125 * ev hpD2 - 50 * kummerQuartic45 ![1, s₁, s₂, 5 * x₄] := by
    simp only [kummerDup45, kummerBiquad45, kummerM24_45, kummerQuartic45, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons]
    dsimp only [ev, hpD2, ev3, ev2, ev1, lEv]; push_cast; ring
  have hD3_br : kummerDup45 ![1, s₁, s₂, 5 * x₄] 2 = 125 * ev hpD3 := by
    simp only [kummerDup45, kummerBiquad45, kummerM34_45, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    dsimp only [ev, hpD3, ev3, ev2, ev1, lEv]; push_cast; ring
  have hD4_br : kummerDup45 ![1, s₁, s₂, 5 * x₄] 3 = 625 * ev hpD4 := by
    simp only [kummerDup45, kummerBiquad45, kummerM44_45, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    dsimp only [ev, hpD4, ev3, ev2, ev1, lEv]; push_cast; ring
  have hid1 : 2 * ev hpP33 - 5 * ev hpD1 = 0 := by
    have h := hev3_z s₁ s₂ x₄ _ hid1_chk
    simp only [hev3_sub, hev3_sc, hev3_mul, Int.cast_ofNat] at h
    rw [show ev3 s₁ s₂ x₄ hpK = 0 from hKr, mul_zero, sub_zero] at h; exact h
  have hid2 : 2 * ev hpZ2 - 5 * ev hpD2 = 0 := by
    have h := hev3_z s₁ s₂ x₄ _ hid2_chk
    simp only [hev3_sub, hev3_sc, hev3_mul, Int.cast_ofNat] at h
    rw [show ev3 s₁ s₂ x₄ hpK = 0 from hKr, mul_zero, sub_zero] at h; exact h
  have hid3 : 2 * (ev hpP22 + 2 * ev hpP31 - ev hpE1 * ev hpZ2 - ev hpE2 * ev hpP33) -
      5 * ev hpD3 = 0 := by
    have h := hev3_z s₁ s₂ x₄ _ hid3_chk
    simp only [hev3_sub, hev3_add, hev3_sc, hev3_mul, Int.cast_ofNat] at h
    rw [show ev3 s₁ s₂ x₄ hpK = 0 from hKr, mul_zero, sub_zero] at h; exact h
  have hidW : ev hpE1 * ev hpP32 + ev hpE2 * ev hpP33 - ev hpP31 + ev hpP22 -
      5 * (Dh_small * W_quot) = 0 := by
    have h := hev3_z s₁ s₂ x₄ _ hidW_chk
    simp only [hev3_sub, hev3_add, hev3_sc, hev3_mul, Int.cast_ofNat] at h
    rw [show ev3 s₁ s₂ x₄ hpK = 0 from hKr, mul_zero, sub_zero,
      show ev3 s₁ s₂ x₄ hpDh = Dh_small from hDh_ev.symm,
      show ev3 s₁ s₂ x₄ hpWq = W_quot from hWq_ev.symm] at h; exact h
  have hid4 : 2 * ev hpR - 5 * (ev hpD4 - W_quot ^ 2) = 0 := by
    have h := hev3_z s₁ s₂ x₄ _ hid4_chk
    simp only [hev3_sub, hev3_sc, hev3_mul, Int.cast_ofNat] at h
    rw [show ev3 s₁ s₂ x₄ hpK = 0 from hKr,
      show ev3 s₁ s₂ x₄ hpWq = W_quot from hWq_ev.symm] at h
    dsimp only [ev]; linear_combination h
  have hZ2 : ev hpZ2 = 10 * Dh_small ^ 2 - 2 * ev hpP32 - E₁ * ev hpP33 := by
    simp only [hpZ2, ev, hev3_sub, hev3_sc, hev3_mul, ← hDh_ev, ← hE1_ev, Int.cast_ofNat]; ring
  have hR_val : ev hpR =
      -E₁ * E₂ * ev hpP33 - E₁ * ev hpP22 - 5 * E₁ * ev hpP33 + 10 * E₂ * Dh_small ^ 2 -
        4 * E₂ * ev hpP32 + 50 * Dh_small ^ 2 + 2 * ev hpP21 - 10 * ev hpP32 := by
    simp only [hpR, ev, hev3_sub, hev3_add, hev3_sc, hev3_mul, ← hDh_ev, ← hE1_ev, ← hE2_ev,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat]; ring
  refine ⟨hDh, ?_, ?_, ?_, ?_, ?_⟩
  · have hz1 : 4 * z₁ = 25 * (2 * ev hpP33) := by
      dsimp only [z₁]; rw [hc3]; linear_combination 50 * hp33
    linarith only [hz1, hid1, hD1_br]
  · have hz2 : 4 * z₂ = 25 * (2 * ev hpZ2) := by
      dsimp only [z₂]; rw [hZ2, hDh, hc3, hc2]; linear_combination -100 * hp32 - 50 * E₁ * hp33
    linarith only [hz2, hid2, hD2_br, hK]
  · have hz3 : 4 * z₃ = 25 * (2 * (ev hpP22 + 2 * ev hpP31 - ev hpE1 * ev hpZ2 -
        ev hpE2 * ev hpP33)) := by
      have hz2 : 4 * z₂ = 25 * (2 * ev hpZ2) := by
        dsimp only [z₂]; rw [hZ2, hDh, hc3, hc2]; linear_combination -100 * hp32 - 50 * E₁ * hp33
      dsimp only [z₃]; rw [hc3, hc2, hc1, hE1_ev, hE2_ev]
      linear_combination 50 * hp22 + 100 * hp31 - ev hpE1 * hz2 - 50 * ev hpE2 * hp33
    linarith only [hz3, hid3, hD3_br]
  · have hW : 2 * W = 25 * (ev hpE1 * ev hpP32 + ev hpE2 * ev hpP33 - ev hpP31 + ev hpP22) := by
      dsimp only [W]; rw [hc3, hc2, hc1, hE1_ev, hE2_ev]
      linear_combination 25 * ev hpE1 * hp32 + 25 * ev hpE2 * hp33 - 25 * hp31 + 25 * hp22
    linarith only [hW, hidW]
  · have hrest : 20 * rest = 250 * ev hpR := by
      dsimp only [rest]; rw [hR_val, hc3, hc2, hc1, hDh]
      linear_combination -250 * E₁ * E₂ * hp33 - 250 * E₁ * hp22 - 1250 * E₁ * hp33 -
        1000 * E₂ * hp32 + 500 * hp21 - 2500 * hp32
    linarith only [hrest, hid4, hD4_br]

end SingmastersConjecture

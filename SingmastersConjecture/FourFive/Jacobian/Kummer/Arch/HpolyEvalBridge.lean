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
public import SingmastersConjecture.FourFive.HPolyDefs
public import SingmastersConjecture.FourFive.Jacobian.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Arch.Defs

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 2000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_hpoly_eval_and_bridge (k : Fin 4 → ℝ) :
    (∀ (d : ℕ) (p q : HPoly3), hShape3b d p = true → hShape3b d q = true →
      hShape3b d (hAdd3 p q) = true ∧ hEval3D d (hAdd3 p q) k = hEval3D d p k + hEval3D d q k) ∧
    (∀ (c : ℤ) (d : ℕ) (p : HPoly3), hShape3b d p = true →
      hShape3b d (hScale3 c p) = true ∧ hEval3D d (hScale3 c p) k = (c : ℝ) * hEval3D d p k) ∧
    (∀ (d₁ d₂ : ℕ) (p q : HPoly3), hShape3b d₁ p = true → hShape3b d₂ q = true →
      hShape3b (d₁ + d₂) (hMul3 p q) = true ∧
      hEval3D (d₁ + d₂) (hMul3 p q) k = hEval3D d₁ p k * hEval3D d₂ q k) ∧
    (∀ (ch : List (ℤ × HPoly3)), sosPeeledValid ch = true →
      hShape3b 8 (sosSumPeeled ch) = true ∧
      hEval3D 8 (sosSumPeeled ch) k = (ch.map (fun x => (x.1 : ℝ) * (hEval3D 4 x.2 k) ^ 2)).sum) ∧
    (∀ (dl : List (ℤ × ℕ × ℕ × ℕ)), sosDiagValid dl = true →
      hShape3b 8 (sosBuildDiagChunked dl) = true ∧
      hEval3D 8 (sosBuildDiagChunked dl) k = (dl.map (evalDiagTerm k)).sum) ∧
    (∀ (ol : List (ℤ × ℤ × ℕ × ℕ × ℕ × ℤ × ℕ × ℕ × ℕ)), sosOffValid ol = true →
      hShape3b 8 (sosBuildOffChunked ol) = true ∧
      hEval3D 8 (sosBuildOffChunked ol) k = (ol.map (evalOffTerm k)).sum) ∧
    hEval3D 4 sosK k = rkummerQuarticR45 k ∧
    hEval3D 4 sosD2 k = rkummerDelta2R45 k ∧
    hEval3D 4 sosD3 k = rkummerDelta3R45 k ∧
    hEval3D 4 sosD4 k = rkummerDelta4R45 k ∧
    hEval3D 8 sosK8 k = k 0 ^ 8 + k 1 ^ 8 + k 2 ^ 8 + k 3 ^ 8 :=
by
  exact
    have hShape1b_mono (d₁ d₂ : ℕ) (p : List ℤ) :
        d₁ ≤ d₂ → hShape1b d₁ p = true → hShape1b d₂ p = true := by
      intro hle hp
      induction p generalizing d₁ d₂ with
      | nil => simp [hShape1b]
      | cons a as ih =>
        cases d₁ with
        | zero =>
          cases as with
          | nil => cases d₂ <;> simp [hShape1b]
          | cons _ _ => simp [hShape1b] at hp
        | succ d₁' =>
          cases d₂ with
          | zero => omega
          | succ d₂' =>
            simp only [hShape1b] at hp ⊢
            exact ih d₁' d₂' (by omega) hp
    let rec hEval1D_shift : ∀ (d n : ℕ) (p : List ℤ) (x y : ℝ),
        hShape1b d p = true → hEval1D (d + n) p x y = y ^ n * hEval1D d p x y
      | _, _, [], _, _, _ => by simp [hEval1D]
      | 0, 0, [_], _, _, _ => by simp [hEval1D]
      | 0, _ + 1, [_], _, _, _ => by simp [hEval1D]; ring
      | 0, _, _ :: _ :: _, _, _, h => by simp [hShape1b] at h
      | d + 1, n, c :: cs, x, y, h => by
        have hcs : hShape1b d cs = true := by simpa [hShape1b] using h
        have ih := hEval1D_shift d n cs x y hcs
        rw [Nat.succ_add]
        simp only [hEval1D]
        rw [ih, show d + n + 1 = n + (d + 1) by omega, pow_add]
        ring
    let rec hAdd1_sound : ∀ (d : ℕ) (p q : List ℤ) (x y : ℝ),
        hShape1b d p = true → hShape1b d q = true →
        hShape1b d (hAdd1 p q) = true ∧ hEval1D d (hAdd1 p q) x y =
          hEval1D d p x y + hEval1D d q x y
      | _, [], q, _, _, _, hq => by simp [hAdd1, hEval1D, hq]
      | _, a :: as, [], _, _, hp, _ => by simp [hAdd1, hEval1D, hp]
      | 0, [a], [b], _, _, _, _ => by simp [hAdd1, hShape1b, hEval1D]
      | 0, _ :: _ :: _, _ :: _, _, _, hp, _ => by simp [hShape1b] at hp
      | 0, [_], _ :: _ :: _, _, _, _, hq => by simp [hShape1b] at hq
      | d + 1, a :: as, b :: bs, x, y, hp, hq => by
        have ih := hAdd1_sound d as bs x y
          (by simpa [hShape1b] using hp) (by simpa [hShape1b] using hq)
        refine ⟨?_, ?_⟩
        · simp only [hAdd1, hShape1b]
          exact ih.1
        · simp only [hAdd1, hEval1D]
          rw [ih.2]
          push_cast
          ring
    let rec hScale1_sound : ∀ (d : ℕ) (c : ℤ) (p : List ℤ) (x y : ℝ),
        hShape1b d p = true →
        hShape1b d (hScale1 c p) = true ∧ hEval1D d (hScale1 c p) x y = (c : ℝ) * hEval1D d p x y
      | _, _, [], _, _, _ => by simp [hScale1, hEval1D, hShape1b]
      | 0, _, [_], _, _, _ => by simp [hScale1, hShape1b, hEval1D]
      | 0, _, _ :: _ :: _, _, _, hp => by simp [hShape1b] at hp
      | d + 1, c, a :: as, x, y, hp => by
        have ih := hScale1_sound d c as x y (by simpa [hShape1b] using hp)
        change hShape1b (d + 1) ((c * a) :: hScale1 c as) = true ∧
          hEval1D (d + 1) ((c * a) :: hScale1 c as) x y = (c : ℝ) * hEval1D (d + 1) (a :: as) x y
        refine ⟨by simpa [hShape1b] using ih.1, ?_⟩
        simp only [hEval1D]
        rw [ih.2]
        push_cast
        ring
    let rec hMul1_sound : ∀ (d₁ d₂ : ℕ) (p q : List ℤ) (x y : ℝ),
        hShape1b d₁ p = true → hShape1b d₂ q = true →
        hShape1b (d₁ + d₂) (hMul1 p q) = true ∧
        hEval1D (d₁ + d₂) (hMul1 p q) x y = hEval1D d₁ p x y * hEval1D d₂ q x y
      | _, _, [], _, _, _, _, _ => by simp [hMul1, hShape1b, hEval1D]
      | _, _, _ :: _, [], _, _, _, _ => by simp [hMul1, hShape1b, hEval1D]
      | d₁, d₂, [a], b :: bs, x, y, _, hq => by
        have hsc := hScale1_sound d₂ a (b :: bs) x y hq
        have hsh : hShape1b (d₁ + d₂) (hScale1 a (b :: bs)) = true :=
          hShape1b_mono d₂ (d₁ + d₂) _ (Nat.le_add_left d₂ d₁) hsc.1
        refine ⟨by simpa [hMul1] using hsh, ?_⟩
        have hshift := hEval1D_shift d₂ d₁ (hScale1 a (b :: bs)) x y hsc.1
        rw [Nat.add_comm d₂ d₁] at hshift
        simp only [hMul1]
        rw [hshift, hsc.2]
        cases d₁ with
        | zero => simp [hEval1D]
        | succ d₁' => simp [hEval1D]; ring
      | 0, _, _ :: _ :: _, _ :: _, _, _, hp, _ => by simp [hShape1b] at hp
      | d₁ + 1, d₂, a :: a₂ :: as, b :: bs, x, y, hp, hq => by
        have has : hShape1b d₁ (a₂ :: as) = true := by simpa [hShape1b] using hp
        have ih := hMul1_sound d₁ d₂ (a₂ :: as) (b :: bs) x y has hq
        have hsc := hScale1_sound d₂ a (b :: bs) x y hq
        have hsc_sh : hShape1b (d₁ + 1 + d₂) (hScale1 a (b :: bs)) = true :=
          hShape1b_mono d₂ (d₁ + 1 + d₂) _ (by omega) hsc.1
        have h0_sh : hShape1b (d₁ + 1 + d₂) (0 :: hMul1 (a₂ :: as) (b :: bs)) = true := by
          rw [show d₁ + 1 + d₂ = (d₁ + d₂) + 1 by omega]
          simpa [hShape1b] using ih.1
        have hadd := hAdd1_sound (d₁ + 1 + d₂) (hScale1 a (b :: bs))
          (0 :: hMul1 (a₂ :: as) (b :: bs)) x y hsc_sh h0_sh
        refine ⟨by simpa [hMul1] using hadd.1, ?_⟩
        have hshift := hEval1D_shift d₂ (d₁ + 1) (hScale1 a (b :: bs)) x y hsc.1
        rw [show d₂ + (d₁ + 1) = d₁ + 1 + d₂ by omega] at hshift
        have h0_ev : hEval1D (d₁ + 1 + d₂) (0 :: hMul1 (a₂ :: as) (b :: bs)) x y =
            x * hEval1D (d₁ + d₂) (hMul1 (a₂ :: as) (b :: bs)) x y := by
          rw [show d₁ + 1 + d₂ = (d₁ + d₂) + 1 by omega]
          simp [hEval1D]
        simp only [hMul1]
        rw [hadd.2, hshift, hsc.2, h0_ev, ih.2]
        simp only [hEval1D]
        ring
    let rec hAddMono1_sound : ∀ (idx d : ℕ) (cf : ℤ) (p : List ℤ) (x y : ℝ),
        idx ≤ d → hShape1b d p = true →
        hShape1b d (hAddMono1 idx cf p) = true ∧
        hEval1D d (hAddMono1 idx cf p) x y = hEval1D d p x y + (cf : ℝ) * x ^ idx * y ^ (d - idx)
      | 0, 0, cf, [], x, y, _, _ => by simp [hAddMono1, hShape1b, hEval1D]
      | 0, d + 1, cf, [], x, y, _, _ => by simp [hAddMono1, hShape1b, hEval1D]
      | 0, 0, cf, [c], x, y, _, _ => by simp [hAddMono1, hShape1b, hEval1D]
      | 0, 0, _, _ :: _ :: _, _, _, _, hp => by simp [hShape1b] at hp
      | 0, d + 1, cf, c :: cs, x, y, _, hp => by
        refine ⟨by simpa [hAddMono1, hShape1b] using hp, ?_⟩
        simp only [hAddMono1, hEval1D, Nat.sub_zero, pow_zero, mul_one]
        push_cast
        ring
      | idx + 1, 0, _, _, _, _, hle, _ => by omega
      | idx + 1, d + 1, cf, [], x, y, hle, _ => by
        have ih := hAddMono1_sound idx d cf [] x y (by omega) (by simp [hShape1b])
        refine ⟨by simpa [hAddMono1, hShape1b] using ih.1, ?_⟩
        simp only [hAddMono1, hEval1D, Int.cast_zero, zero_mul, zero_add] at ih ⊢
        rw [ih.2, show d + 1 - (idx + 1) = d - idx by omega, pow_succ']
        ring
      | idx + 1, d + 1, cf, c :: cs, x, y, hle, hp => by
        have hcs : hShape1b d cs = true := by simpa [hShape1b] using hp
        have ih := hAddMono1_sound idx d cf cs x y (by omega) hcs
        refine ⟨by simpa [hAddMono1, hShape1b] using ih.1, ?_⟩
        simp only [hAddMono1, hEval1D]
        rw [ih.2, show d + 1 - (idx + 1) = d - idx by omega, pow_succ']
        ring
    let rec layerAdd_sound {α : Type} (shapeSub : ℕ → α → Bool) (evalSub : ℕ → α → ℝ)
        (addSub : α → α → α) (x : ℝ)
        (add_ok : ∀ d a b, shapeSub d a = true → shapeSub d b = true →
          shapeSub d (addSub a b) = true ∧ evalSub d (addSub a b) = evalSub d a + evalSub d b) :
        ∀ (d : ℕ) (p q : List α),
          layerShapeb shapeSub d p = true → layerShapeb shapeSub d q = true →
          layerShapeb shapeSub d (layerAdd addSub p q) = true ∧
          layerEval evalSub x d (layerAdd addSub p q) =
            layerEval evalSub x d p + layerEval evalSub x d q
      | _, [], q, _, hq => by simp [layerAdd, layerEval, hq]
      | _, a :: as, [], hp, _ => by simp [layerAdd, layerEval, hp]
      | 0, [a], [b], hp, hq => by
        have ha : shapeSub 0 a = true := by simpa [layerShapeb] using hp
        have hb : shapeSub 0 b = true := by simpa [layerShapeb] using hq
        have h := add_ok 0 a b ha hb
        refine ⟨by simpa [layerAdd, layerShapeb] using h.1, ?_⟩
        simp only [layerAdd, layerEval]
        exact h.2
      | 0, _ :: _ :: _, _ :: _, hp, _ => by simp [layerShapeb] at hp
      | 0, [_], _ :: _ :: _, _, hq => by simp [layerShapeb] at hq
      | d + 1, a :: as, b :: bs, hp, hq => by
        simp only [layerShapeb, Bool.and_eq_true] at hp hq
        have h := add_ok (d + 1) a b hp.1 hq.1
        have ih := layerAdd_sound shapeSub evalSub addSub x add_ok d as bs hp.2 hq.2
        refine ⟨by simp [layerAdd, layerShapeb, h.1, ih.1], ?_⟩
        simp only [layerAdd, layerEval]
        rw [h.2, ih.2]
        ring
    let rec layerScale_sound {α : Type} (shapeSub : ℕ → α → Bool) (evalSub : ℕ → α → ℝ)
        (scaleSub : ℤ → α → α) (x : ℝ) (c : ℤ)
        (scale_ok : ∀ d a, shapeSub d a = true →
          shapeSub d (scaleSub c a) = true ∧ evalSub d (scaleSub c a) = (c : ℝ) * evalSub d a) :
        ∀ (d : ℕ) (p : List α),
          layerShapeb shapeSub d p = true →
          layerShapeb shapeSub d (layerScale scaleSub c p) = true ∧
          layerEval evalSub x d (layerScale scaleSub c p) = (c : ℝ) * layerEval evalSub x d p
      | _, [], _ => by simp [layerScale, layerShapeb, layerEval]
      | 0, [a], hp => by
        have ha : shapeSub 0 a = true := by simpa [layerShapeb] using hp
        have h := scale_ok 0 a ha
        refine ⟨by simpa [layerScale, layerShapeb] using h.1, ?_⟩
        simp only [layerScale, List.map_cons, List.map_nil, layerEval]
        exact h.2
      | 0, _ :: _ :: _, hp => by simp [layerShapeb] at hp
      | d + 1, a :: as, hp => by
        simp only [layerShapeb, Bool.and_eq_true] at hp
        have h := scale_ok (d + 1) a hp.1
        have ih := layerScale_sound shapeSub evalSub scaleSub x c scale_ok d as hp.2
        change layerShapeb shapeSub (d + 1) (scaleSub c a :: layerScale scaleSub c as) = true ∧
          layerEval evalSub x (d + 1) (scaleSub c a :: layerScale scaleSub c as) =
            (c : ℝ) * layerEval evalSub x (d + 1) (a :: as)
        refine ⟨by simp [layerShapeb, h.1, ih.1], ?_⟩
        simp only [layerEval]
        rw [h.2, ih.2]
        ring
    let rec layerMul_map_sound {α : Type} (shapeSub : ℕ → α → Bool) (evalSub : ℕ → α → ℝ)
        (mulSub : α → α → α) (x : ℝ)
        (mul_ok : ∀ d₁ d₂ a b, shapeSub d₁ a = true → shapeSub d₂ b = true →
          shapeSub (d₁ + d₂) (mulSub a b) = true ∧ evalSub (d₁ + d₂) (mulSub a b) =
            evalSub d₁ a * evalSub d₂ b) :
        ∀ (d₁ d₂ : ℕ) (a : α) (q : List α),
          shapeSub d₁ a = true → layerShapeb shapeSub d₂ q = true →
          layerShapeb shapeSub (d₁ + d₂) (q.map (mulSub a)) = true ∧
          layerEval evalSub x (d₁ + d₂) (q.map (mulSub a)) = evalSub d₁ a * layerEval evalSub x d₂ q
      | _, _, _, [], _, _ => by simp [layerShapeb, layerEval]
      | d₁, 0, a, [b], ha, hq => by
        have hb : shapeSub 0 b = true := by simpa [layerShapeb] using hq
        have h := mul_ok d₁ 0 a b ha hb
        refine ⟨?_, ?_⟩
        · cases d₁ with
          | zero => simpa [layerShapeb] using h.1
          | succ d₁' => simp [layerShapeb, h.1]
        · cases d₁ with
          | zero => simpa [layerEval] using h.2
          | succ d₁' =>
            simp only [List.map_cons, List.map_nil, layerEval, mul_zero, add_zero]
            exact h.2
      | _, 0, _, _ :: _ :: _, _, hq => by simp [layerShapeb] at hq
      | d₁, d₂ + 1, a, b :: bs, ha, hq => by
        simp only [layerShapeb, Bool.and_eq_true] at hq
        have h := mul_ok d₁ (d₂ + 1) a b ha hq.1
        rw [show d₁ + (d₂ + 1) = d₁ + d₂ + 1 from rfl] at h
        have ih := layerMul_map_sound shapeSub evalSub mulSub x mul_ok d₁ d₂ a bs ha hq.2
        refine ⟨?_, ?_⟩
        · change layerShapeb shapeSub (d₁ + d₂ + 1) (mulSub a b :: bs.map (mulSub a)) = true
          simp only [layerShapeb, Bool.and_eq_true]
          exact ⟨h.1, ih.1⟩
        · change layerEval evalSub x (d₁ + d₂ + 1) (mulSub a b :: bs.map (mulSub a)) =
            evalSub d₁ a * layerEval evalSub x (d₂ + 1) (b :: bs)
          simp only [layerEval]
          rw [h.2, ih.2]
          ring
    let rec layerMul_sound {α : Type} (shapeSub : ℕ → α → Bool) (evalSub : ℕ → α → ℝ)
        (zSub : α) (addSub : α → α → α) (mulSub : α → α → α) (x : ℝ)
        (shape_z : ∀ d, shapeSub d zSub = true)
        (eval_z : ∀ d, evalSub d zSub = 0)
        (add_ok : ∀ d a b, shapeSub d a = true → shapeSub d b = true →
          shapeSub d (addSub a b) = true ∧ evalSub d (addSub a b) = evalSub d a + evalSub d b)
        (mul_ok : ∀ d₁ d₂ a b, shapeSub d₁ a = true → shapeSub d₂ b = true →
          shapeSub (d₁ + d₂) (mulSub a b) = true ∧ evalSub (d₁ + d₂) (mulSub a b) =
            evalSub d₁ a * evalSub d₂ b) :
        ∀ (d₁ d₂ : ℕ) (p q : List α),
          layerShapeb shapeSub d₁ p = true → layerShapeb shapeSub d₂ q = true →
          layerShapeb shapeSub (d₁ + d₂) (layerMul zSub addSub mulSub p q) = true ∧
          layerEval evalSub x (d₁ + d₂) (layerMul zSub addSub mulSub p q) =
            layerEval evalSub x d₁ p * layerEval evalSub x d₂ q
      | _, _, [], _, _, _ => by simp [layerMul, layerShapeb, layerEval]
      | _, _, _ :: _, [], _, _ => by simp [layerMul, layerShapeb, layerEval]
      | 0, d₂, [a], b :: bs, hp, hq => by
        have ha : shapeSub 0 a = true := by simpa [layerShapeb] using hp
        have hm := layerMul_map_sound shapeSub evalSub mulSub x mul_ok 0 d₂ a (b :: bs) ha hq
        refine ⟨by simpa [layerMul] using hm.1, ?_⟩
        simp only [layerMul, layerEval]
        exact hm.2
      | d₁ + 1, d₂, [a], b :: bs, hp, hq => by
        simp only [layerShapeb, Bool.and_eq_true] at hp
        have hm := layerMul_map_sound shapeSub evalSub mulSub x mul_ok (d₁ +
            1) d₂ a (b :: bs) hp.1 hq
        refine ⟨by simpa [layerMul] using hm.1, ?_⟩
        simp only [layerMul, layerEval, mul_zero, add_zero]
        exact hm.2
      | 0, _, _ :: _ :: _, _ :: _, hp, _ => by simp [layerShapeb] at hp
      | d₁ + 1, d₂, a :: a₂ :: as, b :: bs, hp, hq => by
        simp only [layerShapeb, Bool.and_eq_true] at hp
        have hm := layerMul_map_sound shapeSub evalSub mulSub x mul_ok (d₁ +
            1) d₂ a (b :: bs) hp.1 hq
        have ih := layerMul_sound shapeSub evalSub zSub addSub mulSub x shape_z eval_z add_ok mul_ok
          d₁ d₂ (a₂ :: as) (b :: bs) hp.2 hq
        have hz_sh : layerShapeb shapeSub (d₁ + 1 + d₂)
            (zSub :: layerMul zSub addSub mulSub (a₂ :: as) (b :: bs)) = true := by
          rw [show d₁ + 1 + d₂ = (d₁ + d₂) + 1 by omega]
          simp [layerShapeb, shape_z, ih.1]
        have hadd := layerAdd_sound shapeSub evalSub addSub x add_ok (d₁ + 1 + d₂)
          ((b :: bs).map (mulSub a)) (zSub :: layerMul zSub addSub mulSub (a₂ :: as) (b :: bs))
          hm.1 hz_sh
        refine ⟨by simpa [layerMul] using hadd.1, ?_⟩
        have hz_ev : layerEval evalSub x (d₁ + 1 + d₂)
            (zSub :: layerMul zSub addSub mulSub (a₂ :: as) (b :: bs)) =
            x * layerEval evalSub x (d₁ + d₂) (layerMul zSub addSub mulSub (a₂ :: as) (b :: bs)) :=
              by
          rw [show d₁ + 1 + d₂ = (d₁ + d₂) + 1 by omega]
          simp [layerEval, eval_z]
        simp only [layerMul]
        rw [hadd.2, hm.2, hz_ev, ih.2]
        simp only [layerEval]
        ring
    let rec layerAddMono_sound {α β : Type} (shapeSub : ℕ → α → Bool) (evalSub : ℕ → α → ℝ)
        (zSub : α) (subUpd : β → α → α) (x : ℝ) (arg : β) (delta : ℕ → ℝ)
        (shape_z : ∀ d, shapeSub d zSub = true)
        (eval_z : ∀ d, evalSub d zSub = 0)
        (req : ℕ → Prop)
        (upd_ok : ∀ m a, req m → shapeSub m a = true →
          shapeSub m (subUpd arg a) = true ∧ evalSub m (subUpd arg a) = evalSub m a + delta m) :
        ∀ (idx d : ℕ) (p : List α),
          idx ≤ d → req (d - idx) → layerShapeb shapeSub d p = true →
          layerShapeb shapeSub d (layerAddMono zSub subUpd idx arg p) = true ∧
          layerEval evalSub x d (layerAddMono zSub subUpd idx arg p) =
            layerEval evalSub x d p + x ^ idx * delta (d - idx)
      | 0, 0, [], _, hreq, _ => by
        have h := upd_ok 0 zSub (by simpa using hreq) (shape_z 0)
        refine ⟨by simpa [layerAddMono, layerShapeb] using h.1, ?_⟩
        simp [layerAddMono, layerEval, h.2, eval_z]
      | 0, d + 1, [], _, hreq, _ => by
        have h := upd_ok (d + 1) zSub (by simpa using hreq) (shape_z (d + 1))
        refine ⟨by simp [layerAddMono, layerShapeb, h.1], ?_⟩
        simp [layerAddMono, layerEval, h.2, eval_z]
      | 0, 0, [a], _, hreq, hp => by
        have ha : shapeSub 0 a = true := by simpa [layerShapeb] using hp
        have h := upd_ok 0 a (by simpa using hreq) ha
        refine ⟨by simpa [layerAddMono, layerShapeb] using h.1, ?_⟩
        simp [layerAddMono, layerEval, h.2]
      | 0, 0, _ :: _ :: _, _, _, hp => by simp [layerShapeb] at hp
      | 0, d + 1, a :: as, _, hreq, hp => by
        simp only [layerShapeb, Bool.and_eq_true] at hp
        have h := upd_ok (d + 1) a (by simpa using hreq) hp.1
        refine ⟨by simp [layerAddMono, layerShapeb, h.1, hp.2], ?_⟩
        simp [layerAddMono, layerEval, h.2]
        ring
      | idx + 1, 0, _, hle, _, _ => by omega
      | idx + 1, d + 1, [], hle, hreq, _ => by
        have ih :=
            layerAddMono_sound shapeSub evalSub zSub subUpd x arg delta shape_z eval_z req upd_ok
          idx d [] (by omega) (by simpa [Nat.succ_sub_succ_eq_sub] using hreq) (by simp
            [layerShapeb])
        refine ⟨by simp [layerAddMono, layerShapeb, shape_z, ih.1], ?_⟩
        simp only [layerAddMono, layerEval, eval_z, zero_add] at ih ⊢
        rw [ih.2, Nat.succ_sub_succ_eq_sub, pow_succ']
        ring
      | idx + 1, d + 1, a :: as, hle, hreq, hp => by
        simp only [layerShapeb, Bool.and_eq_true] at hp
        have ih :=
            layerAddMono_sound shapeSub evalSub zSub subUpd x arg delta shape_z eval_z req upd_ok
          idx d as (by omega) (by simpa [Nat.succ_sub_succ_eq_sub] using hreq) hp.2
        refine ⟨by simp [layerAddMono, layerShapeb, hp.1, ih.1], ?_⟩
        simp only [layerAddMono, layerEval]
        rw [ih.2, Nat.succ_sub_succ_eq_sub, pow_succ']
        ring
    have hAdd2_sound (x1 x2 x3 : ℝ) : ∀ (d : ℕ) (p q : HPoly2),
        hShape2b d p = true → hShape2b d q = true →
        hShape2b d (hAdd2 p q) = true ∧
        hEval2D d (hAdd2 p q) x1 x2 x3 = hEval2D d p x1 x2 x3 + hEval2D d q x1 x2 x3 :=
      layerAdd_sound hShape1b (fun d cs => hEval1D d cs x2 x3) hAdd1 x1
        (fun d a b ha hb => hAdd1_sound d a b x2 x3 ha hb)
    have hScale2_sound (x1 x2 x3 : ℝ) (c : ℤ) : ∀ (d : ℕ) (p : HPoly2),
        hShape2b d p = true →
        hShape2b d (hScale2 c p) = true ∧
        hEval2D d (hScale2 c p) x1 x2 x3 = (c : ℝ) * hEval2D d p x1 x2 x3 :=
      layerScale_sound hShape1b (fun d cs => hEval1D d cs x2 x3) hScale1 x1 c
        (fun d a ha => hScale1_sound d c a x2 x3 ha)
    have hMul2_sound (x1 x2 x3 : ℝ) : ∀ (d₁ d₂ : ℕ) (p q : HPoly2),
        hShape2b d₁ p = true → hShape2b d₂ q = true →
        hShape2b (d₁ + d₂) (hMul2 p q) = true ∧
        hEval2D (d₁ + d₂) (hMul2 p q) x1 x2 x3 = hEval2D d₁ p x1 x2 x3 * hEval2D d₂ q x1 x2 x3 :=
      layerMul_sound hShape1b (fun d cs => hEval1D d cs x2 x3) [] hAdd1 hMul1 x1
        (fun _ => by simp [hShape1b]) (fun _ => by simp [hEval1D])
        (fun d a b ha hb => hAdd1_sound d a b x2 x3 ha hb)
        (fun d₁ d₂ a b ha hb => hMul1_sound d₁ d₂ a b x2 x3 ha hb)
    have hAddMono2_sound (b c : ℕ) (cf : ℤ) (d : ℕ) (p : HPoly2) (x1 x2 x3 : ℝ)
        (hbc : b + c ≤ d) (hp : hShape2b d p = true) :
        hShape2b d (hAddMono2 b c cf p) = true ∧
        hEval2D d (hAddMono2 b c cf p) x1 x2 x3 =
          hEval2D d p x1 x2 x3 + (cf : ℝ) * x1 ^ b * x2 ^ c * x3 ^ (d - b - c) := by
      have h := layerAddMono_sound hShape1b (fun m cs => hEval1D m cs x2 x3) []
        (fun (c', cf') => hAddMono1 c' cf') x1 (c, cf)
        (fun m => (cf : ℝ) * x2 ^ c * x3 ^ (m - c))
        (fun _ => by simp [hShape1b]) (fun _ => by simp [hEval1D]) (fun m => c ≤ m)
        (fun m a hm ha => hAddMono1_sound c m cf a x2 x3 hm ha)
        b d p (by omega) (by omega) hp
      refine ⟨h.1, ?_⟩
      dsimp only [hEval2D, hAddMono2]
      rw [h.2]
      ring
    have hAdd3_sound (k : Fin 4 → ℝ) : ∀ (d : ℕ) (p q : HPoly3),
        hShape3b d p = true → hShape3b d q = true →
        hShape3b d (hAdd3 p q) = true ∧
        hEval3D d (hAdd3 p q) k = hEval3D d p k + hEval3D d q k :=
      layerAdd_sound hShape2b (fun d q => hEval2D d q (k 1) (k 2) (k 3)) hAdd2 (k 0)
        (hAdd2_sound (k 1) (k 2) (k 3))
    have hScale3_sound (k : Fin 4 → ℝ) (c : ℤ) : ∀ (d : ℕ) (p : HPoly3),
        hShape3b d p = true →
        hShape3b d (hScale3 c p) = true ∧
        hEval3D d (hScale3 c p) k = (c : ℝ) * hEval3D d p k :=
      layerScale_sound hShape2b (fun d q => hEval2D d q (k 1) (k 2) (k 3)) hScale2 (k 0) c
        (hScale2_sound (k 1) (k 2) (k 3) c)
    have hMul3_sound (k : Fin 4 → ℝ) : ∀ (d₁ d₂ : ℕ) (p q : HPoly3),
        hShape3b d₁ p = true → hShape3b d₂ q = true →
        hShape3b (d₁ + d₂) (hMul3 p q) = true ∧
        hEval3D (d₁ + d₂) (hMul3 p q) k = hEval3D d₁ p k * hEval3D d₂ q k :=
      layerMul_sound hShape2b (fun d q => hEval2D d q (k 1) (k 2) (k 3)) [] hAdd2 hMul2 (k 0)
        (fun _ => by simp [hShape2b, layerShapeb]) (fun _ => by simp [hEval2D, layerEval])
        (hAdd2_sound (k 1) (k 2) (k 3))
        (hMul2_sound (k 1) (k 2) (k 3))
    have hAddMono3_sound (a b c : ℕ) (cf : ℤ) (d : ℕ) (p : HPoly3) (k : Fin 4 → ℝ)
        (habc : a + b + c ≤ d) (hp : hShape3b d p = true) :
        hShape3b d (hAddMono3 a b c cf p) = true ∧
        hEval3D d (hAddMono3 a b c cf p) k =
          hEval3D d p k + (cf : ℝ) * k 0 ^ a * k 1 ^ b * k 2 ^ c * k 3 ^ (d - a - b - c) := by
      have h := layerAddMono_sound hShape2b (fun m q => hEval2D m q (k 1) (k 2) (k 3)) []
        (fun (b', c', cf') => hAddMono2 b' c' cf') (k 0) (b, c, cf)
        (fun m => (cf : ℝ) * k 1 ^ b * k 2 ^ c * k 3 ^ (m - b - c))
        (fun _ => by simp [hShape2b, layerShapeb]) (fun _ => by simp [hEval2D, layerEval])
        (fun m => b + c ≤ m)
        (fun m q hm hq => hAddMono2_sound b c cf m q (k 1) (k 2) (k 3) hm hq)
        a d p (by omega) (by omega) hp
      refine ⟨h.1, ?_⟩
      dsimp only [hEval3D, hAddMono3]
      rw [h.2]
      ring
    let rec sosSumPeeled_foldl_sound (k : Fin 4 → ℝ) :
        ∀ (ch : List (ℤ × HPoly3)) (acc : HPoly3),
          hShape3b 8 acc = true → sosPeeledValid ch = true →
          hShape3b 8 (ch.foldl (fun a ⟨c, r⟩ => hAdd3 a (hScale3 c (hMul3 r r))) acc) = true ∧
          hEval3D 8 (ch.foldl (fun a ⟨c, r⟩ => hAdd3 a (hScale3 c (hMul3 r r))) acc) k =
            hEval3D 8 acc k + (ch.map (fun x => (x.1 : ℝ) * (hEval3D 4 x.2 k) ^ 2)).sum
      | [], acc, hacc, _ => by simp [List.foldl, hacc]
      | (c, r) :: ch, acc, hacc, hch => by
        simp only [sosPeeledValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hch
        rcases hch with ⟨⟨_, hr⟩, hrest⟩
        have hm := hMul3_sound k 4 4 r r hr hr
        have hsc := hScale3_sound k c 8 (hMul3 r r) hm.1
        have hadd := hAdd3_sound k 8 acc (hScale3 c (hMul3 r r)) hacc hsc.1
        have ih := sosSumPeeled_foldl_sound k ch (hAdd3 acc (hScale3 c (hMul3 r r))) hadd.1 hrest
        refine ⟨ih.1, ?_⟩
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih.2, hadd.2, hsc.2, hm.2]
        ring
    have sosSumPeeled_sound (k : Fin 4 → ℝ) (ch : List (ℤ × HPoly3))
        (hch : sosPeeledValid ch = true) :
        hShape3b 8 (sosSumPeeled ch) = true ∧
        hEval3D 8 (sosSumPeeled ch) k = (ch.map (fun x => (x.1 : ℝ) *
          (hEval3D 4 x.2 k) ^ 2)).sum := by
      have h := sosSumPeeled_foldl_sound k ch [] rfl hch
      refine ⟨h.1, ?_⟩
      rw [sosSumPeeled, h.2]
      simp [hEval3D, layerEval]
    let rec sosBuildDiag_foldl_sound (k : Fin 4 → ℝ) :
        ∀ (dl : List (ℤ × ℕ × ℕ × ℕ)) (acc : HPoly3),
          hShape3b 8 acc = true → sosDiagValid dl = true →
          hShape3b 8 (sosBuildDiag dl acc) = true ∧
          hEval3D 8 (sosBuildDiag dl acc) k = hEval3D 8 acc k + (dl.map (evalDiagTerm k)).sum
      | [], acc, hacc, _ => by simp [sosBuildDiag, List.foldl, hacc]
      | (c, a, b, g) :: dl, acc, hacc, hdl => by
        simp only [sosDiagValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hdl
        rcases hdl with ⟨⟨_, habg⟩, hrest⟩
        have hupd := hAddMono3_sound (2 * a) (2 * b) (2 * g) c 8 acc k (by omega) hacc
        have ih := sosBuildDiag_foldl_sound k dl (hAddMono3 (2 * a) (2 * b) (2 *
            g) c acc) hupd.1 hrest
        refine ⟨ih.1, ?_⟩
        simp only [sosBuildDiag, List.foldl_cons, List.map_cons, List.sum_cons,
            evalDiagTerm] at ih ⊢
        rw [ih.2, hupd.2]
        have hexp : 8 - 2 * a - 2 * b - 2 * g = 2 * (4 - a - b - g) := by omega
        rw [hexp]
        ring
    let rec sosBuildOff_foldl_sound (k : Fin 4 → ℝ) :
        ∀ (ol : List (ℤ × ℤ × ℕ × ℕ × ℕ × ℤ × ℕ × ℕ × ℕ)) (acc : HPoly3),
          hShape3b 8 acc = true → sosOffValid ol = true →
          hShape3b 8 (sosBuildOff ol acc) = true ∧
          hEval3D 8 (sosBuildOff ol acc) k = hEval3D 8 acc k + (ol.map (evalOffTerm k)).sum
      | [], acc, hacc, _ => by simp [sosBuildOff, List.foldl, hacc]
      | (c, s1, a1, b1, g1, s2, a2, b2, g2) :: ol, acc, hacc, hol => by
        simp only [sosOffValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hol
        rcases hol with ⟨⟨_, h1, h2⟩, hrest⟩
        have u1 := hAddMono3_sound (2 * a1) (2 * b1) (2 * g1) (c * s1 * s1) 8 acc k (by omega) hacc
        have u2 := hAddMono3_sound (a1 + a2) (b1 + b2) (g1 + g2) (2 * c * s1 *
            s2) 8 _ k (by omega) u1.1
        have u3 := hAddMono3_sound (2 * a2) (2 * b2) (2 * g2) (c * s2 * s2) 8 _ k (by omega) u2.1
        have ih := sosBuildOff_foldl_sound k ol _ u3.1 hrest
        refine ⟨ih.1, ?_⟩
        simp only [sosBuildOff, List.foldl_cons, List.map_cons, List.sum_cons, evalOffTerm] at ih ⊢
        rw [ih.2, u3.2, u2.2, u1.2]
        have e1 : 8 - 2 * a1 - 2 * b1 - 2 * g1 = 2 * (4 - a1 - b1 - g1) := by omega
        have e2 : 8 - (a1 + a2) - (b1 + b2) - (g1 + g2) = (4 - a1 - b1 - g1) +
            (4 - a2 - b2 - g2) := by omega
        have e3 : 8 - 2 * a2 - 2 * b2 - 2 * g2 = 2 * (4 - a2 - b2 - g2) := by omega
        rw [e1, e2, e3, pow_add]
        push_cast
        ring
    let rec listChunks8_flatten {α : Type} : ∀ l : List α, (listChunks8 l).flatten = l
      | [] => rfl
      | [_] => rfl
      | [_, _] => rfl
      | [_, _, _] => rfl
      | [_, _, _, _] => rfl
      | [_, _, _, _, _] => rfl
      | [_, _, _, _, _, _] => rfl
      | [_, _, _, _, _, _, _] => rfl
      | a :: b :: c :: d :: e :: f :: g :: h :: rest => by
        simp only [listChunks8, List.flatten_cons, List.cons_append, List.nil_append]
        rw [listChunks8_flatten rest]
    let rec sosChunked_foldr_sound {α : Type} (k : Fin 4 → ℝ)
        (B : List α → HPoly3) (ev : α → ℝ) (P : α → Bool)
        (hB : ∀ ch : List α, ch.all P = true →
          hShape3b 8 (B ch) = true ∧ hEval3D 8 (B ch) k = (ch.map ev).sum) :
        ∀ cs : List (List α), cs.flatten.all P = true →
          hShape3b 8 (cs.foldr (fun ch acc => hAdd3 (B ch) acc) []) = true ∧
          hEval3D 8 (cs.foldr (fun ch acc => hAdd3 (B ch) acc) []) k =
            (cs.flatten.map ev).sum
      | [], _ => by simp [hShape3b, layerShapeb, hEval3D, layerEval]
      | ch :: cs, hvalid => by
        simp only [List.flatten_cons, List.all_append, Bool.and_eq_true] at hvalid
        have h1 := hB ch hvalid.1
        have ih := sosChunked_foldr_sound k B ev P hB cs hvalid.2
        have hadd := hAdd3_sound k 8 (B ch) (cs.foldr (fun ch acc => hAdd3 (B ch) acc) []) h1.1 ih.1
        refine ⟨hadd.1, ?_⟩
        simp only [List.foldr_cons, List.flatten_cons, List.map_append, List.sum_append]
        rw [hadd.2, h1.2, ih.2]
    by
      refine ⟨hAdd3_sound k, fun c => hScale3_sound k c, hMul3_sound k, sosSumPeeled_sound k,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro dl hdl
        have hB : ∀ ch : List (ℤ × ℕ × ℕ × ℕ),
            ch.all (fun ⟨c, a, b, g⟩ => decide (0 < c ∧ a + b + g ≤ 4)) = true →
            hShape3b 8 (sosBuildDiag ch []) = true ∧
            hEval3D 8 (sosBuildDiag ch []) k = (ch.map (evalDiagTerm k)).sum := by
          intro ch hch
          have h := sosBuildDiag_foldl_sound k ch [] rfl hch
          exact ⟨h.1, by rw [h.2]; simp [hEval3D, layerEval]⟩
        have h := sosChunked_foldr_sound k (fun ch => sosBuildDiag ch []) (evalDiagTerm k) _ hB
          (listChunks8 dl) (by rw [listChunks8_flatten]; exact hdl)
        rw [listChunks8_flatten] at h
        exact h
      · intro ol hol
        have hB : ∀ ch : List (ℤ × ℤ × ℕ × ℕ × ℕ × ℤ × ℕ × ℕ × ℕ),
            ch.all (fun ⟨c, _, a1, b1, g1, _, a2, b2, g2⟩ =>
              decide (0 < c ∧ a1 + b1 + g1 ≤ 4 ∧ a2 + b2 + g2 ≤ 4)) = true →
            hShape3b 8 (sosBuildOff ch []) = true ∧
            hEval3D 8 (sosBuildOff ch []) k = (ch.map (evalOffTerm k)).sum := by
          intro ch hch
          have h := sosBuildOff_foldl_sound k ch [] rfl hch
          exact ⟨h.1, by rw [h.2]; simp [hEval3D, layerEval]⟩
        have h := sosChunked_foldr_sound k (fun ch => sosBuildOff ch []) (evalOffTerm k) _ hB
          (listChunks8 ol) (by rw [listChunks8_flatten]; exact hol)
        rw [listChunks8_flatten] at h
        exact h
      · simp only [sosK, hEval3D, hEval2D, layerEval, hEval1D, rkummerQuarticR45,
          Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
        ring
      · simp only [sosD2, hEval3D, hEval2D, layerEval, hEval1D, rkummerDelta2R45,
          Int.cast_ofNat, Int.cast_neg, Int.cast_zero]
        ring
      · simp only [sosD3, hEval3D, hEval2D, layerEval, hEval1D, rkummerDelta3R45,
          Int.cast_ofNat, Int.cast_neg, Int.cast_zero]
        ring
      · simp only [sosD4, hEval3D, hEval2D, layerEval, hEval1D, rkummerDelta4R45,
          Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
        ring
      · have u0 := hAddMono3_sound 0 0 0 1 8 [] k (by omega) rfl
        have u1 := hAddMono3_sound 0 0 8 1 8 _ k (by omega) u0.1
        have u2 := hAddMono3_sound 0 8 0 1 8 _ k (by omega) u1.1
        have u3 := hAddMono3_sound 8 0 0 1 8 _ k (by omega) u2.1
        dsimp only [sosK8]
        rw [u3.2, u2.2, u1.2, u0.2]
        simp only [hEval3D, layerEval]
        norm_num
        ring

end SingmastersConjecture

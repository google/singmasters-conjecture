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
public import SingmastersConjecture.FourFive.Jacobian.Kummer.GcdDivides16

@[expose] public section

namespace SingmastersConjecture

private def box8List45 : List (ℤ × ℤ × ℤ × ℤ) :=
  [(0, 1, 0, 0), (0, 1, 1, 1), (0, 1, -1, 1), (0, 1, 2, 4), (0, 1, -2, 4),
   (0, 4, 2, 1), (0, 4, -2, 1), (1, 1, -2, 2), (1, 1, 0, 4), (1, -1, -2, -2),
   (1, -1, 0, -4), (1, 3, 0, 8), (1, 0, -4, 0), (1, 0, -1, 5), (1, 2, 0, 2),
   (1, 0, -1, 0), (1, 2, -3, 1), (1, -2, 0, -2), (1, 2, 0, 7), (1, -3, 2, 6),
   (1, 3, 2, -6), (1, -2, 0, 3), (4, -7, 5, -7), (5, 1, -8, 4), (5, 0, 0, 4),
   (5, -1, -3, -4)]

private def isQrOk45 (v : ℕ) : Bool :=
  (let r := v % 16; r == 0 || r == 1 || r == 4 || r == 9) &&
  (let r := v % 9; r == 0 || r == 1 || r == 4 || r == 7) &&
  (let r := v % 5; r == 0 || r == 1 || r == 4) &&
  (let r := v % 7; r == 0 || r == 1 || r == 2 || r == 4)

private def allZ45 : ℕ → (ℤ → Bool) → Bool
  | 0, _ => true
  | m + 1, f => f ((m : ℤ) - 8) && allZ45 m f

private def okSol45 (k1 k2 k3 k4 : ℤ) : Bool :=
  (k1 != 1 && k2 % k1 == 0 && k3 % k1 == 0 && k4 % k1 == 0) ||
  box8List45.any (· == (k1, k2, k3, k4))

private def chkSlice45 (k1 k2 k3 : ℤ) : Bool :=
  let a := k2 * k2 - 4 * k1 * k3
  let b0 := 10 * k1 ^ 3 + 4 * k1 ^ 2 * k2 - 5 * k1 * k2 * k3 + k2 * k3 ^ 2
  let c := 16 * k1 ^ 4 + 100 * k1 ^ 3 * k2 + 40 * k1 ^ 3 * k3 + 20 * k1 ^ 2 * k2 * k3 +
    33 * k1 ^ 2 * k3 ^ 2 - 20 * k1 * k2 ^ 3 - 16 * k1 * k2 ^ 2 * k3 +
    10 * k1 * k3 ^ 3 + k3 ^ 4
  if a == 0 then
    if b0.natAbs * 16 < c.natAbs then true
    else allZ45 17 fun k4 => (2 * b0 * k4 != c) || okSol45 k1 k2 k3 k4
  else
    let ap := if 0 < a then a else -a
    let bp := if 0 < a then -2 * b0 else 2 * b0
    let cp := if 0 < a then c else -c
    let qm8 := 64 * ap - 8 * bp + cp
    let qp8 := 64 * ap + 8 * bp + cp
    if (qm8 < 0 && qp8 < 0) || (16 * ap ≤ bp && 0 < qm8) || (bp ≤ -16 * ap && 0 < qp8) then true
    else
      let d0 := b0 * b0 - a * c
      if d0 < 0 then true
      else
        let v := d0.toNat / 4
        let ok := isQrOk45 v && (if v % 4 == 0 then isQrOk45 (v / 4) else true) &&
          (if v % 5 == 0 then v % 25 == 0 && isQrOk45 (v / 25) else true)
        if !ok then true
        else allZ45 17 fun k4 => ((a * k4 - 2 * b0) * k4 != -c) || okSol45 k1 k2 k3 k4

private lemma allZ45_sound : ∀ {n : ℕ} {f : ℤ → Bool},
    allZ45 n f = true → ∀ k : ℤ, -8 ≤ k → k < (n : ℤ) - 8 → f k = true
  | 0, _, _, _, hlo, hhi => by omega
  | m + 1, f, h, k, hlo, hhi => by
    simp only [allZ45, Bool.and_eq_true] at h
    by_cases heq : k = (m : ℤ) - 8
    · exact heq ▸ h.1
    · exact allZ45_sound h.2 k hlo (by omega)

private lemma isQrOk45_sq (q : ℕ) : isQrOk45 (q ^ 2) = true := by
  have h16 : ∀ r : Fin 16, let x := r.1 * r.1 % 16; x == 0 || x == 1 || x == 4 || x == 9 := by
    decide
  have h9 : ∀ r : Fin 9, let x := r.1 * r.1 % 9; x == 0 || x == 1 || x == 4 || x == 7 := by decide
  have h5 : ∀ r : Fin 5, let x := r.1 * r.1 % 5; x == 0 || x == 1 || x == 4 := by decide
  have h7 : ∀ r : Fin 7, let x := r.1 * r.1 % 7; x == 0 || x == 1 || x == 2 || x == 4 := by decide
  have c16 := h16 ⟨q % 16, Nat.mod_lt q (by omega)⟩
  have c9 := h9 ⟨q % 9, Nat.mod_lt q (by omega)⟩
  have c5 := h5 ⟨q % 5, Nat.mod_lt q (by omega)⟩
  have c7 := h7 ⟨q % 7, Nat.mod_lt q (by omega)⟩
  dsimp only at c16 c9 c5 c7; rw [← Nat.mul_mod, ← sq] at c16 c9 c5 c7
  simp only [isQrOk45, Bool.and_eq_true, c16, c9, c5, c7, and_self]

private lemma qr_div_ok45 {d0 m : ℤ} (hd : d0 = 4 * m ^ 2) :
    let v := d0.toNat / 4
    (isQrOk45 v && (if v % 4 == 0 then isQrOk45 (v / 4) else true) &&
      (if v % 5 == 0 then v % 25 == 0 && isQrOk45 (v / 25) else true)) = true := by
  have hv : d0.toNat / 4 = m.natAbs ^ 2 := by
    have h1 : d0 = ((4 * m.natAbs ^ 2 : ℕ) : ℤ) := by push_cast; rw [sq_abs]; exact hd
    rw [h1, Int.toNat_natCast]; omega
  have hdiv : ∀ p : ℕ, p.Prime → p ∣ m.natAbs ^ 2 →
      m.natAbs ^ 2 % p ^ 2 = 0 ∧ m.natAbs ^ 2 / p ^ 2 = (m.natAbs / p) ^ 2 := by
    intro p hp hdvd
    rcases hp.dvd_of_dvd_pow hdvd with ⟨q, hq⟩
    have hsq : m.natAbs ^ 2 = p ^ 2 * q ^ 2 := by rw [hq]; ring
    have hqp : m.natAbs / p = q := by rw [hq, Nat.mul_div_cancel_left q hp.pos]
    rw [hqp, hsq, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (pow_pos hp.pos 2)]
    exact ⟨rfl, rfl⟩
  dsimp only; rw [hv]; simp only [Bool.and_eq_true, isQrOk45_sq, true_and]
  constructor
  · split_ifs with h
    · have h2 : 2 ∣ m.natAbs ^ 2 := Nat.dvd_of_mod_eq_zero (by have := beq_iff_eq.mp h; omega)
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, (hdiv 2 Nat.prime_two h2).2]; exact isQrOk45_sq _
    · rfl
  · split_ifs with h
    · have h5 : 5 ∣ m.natAbs ^ 2 := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
      obtain ⟨hm25, hd25⟩ := hdiv 5 (by norm_num) h5
      simp only [show (25 : ℕ) = 5 ^ 2 from rfl, hm25, hd25, isQrOk45_sq, beq_self_eq_true,
        Bool.true_and]
    · rfl

private lemma chkSlice45_sound (k1 k2 k3 k4 : ℤ) (hk4l : -8 ≤ k4) (hk4u : k4 ≤ 8)
    (hq : rkummerQuartic45 ![k1, k2, k3, k4] = 0) (hchk : chkSlice45 k1 k2 k3 = true) :
    okSol45 k1 k2 k3 k4 = true := by
  dsimp only [chkSlice45] at hchk
  set a := k2 * k2 - 4 * k1 * k3
  set b0 := 10 * k1 ^ 3 + 4 * k1 ^ 2 * k2 - 5 * k1 * k2 * k3 + k2 * k3 ^ 2
  set c := 16 * k1 ^ 4 + 100 * k1 ^ 3 * k2 + 40 * k1 ^ 3 * k3 + 20 * k1 ^ 2 * k2 * k3 +
    33 * k1 ^ 2 * k3 ^ 2 - 20 * k1 * k2 ^ 3 - 16 * k1 * k2 ^ 2 * k3 +
    10 * k1 * k3 ^ 3 + k3 ^ 4
  have hquad : a * k4 ^ 2 - 2 * b0 * k4 + c = 0 := by
    rw [← hq]; dsimp only [rkummerQuartic45, a, b0, c, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; ring
  by_cases ha : a = 0
  · simp only [ha, beq_self_eq_true, ↓reduceIte] at hchk
    have hlin : 2 * b0 * k4 = c := by rw [ha] at hquad; linarith only [hquad]
    have hnot : ¬ (b0.natAbs * 16 < c.natAbs) := by
      have hc : c.natAbs = 2 * b0.natAbs * k4.natAbs := by
        rw [← hlin, Int.natAbs_mul, Int.natAbs_mul]; rfl
      have := Nat.mul_le_mul_left (2 * b0.natAbs) (show k4.natAbs ≤ 8 by omega)
      omega
    rw [if_neg hnot] at hchk
    simpa [hlin] using allZ45_sound hchk k4 hk4l (by omega)
  · simp only [beq_false_of_ne ha, Bool.false_eq_true, ↓reduceIte] at hchk
    set ap := if 0 < a then a else -a
    set bp := if 0 < a then -2 * b0 else 2 * b0
    set cp := if 0 < a then c else -c
    have hap : 0 < ap := by dsimp [ap]; split_ifs <;> omega
    have hqp : ap * k4 ^ 2 + bp * k4 + cp = 0 := by
      dsimp [ap, bp, cp]; split_ifs <;> linarith only [hquad]
    set qm8 := 64 * ap - 8 * bp + cp
    set qp8 := 64 * ap + 8 * bp + cp
    have hnot_rng : ¬ ((qm8 < 0 ∧ qp8 < 0) ∨ (16 * ap ≤ bp ∧ 0 < qm8) ∨
        (bp ≤ -16 * ap ∧ 0 < qp8)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have hid : 16 * (ap * k4 ^ 2 + bp * k4 + cp) =
            (8 - k4) * qm8 + (8 + k4) * qp8 - 16 * ap * (64 - k4 ^ 2) := by dsimp [qm8, qp8]; ring
        have hm1 := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ 8 - k4) (by omega : qm8 + 1 ≤ 0)
        have hm2 := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ 8 + k4) (by omega : qp8 + 1 ≤ 0)
        have h64 : 0 ≤ 64 - k4 ^ 2 := by
          rw [show 64 - k4 ^ 2 = (8 - k4) * (8 + k4) by ring]
          exact mul_nonneg (by omega) (by omega)
        have hm3 := mul_nonneg (by omega : 0 ≤ 16 * ap) h64
        linarith only [hqp, hid, hm1, hm2, hm3]
      · have hid : (ap * k4 ^ 2 + bp * k4 + cp) - qm8 = (k4 + 8) * (ap * (k4 - 8) + bp) := by
          dsimp [qm8]; ring
        have hlin : 0 ≤ ap * (k4 - 8) + bp := by
          have := mul_nonneg hap.le (by omega : 0 ≤ k4 + 8); linarith only [h1, this]
        have := mul_nonneg (by omega : 0 ≤ k4 + 8) hlin
        linarith only [hqp, h2, hid, this]
      · have hid : (ap * k4 ^ 2 + bp * k4 + cp) - qp8 = (8 - k4) * (-ap * (k4 + 8) - bp) := by
          dsimp [qp8]; ring
        have hlin : 0 ≤ -ap * (k4 + 8) - bp := by
          have := mul_nonneg hap.le (by omega : 0 ≤ 8 - k4); linarith only [h1, this]
        have := mul_nonneg (by omega : 0 ≤ 8 - k4) hlin
        linarith only [hqp, h2, hid, this]
    have hif_rng : ((decide (qm8 < 0) && decide (qp8 < 0)) ||
        (decide (16 * ap ≤ bp) && decide (0 < qm8)) ||
        (decide (bp ≤ -16 * ap) && decide (0 < qp8))) = false := by
      rw [Bool.eq_false_iff]; intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; tauto
    rw [hif_rng] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hm2 : (2 : ℤ) ∣ a * k4 - b0 := by
      have hq2 : rkummerQuarticR45 ![(k1 : ZMod 2), (k2 : ZMod 2), (k3 : ZMod 2), (k4 : ZMod 2)] =
          0 := by
        have h : ((rkummerQuartic45 ![k1, k2, k3, k4] : ℤ) : ZMod 2) = 0 := by
          rw [hq, Int.cast_zero]
        dsimp only [rkummerQuartic45, rkummerQuarticR45, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at h ⊢
        push_cast at h; exact h
      have hdec : ∀ x1 x2 x3 x4 : ZMod 2, rkummerQuarticR45 ![x1, x2, x3, x4] = 0 →
          (x2 * x2 - 4 * x1 * x3) * x4 -
            (10 * x1 ^ 3 + 4 * x1 ^ 2 * x2 - 5 * x1 * x2 * x3 + x2 * x3 ^ 2) = 0 := by decide
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ?_
      dsimp only [a, b0]; push_cast; exact hdec _ _ _ _ hq2
    rcases hm2 with ⟨m, hm⟩
    have hd0 : b0 * b0 - a * c = 4 * m ^ 2 := by
      have h1 : (a * k4 - b0) ^ 2 - a * (a * k4 ^ 2 - 2 * b0 * k4 + c) = b0 * b0 - a * c := by ring
      rw [hquad, hm] at h1; linarith only [h1]
    rw [if_neg (by rw [hd0]; nlinarith only [sq_nonneg m])] at hchk
    have hok := qr_div_ok45 hd0; dsimp only at hok
    rw [hok] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have heq : (a * k4 - 2 * b0) * k4 = -c := by linarith only [hquad]
    simpa [heq] using allZ45_sound hchk k4 hk4l (by omega)

set_option maxHeartbeats 2000000 in
-- Exhaustive kernel reduction over box-8 slices for k1 ∈ {1..8}.
private lemma box8_classification (k : Fin 4 → ℤ) (hprim : IsPrimTuple45 k)
    (hnorm : rkummerInfNorm45 k ≤ 8) (hq : rkummerQuartic45 k = 0)
    (hne1 : k ≠ ![0, 0, 0, 1]) (hne2 : k ≠ -![0, 0, 0, 1]) :
    ∃ t ∈ box8List45, k = kummerToVec4_45 t ∨ k = -kummerToVec4_45 t := by
  have hbox : ([1, 2, 3, 4, 5, 6, 7, 8] : List ℤ).all
      (fun k1 => allZ45 17 fun k2 => allZ45 17 fun k3 => chkSlice45 k1 k2 k3) = true := rfl
  have hdec0 : ∀ (i2 : Fin 8) (i3 : Fin 17),
      let k2 : ℤ := (i2.1 : ℤ) + 1; let k3 : ℤ := (i3.1 : ℤ) - 8
      let k4 : ℤ := k3 ^ 2 / k2
      k3 ^ 2 % k2 = 0 → k4 ≤ 8 → rkummerGcd45 ![0, k2, k3, k4] = 1 →
        box8List45.any (· == (0, k2, k3, k4)) = true := by decide
  have hneg_prim (v : Fin 4 → ℤ) : IsPrimTuple45 (-v) ↔ IsPrimTuple45 v := by
    simp [IsPrimTuple45, rkummerGcd45, Pi.neg_apply, Int.natAbs_neg]
  have hneg_norm (v : Fin 4 → ℤ) : rkummerInfNorm45 (-v) = rkummerInfNorm45 v := by
    simp [rkummerInfNorm45, Pi.neg_apply, Int.natAbs_neg]
  have hneg_q (v : Fin 4 → ℤ) : rkummerQuartic45 (-v) = rkummerQuartic45 v := by
    simp only [rkummerQuartic45, Pi.neg_apply]; ring
  have hzero_nn (k2 k3 k4 : ℤ) (hp : IsPrimTuple45 ![0, k2, k3, k4])
      (h2l : 0 ≤ k2) (h2u : k2 ≤ 8) (h3l : -8 ≤ k3) (h3u : k3 ≤ 8) (h4u : k4 ≤ 8)
      (hq0 : rkummerQuartic45 ![0, k2, k3, k4] = 0)
      (hn1 : ![0, k2, k3, k4] ≠ ![0, 0, 0, 1]) (hn2 : ![0, k2, k3, k4] ≠ -![0, 0, 0, 1]) :
      ∃ t ∈ box8List45, ![0, k2, k3, k4] = kummerToVec4_45 t ∨
        ![0, k2, k3, k4] = -kummerToVec4_45 t := by
    have hmul : k2 * k4 = k3 ^ 2 := by
      have hid : rkummerQuartic45 ![0, k2, k3, k4] = (k2 * k4 - k3 ^ 2) ^ 2 := by
        simp only [rkummerQuartic45, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [hid] at hq0; nlinarith only [hq0]
    by_cases hk2 : k2 = 0
    · subst hk2
      have hk3 : k3 = 0 := by nlinarith only [hmul]
      subst hk3
      have hg : k4.natAbs = 1 := by simpa [IsPrimTuple45, rkummerGcd45] using hp
      rcases Int.natAbs_eq k4 with h4 | h4 <;> rw [hg] at h4
      · exact absurd (by rw [show k4 = 1 by omega]) hn1
      · exact absurd (by rw [show k4 = -1 by omega]; ext i; fin_cases i <;> rfl) hn2
    · have hk4_eq : k4 = k3 ^ 2 / k2 := by rw [← hmul, Int.mul_ediv_cancel_left _ hk2]
      have hrem : k3 ^ 2 % k2 = 0 := by rw [← hmul, Int.mul_emod_right]
      have hd := hdec0 ⟨(k2 - 1).toNat, by omega⟩ ⟨(k3 + 8).toNat, by omega⟩
      dsimp only at hd
      rw [show ((k2 - 1).toNat : ℤ) + 1 = k2 by omega,
        show ((k3 + 8).toNat : ℤ) - 8 = k3 by omega, ← hk4_eq] at hd
      rcases List.any_eq_true.mp (hd hrem h4u hp) with ⟨t, ht, hteq⟩
      exact ⟨t, ht, Or.inl (by rw [beq_iff_eq.mp hteq]; rfl)⟩
  have hreduce (v : Fin 4 → ℤ) (hv_p : IsPrimTuple45 v) (hv_n : rkummerInfNorm45 v ≤ 8)
      (hv_q : rkummerQuartic45 v = 0) (hv1 : v ≠ ![0, 0, 0, 1]) (hv2 : v ≠ -![0, 0, 0, 1])
      (hv0 : 0 ≤ v 0) :
      ∃ t ∈ box8List45, v = kummerToVec4_45 t ∨ v = -kummerToVec4_45 t := by
    have hvb : (v 0).natAbs ≤ 8 ∧ (v 1).natAbs ≤ 8 ∧ (v 2).natAbs ≤ 8 ∧ (v 3).natAbs ≤ 8 := by
      simp only [rkummerInfNorm45] at hv_n; omega
    have hveq : v = ![v 0, v 1, v 2, v 3] := by ext i; fin_cases i <;> rfl
    rw [hveq] at hv_p hv_q hv1 hv2 ⊢
    set k1 := v 0; set k2 := v 1; set k3 := v 2; set k4 := v 3
    by_cases hk1 : k1 = 0
    · rw [hk1] at hv_p hv_q hv1 hv2 ⊢
      by_cases hk2 : 0 ≤ k2
      · exact hzero_nn k2 k3 k4 hv_p hk2 (by omega) (by omega) (by omega) (by omega) hv_q hv1 hv2
      · have hne : -(![0, k2, k3, k4] : Fin 4 → ℤ) = ![0, -k2, -k3, -k4] := by
          ext i; fin_cases i <;> simp
        rcases hzero_nn (-k2) (-k3) (-k4) (by rw [← hne]; exact (hneg_prim _).mpr hv_p)
            (by omega) (by omega) (by omega) (by omega) (by omega)
            (by rw [← hne, hneg_q]; exact hv_q)
            (by rw [← hne]; exact fun h => hv2 (by rw [← neg_neg ![0, k2, k3, k4], h]))
            (by rw [← hne]; exact fun h => hv1 (neg_inj.mp h)) with ⟨t, ht, hs | hs⟩
        · exact ⟨t, ht, Or.inr (by rw [← hs, ← hne, neg_neg])⟩
        · exact ⟨t, ht, Or.inl (neg_inj.mp (by rw [hne]; exact hs))⟩
    · have hk1_mem : k1 ∈ ([1, 2, 3, 4, 5, 6, 7, 8] : List ℤ) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have hchk := allZ45_sound (allZ45_sound (List.all_eq_true.mp hbox k1 hk1_mem) k2
        (by omega) (by omega)) k3 (by omega) (by omega)
      have hsol := chkSlice45_sound k1 k2 k3 k4 (by omega) (by omega) hv_q hchk
      simp only [okSol45, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
        List.any_eq_true] at hsol
      rcases hsol with ⟨⟨⟨hk1n, hd2⟩, hd3⟩, hd4⟩ | ⟨t, ht, hteq⟩
      · exfalso
        have hp_dvd : ∀ x : ℤ, x % k1 = 0 → k1.natAbs ∣ x.natAbs := fun x hx =>
          Int.ofNat_dvd_left.mp (by
            rw [Int.natAbs_of_nonneg (by omega)]; exact Int.dvd_of_emod_eq_zero hx)
        have hpg : k1.natAbs ∣ rkummerGcd45 ![k1, k2, k3, k4] :=
          Nat.dvd_gcd (Nat.dvd_gcd (dvd_refl _) (hp_dvd k2 hd2))
            (Nat.dvd_gcd (hp_dvd k3 hd3) (hp_dvd k4 hd4))
        rw [hv_p] at hpg; have := Nat.dvd_one.mp hpg; omega
      · exact ⟨t, ht, Or.inl (by rw [hteq]; rfl)⟩
  by_cases hk0 : 0 ≤ k 0
  · exact hreduce k hprim hnorm hq hne1 hne2 hk0
  · rcases hreduce (-k) ((hneg_prim k).mpr hprim) (by rw [hneg_norm]; exact hnorm)
        (by rw [hneg_q]; exact hq) (fun h => hne2 (by rw [← neg_neg k, h]))
        (fun h => hne1 (neg_inj.mp h)) (by simp only [Pi.neg_apply]; omega) with ⟨t, ht, hs | hs⟩
    · exact ⟨t, ht, Or.inr (by rw [← hs, neg_neg])⟩
    · exact ⟨t, ht, Or.inl (neg_inj.mp hs)⟩

private def quarticFast45 (t : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  let (k1, k2, k3, k4) := t
  16 * k1 ^ 4 + 100 * k1 ^ 3 * k2 + 40 * k1 ^ 3 * k3 - 20 * k1 ^ 3 * k4 +
  20 * k1 ^ 2 * k2 * k3 - 8 * k1 ^ 2 * k2 * k4 + 33 * k1 ^ 2 * k3 ^ 2 -
  20 * k1 * k2 ^ 3 - 16 * k1 * k2 ^ 2 * k3 + 10 * k1 * k2 * k3 * k4 +
  10 * k1 * k3 ^ 3 - 4 * k1 * k3 * k4 ^ 2 + k2 ^ 2 * k4 ^ 2 - 2 * k2 * k3 ^ 2 * k4 + k3 ^ 4

private def allDvd45 (p : ℤ) (t : ℤ × ℤ × ℤ × ℤ) : Bool :=
  t.1 % p == 0 && t.2.1 % p == 0 && t.2.2.1 % p == 0 && t.2.2.2 % p == 0

private def stepAuto45 (t : ℤ × ℤ × ℤ × ℤ) : Option (ℤ × ℤ × ℤ × ℤ) :=
  let d := kummerDeltaFast45 t
  let g : ℤ := if allDvd45 16 d then 16 else if allDvd45 4 d then 4 else 1
  let t' := (d.1 / g, d.2.1 / g, d.2.2.1 / g, d.2.2.2 / g)
  if !allDvd45 2 t' && !allDvd45 29 t' && !allDvd45 1009 t' then some t' else none

private def stepAutoN45 : ℕ → ℤ × ℤ × ℤ × ℤ → Option (ℤ × ℤ × ℤ × ℤ)
  | 0, t => some t
  | n + 1, t =>
    if quarticFast45 t != 0 then none
    else match stepAuto45 t with
      | none => none
      | some t' => stepAutoN45 n t'

private def check2Min45 (t0 : ℤ × ℤ × ℤ × ℤ) : Bool :=
  match stepAutoN45 2 t0 with
  | none => false
  | some t2 => Nat.ble 162789 (kummerNormTup4_45 t2)

private def check4Bits45 (t0 : ℤ × ℤ × ℤ × ℤ) (b : ℕ) : Bool :=
  match stepAutoN45 4 t0 with
  | none => false
  | some t4 =>
    let N := kummerNormTup4_45 t4
    Nat.ble (kummerPow2Fast45 b) N && Nat.ble N (kummerPow2Fast45 (b + 1))

private lemma kummerNorm_eq (t : ℤ × ℤ × ℤ × ℤ) :
    kummerNormTup4_45 t = rkummerInfNorm45 (kummerToVec4_45 t) := by
  have hmax (a b : ℕ) : kummerNatMax45 a b = max a b := by
    dsimp only [kummerNatMax45]
    by_cases h : a ≤ b
    · simp [Nat.ble_eq.mpr h, max_eq_right h]
    · have hf : Nat.ble a b = false := Bool.eq_false_iff.mpr fun h1 => h (Nat.ble_eq.mp h1)
      simp [hf, max_eq_left (Nat.le_of_not_le h)]
  rcases t with ⟨k1, k2, k3, k4⟩
  simp only [kummerNormTup4_45, rkummerInfNorm45, kummerToVec4_45, hmax, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]

private lemma quarticFast45_eq (t : ℤ × ℤ × ℤ × ℤ) :
    quarticFast45 t = rkummerQuartic45 (kummerToVec4_45 t) := by
  rcases t with ⟨k1, k2, k3, k4⟩
  simp only [quarticFast45, rkummerQuartic45, kummerToVec4_45, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]

private lemma stepAuto45_sound {t t' : ℤ × ℤ × ℤ × ℤ}
    (hprim : IsPrimTuple45 (kummerToVec4_45 t))
    (hq : rkummerQuartic45 (kummerToVec4_45 t) = 0)
    (hs : stepAuto45 t = some t') :
    rkummerPrimDouble45 (kummerToVec4_45 t) = kummerToVec4_45 t' ∧
      IsPrimTuple45 (kummerToVec4_45 t') := by
  have hdelta : rkummerDelta45 (kummerToVec4_45 t) = kummerToVec4_45 (kummerDeltaFast45 t) := by
    rcases t with ⟨k1, k2, k3, k4⟩
    have h1 : rkummerDelta1_45 ![k1, k2, k3, k4] = (kummerDeltaFast45 (k1, k2, k3, k4)).1 := by
      simp only [rkummerDelta1_45, kummerDeltaFast45, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    have h2 : rkummerDelta2_45 ![k1, k2, k3, k4] = (kummerDeltaFast45 (k1, k2, k3, k4)).2.1 := by
      simp only [rkummerDelta2_45, kummerDeltaFast45, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    have h3 : rkummerDelta3_45 ![k1, k2, k3, k4] = (kummerDeltaFast45 (k1, k2, k3, k4)).2.2.1 := by
      simp only [rkummerDelta3_45, kummerDeltaFast45, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    have h4 : rkummerDelta4_45 ![k1, k2, k3, k4] = (kummerDeltaFast45 (k1, k2, k3, k4)).2.2.2 := by
      simp only [rkummerDelta4_45, kummerDeltaFast45, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    simp only [rkummerDelta45, kummerToVec4_45, h1, h2, h3, h4]
  dsimp only [stepAuto45] at hs
  set d := kummerDeltaFast45 t
  set gn : ℕ := if allDvd45 16 d then 16 else if allDvd45 4 d then 4 else 1
  have hgn_pos : 0 < gn := by dsimp [gn]; split_ifs <;> omega
  have hgn_cast : (gn : ℤ) = if allDvd45 16 d then 16 else if allDvd45 4 d then 4 else 1 := by
    dsimp [gn]; split_ifs <;> rfl
  have hgn_dvd : allDvd45 (gn : ℤ) d = true := by
    dsimp [gn]; split_ifs with h16 h4
    · exact h16
    · exact h4
    · simp [allDvd45]
  rw [← hgn_cast] at hs
  split_ifs at hs with h2
  injection hs with ht'; subst ht'
  simp only [allDvd45, Bool.and_eq_true, beq_iff_eq] at hgn_dvd
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
  have hG_ne : (gn : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hgn_pos.ne'
  have hd_eq : ∀ i : Fin 4,
      rkummerDelta45 (kummerToVec4_45 t) i = (gn : ℤ) *
        kummerToVec4_45 (d.1 / gn, d.2.1 / gn, d.2.2.1 / gn, d.2.2.2 / gn) i := by
    rw [hdelta]
    intro i; fin_cases i
    · exact (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hgn_dvd.1.1.1)).symm
    · exact (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hgn_dvd.1.1.2)).symm
    · exact (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hgn_dvd.1.2)).symm
    · exact (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hgn_dvd.2)).symm
  set t' : ℤ × ℤ × ℤ × ℤ := (d.1 / gn, d.2.1 / gn, d.2.2.1 / gn, d.2.2.2 / gn)
  have hgcd_mul : rkummerGcd45 (rkummerDelta45 (kummerToVec4_45 t)) =
      gn * rkummerGcd45 (kummerToVec4_45 t') := by
    simp only [rkummerGcd45, hd_eq, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]
  have hnot_dvd (p : ℕ) (hnd : allDvd45 p t' = false) :
      ¬ (p ∣ rkummerGcd45 (kummerToVec4_45 t')) := by
    intro hp
    have hdi : ∀ i : Fin 4, (p : ℤ) ∣ kummerToVec4_45 t' i := fun i => by
      apply Int.ofNat_dvd_left.mpr
      fin_cases i
      · exact hp.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
      · exact hp.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
      · exact hp.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
      · exact hp.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
    have hall : allDvd45 p t' = true := by
      simp only [allDvd45, Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨⟨Int.emod_eq_zero_of_dvd (hdi 0), Int.emod_eq_zero_of_dvd (hdi 1)⟩,
        Int.emod_eq_zero_of_dvd (hdi 2)⟩, Int.emod_eq_zero_of_dvd (hdi 3)⟩
    rw [hall] at hnd; cases hnd
  have hprim' : IsPrimTuple45 (kummerToVec4_45 t') := by
    by_contra hne1
    rcases Nat.exists_prime_and_dvd hne1 with ⟨p, hp, hpd⟩
    have hpd' : p ∣ rkummerGcd45 (rkummerDelta45 (kummerToVec4_45 t)) := by
      rw [hgcd_mul]; exact dvd_mul_of_dvd_right hpd gn
    have hbad := (j45_kummer_gcd_divides_16_away_from_29_1009 _ hprim hq).2 p hp
    by_cases hp2 : p = 2
    · exact hnot_dvd 2 h2.1.1 (hp2 ▸ hpd)
    · by_cases hp29 : p = 29
      · exact hnot_dvd 29 h2.1.2 (hp29 ▸ hpd)
      · by_cases hp1009 : p = 1009
        · exact hnot_dvd 1009 h2.2 (hp1009 ▸ hpd)
        · exact hbad hp2 hp29 hp1009 hpd'
  refine ⟨?_, hprim'⟩
  have hgcd_eq : rkummerGcd45 (rkummerDelta45 (kummerToVec4_45 t)) = gn := by
    rw [hgcd_mul, hprim', mul_one]
  dsimp only [rkummerPrimDouble45]; rw [hgcd_eq, if_neg hgn_pos.ne']
  ext i; rw [hd_eq i, Int.mul_ediv_cancel_left _ hG_ne]

private lemma stepAutoN45_sound : ∀ (n : ℕ) {t t' : ℤ × ℤ × ℤ × ℤ},
    IsPrimTuple45 (kummerToVec4_45 t) → stepAutoN45 n t = some t' →
    rkummerPrimDouble45^[n] (kummerToVec4_45 t) = kummerToVec4_45 t'
  | 0, _, _, _, h => by injection h with h; rw [h]; rfl
  | n + 1, t, t', hp, h => by
    dsimp only [stepAutoN45] at h; split_ifs at h with hq
    have hq' : rkummerQuartic45 (kummerToVec4_45 t) = 0 := by
      rw [← quarticFast45_eq]; simpa using hq
    cases hs : stepAuto45 t with
    | none => simp [hs] at h
    | some t1 =>
      rw [hs] at h; obtain ⟨hd1, hp1⟩ := stepAuto45_sound hp hq' hs
      rw [Function.iterate_succ_apply, hd1]; exact stepAutoN45_sound n hp1 h

private lemma check2Min45_sound {t0 : ℤ × ℤ × ℤ × ℤ}
    (hp0 : IsPrimTuple45 (kummerToVec4_45 t0)) (hchk : check2Min45 t0 = true) :
    162789 ≤ rkummerInfNorm45 (rkummerPrimDouble45^[2] (kummerToVec4_45 t0)) := by
  dsimp only [check2Min45] at hchk
  cases h : stepAutoN45 2 t0 with
  | none => simp [h] at hchk
  | some t2 =>
    rw [h] at hchk; rw [stepAutoN45_sound 2 hp0 h, ← kummerNorm_eq]; exact Nat.ble_eq.mp hchk

private lemma check4Bits45_sound {t0 : ℤ × ℤ × ℤ × ℤ} {b b1 : ℕ} (hb1 : b1 = b + 1)
    (hp0 : IsPrimTuple45 (kummerToVec4_45 t0)) (hchk : check4Bits45 t0 b = true) :
    2 ^ b ≤ rkummerInfNorm45 (rkummerPrimDouble45^[4] (kummerToVec4_45 t0)) ∧
      rkummerInfNorm45 (rkummerPrimDouble45^[4] (kummerToVec4_45 t0)) ≤ 2 ^ b1 := by
  subst hb1
  have hpow2 (n : ℕ) : kummerPow2Fast45 n = 2 ^ n := by
    dsimp only [kummerPow2Fast45]; rw [← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
  dsimp only [check4Bits45] at hchk
  cases h : stepAutoN45 4 t0 with
  | none => simp [h] at hchk
  | some t4 =>
    rw [h] at hchk; simp only [Bool.and_eq_true] at hchk
    rw [stepAutoN45_sound 4 hp0 h, ← kummerNorm_eq, ← hpow2 b, ← hpow2 (b + 1)]
    exact ⟨Nat.ble_eq.mp hchk.1, Nat.ble_eq.mp hchk.2⟩

theorem j45_kummer_basis_pair_double4_bit_bounds :
    (2 ^ 494 ≤
  rkummerInfNorm45 (rkummerPrimDouble45^[4] (rkummerBasisTuple45 0)) ∧
      rkummerInfNorm45 (rkummerPrimDouble45^[4] (rkummerBasisTuple45 0)) ≤ 2 ^ 495) ∧
    (2 ^ 324 ≤ rkummerInfNorm45 (rkummerPrimDouble45^[4] (rkummerBasisTuple45 1)) ∧
      rkummerInfNorm45 (rkummerPrimDouble45^[4] (rkummerBasisTuple45 1)) ≤ 2 ^ 325) ∧
    (2 ^ 282 ≤ rkummerInfNorm45 (rkummerPrimDouble45^[4] (rkummerBasisTuple45 2)) ∧
      rkummerInfNorm45 (rkummerPrimDouble45^[4] (rkummerBasisTuple45 2)) ≤ 2 ^ 283) ∧
    (2 ^ 286 ≤ rkummerInfNorm45 (rkummerPrimDouble45^[4] (rkummerBasisTuple45 3)) ∧
      rkummerInfNorm45 (rkummerPrimDouble45^[4] (rkummerBasisTuple45 3)) ≤ 2 ^ 287) ∧
    (2 ^ 677 ≤ rkummerInfNorm45 (rkummerPrimDouble45^[4] (rkummerPairTuple45 0 1)) ∧
      rkummerInfNorm45 (rkummerPrimDouble45^[4] (rkummerPairTuple45 0 1)) ≤ 2 ^ 678) ∧
    (2 ^ 677 ≤ rkummerInfNorm45 (rkummerPrimDouble45^[4] (rkummerPairTuple45 0 2)) ∧
      rkummerInfNorm45 (rkummerPrimDouble45^[4] (rkummerPairTuple45 0 2)) ≤ 2 ^ 678) ∧
    (2 ^ 380 ≤ rkummerInfNorm45 (rkummerPrimDouble45^[4] (rkummerPairTuple45 0 3)) ∧
      rkummerInfNorm45 (rkummerPrimDouble45^[4] (rkummerPairTuple45 0 3)) ≤ 2 ^ 381) ∧
    (2 ^ 457 ≤ rkummerInfNorm45 (rkummerPrimDouble45^[4] (rkummerPairTuple45 1 2)) ∧
      rkummerInfNorm45 (rkummerPrimDouble45^[4] (rkummerPairTuple45 1 2)) ≤ 2 ^ 458) ∧
    (2 ^ 658 ≤ rkummerInfNorm45 (rkummerPrimDouble45^[4] (rkummerPairTuple45 1 3)) ∧
      rkummerInfNorm45 (rkummerPrimDouble45^[4] (rkummerPairTuple45 1 3)) ≤ 2 ^ 659) ∧
    (2 ^ 299 ≤ rkummerInfNorm45 (rkummerPrimDouble45^[4] (rkummerPairTuple45 2 3)) ∧
      rkummerInfNorm45 (rkummerPrimDouble45^[4] (rkummerPairTuple45 2 3)) ≤ 2 ^ 300) :=
  ⟨check4Bits45_sound (t0 := (0, 1, -2, 4)) (b := 494) (b1 := 495) rfl rfl rfl,
   check4Bits45_sound (t0 := (0, 1, -1, 1)) (b := 324) (b1 := 325) rfl rfl rfl,
   check4Bits45_sound (t0 := (0, 1, 0, 0)) (b := 282) (b1 := 283) rfl rfl rfl,
   check4Bits45_sound (t0 := (0, 1, 1, 1)) (b := 286) (b1 := 287) rfl rfl rfl,
   check4Bits45_sound (t0 := (1, -3, 2, 6)) (b := 677) (b1 := 678) rfl rfl rfl,
   check4Bits45_sound (t0 := (1, -2, 0, -2)) (b := 677) (b1 := 678) rfl rfl rfl,
   check4Bits45_sound (t0 := (1, -1, -2, -2)) (b := 380) (b1 := 381) rfl rfl rfl,
   check4Bits45_sound (t0 := (1, -1, 0, -4)) (b := 457) (b1 := 458) rfl rfl rfl,
   check4Bits45_sound (t0 := (1, 0, -1, 0)) (b := 658) (b1 := 659) rfl rfl rfl,
   check4Bits45_sound (t0 := (1, 1, 0, 4)) (b := 299) (b1 := 300) rfl rfl rfl⟩

private lemma regulator_det_centered_bound (M : Matrix (Fin 4) (Fin 4) ℝ) (hMsymm : M.IsSymm)
    (h00 : |M 0 0 - (67 : ℝ) / 50| ≤ 2 / 125) (h11 : |M 1 1 - (22 : ℝ) / 25| ≤ 2 / 125)
    (h22 : |M 2 2 - (77 : ℝ) / 100| ≤ 2 / 125) (h33 : |M 3 3 - (39 : ℝ) / 50| ≤ 2 / 125)
    (h01 : |M 0 0 + 2 * M 0 1 + M 1 1 - (46 : ℝ) / 25| ≤ 2 / 125)
    (h02 : |M 0 0 + 2 * M 0 2 + M 2 2 - (46 : ℝ) / 25| ≤ 2 / 125)
    (h03 : |M 0 0 + 2 * M 0 3 + M 3 3 - (103 : ℝ) / 100| ≤ 2 / 125)
    (h12 : |M 1 1 + 2 * M 1 2 + M 2 2 - (31 : ℝ) / 25| ≤ 2 / 125)
    (h13 : |M 1 1 + 2 * M 1 3 + M 3 3 - (179 : ℝ) / 100| ≤ 2 / 125)
    (h23 : |M 2 2 + 2 * M 2 3 + M 3 3 - (81 : ℝ) / 100| ≤ 2 / 125) :
    M.det ≤ (17 : ℝ) / 50 := by
  rw [abs_le] at h00 h11 h22 h33 h01 h02 h03 h12 h13 h23
  let M₀ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
    ![![(67 : ℝ) / 50, -19 / 100, -27 / 200, -109 / 200],
      ![-19 / 100, 22 / 25, -41 / 200, 13 / 200],
      ![-27 / 200, -41 / 200, 77 / 100, -37 / 100],
      ![-109 / 200, 13 / 200, -37 / 100, 39 / 50]]
  let B : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![7, 0, 0, 0], ![1, 9, 0, 0], ![1, 3, 10, 0], ![7, 3, 9, 15]]
  let E : Matrix (Fin 4) (Fin 4) ℝ := M - M₀
  let N : Matrix (Fin 4) (Fin 4) ℝ := B * M * B.transpose
  have hB_tri : B.BlockTriangular ⇑OrderDual.toDual := by
    intro i j hij; fin_cases i <;> fin_cases j <;> first | exact (by revert hij; decide) | rfl
  have hB_det : B.det = 9450 := by
    rw [Matrix.det_of_isLowerTriangular B hB_tri, Fin.prod_univ_four]; simp [B]; norm_num
  have hN_det : N.det = 9450 ^ 2 * M.det := by
    simp only [N, Matrix.det_mul, Matrix.det_transpose, hB_det]; ring
  have hN_herm : N.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [N, Matrix.transpose_mul, Matrix.transpose_transpose, hMsymm.eq, Matrix.mul_assoc]
  have hquad_form (A : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 4 → ℝ)
      (hAs : ∀ i j : Fin 4, A j i = A i j) : u ⬝ᵥ A.mulVec u =
        A 0 0 * u 0 ^ 2 + A 1 1 * u 1 ^ 2 + A 2 2 * u 2 ^ 2 + A 3 3 * u 3 ^ 2 +
        2 * A 0 1 * u 0 * u 1 + 2 * A 0 2 * u 0 * u 2 + 2 * A 0 3 * u 0 * u 3 +
        2 * A 1 2 * u 1 * u 2 + 2 * A 1 3 * u 1 * u 3 + 2 * A 2 3 * u 2 * u 3 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    rw [hAs 0 1, hAs 0 2, hAs 0 3, hAs 1 2, hAs 1 3, hAs 2 3]; ring
  have hM0_symm : ∀ i j : Fin 4, M₀ j i = M₀ i j := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  have hN_psd : N.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hN_herm, fun x => ?_⟩
    let y : Fin 4 → ℝ := B.transpose.mulVec x
    have hquad : star x ⬝ᵥ N.mulVec x = y ⬝ᵥ M₀.mulVec y + y ⬝ᵥ E.mulVec y := by
      have hvec : Matrix.vecMul x B = y := by
        simp only [y, ← Matrix.vecMul_transpose B.transpose x, Matrix.transpose_transpose]
      rw [star_trivial]
      calc x ⬝ᵥ N.mulVec x = x ⬝ᵥ B.mulVec ((M * B.transpose).mulVec x) := by
              simp only [N, Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = y ⬝ᵥ (M₀ + E).mulVec y := by
              rw [Matrix.dotProduct_mulVec, hvec, Matrix.mulVec_mulVec, add_sub_cancel]
        _ = y ⬝ᵥ M₀.mulVec y + y ⬝ᵥ E.mulVec y := by rw [Matrix.add_mulVec, dotProduct_add]
    have hy0 : y 0 = 7 * x 0 + x 1 + x 2 + 7 * x 3 := by
      simp [y, B, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hy1 : y 1 = 9 * x 1 + 3 * x 2 + 3 * x 3 := by
      simp [y, B, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hy2 : y 2 = 10 * x 2 + 9 * x 3 := by
      simp [y, B, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hy3 : y 3 = 15 * x 3 := by
      simp [y, B, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hM0_lb : 54 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ≤ y ⬝ᵥ M₀.mulVec y := by
      rw [hquad_form M₀ y hM0_symm]
      let S : ℝ := (95 : ℝ) / 100 * x 0 ^ 2 + 621 / 100 * x 1 ^ 2 + 798 / 100 * x 2 ^ 2 +
        439 / 100 * x 3 ^ 2 + 259 / 100 * (x 0 - x 1) ^ 2 + 406 / 100 * (x 0 - x 2) ^ 2 +
        406 / 100 * (x 0 - x 3) ^ 2 + 302 / 100 * (x 1 + x 2) ^ 2 +
        338 / 100 * (x 1 + x 3) ^ 2 + 106 / 100 * (x 2 - x 3) ^ 2
      have hid : M₀ 0 0 * y 0 ^ 2 + M₀ 1 1 * y 1 ^ 2 + M₀ 2 2 * y 2 ^ 2 + M₀ 3 3 * y 3 ^ 2 +
          2 * M₀ 0 1 * y 0 * y 1 + 2 * M₀ 0 2 * y 0 * y 2 + 2 * M₀ 0 3 * y 0 * y 3 +
          2 * M₀ 1 2 * y 1 * y 2 + 2 * M₀ 1 3 * y 1 * y 3 + 2 * M₀ 2 3 * y 2 * y 3 -
          54 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) = S := by
        simp only [M₀, S, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, hy0, hy1, hy2, hy3]; ring
      linarith only [hid, show 0 ≤ S by positivity]
    have hy_ub : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 ≤
        605 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
      let S : ℝ := 505 * x 0 ^ 2 + 406 * x 1 ^ 2 + 225 * x 2 ^ 2 +
        (7 * x 1 - x 0) ^ 2 + (7 * x 2 - x 0) ^ 2 + (7 * x 3 - 7 * x 0) ^ 2 +
        (x 2 - x 1) ^ 2 + (x 3 - 7 * x 1) ^ 2 + (x 3 - 7 * x 2) ^ 2 +
        (9 * x 2 - 3 * x 1) ^ 2 + (9 * x 3 - 3 * x 1) ^ 2 + (3 * x 3 - 3 * x 2) ^ 2 +
        (10 * x 3 - 9 * x 2) ^ 2
      have hid : 605 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) -
          (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) = S := by dsimp [S]; rw [hy0, hy1, hy2, hy3]; ring
      linarith only [hid, show 0 ≤ S by positivity]
    have hE_lb : -(11 : ℝ) / 125 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) ≤ y ⬝ᵥ E.mulVec y := by
      rw [hquad_form E y fun i j => by simp [E, hMsymm.apply i j, hM0_symm i j]]
      have hdiag (a u : ℝ) (ha : -(2 : ℝ) / 125 ≤ a) : 0 ≤ (2 / 125 + a) * u ^ 2 :=
        mul_nonneg (by linarith only [ha]) (sq_nonneg u)
      have hpair (a u v : ℝ) (hl : -(3 : ℝ) / 125 ≤ a) (hu : a ≤ 3 / 125) :
          0 ≤ 1 / 2 * (3 / 125 - a) * (u - v) ^ 2 + 1 / 2 * (3 / 125 + a) * (u + v) ^ 2 := by
        have h1 := mul_nonneg (by linarith only [hu] : (0 : ℝ) ≤ 3 / 125 - a) (sq_nonneg (u - v))
        have h2 := mul_nonneg (by linarith only [hl] : (0 : ℝ) ≤ 3 / 125 + a) (sq_nonneg (u + v))
        linarith only [h1, h2]
      have hE00 : -(2 : ℝ) / 125 ≤ E 0 0 := by simp [E, M₀]; linarith only [h00.1]
      have hE11 : -(2 : ℝ) / 125 ≤ E 1 1 := by simp [E, M₀]; linarith only [h11.1]
      have hE22 : -(2 : ℝ) / 125 ≤ E 2 2 := by simp [E, M₀]; linarith only [h22.1]
      have hE33 : -(2 : ℝ) / 125 ≤ E 3 3 := by simp [E, M₀]; linarith only [h33.1]
      have hE01 : -(3 : ℝ) / 125 ≤ E 0 1 ∧ E 0 1 ≤ 3 / 125 := by
        simp [E, M₀]; constructor <;> linarith only [h00.1, h00.2, h11.1, h11.2, h01.1, h01.2]
      have hE02 : -(3 : ℝ) / 125 ≤ E 0 2 ∧ E 0 2 ≤ 3 / 125 := by
        simp [E, M₀]; constructor <;> linarith only [h00.1, h00.2, h22.1, h22.2, h02.1, h02.2]
      have hE03 : -(3 : ℝ) / 125 ≤ E 0 3 ∧ E 0 3 ≤ 3 / 125 := by
        simp [E, M₀]; constructor <;> linarith only [h00.1, h00.2, h33.1, h33.2, h03.1, h03.2]
      have hE12 : -(3 : ℝ) / 125 ≤ E 1 2 ∧ E 1 2 ≤ 3 / 125 := by
        simp [E, M₀]; constructor <;> linarith only [h11.1, h11.2, h22.1, h22.2, h12.1, h12.2]
      have hE13 : -(3 : ℝ) / 125 ≤ E 1 3 ∧ E 1 3 ≤ 3 / 125 := by
        simp [E, M₀]; constructor <;> linarith only [h11.1, h11.2, h33.1, h33.2, h13.1, h13.2]
      have hE23 : -(3 : ℝ) / 125 ≤ E 2 3 ∧ E 2 3 ≤ 3 / 125 := by
        simp [E, M₀]; constructor <;> linarith only [h22.1, h22.2, h33.1, h33.2, h23.1, h23.2]
      have hid : E 0 0 * y 0 ^ 2 + E 1 1 * y 1 ^ 2 + E 2 2 * y 2 ^ 2 + E 3 3 * y 3 ^ 2 +
          2 * E 0 1 * y 0 * y 1 + 2 * E 0 2 * y 0 * y 2 + 2 * E 0 3 * y 0 * y 3 +
          2 * E 1 2 * y 1 * y 2 + 2 * E 1 3 * y 1 * y 3 + 2 * E 2 3 * y 2 * y 3 +
          (11 : ℝ) / 125 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) =
          (2 / 125 + E 0 0) * y 0 ^ 2 + (2 / 125 + E 1 1) * y 1 ^ 2 +
          (2 / 125 + E 2 2) * y 2 ^ 2 + (2 / 125 + E 3 3) * y 3 ^ 2 +
          (1 / 2 * (3 / 125 - E 0 1) * (y 0 - y 1) ^ 2 +
            1 / 2 * (3 / 125 + E 0 1) * (y 0 + y 1) ^ 2) +
          (1 / 2 * (3 / 125 - E 0 2) * (y 0 - y 2) ^ 2 +
            1 / 2 * (3 / 125 + E 0 2) * (y 0 + y 2) ^ 2) +
          (1 / 2 * (3 / 125 - E 0 3) * (y 0 - y 3) ^ 2 +
            1 / 2 * (3 / 125 + E 0 3) * (y 0 + y 3) ^ 2) +
          (1 / 2 * (3 / 125 - E 1 2) * (y 1 - y 2) ^ 2 +
            1 / 2 * (3 / 125 + E 1 2) * (y 1 + y 2) ^ 2) +
          (1 / 2 * (3 / 125 - E 1 3) * (y 1 - y 3) ^ 2 +
            1 / 2 * (3 / 125 + E 1 3) * (y 1 + y 3) ^ 2) +
          (1 / 2 * (3 / 125 - E 2 3) * (y 2 - y 3) ^ 2 +
            1 / 2 * (3 / 125 + E 2 3) * (y 2 + y 3) ^ 2) := by ring
      linarith only [hid, hdiag _ (y 0) hE00, hdiag _ (y 1) hE11, hdiag _ (y 2) hE22,
        hdiag _ (y 3) hE33, hpair _ (y 0) (y 1) hE01.1 hE01.2, hpair _ (y 0) (y 2) hE02.1 hE02.2,
        hpair _ (y 0) (y 3) hE03.1 hE03.2, hpair _ (y 1) (y 2) hE12.1 hE12.2,
        hpair _ (y 1) (y 3) hE13.1 hE13.2, hpair _ (y 2) (y 3) hE23.1 hE23.2]
    rw [hquad]
    linarith only [hM0_lb, hy_ub, hE_lb,
      show (0 : ℝ) ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 by positivity]
  have hN_trace_eq : N.trace =
      -111 * M 0 0 - 36 * M 1 1 - 84 * M 2 2 - 60 * M 3 3 +
      33 * (M 0 0 + 2 * M 0 1 + M 1 1) + 73 * (M 0 0 + 2 * M 0 2 + M 2 2) +
      105 * (M 0 0 + 2 * M 0 3 + M 3 3) + 57 * (M 1 1 + 2 * M 1 2 + M 2 2) +
      45 * (M 1 1 + 2 * M 1 3 + M 3 3) + 135 * (M 2 2 + 2 * M 2 3 + M 3 3) := by
    simp only [N, B, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [hMsymm.apply 0 1, hMsymm.apply 0 2, hMsymm.apply 0 3,
      hMsymm.apply 1 2, hMsymm.apply 1 3, hMsymm.apply 2 3]; ring
  have hN_trace_ub : N.trace ≤ 284 := by
    linarith only [hN_trace_eq, h00.1, h11.1, h22.1, h33.1,
      h01.2, h02.2, h03.2, h12.2, h13.2, h23.2]
  let ev := hN_psd.isHermitian.eigenvalues
  have hev : ∀ i : Fin 4, 0 ≤ ev i := hN_psd.eigenvalues_nonneg
  have hdet_ev : N.det = ev 0 * ev 1 * ev 2 * ev 3 := by
    simpa [Fin.prod_univ_four] using hN_psd.isHermitian.det_eq_prod_eigenvalues
  have htr_ev : N.trace = ev 0 + ev 1 + ev 2 + ev 3 := by
    simpa [Fin.sum_univ_four] using hN_psd.isHermitian.trace_eq_sum_eigenvalues
  have hAMGM : 256 * N.det ≤ N.trace ^ 4 := by
    rw [hdet_ev, htr_ev]
    have h1 : 4 * (ev 0 * ev 1) ≤ (ev 0 + ev 1) ^ 2 := by nlinarith only [sq_nonneg (ev 0 - ev 1)]
    have h2 : 4 * (ev 2 * ev 3) ≤ (ev 2 + ev 3) ^ 2 := by nlinarith only [sq_nonneg (ev 2 - ev 3)]
    have h3 : 16 * (ev 0 * ev 1 * ev 2 * ev 3) ≤ ((ev 0 + ev 1) * (ev 2 + ev 3)) ^ 2 := by
      have := mul_le_mul h1 h2 (by have := hev 2; have := hev 3; positivity) (sq_nonneg _)
      linarith only [this]
    have h4 : 4 * ((ev 0 + ev 1) * (ev 2 + ev 3)) ≤ (ev 0 + ev 1 + ev 2 + ev 3) ^ 2 := by
      nlinarith only [sq_nonneg (ev 0 + ev 1 - ev 2 - ev 3)]
    have h5 := pow_le_pow_left₀
      (by have := hev 0; have := hev 1; have := hev 2; have := hev 3; positivity) h4 2
    linarith only [h3, h5]
  have htrace_pow : N.trace ^ 4 ≤ (284 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by rw [htr_ev]; linarith only [hev 0, hev 1, hev 2, hev 3]) hN_trace_ub 4
  linarith only [hN_det, hAMGM, htrace_pow,
    show (284 : ℝ) ^ 4 ≤ (17 : ℝ) / 50 * (256 * 9450 ^ 2) by norm_num]

theorem j45_kummer_finite_certificates :
    (∀ k : Fin 4 → ℤ, IsPrimTuple45 k → rkummerInfNorm45 k ≤ 8 →
      rkummerQuartic45 k = 0 → k ≠ ![0, 0, 0, 1] → k ≠ -![0, 0, 0, 1] →
      162789 ≤ rkummerInfNorm45 (rkummerPrimDouble45^[2] k)) ∧
    ((13 : ℝ) / 20 ≤ (Real.log 162789 - Real.log 96 / 3) / 16) ∧
    (∀ M : Matrix (Fin 4) (Fin 4) ℝ, M.IsSymm →
      (∀ i : Fin 4,
        (rkummerTupleHeight45 (rkummerPrimDouble45^[4] (rkummerBasisTuple45 i)) -
          Real.log 96 / 3) / 256 ≤ M i i ∧
        M i i ≤
          (rkummerTupleHeight45 (rkummerPrimDouble45^[4] (rkummerBasisTuple45 i)) +
            Real.log 9788 / 3) / 256) →
      (∀ i j : Fin 4, i < j →
        (rkummerTupleHeight45 (rkummerPrimDouble45^[4] (rkummerPairTuple45 i j)) -
          Real.log 96 / 3) / 256 ≤ M i i + 2 * M i j + M j j ∧
        M i i + 2 * M i j + M j j ≤
          (rkummerTupleHeight45 (rkummerPrimDouble45^[4] (rkummerPairTuple45 i j)) +
            Real.log 9788 / 3) / 256) →
      M.det ≤ (17 : ℝ) / 50) := by
  refine ⟨?_, ?_, ?_⟩
  · have hbox2 : box8List45.all check2Min45 = true := rfl
    have hdelta_neg (k : Fin 4 → ℤ) : rkummerDelta45 (-k) = rkummerDelta45 k := by
      have h1 : rkummerDelta1_45 (-k) = rkummerDelta1_45 k := by
        simp only [rkummerDelta1_45, Pi.neg_apply]; ring
      have h2 : rkummerDelta2_45 (-k) = rkummerDelta2_45 k := by
        simp only [rkummerDelta2_45, Pi.neg_apply]; ring
      have h3 : rkummerDelta3_45 (-k) = rkummerDelta3_45 k := by
        simp only [rkummerDelta3_45, Pi.neg_apply]; ring
      have h4 : rkummerDelta4_45 (-k) = rkummerDelta4_45 k := by
        simp only [rkummerDelta4_45, Pi.neg_apply]; ring
      simp only [rkummerDelta45, h1, h2, h3, h4]
    have hprim2_neg (k : Fin 4 → ℤ) :
        rkummerPrimDouble45^[2] (-k) = rkummerPrimDouble45^[2] k := by
      change rkummerPrimDouble45 (rkummerPrimDouble45 (-k)) =
        rkummerPrimDouble45 (rkummerPrimDouble45 k)
      simp only [rkummerPrimDouble45, hdelta_neg]
      rfl
    intro k hprim hnorm hq hne1 hne2
    rcases box8_classification k hprim hnorm hq hne1 hne2 with ⟨t, ht, hkt | hkt⟩
    · rw [hkt] at hprim ⊢
      exact check2Min45_sound hprim (List.all_eq_true.mp hbox2 t ht)
    · have hp_t : IsPrimTuple45 (kummerToVec4_45 t) := by
        rw [hkt] at hprim; simpa [IsPrimTuple45, rkummerGcd45, Pi.neg_apply, Int.natAbs_neg]
          using hprim
      rw [hkt, hprim2_neg]
      exact check2Min45_sound hp_t (List.all_eq_true.mp hbox2 t ht)
  · have he31 : (Real.exp 1) ^ (31 : ℕ) < ((68 : ℝ) / 25) ^ (31 : ℕ) :=
      pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num)) (Real.exp_pos 1).le (by norm_num)
    have he15 : Real.exp ((1 : ℝ) / 5) ≤ (5 : ℝ) / 4 := by
      have h45 : (4 : ℝ) / 5 ≤ (Real.exp ((1 : ℝ) / 5))⁻¹ := by
        rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-((1 : ℝ) / 5))]
      have hmul : (4 : ℝ) / 5 * Real.exp ((1 : ℝ) / 5) ≤ 1 := by
        calc (4 : ℝ) / 5 * Real.exp ((1 : ℝ) / 5)
            ≤ (Real.exp ((1 : ℝ) / 5))⁻¹ * Real.exp ((1 : ℝ) / 5) :=
              mul_le_mul_of_nonneg_right h45 (Real.exp_pos _).le
          _ = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
      linarith only [hmul]
    have hexp_lt : Real.exp ((156 : ℝ) / 5) < (162789 : ℝ) ^ (3 : ℕ) / 96 := by
      have heq : Real.exp ((156 : ℝ) / 5) = (Real.exp 1) ^ (31 : ℕ) * Real.exp ((1 : ℝ) / 5) := by
        rw [show (156 : ℝ) / 5 = ((31 : ℕ) : ℝ) * 1 + (1 : ℝ) / 5 by norm_num,
          Real.exp_add, Real.exp_nat_mul]
      calc Real.exp ((156 : ℝ) / 5) = (Real.exp 1) ^ (31 : ℕ) * Real.exp ((1 : ℝ) / 5) := heq
        _ ≤ (Real.exp 1) ^ (31 : ℕ) * ((5 : ℝ) / 4) :=
              mul_le_mul_of_nonneg_left he15 (by positivity)
        _ < ((68 : ℝ) / 25) ^ (31 : ℕ) * ((5 : ℝ) / 4) := mul_lt_mul_of_pos_right he31 (by norm_num)
        _ < (162789 : ℝ) ^ (3 : ℕ) / 96 := by norm_num
    have hlog_lt : (156 : ℝ) / 5 < Real.log ((162789 : ℝ) ^ (3 : ℕ) / 96) := by
      rw [← Real.log_exp ((156 : ℝ) / 5)]; exact Real.log_lt_log (Real.exp_pos _) hexp_lt
    have hlog_eq : Real.log ((162789 : ℝ) ^ (3 : ℕ) / 96) = 3 * Real.log 162789 - Real.log 96 := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow]; norm_num
    linarith only [hlog_lt, hlog_eq]
  · intro M hMsymm hdiag hpair
    have hlog2_lo : (693 : ℝ) / 1000 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hlog2_hi : Real.log 2 < (694 : ℝ) / 1000 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hlog96 : Real.log 96 ≤ 7 * Real.log 2 := by
      calc Real.log (96 : ℝ) ≤ Real.log ((2 : ℝ) ^ (7 : ℕ)) :=
            Real.log_le_log (by norm_num) (by norm_num)
        _ = 7 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have hlog9788 : Real.log 9788 ≤ 14 * Real.log 2 := by
      calc Real.log (9788 : ℝ) ≤ Real.log ((2 : ℝ) ^ (14 : ℕ)) :=
            Real.log_le_log (by norm_num) (by norm_num)
        _ = 14 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have hbit {k : Fin 4 → ℤ} {S s0 : ℝ} (b b1 : ℕ) (hb1 : b1 = b + 1) (hb : 3 ≤ b)
        (hN : 2 ^ b ≤ rkummerInfNorm45 k ∧ rkummerInfNorm45 k ≤ 2 ^ b1)
        (hS : (rkummerTupleHeight45 k - Real.log 96 / 3) / 256 ≤ S ∧
          S ≤ (rkummerTupleHeight45 k + Real.log 9788 / 3) / 256)
        (hlo : s0 - (2 : ℝ) / 125 ≤ ((b : ℝ) - 7 / 3) * ((693 : ℝ) / 1000) / 256)
        (hhi : ((b : ℝ) + 17 / 3) * ((694 : ℝ) / 1000) / 256 ≤ s0 + (2 : ℝ) / 125) :
        |S - s0| ≤ (2 : ℝ) / 125 := by
      subst hb1
      set N : ℕ := rkummerInfNorm45 k
      dsimp only [rkummerTupleHeight45] at hS
      have h2b : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
      have hNlo' : (2 : ℝ) ^ b ≤ (N : ℝ) := by exact_mod_cast hN.1
      have hNhi' : (N : ℝ) ≤ (2 : ℝ) ^ (b + 1) := by exact_mod_cast hN.2
      have hlogN_lo : (b : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
        rw [← Real.log_pow]; exact Real.log_le_log h2b hNlo'
      have hlogN_hi : Real.log (N : ℝ) ≤ ((b : ℝ) + 1) * Real.log 2 := by
        calc Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ (b + 1)) :=
              Real.log_le_log (lt_of_lt_of_le h2b hNlo') hNhi'
          _ = ((b : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
      have hb_r : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      have h1 := mul_le_mul_of_nonneg_left hlog2_lo.le
        (by linarith only [hb_r] : 0 ≤ (b : ℝ) - 7 / 3)
      have h2 := mul_le_mul_of_nonneg_left hlog2_hi.le
        (by linarith only [hb_r] : 0 ≤ (b : ℝ) + 17 / 3)
      rw [abs_le]; constructor <;>
        linarith only [hS.1, hS.2, hlogN_lo, hlogN_hi, hlog96, hlog9788, h1, h2, hlo, hhi]
    rcases j45_kummer_basis_pair_double4_bit_bounds with
      ⟨hb0, hb1, hb2, hb3, hp01, hp02, hp03, hp12, hp13, hp23⟩
    exact regulator_det_centered_bound M hMsymm
      (hbit 494 495 rfl (by norm_num) hb0 (hdiag 0) (by norm_num) (by norm_num))
      (hbit 324 325 rfl (by norm_num) hb1 (hdiag 1) (by norm_num) (by norm_num))
      (hbit 282 283 rfl (by norm_num) hb2 (hdiag 2) (by norm_num) (by norm_num))
      (hbit 286 287 rfl (by norm_num) hb3 (hdiag 3) (by norm_num) (by norm_num))
      (hbit 677 678 rfl (by norm_num) hp01 (hpair 0 1 (by decide)) (by norm_num) (by norm_num))
      (hbit 677 678 rfl (by norm_num) hp02 (hpair 0 2 (by decide)) (by norm_num) (by norm_num))
      (hbit 380 381 rfl (by norm_num) hp03 (hpair 0 3 (by decide)) (by norm_num) (by norm_num))
      (hbit 457 458 rfl (by norm_num) hp12 (hpair 1 2 (by decide)) (by norm_num) (by norm_num))
      (hbit 658 659 rfl (by norm_num) hp13 (hpair 1 3 (by decide)) (by norm_num) (by norm_num))
      (hbit 299 300 rfl (by norm_num) hp23 (hpair 2 3 (by decide)) (by norm_num) (by norm_num))

end SingmastersConjecture

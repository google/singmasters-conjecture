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
public import SingmastersConjecture.FourFive.Jacobian.FiniteCerts.Defs

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 2000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_kummer_box8_k1_one :
    ∀ k2 k3 k4 : ℤ,
    -8 ≤ k2 → k2 ≤ 8 → -8 ≤ k3 → k3 ≤ 8 → -8 ≤ k4 → k4 ≤ 8 →
    rkummerQuartic45 ![1, k2, k3, k4] = 0 →
    ![1, k2, k3, k4] ∈ box8Sols45 :=
by
  have hdvd2_sq : ∀ x : ℤ, (2 : ℤ) ∣ x ^ 2 → (2 : ℤ) ∣ x := fun x h => by
    exact_mod_cast Int.Prime.dvd_pow' (n := x) (k := 2) (p := 2) (by norm_num) (by exact_mod_cast h)
  have hdvd5_sq : ∀ x : ℤ, (5 : ℤ) ∣ x ^ 2 → (5 : ℤ) ∣ x := fun x h => by
    exact_mod_cast Int.Prime.dvd_pow' (n := x) (k := 2) (p := 5) (by norm_num) (by exact_mod_cast h)
  have hQ_quad : ∀ k1 k2 k3 k4,
      rkummerQuartic45 ![k1, k2, k3, k4] =
        rA45 k1 k2 k3 * k4 ^ 2 - 2 * rB045 k1 k2 k3 * k4 + rC45 k1 k2 k3 := by
    intro k1 k2 k3 k4
    simp only [rkummerQuartic45, rA45, rB045, rC45, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
  have h_master : ∀ k1 k2 k3 k4,
      (rA45 k1 k2 k3 * k4 - rB045 k1 k2 k3) ^ 2 -
        rA45 k1 k2 k3 * rkummerQuartic45 ![k1, k2, k3, k4] = 4 * k1 * rR45 k1 k2 k3 := by
    intro k1 k2 k3 k4
    simp only [rkummerQuartic45, rA45, rB045, rR45, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
  have h_master_sq : ∀ k1 k2 k3 k4, rkummerQuartic45 ![k1, k2, k3, k4] = 0 →
      ∃ m : ℤ, rA45 k1 k2 k3 * k4 - rB045 k1 k2 k3 = 2 * m ∧ m ^ 2 = k1 * rR45 k1 k2 k3 := by
    intro k1 k2 k3 k4 hq
    have hm := h_master k1 k2 k3 k4
    rw [hq, mul_zero, sub_zero] at hm
    rcases hdvd2_sq (rA45 k1 k2 k3 * k4 - rB045 k1 k2 k3)
        ⟨2 * k1 * rR45 k1 k2 k3, by rw [hm]; ring⟩ with ⟨m, hm2⟩
    refine ⟨m, hm2, ?_⟩
    have h4 : 4 * m ^ 2 = 4 * (k1 * rR45 k1 k2 k3) := by rw [hm2] at hm; linear_combination hm
    linarith only [h4]
  have hzp_norm : ∀ u : ℕ × ℕ, ((zpNorm45 u).1 : ℤ) - (zpNorm45 u).2 = (u.1 : ℤ) - u.2 := by
    intro u; dsimp only [zpNorm45]; split_ifs with h <;> omega
  have hzp_add : ∀ u v : ℕ × ℕ, ((zpAdd45 u v).1 : ℤ) - (zpAdd45 u v).2 =
      ((u.1 : ℤ) - u.2) + ((v.1 : ℤ) - v.2) := by
    intro u v; simp only [zpAdd45]; push_cast; ring
  have hzp_sub : ∀ u v : ℕ × ℕ, ((zpSub45 u v).1 : ℤ) - (zpSub45 u v).2 =
      ((u.1 : ℤ) - u.2) - ((v.1 : ℤ) - v.2) := by
    intro u v; simp only [zpSub45]; push_cast; ring
  have hzp_neg : ∀ u : ℕ × ℕ, ((zpNeg45 u).1 : ℤ) - (zpNeg45 u).2 = -((u.1 : ℤ) - u.2) := by
    intro u; simp only [zpNeg45]; ring
  have hzp_mul : ∀ u v : ℕ × ℕ, ((zpMul45 u v).1 : ℤ) - (zpMul45 u v).2 =
      ((u.1 : ℤ) - u.2) * ((v.1 : ℤ) - v.2) := by
    intro u v; simp only [zpMul45]; push_cast; ring
  have hzp_scale : ∀ (s : ℕ) (u : ℕ × ℕ), ((zpScale45 s u).1 : ℤ) - (zpScale45 s u).2 =
      (s : ℤ) * ((u.1 : ℤ) - u.2) := by
    intro s u; simp only [zpScale45]; push_cast; ring
  have hzp_val_A : ∀ k1 k2 k3 : ℕ × ℕ,
      ((zpA45 k1 k2 k3).1 : ℤ) - (zpA45 k1 k2 k3).2 =
        rA45 ((k1.1 : ℤ) - k1.2) ((k2.1 : ℤ) - k2.2) ((k3.1 : ℤ) - k3.2) := by
    intro u1 u2 u3; simp only [zpA45, hzp_norm, hzp_sub, hzp_mul, hzp_scale, rA45]; ring
  have hzp_val_B0 : ∀ k1 k2 k3 : ℕ × ℕ,
      ((zpB045 k1 k2 k3).1 : ℤ) - (zpB045 k1 k2 k3).2 =
        rB045 ((k1.1 : ℤ) - k1.2) ((k2.1 : ℤ) - k2.2) ((k3.1 : ℤ) - k3.2) := by
    intro u1 u2 u3; simp only [zpB045, hzp_norm, hzp_sub, hzp_add, hzp_mul, hzp_scale, rB045]; ring
  have hzp_val_C : ∀ k1 k2 k3 : ℕ × ℕ,
      ((zpC45 k1 k2 k3).1 : ℤ) - (zpC45 k1 k2 k3).2 =
        rC45 ((k1.1 : ℤ) - k1.2) ((k2.1 : ℤ) - k2.2) ((k3.1 : ℤ) - k3.2) := by
    intro u1 u2 u3; simp only [zpC45, hzp_norm, hzp_sub, hzp_add, hzp_mul, hzp_scale, rC45]; ring
  have hallNat_sound : ∀ (n : ℕ) (p : ℕ → Bool), allNat45 n p = true →
      ∀ i : ℕ, i < n → p i = true := by
    intro n p hn; induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      simp only [allNat45, Bool.and_eq_true] at hn
      intro i hi; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact ih hn.2 i hlt
      · exact hn.1
  have hqr_nat_sq : ∀ q : ℕ, isQrOkNat45 (q ^ 2) = true := by
    have h16 : allNat45 16 (fun r => let x := (r * r) % 16; x == 0 || x == 1 || x == 4 || x == 9) =
        true := by decide
    have h9 : allNat45 9 (fun r => let x := (r * r) % 9; x == 0 || x == 1 || x == 4 || x == 7) =
        true := by decide
    have h5 : allNat45 5 (fun r => let x := (r * r) % 5; x == 0 || x == 1 || x == 4) = true := by
      decide
    have h7 : allNat45 7 (fun r => let x := (r * r) % 7; x == 0 || x == 1 || x == 2 || x == 4) =
        true := by decide
    intro q
    have c16 := hallNat_sound 16 _ h16 (q % 16) (Nat.mod_lt q (by norm_num))
    have c9 := hallNat_sound 9 _ h9 (q % 9) (Nat.mod_lt q (by norm_num))
    have c5 := hallNat_sound 5 _ h5 (q % 5) (Nat.mod_lt q (by norm_num))
    have c7 := hallNat_sound 7 _ h7 (q % 7) (Nat.mod_lt q (by norm_num))
    dsimp only at c16 c9 c5 c7
    rw [← Nat.mul_mod, ← sq] at c16 c9 c5 c7
    simp only [isQrOkNat45, Bool.and_eq_true, c16, c9, c5, c7, and_self]
  have hqr_div_ok : ∀ (n : ℕ) (m : ℤ), (n : ℤ) = 4 * m ^ 2 →
      isQrOkNat45 (n / 4) = true ∧
      ((n / 4) % 4 = 0 → isQrOkNat45 ((n / 4) / 4) = true) ∧
      ((n / 4) % 5 = 0 → (n / 4) % 25 = 0 ∧ isQrOkNat45 ((n / 4) / 25) = true) := by
    intro n m hm
    have hm_sq : (m.natAbs : ℤ) ^ 2 = m ^ 2 := by
      rcases Int.natAbs_eq m with h | h
      · rw [← h]
      · conv_rhs => rw [h, neg_sq]
    have hn_eq : n = 4 * m.natAbs ^ 2 := by
      apply Int.ofNat.inj
      calc ((n : ℕ) : ℤ) = 4 * m ^ 2 := hm
        _ = 4 * (m.natAbs : ℤ) ^ 2 := by rw [hm_sq]
        _ = ((4 * m.natAbs ^ 2 : ℕ) : ℤ) := by push_cast; ring
    have hv_eq : n / 4 = m.natAbs ^ 2 := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hv_eq]; exact hqr_nat_sq m.natAbs
    · intro hv4; rw [hv_eq] at hv4 ⊢
      have hd2 : (2 : ℤ) ∣ (m.natAbs : ℤ) ^ 2 := by exact_mod_cast (by omega : 2 ∣ m.natAbs ^ 2)
      rcases hdvd2_sq (m.natAbs : ℤ) hd2 with ⟨q0, hq0⟩
      rcases Int.ofNat_dvd.mp ⟨q0, hq0⟩ with ⟨q, hq⟩
      have hdiv4 : m.natAbs ^ 2 / 4 = q ^ 2 := by rw [hq]; ring_nf; omega
      rw [hdiv4]; exact hqr_nat_sq q
    · intro hv5; rw [hv_eq] at hv5 ⊢
      have hd5 : (5 : ℤ) ∣ (m.natAbs : ℤ) ^ 2 := by exact_mod_cast (by omega : 5 ∣ m.natAbs ^ 2)
      rcases hdvd5_sq (m.natAbs : ℤ) hd5 with ⟨q0, hq0⟩
      rcases Int.ofNat_dvd.mp ⟨q0, hq0⟩ with ⟨q, hq⟩
      have hmod25 : m.natAbs ^ 2 % 25 = 0 := by rw [hq]; ring_nf; omega
      have hdiv25 : m.natAbs ^ 2 / 25 = q ^ 2 := by rw [hq]; ring_nf; omega
      exact ⟨hmod25, by rw [hdiv25]; exact hqr_nat_sq q⟩
  have hcheck_slice_sound : ∀ (k1Nat : ℕ) (solOk : ℕ → ℕ → ℕ → Bool),
      (∀ i2 i3 : ℕ, i2 < 17 → i3 < 17 → checkPairSliceNat45 k1Nat false solOk i2 i3 = true) →
      ∀ k2 k3 k4 : ℤ, -8 ≤ k2 → k2 ≤ 8 → -8 ≤ k3 → k3 ≤ 8 → -8 ≤ k4 → k4 ≤ 8 →
        rkummerQuartic45 ![(k1Nat : ℤ), k2, k3, k4] = 0 →
        solOk (k2 + 8).toNat (k3 + 8).toNat (k4 + 8).toNat = true := by
    intro k1Nat solOk hchk k2 k3 k4 hk2_lo hk2_hi hk3_lo hk3_hi hk4_lo hk4_hi hq
    set i2 := (k2 + 8).toNat
    set i3 := (k3 + 8).toNat
    set i4 := (k4 + 8).toNat
    have hi2_eq : (i2 : ℤ) = k2 + 8 := Int.toNat_of_nonneg (by omega)
    have hi3_eq : (i3 : ℤ) = k3 + 8 := Int.toNat_of_nonneg (by omega)
    have hi4_eq : (i4 : ℤ) = k4 + 8 := Int.toNat_of_nonneg (by omega)
    have hi2_lt : i2 < 17 := by omega
    have hi3_lt : i3 < 17 := by omega
    have hi4_lt : i4 < 17 := by omega
    have hpair := hchk i2 i3 hi2_lt hi3_lt
    dsimp only [checkPairSliceNat45] at hpair
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hpair
    have hbranch : ∀ (A B0 C : ℤ) (a b0 c : ℕ × ℕ),
        A * k4 ^ 2 - 2 * B0 * k4 + C = 0 →
        (∃ m : ℤ, A * k4 - B0 = 2 * m) →
        (a.1 : ℤ) - a.2 = A →
        (b0.1 : ℤ) - b0.2 = B0 →
        (c.1 : ℤ) - c.2 = C →
        (if a.1 == a.2 then
          if zpAbs45 b0 * 16 < zpAbs45 c then true
          else allNat45 17 fun i4 =>
            let k4 := (i4, 8)
            !zpEq45 (zpMul45 (zpScale45 2 b0) k4) c || solOk i2 i3 i4
        else
          let ap := if a.2 < a.1 then a else zpNeg45 a
          let bp := if a.2 < a.1 then zpNeg45 (zpScale45 2 b0) else zpScale45 2 b0
          let cp := if a.2 < a.1 then c else zpNeg45 c
          let qm8 := zpAdd45 (zpScale45 64 ap) (zpSub45 cp (zpScale45 8 bp))
          let qp8 := zpAdd45 (zpScale45 64 ap) (zpAdd45 (zpScale45 8 bp) cp)
          if (qm8.1 < qm8.2 && qp8.1 < qp8.2) ||
             (zpLe45 (zpScale45 16 ap) bp && qm8.2 < qm8.1) ||
             (zpLe45 bp (zpNeg45 (zpScale45 16 ap)) && qp8.2 < qp8.1) then true
          else
            let d0 := zpNorm45 (zpSub45 (zpMul45 b0 b0) (zpMul45 a c))
            if d0.1 < d0.2 then true
            else
              let v := (d0.1 - d0.2) / 4
              let ok := isQrOkNat45 v && (if v % 4 == 0 then isQrOkNat45 (v / 4) else true) &&
                (if v % 5 == 0 then v % 25 == 0 && isQrOkNat45 (v / 25) else true)
              if !ok then true
              else allNat45 17 fun i4 =>
                let k4 := (i4, 8)
                !zpEq45 (zpMul45 (zpSub45 (zpMul45 a k4) (zpScale45 2 b0)) k4) (zpNeg45 c) ||
                  solOk i2 i3 i4) = true →
        solOk i2 i3 i4 = true := by
      intro A B0 C a b0 c hquad_k4 h_m ha_val hb0_val hc_val hpair
      have h_if_lt : ∀ {P : Prop} [Decidable P] {e : Bool}, ¬ P → (if P then true else e) = true →
          e = true := by
        intro P _ e hP h; rwa [if_neg hP] at h
      have h_if_bool : ∀ (b e : Bool), b = false → (if b = true then true else e) = true →
          e = true := by
        rintro _ e rfl h; exact h
      have h_if_not : ∀ (ok P : Bool), ok = true → (if (!ok) = true then true else P) = true →
          P = true := by
        rintro _ P rfl h; exact h
      have hi4v : (((i4, 8) : ℕ × ℕ).1 : ℤ) - (((i4, 8) : ℕ × ℕ).2 : ℤ) = k4 := by
        dsimp only; push_cast; linarith only [hi4_eq]
      by_cases ha0 : a.1 = a.2
      · have ha0_bool : (a.1 == a.2) = true := beq_iff_eq.mpr ha0
        rw [ha0_bool] at hpair
        simp only [↓reduceIte] at hpair
        have hAz : A = 0 := by linarith only [ha_val, ha0]
        rw [hAz, zero_mul, zero_sub] at hquad_k4
        have hlin : 2 * B0 * k4 = C := by linarith only [hquad_k4]
        have hnot_lin : ¬ (zpAbs45 b0 * 16 < zpAbs45 c) := by
          intro hlt
          have habs_b : zpAbs45 b0 = B0.natAbs := by
            dsimp only [zpAbs45]; split_ifs with h <;> omega
          have habs_c : zpAbs45 c = C.natAbs := by
            dsimp only [zpAbs45]; split_ifs with h <;> omega
          rw [habs_b, habs_c] at hlt
          have hc_abs : C.natAbs = 2 * B0.natAbs * k4.natAbs := by
            rw [← hlin, Int.natAbs_mul, Int.natAbs_mul]; rfl
          have hk4_abs : k4.natAbs ≤ 8 := by omega
          have : C.natAbs ≤ B0.natAbs * 16 := by
            rw [hc_abs]
            calc 2 * B0.natAbs * k4.natAbs
                ≤ 2 * B0.natAbs * 8 := Nat.mul_le_mul_left _ hk4_abs
              _ = B0.natAbs * 16 := by ring
          omega
        have hpair' := h_if_lt hnot_lin hpair
        have h4 := hallNat_sound 17 _ hpair' i4 hi4_lt
        have heq_zp : zpEq45 (zpMul45 (zpScale45 2 b0) (i4, 8)) c = true := by
          simp only [zpEq45, beq_iff_eq]
          have hlhs : ((zpMul45 (zpScale45 2 b0) (i4, 8)).1 : ℤ) -
              (zpMul45 (zpScale45 2 b0) (i4, 8)).2 = 2 * B0 * k4 := by
            rw [hzp_mul, hzp_scale, hb0_val, hi4v]; push_cast; ring
          have heq_z : ((zpMul45 (zpScale45 2 b0) (i4, 8)).1 : ℤ) + (c.2 : ℤ) =
              (zpMul45 (zpScale45 2 b0) (i4, 8)).2 + (c.1 : ℤ) := by
            linarith only [hlhs, hc_val, hlin]
          exact_mod_cast heq_z
        rw [heq_zp] at h4
        simp only [Bool.not_true, Bool.false_or] at h4
        exact h4
      · have ha0_bool : (a.1 == a.2) = false := beq_false_of_ne ha0
        rw [ha0_bool] at hpair
        simp only [Bool.false_eq_true, ↓reduceIte] at hpair
        let ap := if a.2 < a.1 then a else zpNeg45 a
        let bp := if a.2 < a.1 then zpNeg45 (zpScale45 2 b0) else zpScale45 2 b0
        let cp := if a.2 < a.1 then c else zpNeg45 c
        let Ap : ℤ := (ap.1 : ℤ) - ap.2
        let Bp : ℤ := (bp.1 : ℤ) - bp.2
        let Cp : ℤ := (cp.1 : ℤ) - cp.2
        have hap_pos : 0 < Ap := by
          dsimp only [Ap, ap]; split_ifs with h <;> [omega; (simp only [zpNeg45]; omega)]
        have hQ_pos_eq : Ap * k4 ^ 2 + Bp * k4 + Cp = 0 := by
          dsimp only [Ap, Bp, Cp, ap, bp, cp]
          split_ifs with h
          · rw [hzp_neg, hzp_scale, ha_val, hb0_val, hc_val]; push_cast; linarith only [hquad_k4]
          · rw [hzp_neg, hzp_neg, hzp_scale, ha_val, hb0_val,
              hc_val]; push_cast; linarith only [hquad_k4]
        let qm8 := zpAdd45 (zpScale45 64 ap) (zpSub45 cp (zpScale45 8 bp))
        let qp8 := zpAdd45 (zpScale45 64 ap) (zpAdd45 (zpScale45 8 bp) cp)
        have hqm8_val : (qm8.1 : ℤ) - qm8.2 = Ap * 64 - Bp * 8 + Cp := by
          dsimp only [qm8, Ap, Bp, Cp]; rw [hzp_add, hzp_scale, hzp_sub, hzp_scale]; ring
        have hqp8_val : (qp8.1 : ℤ) - qp8.2 = Ap * 64 + Bp * 8 + Cp := by
          dsimp only [qp8, Ap, Bp, Cp]; rw [hzp_add, hzp_scale, hzp_add, hzp_scale]; ring
        have hnot_rng : ¬ ((qm8.1 < qm8.2 ∧ qp8.1 < qp8.2) ∨
            (16 * Ap ≤ Bp ∧ qm8.2 < qm8.1) ∨
            (Bp ≤ -16 * Ap ∧ qp8.2 < qp8.1)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · have h1' : Ap * 64 - Bp * 8 + Cp ≤ -1 := by
              linarith only [hqm8_val, show (qm8.1 : ℤ) < qm8.2 by exact_mod_cast h1]
            have h2' : Ap * 64 + Bp * 8 + Cp ≤ -1 := by
              linarith only [hqp8_val, show (qp8.1 : ℤ) < qp8.2 by exact_mod_cast h2]
            have hid : 16 * (Ap * k4 ^ 2 + Bp * k4 + Cp) =
                (8 - k4) * (Ap * 64 - Bp * 8 + Cp) + (8 + k4) * (Ap * 64 + Bp * 8 + Cp) -
                16 * Ap * (64 - k4 ^ 2) := by ring
            have h8m : 0 ≤ 8 - k4 := by omega
            have h8p : 0 ≤ 8 + k4 := by omega
            have h64 : 0 ≤ 64 - k4 ^ 2 := by
              have : 64 - k4 ^ 2 = (8 - k4) * (8 + k4) := by ring
              rw [this]; exact mul_nonneg h8m h8p
            have hm1 : (8 - k4) * (Ap * 64 - Bp * 8 + Cp) ≤ -(8 - k4) := by
              have : (8 - k4) * ((Ap * 64 - Bp * 8 + Cp) + 1) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos h8m (by linarith only [h1'])
              linarith only [this]
            have hm2 : (8 + k4) * (Ap * 64 + Bp * 8 + Cp) ≤ -(8 + k4) := by
              have : (8 + k4) * ((Ap * 64 + Bp * 8 + Cp) + 1) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos h8p (by linarith only [h2'])
              linarith only [this]
            have hm3 : 0 ≤ 16 * Ap * (64 - k4 ^ 2) := mul_nonneg (by linarith only [hap_pos]) h64
            linarith only [hQ_pos_eq, hid, hm1, hm2, hm3]
          · have h2' : 0 < Ap * 64 - Bp * 8 + Cp := by
              linarith only [hqm8_val, show (qm8.2 : ℤ) < qm8.1 by exact_mod_cast h2]
            have hid : (Ap * k4 ^ 2 + Bp * k4 + Cp) - (Ap * 64 - Bp * 8 + Cp) =
                (k4 + 8) * (Ap * (k4 - 8) + Bp) := by ring
            have hk8 : 0 ≤ k4 + 8 := by omega
            have hlin1 : -16 * Ap ≤ Ap * (k4 - 8) := by
              have : 0 ≤ Ap * ((k4 - 8) + 16) := mul_nonneg (le_of_lt hap_pos) (by omega)
              linarith only [this]
            have hlin : 0 ≤ Ap * (k4 - 8) + Bp := by linarith only [h1, hlin1]
            have hmul : 0 ≤ (k4 + 8) * (Ap * (k4 - 8) + Bp) := mul_nonneg hk8 hlin
            linarith only [hQ_pos_eq, h2', hid, hmul]
          · have h2' : 0 < Ap * 64 + Bp * 8 + Cp := by
              linarith only [hqp8_val, show (qp8.2 : ℤ) < qp8.1 by exact_mod_cast h2]
            have hid : (Ap * k4 ^ 2 + Bp * k4 + Cp) - (Ap * 64 + Bp * 8 + Cp) =
                (8 - k4) * (-Ap * (k4 + 8) - Bp) := by ring
            have hk8 : 0 ≤ 8 - k4 := by omega
            have hlin1 : Ap * (k4 + 8) ≤ 16 * Ap := by
              have : 0 ≤ Ap * (16 - (k4 + 8)) := mul_nonneg (le_of_lt hap_pos) (by omega)
              linarith only [this]
            have hlin : 0 ≤ -Ap * (k4 + 8) - Bp := by linarith only [h1, hlin1]
            have hmul : 0 ≤ (8 - k4) * (-Ap * (k4 + 8) - Bp) := mul_nonneg hk8 hlin
            linarith only [hQ_pos_eq, h2', hid, hmul]
        have hif_rng : ((qm8.1 < qm8.2 && qp8.1 < qp8.2) ||
            (zpLe45 (zpScale45 16 ap) bp && qm8.2 < qm8.1) ||
            (zpLe45 bp (zpNeg45 (zpScale45 16 ap)) && qp8.2 < qp8.1)) = false := by
          simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
            zpLe45, zpScale45, zpNeg45]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · by_cases h1 : qm8.1 < qm8.2 <;> by_cases h2 : qp8.1 < qp8.2
            · exfalso; exact hnot_rng (Or.inl ⟨h1, h2⟩)
            · exact Or.inr h2
            · exact Or.inl h1
            · exact Or.inl h1
          · by_cases h1 : 16 * ap.1 + bp.2 ≤ 16 * ap.2 + bp.1 <;> by_cases h2 : qm8.2 < qm8.1
            · exfalso; apply hnot_rng; right; left
              exact ⟨by dsimp only [Ap, Bp]; linarith only [show 16 * (ap.1 : ℤ) + bp.2 ≤
                  16 * ap.2 + bp.1 by exact_mod_cast h1], h2⟩
            · exact Or.inr h2
            · exact Or.inl (decide_eq_false h1)
            · exact Or.inl (decide_eq_false h1)
          · by_cases h1 : bp.1 + 16 * ap.1 ≤ bp.2 + 16 * ap.2 <;> by_cases h2 : qp8.2 < qp8.1
            · exfalso; apply hnot_rng; right; right
              exact ⟨by dsimp only [Ap, Bp]; linarith only [show (bp.1 : ℤ) + 16 * ap.1 ≤
                  bp.2 + 16 * ap.2 by exact_mod_cast h1], h2⟩
            · exact Or.inr h2
            · exact Or.inl (decide_eq_false h1)
            · exact Or.inl (decide_eq_false h1)
        have hpair1 := h_if_bool _ _ hif_rng hpair
        have hstep_d0 : ∀ d0 : ℕ × ℕ,
            (d0.1 : ℤ) - d0.2 = B0 ^ 2 - A * C →
            (if d0.1 < d0.2 then true
             else
               let v := (d0.1 - d0.2) / 4
               let ok := isQrOkNat45 v && (if v % 4 == 0 then isQrOkNat45 (v / 4) else true) &&
                 (if v % 5 == 0 then v % 25 == 0 && isQrOkNat45 (v / 25) else true)
               if !ok then true
               else allNat45 17 fun i4 =>
                 let k4 := (i4, 8)
                 !zpEq45 (zpMul45 (zpSub45 (zpMul45 a k4) (zpScale45 2 b0)) k4) (zpNeg45 c) ||
                   solOk i2 i3 i4) = true →
            solOk i2 i3 i4 = true := by
          intro d0 hd0_val hpair'
          rcases h_m with ⟨m, hm1⟩
          have hd0_eq_4m2 : (d0.1 : ℤ) - d0.2 = 4 * m ^ 2 := by
            have hm_disc : (A * k4 - B0) ^ 2 - A * (A * k4 ^ 2 - 2 * B0 * k4 + C) =
                B0 ^ 2 - A * C := by ring
            rw [hquad_k4, hm1] at hm_disc
            linarith only [hd0_val, hm_disc]
          have hd0_nonneg : ¬ (d0.1 < d0.2) := by
            intro hlt
            have hm_pos : (0 : ℤ) ≤ 4 * m ^ 2 := by positivity
            have hlt_z : (d0.1 : ℤ) < d0.2 := by exact_mod_cast hlt
            linarith only [hd0_eq_4m2, hm_pos, hlt_z]
          have hd0_le : d0.2 ≤ d0.1 := not_lt.mp hd0_nonneg
          have hpair2 := h_if_lt hd0_nonneg hpair'
          have hd0_nat : ((d0.1 - d0.2 : ℕ) : ℤ) = 4 * m ^ 2 := by
            rw [Int.ofNat_sub hd0_le]; exact hd0_eq_4m2
          obtain ⟨hqr0, hqr4, hqr5⟩ := hqr_div_ok (d0.1 - d0.2) m hd0_nat
          have hok_true : (let v := (d0.1 - d0.2) / 4
              isQrOkNat45 v && (if v % 4 == 0 then isQrOkNat45 (v / 4) else true) &&
                (if v % 5 == 0 then v % 25 == 0 && isQrOkNat45 (v / 25) else true)) = true := by
            dsimp only
            simp only [Bool.and_eq_true]
            refine ⟨⟨hqr0, ?_⟩, ?_⟩
            · split_ifs with h
              · exact hqr4 (beq_iff_eq.mp h)
              · rfl
            · split_ifs with h
              · obtain ⟨hm25, hq25⟩ := hqr5 (beq_iff_eq.mp h)
                simp only [hm25, hq25, beq_self_eq_true, Bool.true_and]
              · rfl
          have hpair3 := h_if_not _ _ hok_true hpair2
          have h4 := hallNat_sound 17 _ hpair3 i4 hi4_lt
          dsimp only at h4
          have heq_zp : zpEq45 (zpMul45 (zpSub45 (zpMul45 a (i4, 8)) (zpScale45 2 b0)) (i4, 8))
              (zpNeg45 c) = true := by
            simp only [zpEq45, beq_iff_eq]
            have hlhs : ((zpMul45 (zpSub45 (zpMul45 a (i4, 8)) (zpScale45 2 b0)) (i4, 8)).1 : ℤ) -
                (zpMul45 (zpSub45 (zpMul45 a (i4, 8)) (zpScale45 2 b0)) (i4, 8)).2 =
                (A * k4 - 2 * B0) * k4 := by
              rw [hzp_mul, hzp_sub, hzp_mul, hzp_scale, ha_val, hb0_val, hi4v]; push_cast; ring
            have hrhs : ((zpNeg45 c).1 : ℤ) - (zpNeg45 c).2 = -C := by
              rw [hzp_neg, hc_val]
            have hq_re : (A * k4 - 2 * B0) * k4 = -C := by linarith only [hquad_k4]
            have heq_z : ((zpMul45 (zpSub45 (zpMul45 a (i4, 8)) (zpScale45 2 b0)) (i4, 8)).1 : ℤ) +
                ((zpNeg45 c).2 : ℤ) =
                (zpMul45 (zpSub45 (zpMul45 a (i4, 8)) (zpScale45 2 b0)) (i4, 8)).2 +
                ((zpNeg45 c).1 : ℤ) := by
              linarith only [hlhs, hrhs, hq_re]
            exact_mod_cast heq_z
          rw [heq_zp] at h4
          simp only [Bool.not_true, Bool.false_or] at h4
          exact h4
        exact hstep_d0 (zpNorm45 (zpSub45 (zpMul45 b0 b0) (zpMul45 a c)))
          (by rw [hzp_norm, hzp_sub, hzp_mul, hzp_mul, ha_val, hb0_val, hc_val]; ring)
          hpair1
    have hk1v : (((k1Nat, 0) : ℕ × ℕ).1 : ℤ) - (((k1Nat, 0) : ℕ × ℕ).2 : ℤ) = k1Nat := by simp
    have hk2v : (((i2, 8) : ℕ × ℕ).1 : ℤ) - (((i2, 8) : ℕ × ℕ).2 : ℤ) = k2 := by
      dsimp only; push_cast; linarith only [hi2_eq]
    have hk3v : (((i3, 8) : ℕ × ℕ).1 : ℤ) - (((i3, 8) : ℕ × ℕ).2 : ℤ) = k3 := by
      dsimp only; push_cast; linarith only [hi3_eq]
    have hq4 := hQ_quad (k1Nat : ℤ) k2 k3 k4
    rw [hq] at hq4
    rcases h_master_sq (k1Nat : ℤ) k2 k3 k4 hq with ⟨m, hm1, _⟩
    exact hbranch (rA45 (k1Nat : ℤ) k2 k3) (rB045 (k1Nat : ℤ) k2 k3) (rC45 (k1Nat : ℤ) k2 k3)
      (zpA45 (k1Nat, 0) (i2, 8) (i3, 8)) (zpB045 (k1Nat, 0) (i2, 8) (i3, 8))
      (zpC45 (k1Nat, 0) (i2, 8) (i3, 8))
      hq4.symm ⟨m, hm1⟩
      (by have h := hzp_val_A (k1Nat, 0) (i2, 8) (i3, 8); rwa [hk1v, hk2v, hk3v] at h)
      (by have h := hzp_val_B0 (k1Nat, 0) (i2, 8) (i3, 8); rwa [hk1v, hk2v, hk3v] at h)
      (by have h := hzp_val_C (k1Nat, 0) (i2, 8) (i3, 8); rwa [hk1v, hk2v, hk3v] at h)
      hpair
  have hdec : allNat45 17 (fun i2 => allNat45 17 (fun i3 =>
      checkPairSliceNat45 1 false isK1OneSolNat45 i2 i3)) = true := by decide
  intro k2 k3 k4 hk2_lo hk2_hi hk3_lo hk3_hi hk4_lo hk4_hi hq
  have hsol := hcheck_slice_sound 1 isK1OneSolNat45
    (fun i2 i3 hi2 hi3 => hallNat_sound 17 _ (hallNat_sound 17 _ hdec i2 hi2) i3 hi3)
    k2 k3 k4 hk2_lo hk2_hi hk3_lo hk3_hi hk4_lo hk4_hi hq
  have hi2_eq : ((k2 + 8).toNat : ℤ) = k2 + 8 := Int.toNat_of_nonneg (by omega)
  have hi3_eq : ((k3 + 8).toNat : ℤ) = k3 + 8 := Int.toNat_of_nonneg (by omega)
  have hi4_eq : ((k4 + 8).toNat : ℤ) = k4 + 8 := Int.toNat_of_nonneg (by omega)
  have hk2_nat : k2 = ((k2 + 8).toNat : ℤ) - 8 := by omega
  have hk3_nat : k3 = ((k3 + 8).toNat : ℤ) - 8 := by omega
  have hk4_nat : k4 = ((k4 + 8).toNat : ℤ) - 8 := by omega
  simp only [isK1OneSolNat45, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsol
  rcases hsol with (((((((((((((⟨⟨h2, h3⟩, h4⟩ | ⟨⟨h2, h3⟩, h4⟩) | ⟨⟨h2, h3⟩, h4⟩) |
      ⟨⟨h2, h3⟩, h4⟩) | ⟨⟨h2, h3⟩, h4⟩) | ⟨⟨h2, h3⟩, h4⟩) | ⟨⟨h2, h3⟩, h4⟩) |
      ⟨⟨h2, h3⟩, h4⟩) | ⟨⟨h2, h3⟩, h4⟩) | ⟨⟨h2, h3⟩, h4⟩) | ⟨⟨h2, h3⟩, h4⟩) |
      ⟨⟨h2, h3⟩, h4⟩) | ⟨⟨h2, h3⟩, h4⟩) | ⟨⟨h2, h3⟩, h4⟩) | ⟨⟨h2, h3⟩, h4⟩
  · rw [hk2_nat, h2, hk3_nat, h3, hk4_nat, h4]; norm_num; simp only [box8Sols45, Finset.mem_insert,
      Finset.mem_singleton, true_or, or_true]
  · rw [hk2_nat, h2, hk3_nat, h3, hk4_nat, h4]; norm_num; simp only [box8Sols45, Finset.mem_insert,
      Finset.mem_singleton, true_or, or_true]
  · rw [hk2_nat, h2, hk3_nat, h3, hk4_nat, h4]; norm_num; simp only [box8Sols45, Finset.mem_insert,
      Finset.mem_singleton, true_or, or_true]
  · rw [hk2_nat, h2, hk3_nat, h3, hk4_nat, h4]; norm_num; simp only [box8Sols45, Finset.mem_insert,
      Finset.mem_singleton, true_or, or_true]
  · rw [hk2_nat, h2, hk3_nat, h3, hk4_nat, h4]; norm_num; simp only [box8Sols45, Finset.mem_insert,
      Finset.mem_singleton, true_or, or_true]
  · rw [hk2_nat, h2, hk3_nat, h3, hk4_nat, h4]; norm_num; simp only [box8Sols45, Finset.mem_insert,
      Finset.mem_singleton, true_or, or_true]
  · rw [hk2_nat, h2, hk3_nat, h3, hk4_nat, h4]; norm_num; simp only [box8Sols45, Finset.mem_insert,
      Finset.mem_singleton, true_or, or_true]
  · rw [hk2_nat, h2, hk3_nat, h3, hk4_nat, h4]; norm_num; simp only [box8Sols45, Finset.mem_insert,
      Finset.mem_singleton, true_or, or_true]
  · rw [hk2_nat, h2, hk3_nat, h3, hk4_nat, h4]; norm_num; simp only [box8Sols45, Finset.mem_insert,
      Finset.mem_singleton, true_or, or_true]
  · rw [hk2_nat, h2, hk3_nat, h3, hk4_nat, h4]; norm_num; simp only [box8Sols45, Finset.mem_insert,
      Finset.mem_singleton, true_or, or_true]
  · rw [hk2_nat, h2, hk3_nat, h3, hk4_nat, h4]; norm_num; simp only [box8Sols45, Finset.mem_insert,
      Finset.mem_singleton, true_or, or_true]
  · rw [hk2_nat, h2, hk3_nat, h3, hk4_nat, h4]; norm_num; simp only [box8Sols45, Finset.mem_insert,
      Finset.mem_singleton, true_or, or_true]
  · rw [hk2_nat, h2, hk3_nat, h3, hk4_nat, h4]; norm_num; simp only [box8Sols45, Finset.mem_insert,
      Finset.mem_singleton, true_or, or_true]
  · rw [hk2_nat, h2, hk3_nat, h3, hk4_nat, h4]; norm_num; simp only [box8Sols45, Finset.mem_insert,
      Finset.mem_singleton, true_or, or_true]
  · rw [hk2_nat, h2, hk3_nat, h3, hk4_nat, h4]; norm_num; simp only [box8Sols45, Finset.mem_insert,
      Finset.mem_singleton, true_or, or_true]

end SingmastersConjecture

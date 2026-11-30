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
public import SingmastersConjecture.FourFive.Jacobian.LocDefs

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 2000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_kummer_bad_prime_double_root :
    (∀ (a b : Polynomial ℚ), IsReducedMumford45 a b →
  a.natDegree = 2 →
      (rkummerScaleInt45 (rkummerRat45 a b) 0 : ZMod 29) ≠ 0 →
      (rkummerScaleInt45 (rkummerRat45 a b) 1 : ZMod 29) =
        8 * (rkummerScaleInt45 (rkummerRat45 a b) 0 : ZMod 29) →
      (rkummerScaleInt45 (rkummerRat45 a b) 2 : ZMod 29) =
        16 * (rkummerScaleInt45 (rkummerRat45 a b) 0 : ZMod 29) →
      (rkummerScaleInt45 (rkummerRat45 a b) 3 : ZMod 29) =
        4 * (rkummerScaleInt45 (rkummerRat45 a b) 0 : ZMod 29) →
      False) ∧
    (∀ (a b : Polynomial ℚ), IsReducedMumford45 a b → a.natDegree = 2 →
      (rkummerScaleInt45 (rkummerRat45 a b) 0 : ZMod 1009) ≠ 0 →
      (rkummerScaleInt45 (rkummerRat45 a b) 1 : ZMod 1009) =
        651 * (rkummerScaleInt45 (rkummerRat45 a b) 0 : ZMod 1009) →
      (rkummerScaleInt45 (rkummerRat45 a b) 2 : ZMod 1009) =
        762 * (rkummerScaleInt45 (rkummerRat45 a b) 0 : ZMod 1009) →
      (rkummerScaleInt45 (rkummerRat45 a b) 3 : ZMod 1009) =
        163 * (rkummerScaleInt45 (rkummerRat45 a b) 0 : ZMod 1009) →
      (∀ x : ZMod 1009, x ^ 2 ≠ 239) →
      False) :=
by
  have hmem_sq : ∀ {p : ℕ} [Fact p.Prime] (x : ℚ), x ^ 2 ∈ ZLoc45 p → x ∈ ZLoc45 p := by
    intro p hp x hx2 hpd
    have hpn : ¬ (p ∣ x.num.natAbs) := fun h1 =>
      hp.out.not_dvd_one (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd h1 hpd)
    have hq_eq : ((x ^ 2).num : ℚ) * ((x.den : ℚ) ^ 2) =
        ((x.num : ℚ) ^ 2) * ((x ^ 2).den : ℚ) := by
      have h1 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
      have h2 : ((x ^ 2).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x ^ 2).den_nz
      have hx : ((x ^ 2).num : ℚ) / ((x ^ 2).den : ℚ) = ((x.num : ℚ) / (x.den : ℚ)) ^ 2 := by
        rw [Rat.num_div_den, Rat.num_div_den]
      field_simp at hx
      linarith
    have hz_eq : (x ^ 2).num * (x.den : ℤ) ^ 2 = x.num ^ 2 * ((x ^ 2).den : ℤ) := by
      exact_mod_cast hq_eq
    have hn_eq : (x ^ 2).num.natAbs * x.den ^ 2 = x.num.natAbs ^ 2 * (x ^ 2).den := by
      have := congrArg Int.natAbs hz_eq
      simp only [Int.natAbs_mul, Int.natAbs_pow] at this
      exact this
    have hdiv_lhs : p ∣ (x ^ 2).num.natAbs * x.den ^ 2 :=
      dvd_mul_of_dvd_right (dvd_pow hpd (by norm_num)) _
    rw [hn_eq] at hdiv_lhs
    rcases hp.out.dvd_mul.mp hdiv_lhs with h1 | h2
    · exact hpn (hp.out.dvd_of_dvd_pow h1)
    · exact hx2 h2
  have hdiv_int_mem : ∀ {p : ℕ} [Fact p.Prime] (n d : ℤ),
      ¬ (p ∣ d.natAbs) → (n : ℚ) / (d : ℚ) ∈ ZLoc45 p := by
    intro p hp n d hpd hq_dvd
    have hd0 : d ≠ 0 := fun h0 => hpd (by simp [h0])
    set q : ℚ := (n : ℚ) / (d : ℚ)
    have hpn : ¬ (p ∣ q.num.natAbs) := fun h1 =>
      hp.out.not_dvd_one (q.reduced.gcd_eq_one ▸ Nat.dvd_gcd h1 hq_dvd)
    have hq_eq : (q.num : ℚ) * (d : ℚ) = (n : ℚ) * (q.den : ℚ) := by
      have h1 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have h2 : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd0
      have h3 : (q.num : ℚ) / (q.den : ℚ) = (n : ℚ) / (d : ℚ) := Rat.num_div_den q
      field_simp at h3
      linarith
    have hz_eq : q.num * d = n * (q.den : ℤ) := by exact_mod_cast hq_eq
    have hn_eq : q.num.natAbs * d.natAbs = n.natAbs * q.den := by
      have := congrArg Int.natAbs hz_eq
      simpa [Int.natAbs_mul] using this
    have hdiv : p ∣ q.num.natAbs * d.natAbs := by
      rw [hn_eq]
      exact dvd_mul_of_dvd_right hq_dvd _
    rcases hp.out.dvd_mul.mp hdiv with h1 | h2
    · exact hpn h1
    · exact hpd h2
  have hdiv_int_mem_red : ∀ {p : ℕ} [Fact p.Prime] (n d : ℤ) (c : ZMod p),
      (d : ZMod p) ≠ 0 → (n : ZMod p) = c * (d : ZMod p) →
      ∃ h : (n : ℚ) / (d : ℚ) ∈ ZLoc45 p, redZLoc45 p ⟨(n : ℚ) / (d : ℚ), h⟩ = c := by
    intro p hp n d c hd_ne hnd
    have hpd_z : ¬ ((p : ℤ) ∣ d) := fun hdvd =>
      hd_ne ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mpr hdvd)
    have hpd : ¬ (p ∣ d.natAbs) := fun hdvd => hpd_z (Int.ofNat_dvd_left.mpr hdvd)
    have hd0 : d ≠ 0 := fun h0 => hpd (by simp [h0])
    have hmem : (n : ℚ) / (d : ℚ) ∈ ZLoc45 p := hdiv_int_mem n d hpd
    refine ⟨hmem, ?_⟩
    have hprod : (⟨(n : ℚ) / (d : ℚ), hmem⟩ : ZLoc45 p) * (d : ZLoc45 p) = (n : ZLoc45 p) := by
      apply Subtype.ext
      change (n : ℚ) / (d : ℚ) * (d : ℚ) = (n : ℚ)
      exact div_mul_cancel₀ _ (Int.cast_ne_zero.mpr hd0)
    have hred := congrArg (redZLoc45 p) hprod
    rw [map_mul, map_intCast, map_intCast, hnd] at hred
    exact mul_right_cancel₀ hd_ne hred
  have hmem_div_p : ∀ {p : ℕ} [Fact p.Prime] (z : ZLoc45 p),
      redZLoc45 p z = 0 → z.1 / (p : ℚ) ∈ ZLoc45 p := by
    intro p hp z hz
    have hd0 : (z.1.den : ZMod p) ≠ 0 := fun h0 =>
      z.2 ((ZMod.natCast_eq_zero_iff z.1.den p).mp h0)
    have hnum0 : (z.1.num : ZMod p) = 0 := by
      have h1 : (z.1.num : ZMod p) * (z.1.den : ZMod p)⁻¹ = 0 := hz
      exact (mul_eq_zero.mp h1).resolve_right (inv_ne_zero hd0)
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd z.1.num p).mp hnum0 with ⟨w, hw⟩
    have heq : z.1 / (p : ℚ) = (w : ℚ) / ((z.1.den : ℤ) : ℚ) := by
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      have hdn0 : (z.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.1.den_nz
      have hzw : (z.1.num : ℚ) = (p : ℚ) * (w : ℚ) := by exact_mod_cast hw
      have hz1 : z.1 = (p : ℚ) * (w : ℚ) / (z.1.den : ℚ) := by
        calc z.1 = (z.1.num : ℚ) / (z.1.den : ℚ) := (Rat.num_div_den z.1).symm
          _ = (p : ℚ) * (w : ℚ) / (z.1.den : ℚ) := by rw [hzw]
      calc z.1 / (p : ℚ) = ((p : ℚ) * (w : ℚ) / (z.1.den : ℚ)) / (p : ℚ) :=
            congrArg (· / (p : ℚ)) hz1
        _ = (w : ℚ) / ((z.1.den : ℤ) : ℚ) := by push_cast; field_simp
    rw [heq]
    exact hdiv_int_mem w (z.1.den : ℤ) (by rw [Int.natAbs_natCast]; exact z.2)
  have hunpack : ∀ (a b : Polynomial ℚ), IsReducedMumford45 a b → a.natDegree = 2 →
      let s₁ := -a.coeff 1
      let s₂ := a.coeff 0
      let b₁ := b.coeff 1
      let b₀ := b.coeff 0
      let x₄ := (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)
      let k := rkummerScaleInt45 (rkummerRat45 a b)
      a = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ ∧
      b = Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀ ∧
      (k 0 : ℚ) ≠ 0 ∧
      s₁ = (k 1 : ℚ) / (k 0 : ℚ) ∧
      s₂ = (k 2 : ℚ) / (k 0 : ℚ) ∧
      x₄ = (k 3 : ℚ) / (k 0 : ℚ) ∧
      b₁ ^ 2 = 5 * (x₄ + s₁ * (s₁ ^ 2 - s₂ - 5)) := by
    intro a b hred hdeg2
    dsimp only
    have ha_eq : a = Polynomial.X ^ 2 - Polynomial.C (-a.coeff 1) * Polynomial.X +
        Polynomial.C (a.coeff 0) := by
      ext n
      match n with
      | 0 => simp
      | 1 => simp
      | 2 =>
        have hlc : a.coeff 2 = 1 := by
          rw [← hdeg2]
          exact hred.1.leadingCoeff
        simp [hlc]
      | n + 3 =>
        have hlt : a.natDegree < n + 3 := by omega
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, Polynomial.coeff_X_pow]
    have hb_eq : b = Polynomial.C (b.coeff 1) * Polynomial.X + Polynomial.C (b.coeff 0) := by
      have ha_deg : a.degree = 2 := by
        rw [Polynomial.degree_eq_natDegree (hred.1.ne_zero), hdeg2]; rfl
      have hb_lt : b.degree < 2 := ha_deg ▸ hred.2.2.1
      ext n
      match n with
      | 0 => simp
      | 1 => simp
      | n + 2 =>
        have hlt : b.degree < (n + 2 : ℕ) :=
            lt_of_lt_of_le hb_lt (by exact_mod_cast (by omega : 2 ≤ n + 2))
        simp [Polynomial.coeff_eq_zero_of_degree_lt hlt]
    have hv_eq : rkummerRat45 a b =
        ![1, -a.coeff 1, a.coeff 0,
          (1 / 5 : ℚ) * b.coeff 1 ^ 2 - (-a.coeff 1) * ((-a.coeff 1) ^ 2 - a.coeff 0 - 5)] := by
      simp [rkummerRat45, hdeg2]
    have hv_ne : rkummerRat45 a b ≠ 0 := by
      intro h0
      have := congrFun h0 0
      rw [hv_eq] at this
      norm_num at this
    have hscale : ∃ α : ℚ, 0 < α ∧ ∀ i : Fin 4,
        (rkummerScaleInt45 (rkummerRat45 a b) i : ℚ) = α * rkummerRat45 a b i := by
      set v : Fin 4 → ℚ := rkummerRat45 a b
      let L : ℕ := (v 0).den * (v 1).den * (v 2).den * (v 3).den
      let w : Fin 4 → ℤ := fun i => (v i).num * ((L / (v i).den : ℕ) : ℤ)
      let g : ℕ := rkummerGcd45 w
      have hL_pos : 0 < L := by
        dsimp only [L]
        exact mul_pos (mul_pos (mul_pos (v 0).den_pos (v 1).den_pos) (v 2).den_pos) (v 3).den_pos
      have hv0_eq : v 0 = 1 := by simp [v, hv_eq]
      have hw0 : w 0 = (L : ℤ) := by
        simp [w, hv0_eq]
      have hg_ne : g ≠ 0 := by
        intro hg0
        have h1 : Nat.gcd (w 0).natAbs (w 1).natAbs = 0 :=
          (Nat.gcd_eq_zero_iff.mp hg0).1
        have h2 : (w 0).natAbs = 0 := (Nat.gcd_eq_zero_iff.mp h1).1
        rw [hw0, Int.natAbs_natCast] at h2
        omega
      have hg_pos : 0 < g := Nat.pos_of_ne_zero hg_ne
      have hg_dvd : ∀ i : Fin 4, (g : ℤ) ∣ w i := by
        intro i
        apply Int.ofNat_dvd_left.mpr
        fin_cases i
        · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
        · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
        · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
        · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      have hvd_dvd : ∀ i : Fin 4, (v i).den ∣ L := by
        intro i
        dsimp only [L]
        fin_cases i
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
        · exact dvd_mul_left _ _
      refine ⟨(L : ℚ) / (g : ℚ), div_pos (Nat.cast_pos.mpr hL_pos) (Nat.cast_pos.mpr hg_pos), ?_⟩
      intro i
      have hsc : rkummerScaleInt45 v i = w i / (g : ℤ) := by
        unfold rkummerScaleInt45
        change (if g = 0 then (0 : Fin 4 → ℤ) else fun j => w j / (g : ℤ)) i = w i / (g : ℤ)
        rw [if_neg hg_ne]
      rw [hsc]
      rcases hg_dvd i with ⟨q, hq⟩
      have hg_zne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg_ne
      have hg_qne : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_ne
      have hdiv_eq : w i / (g : ℤ) = q := by
        rw [hq, Int.mul_ediv_cancel_left _ hg_zne]
      rw [hdiv_eq]
      have hwq : (w i : ℚ) = (L : ℚ) * v i := by
        dsimp only [w]
        have hmul : ((L / (v i).den : ℕ) : ℚ) * ((v i).den : ℚ) = (L : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel (hvd_dvd i)
        have hdn : ((v i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v i).den_nz
        have hvi : v i = ((v i).num : ℚ) / ((v i).den : ℚ) := (Rat.num_div_den (v i)).symm
        calc (((v i).num * ((L / (v i).den : ℕ) : ℤ) : ℤ) : ℚ)
            = ((v i).num : ℚ) * ((L / (v i).den : ℕ) : ℚ) := by rw [Int.cast_mul, Int.cast_natCast]
          _ = ((v i).num : ℚ) * ((L : ℚ) / ((v i).den : ℚ)) := by
              congr 1; exact (eq_div_iff hdn).mpr hmul
          _ = (L : ℚ) * (((v i).num : ℚ) / ((v i).den : ℚ)) := by ring
          _ = (L : ℚ) * v i := by rw [← hvi]
      have hqq : (q : ℚ) = (w i : ℚ) / (g : ℚ) := by
        have hq' : (w i : ℚ) = (g : ℚ) * (q : ℚ) := by exact_mod_cast hq
        rw [hq', mul_div_cancel_left₀ _ hg_qne]
      rw [hqq, hwq]
      ring
    rcases hscale with ⟨α, hα_pos, hα⟩
    have hk0_eq : (rkummerScaleInt45 (rkummerRat45 a b) 0 : ℚ) = α := by
      have h0 := hα 0
      have hv0 : rkummerRat45 a b 0 = 1 := by rw [hv_eq]; rfl
      rw [hv0, mul_one] at h0
      exact h0
    have hk0_ne : (rkummerScaleInt45 (rkummerRat45 a b) 0 : ℚ) ≠ 0 := by
      rw [hk0_eq]; exact ne_of_gt hα_pos
    have hs1 : -a.coeff 1 = (rkummerScaleInt45 (rkummerRat45 a b) 1 : ℚ) /
        (rkummerScaleInt45 (rkummerRat45 a b) 0 : ℚ) := by
      have h1 := hα 1
      have hv1 : rkummerRat45 a b 1 = -a.coeff 1 := by rw [hv_eq]; rfl
      rw [hv1] at h1
      rw [hk0_eq, h1, mul_div_cancel_left₀ _ (ne_of_gt hα_pos)]
    have hs2 : a.coeff 0 = (rkummerScaleInt45 (rkummerRat45 a b) 2 : ℚ) /
        (rkummerScaleInt45 (rkummerRat45 a b) 0 : ℚ) := by
      have h2 := hα 2
      have hv2 : rkummerRat45 a b 2 = a.coeff 0 := by rw [hv_eq]; rfl
      rw [hv2] at h2
      rw [hk0_eq, h2, mul_div_cancel_left₀ _ (ne_of_gt hα_pos)]
    have hx4 : (1 / 5 : ℚ) * b.coeff 1 ^ 2 - (-a.coeff 1) * ((-a.coeff 1) ^ 2 - a.coeff 0 - 5) =
        (rkummerScaleInt45 (rkummerRat45 a b) 3 : ℚ) /
          (rkummerScaleInt45 (rkummerRat45 a b) 0 : ℚ) := by
      have h3 := hα 3
      have hv3 : rkummerRat45 a b 3 =
          (1 / 5 : ℚ) * b.coeff 1 ^ 2 - (-a.coeff 1) * ((-a.coeff 1) ^ 2 - a.coeff 0 - 5) := by
        rw [hv_eq]; rfl
      rw [hv3] at h3
      rw [hk0_eq, h3, mul_div_cancel_left₀ _ (ne_of_gt hα_pos)]
    refine ⟨ha_eq, hb_eq, hk0_ne, hs1, hs2, hx4, ?_⟩
    ring
  constructor
  · intro a b hred hdeg2 hk0 hk1 hk2 hk3
    have hq4_c : (320 + 16 * (5 * 8) + 4 * (5 * 8 ^ 2 - 5 * 16 - 25) +
        (8 * (5 * 8 ^ 2 - 5 * 16 - 25) - 16 * (5 * 8) - 5 * (4 + 8 * (8 ^ 2 - 16 -
          5))) : ZMod 29) = 0 := by
      decide
    have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
    rcases hunpack a b hred hdeg2 with ⟨ha_eq, hb_eq, _, hs1_eq, hs2_eq, hx4_eq, hb1sq_eq⟩
    set s₁ : ℚ := -a.coeff 1
    set s₂ : ℚ := a.coeff 0
    set b₁ : ℚ := b.coeff 1
    set b₀ : ℚ := b.coeff 0
    set x₄ : ℚ := (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)
    rcases hdiv_int_mem_red (rkummerScaleInt45 (rkummerRat45 a b) 1)
        (rkummerScaleInt45 (rkummerRat45 a b) 0) (8 : ZMod 29) hk0 hk1 with ⟨hs1_m, hs1_r⟩
    rcases hdiv_int_mem_red (rkummerScaleInt45 (rkummerRat45 a b) 2)
        (rkummerScaleInt45 (rkummerRat45 a b) 0) (16 : ZMod 29) hk0 hk2 with ⟨hs2_m, hs2_r⟩
    rcases hdiv_int_mem_red (rkummerScaleInt45 (rkummerRat45 a b) 3)
        (rkummerScaleInt45 (rkummerRat45 a b) 0) (4 : ZMod 29) hk0 hk3 with ⟨hx4_m, hx4_r⟩
    let s₁z : ZLoc45 29 := ⟨s₁, hs1_eq.symm ▸ hs1_m⟩
    let s₂z : ZLoc45 29 := ⟨s₂, hs2_eq.symm ▸ hs2_m⟩
    let x₄z : ZLoc45 29 := ⟨x₄, hx4_eq.symm ▸ hx4_m⟩
    have hs1_r' : redZLoc45 29 s₁z = (8 : ZMod 29) := by
      rw [show s₁z = ⟨_, hs1_m⟩ from Subtype.ext hs1_eq]; exact hs1_r
    have hs2_r' : redZLoc45 29 s₂z = (16 : ZMod 29) := by
      rw [show s₂z = ⟨_, hs2_m⟩ from Subtype.ext hs2_eq]; exact hs2_r
    have hx4_r' : redZLoc45 29 x₄z = (4 : ZMod 29) := by
      rw [show x₄z = ⟨_, hx4_m⟩ from Subtype.ext hx4_eq]; exact hx4_r
    let b₁sqz : ZLoc45 29 := 5 * (x₄z + s₁z * (s₁z ^ 2 - s₂z - 5))
    have hb1sqz_val : b₁sqz.1 = b₁ ^ 2 := by
      change 5 * (x₄ + s₁ * (s₁ ^ 2 - s₂ - 5)) = b₁ ^ 2
      exact hb1sq_eq.symm
    let q₂ : ℚ := 5 * s₁
    let q₁ : ℚ := 5 * s₁ ^ 2 - 5 * s₂ - 25
    let q₀ : ℚ := s₁ * q₁ - s₂ * q₂ - b₁ ^ 2
    let q : Polynomial ℚ :=
      Polynomial.C 5 * Polynomial.X ^ 3 + Polynomial.C q₂ * Polynomial.X ^ 2 +
        Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀
    have hdiv_poly : curvePoly45 ℚ - b ^ 2 = a * q := by
      have hdvd : a ∣ (curvePoly45 ℚ - b ^ 2) - a * q := dvd_sub hred.2.2.2 (dvd_mul_right a q)
      have hrem : (curvePoly45 ℚ - b ^ 2) - a * q =
          Polynomial.C (20 - 2 * b₁ * b₀ + s₁ * q₀ - s₂ * q₁) * Polynomial.X +
            Polynomial.C (25 - b₀ ^ 2 - s₂ * q₀) := by
        rw [ha_eq, hb_eq]
        simp only [curvePoly45, polyF45, q, q₂, q₁, q₀, map_add, map_sub, map_mul, map_pow,
          map_ofNat]
        ring
      have hdeg_lt : ((curvePoly45 ℚ - b ^ 2) - a * q).degree < a.degree := by
        have ha_deg : a.degree = 2 := by
          rw [Polynomial.degree_eq_natDegree hred.1.ne_zero, hdeg2]; rfl
        rw [hrem, ha_deg]
        calc (Polynomial.C (20 - 2 * b₁ * b₀ + s₁ * q₀ - s₂ * q₁) * Polynomial.X +
              Polynomial.C (25 - b₀ ^ 2 - s₂ * q₀)).degree
            ≤ max (Polynomial.C (20 - 2 * b₁ * b₀ + s₁ * q₀ - s₂ * q₁) * Polynomial.X).degree
                  (Polynomial.C (25 - b₀ ^ 2 - s₂ * q₀)).degree := Polynomial.degree_add_le _ _
          _ ≤ max (0 + 1) 0 := by
              refine max_le_max ?_ Polynomial.degree_C_le
              exact le_trans (Polynomial.degree_mul_le _ _)
                (add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X]))
          _ < 2 := by decide
      exact sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hdeg_lt)
    have hev4 := congrArg (Polynomial.eval (4 : ℚ)) hdiv_poly
    have hF4 : (curvePoly45 ℚ).eval (4 : ℚ) = 29 * 125 := by
      simp only [curvePoly45, polyF45, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
      norm_num
    have ha4_eq : a.eval (4 : ℚ) = 16 - 4 * s₁ + s₂ := by
      rw [ha_eq]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]
      ring
    have hq4_eq : q.eval (4 : ℚ) = 320 + 16 * q₂ + 4 * q₁ + q₀ := by
      simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]
      ring
    let a4z : ZLoc45 29 := 16 - 4 * s₁z + s₂z
    let q₂z : ZLoc45 29 := 5 * s₁z
    let q₁z : ZLoc45 29 := 5 * s₁z ^ 2 - 5 * s₂z - 25
    let q₀z : ZLoc45 29 := s₁z * q₁z - s₂z * q₂z - b₁sqz
    let q4z : ZLoc45 29 := 320 + 16 * q₂z + 4 * q₁z + q₀z
    have ha4z_val : a4z.1 = a.eval (4 : ℚ) := by rw [ha4_eq]; rfl
    have hq4z_val : q4z.1 = q.eval (4 : ℚ) := by
      rw [hq4_eq]
      change 320 + 16 * (5 * s₁) + 4 * (5 * s₁ ^ 2 - 5 * s₂ - 25) +
        (s₁ * (5 * s₁ ^ 2 - 5 * s₂ - 25) - s₂ * (5 * s₁) - b₁sqz.1) = _
      rw [hb1sqz_val]
    have ha4_red : redZLoc45 29 a4z = 0 := by
      simp only [a4z, map_add, map_sub, map_mul, map_ofNat, hs1_r', hs2_r']
      rfl
    have hq4_red : redZLoc45 29 q4z = 0 := by
      simp only [q4z, q₀z, q₁z, q₂z, b₁sqz, map_add, map_sub, map_mul, map_pow, map_ofNat,
        hs1_r', hs2_r', hx4_r']
      exact hq4_c
    have hα1 : a4z.1 / (29 : ℚ) ∈ ZLoc45 29 := hmem_div_p a4z ha4_red
    have hα2 : q4z.1 / (29 : ℚ) ∈ ZLoc45 29 := hmem_div_p q4z hq4_red
    let e : ZLoc45 29 := -(⟨a4z.1 / (29 : ℚ), hα1⟩ * ⟨q4z.1 / (29 : ℚ), hα2⟩)
    set x : ℚ := b.eval (4 : ℚ)
    have hx2_eq : x ^ 2 = 29 * 125 + 29 ^ 2 * e.1 := by
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, hF4] at hev4
      have he_val : e.1 = -(a.eval (4 : ℚ) / 29 * (q.eval (4 : ℚ) / 29)) := by
        change -(a4z.1 / 29 * (q4z.1 / 29)) = _
        rw [ha4z_val, hq4z_val]
      rw [he_val]
      linear_combination -hev4
    have hx2_mem : x ^ 2 ∈ ZLoc45 29 := by
      let rhsZ : ZLoc45 29 := (29 : ZLoc45 29) * (125 : ZLoc45 29) + (29 : ZLoc45 29) ^ 2 * e
      have hrhs_val : rhsZ.1 = x ^ 2 := by
        rw [hx2_eq]
        change (29 : ℚ) * 125 + 29 ^ 2 * e.1 = _
        rfl
      exact hrhs_val ▸ rhsZ.2
    have hx_mem : x ∈ ZLoc45 29 := hmem_sq x hx2_mem
    have hq_clr : (x.num : ℚ) ^ 2 * (e.1.den : ℚ) =
        29 * (x.den : ℚ) ^ 2 * (125 * (e.1.den : ℚ) + 29 * (e.1.num : ℚ)) := by
      have h1 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
      have h2 : (e.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr e.1.den_nz
      have h3 := hx2_eq
      rw [← Rat.num_div_den x, ← Rat.num_div_den e.1] at h3
      field_simp at h3
      linarith
    have hz_clr : x.num ^ 2 * (e.1.den : ℤ) =
        29 * (x.den : ℤ) ^ 2 * (125 * (e.1.den : ℤ) + 29 * e.1.num) := by
      exact_mod_cast hq_clr
    have hp29 : Nat.Prime 29 := by norm_num
    have hdvd_xnum2 : (29 : ℤ) ∣ x.num ^ 2 * (e.1.den : ℤ) :=
      ⟨(x.den : ℤ) ^ 2 * (125 * (e.1.den : ℤ) + 29 * e.1.num), by linarith [hz_clr]⟩
    have h29_not_eden : ¬ ((29 : ℤ) ∣ (e.1.den : ℤ)) := fun h => e.2 (Int.ofNat_dvd.mp h)
    have h29_not_xden : ¬ ((29 : ℤ) ∣ (x.den : ℤ)) := fun h => hx_mem (Int.ofNat_dvd.mp h)
    have h29_xnum : (29 : ℤ) ∣ x.num := by
      have hnat : 29 ∣ x.num.natAbs ^ 2 * e.1.den := by
        have := Int.ofNat_dvd_left.mp hdvd_xnum2
        simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at this
        exact this
      rcases hp29.dvd_mul.mp hnat with h1 | h2
      · exact Int.ofNat_dvd_left.mpr (hp29.dvd_of_dvd_pow h1)
      · exact absurd h2 e.2
    rcases h29_xnum with ⟨w, hw⟩
    rw [hw] at hz_clr
    have hcancel : 29 * w ^ 2 * (e.1.den : ℤ) =
        (x.den : ℤ) ^ 2 * (125 * (e.1.den : ℤ) + 29 * e.1.num) := by linarith
    have h29_125 : (29 : ℤ) ∣ 125 * (x.den : ℤ) ^ 2 * (e.1.den : ℤ) := by
      refine ⟨w ^ 2 * (e.1.den : ℤ) - (x.den : ℤ) ^ 2 * e.1.num, ?_⟩
      linarith
    have hnat125 : 29 ∣ 125 * x.den ^ 2 * e.1.den := by
      have := Int.ofNat_dvd_left.mp h29_125
      simp only [Int.natAbs_mul, Int.natAbs_pow] at this
      exact this
    rcases hp29.dvd_mul.mp hnat125 with h1 | h2
    · rcases hp29.dvd_mul.mp h1 with h1a | h1b
      · omega
      · exact hx_mem (hp29.dvd_of_dvd_pow h1b)
    · exact e.2 h2
  · intro a b hred hdeg2 hk0 hk1 hk2 hk3 hnr
    have hb1_c : (5 * (163 + 651 * (651 ^ 2 - 762 - 5)) : ZMod 1009) = 239 := by decide
    have : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
    rcases hunpack a b hred hdeg2 with ⟨_, _, _, hs1_eq, hs2_eq, hx4_eq, hb1sq_eq⟩
    set s₁ : ℚ := -a.coeff 1
    set s₂ : ℚ := a.coeff 0
    set b₁ : ℚ := b.coeff 1
    set x₄ : ℚ := (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)
    rcases hdiv_int_mem_red (rkummerScaleInt45 (rkummerRat45 a b) 1)
        (rkummerScaleInt45 (rkummerRat45 a b) 0) (651 : ZMod 1009) hk0 hk1 with ⟨hs1_m, hs1_r⟩
    rcases hdiv_int_mem_red (rkummerScaleInt45 (rkummerRat45 a b) 2)
        (rkummerScaleInt45 (rkummerRat45 a b) 0) (762 : ZMod 1009) hk0 hk2 with ⟨hs2_m, hs2_r⟩
    rcases hdiv_int_mem_red (rkummerScaleInt45 (rkummerRat45 a b) 3)
        (rkummerScaleInt45 (rkummerRat45 a b) 0) (163 : ZMod 1009) hk0 hk3 with ⟨hx4_m, hx4_r⟩
    let s₁z : ZLoc45 1009 := ⟨s₁, hs1_eq.symm ▸ hs1_m⟩
    let s₂z : ZLoc45 1009 := ⟨s₂, hs2_eq.symm ▸ hs2_m⟩
    let x₄z : ZLoc45 1009 := ⟨x₄, hx4_eq.symm ▸ hx4_m⟩
    have hs1_r' : redZLoc45 1009 s₁z = (651 : ZMod 1009) := by
      rw [show s₁z = ⟨_, hs1_m⟩ from Subtype.ext hs1_eq]; exact hs1_r
    have hs2_r' : redZLoc45 1009 s₂z = (762 : ZMod 1009) := by
      rw [show s₂z = ⟨_, hs2_m⟩ from Subtype.ext hs2_eq]; exact hs2_r
    have hx4_r' : redZLoc45 1009 x₄z = (163 : ZMod 1009) := by
      rw [show x₄z = ⟨_, hx4_m⟩ from Subtype.ext hx4_eq]; exact hx4_r
    let b₁sqz : ZLoc45 1009 := 5 * (x₄z + s₁z * (s₁z ^ 2 - s₂z - 5))
    have hb1sq_mem : b₁ ^ 2 ∈ ZLoc45 1009 := by
      rw [hb1sq_eq]
      exact b₁sqz.2
    have hb1_mem : b₁ ∈ ZLoc45 1009 := hmem_sq b₁ hb1sq_mem
    have hsub_eq : (⟨b₁, hb1_mem⟩ : ZLoc45 1009) ^ 2 = b₁sqz := by
      apply Subtype.ext
      exact hb1sq_eq
    have hred_eq := congrArg (redZLoc45 1009) hsub_eq
    rw [map_pow] at hred_eq
    have hrhs : redZLoc45 1009 b₁sqz = (239 : ZMod 1009) := by
      simp only [b₁sqz, map_add, map_sub, map_mul, map_pow, map_ofNat, hs1_r', hs2_r', hx4_r']
      exact hb1_c
    rw [hrhs] at hred_eq
    exact hnr (redZLoc45 1009 ⟨b₁, hb1_mem⟩) hred_eq

end SingmastersConjecture

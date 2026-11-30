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
theorem j45_kummer_bad_prime_simple_and_deg_le_one (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hp5 : p ≠ 5) (r_p c_p : ℤ) (hc_p : ¬ ((p : ℤ) ∣ c_p))
    (hcurve_shift : ∃ P : Polynomial ℤ,
      (curvePoly45 ℤ).comp (Polynomial.C r_p + Polynomial.C (p : ℤ) * Polynomial.X) =
        Polynomial.C (c_p * (p : ℤ)) + Polynomial.C ((p : ℤ) ^ 2) * P)
    (a b : Polynomial ℚ) (hred : IsReducedMumford45 a b)
    (hprim : IsPrimTuple45 (rkummerScaleInt45 (rkummerRat45 a b)))
    (hdelta : ∀ i : Fin 4, (p : ℤ) ∣ rkummerDelta45 (rkummerScaleInt45 (rkummerRat45 a b)) i)
    (hlin : (r_p : ZMod p) ^ 2 * (rkummerScaleInt45 (rkummerRat45 a b) 0 : ZMod p) -
      (r_p : ZMod p) * (rkummerScaleInt45 (rkummerRat45 a b) 1 : ZMod p) +
      (rkummerScaleInt45 (rkummerRat45 a b) 2 : ZMod p) = 0)
    (hbranch : a.natDegree ≤ 1 ∨
      (a.natDegree = 2 ∧ ¬ ((p : ℤ) ∣ rkummerScaleInt45 (rkummerRat45 a b) 0) ∧
        2 * (r_p : ZMod p) * (rkummerScaleInt45 (rkummerRat45 a b) 0 : ZMod p) -
          (rkummerScaleInt45 (rkummerRat45 a b) 1 : ZMod p) ≠ 0)) : False :=
by
  have _ := hp2
  have _ := hp5
  have hp : p.Prime := Fact.out
  have hp_ne0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp_zmod0 : ((p : ℤ) : ZMod p) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hmem_sq : ∀ x : ℚ, x ^ 2 ∈ ZLoc45 p → x ∈ ZLoc45 p := by
    intro x hx2 hpd
    have hpn : ¬ (p ∣ x.num.natAbs) := fun h1 =>
      hp.not_dvd_one (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd h1 hpd)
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
    rcases hp.dvd_mul.mp hdiv_lhs with h1 | h2
    · exact hpn (hp.dvd_of_dvd_pow h1)
    · exact hx2 h2
  have hdiv_int_mem : ∀ (n d : ℤ), ¬ (p ∣ d.natAbs) → (n : ℚ) / (d : ℚ) ∈ ZLoc45 p := by
    intro n d hpd hq_dvd
    have hd0 : d ≠ 0 := fun h0 => hpd (by simp [h0])
    set q : ℚ := (n : ℚ) / (d : ℚ)
    have hpn : ¬ (p ∣ q.num.natAbs) := fun h1 =>
      hp.not_dvd_one (q.reduced.gcd_eq_one ▸ Nat.dvd_gcd h1 hq_dvd)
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
    rcases hp.dvd_mul.mp hdiv with h1 | h2
    · exact hpn h1
    · exact hpd h2
  have hdiv_int_mem_red : ∀ (n d : ℤ), ¬ ((p : ℤ) ∣ d) →
      ∃ h : (n : ℚ) / (d : ℚ) ∈ ZLoc45 p,
        redZLoc45 p ⟨(n : ℚ) / (d : ℚ), h⟩ = (n : ZMod p) * (d : ZMod p)⁻¹ := by
    intro n d hpd_z
    have hd_ne : (d : ZMod p) ≠ 0 := fun h0 =>
      hpd_z ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h0)
    have hpd : ¬ (p ∣ d.natAbs) := fun hdvd => hpd_z (Int.ofNat_dvd_left.mpr hdvd)
    have hd0 : d ≠ 0 := fun h0 => hpd (by simp [h0])
    have hmem : (n : ℚ) / (d : ℚ) ∈ ZLoc45 p := hdiv_int_mem n d hpd
    refine ⟨hmem, ?_⟩
    have hprod : (⟨(n : ℚ) / (d : ℚ), hmem⟩ : ZLoc45 p) * (d : ZLoc45 p) = (n : ZLoc45 p) := by
      apply Subtype.ext
      change (n : ℚ) / (d : ℚ) * (d : ℚ) = (n : ℚ)
      exact div_mul_cancel₀ _ (Int.cast_ne_zero.mpr hd0)
    have hred_eq := congrArg (redZLoc45 p) hprod
    rw [map_mul, map_intCast, map_intCast] at hred_eq
    have hmul_inv := congrArg (· * (d : ZMod p)⁻¹) hred_eq
    rwa [mul_assoc, mul_inv_cancel₀ hd_ne, mul_one] at hmul_inv
  have hmem_div_p : ∀ z : ZLoc45 p, redZLoc45 p z = 0 → z.1 / (p : ℚ) ∈ ZLoc45 p := by
    intro z hz
    have hd0 : (z.1.den : ZMod p) ≠ 0 := fun h0 =>
      z.2 ((ZMod.natCast_eq_zero_iff z.1.den p).mp h0)
    have hnum0 : (z.1.num : ZMod p) = 0 := by
      have h1 : (z.1.num : ZMod p) * (z.1.den : ZMod p)⁻¹ = 0 := hz
      exact (mul_eq_zero.mp h1).resolve_right (inv_ne_zero hd0)
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd z.1.num p).mp hnum0 with ⟨w, hw⟩
    have heq : z.1 / (p : ℚ) = (w : ℚ) / ((z.1.den : ℤ) : ℚ) := by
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
  have hinv_mem : ∀ z : ZLoc45 p, redZLoc45 p z ≠ 0 → z.1 ≠ 0 ∧ z.1⁻¹ ∈ ZLoc45 p := by
    intro z hredz
    have hnum_ne : (z.1.num : ZMod p) ≠ 0 := by
      intro h0; apply hredz
      change (z.1.num : ZMod p) * (z.1.den : ZMod p)⁻¹ = 0
      rw [h0, zero_mul]
    have hp_not_num : ¬ p ∣ z.1.num.natAbs := fun h =>
      hnum_ne ((ZMod.intCast_zmod_eq_zero_iff_dvd z.1.num p).mpr (Int.ofNat_dvd_left.mpr h))
    have hnum0 : z.1.num ≠ 0 := fun h => hp_not_num (by simp [h])
    have hz0 : z.1 ≠ 0 := fun h => hnum0 (by simp [h])
    refine ⟨hz0, ?_⟩
    have hinv_eq : z.1⁻¹ = ((z.1.den : ℤ) : ℚ) / (z.1.num : ℚ) := by
      have h1 : (z.1.num : ℚ) / (z.1.den : ℚ) = z.1 := Rat.num_div_den z.1
      conv_lhs => rw [← h1]
      rw [inv_div, Int.cast_natCast]
    rw [hinv_eq]
    exact hdiv_int_mem (z.1.den : ℤ) z.1.num hp_not_num
  have h_eval_shift : ∀ r : ZLoc45 p, redZLoc45 p r = (r_p : ZMod p) →
      ∃ e : ZLoc45 p, (curvePoly45 ℚ).eval r.1 = (p : ℚ) * (c_p : ℚ) + (p : ℚ) ^ 2 * e.1 := by
    intro r hr_red
    have hdiff_red : redZLoc45 p (r - (r_p : ZLoc45 p)) = 0 := by
      rw [map_sub, map_intCast, hr_red, sub_self]
    have hα_mem : (r - (r_p : ZLoc45 p)).1 / (p : ℚ) ∈ ZLoc45 p := hmem_div_p _ hdiff_red
    let αz : ZLoc45 p := ⟨(r - (r_p : ZLoc45 p)).1 / (p : ℚ), hα_mem⟩
    have hr_eq : r.1 = (r_p : ℚ) + (p : ℚ) * αz.1 := by
      change r.1 = (r_p : ℚ) + (p : ℚ) * ((r.1 - (r_p : ℚ)) / (p : ℚ))
      field_simp [hp_ne0]
      ring
    rcases hcurve_shift with ⟨P, hP⟩
    let e : ZLoc45 p := P.eval₂ (Int.castRingHom (ZLoc45 p)) αz
    refine ⟨e, ?_⟩
    have he_val : e.1 = (P.map (Int.castRingHom ℚ)).eval αz.1 := by
      have hhom := Polynomial.hom_eval₂ P (Int.castRingHom (ZLoc45 p)) (ZLoc45 p).subtype αz
      have hcomp : (ZLoc45 p).subtype.comp (Int.castRingHom (ZLoc45 p)) = Int.castRingHom ℚ := by
        ext x; simp
      rw [hcomp] at hhom
      rw [Polynomial.eval_map]
      exact hhom
    have hP_q := congrArg (Polynomial.map (Int.castRingHom ℚ)) hP
    have hcurve_map : (curvePoly45 ℤ).map (Int.castRingHom ℚ) = curvePoly45 ℚ := by
      simp only [curvePoly45, polyF45, Polynomial.map_mul, Polynomial.map_add,
        Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
    rw [Polynomial.map_comp, hcurve_map] at hP_q
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X] at hP_q
    have hev := congrArg (Polynomial.eval αz.1) hP_q
    rw [Polynomial.eval_comp] at hev
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, eq_intCast, Int.cast_mul, Int.cast_natCast,
      Int.cast_pow] at hev
    rw [hr_eq, he_val]
    linarith only [hev]
  have h_sq_absurd : ∀ (x : ℚ) (e : ZLoc45 p),
      x ^ 2 = (p : ℚ) * (c_p : ℚ) + (p : ℚ) ^ 2 * e.1 → False := by
    intro x e hx
    let rhsZ : ZLoc45 p := (p : ZLoc45 p) * (c_p : ZLoc45 p) + (p : ZLoc45 p) ^ 2 * e
    have hx2_mem : x ^ 2 ∈ ZLoc45 p := by
      have hrhs_val : rhsZ.1 = x ^ 2 := by
        rw [hx]; change (p : ℚ) * (c_p : ℚ) + (p : ℚ) ^ 2 * e.1 = _; rfl
      exact hrhs_val ▸ rhsZ.2
    have hx_mem : x ∈ ZLoc45 p := hmem_sq x hx2_mem
    let xz : ZLoc45 p := ⟨x, hx_mem⟩
    have hxz_sq : xz ^ 2 = rhsZ := Subtype.ext hx
    have hred_sq : (redZLoc45 p xz) ^ 2 = 0 := by
      have := congrArg (redZLoc45 p) hxz_sq
      simp only [rhsZ, map_pow, map_add, map_mul, map_natCast, map_intCast,
        ZMod.natCast_self, zero_mul, zero_pow (by norm_num : 2 ≠ 0), add_zero] at this
      exact this
    have hred_x : redZLoc45 p xz = 0 := eq_zero_of_pow_eq_zero hred_sq
    have hy_mem : x / (p : ℚ) ∈ ZLoc45 p := hmem_div_p xz hred_x
    let yz : ZLoc45 p := ⟨x / (p : ℚ), hy_mem⟩
    have hcp_eq : (c_p : ZLoc45 p) = (p : ZLoc45 p) * (yz ^ 2 - e) := by
      apply Subtype.ext
      change (c_p : ℚ) = (p : ℚ) * ((x / (p : ℚ)) ^ 2 - e.1)
      have hx' : (p : ℚ) * ((c_p : ℚ) - (p : ℚ) * ((x / (p : ℚ)) ^ 2 - e.1)) = 0 := by
        field_simp [hp_ne0]
        linarith only [hx]
      have := (mul_eq_zero.mp hx').resolve_left hp_ne0
      linarith only [this]
    have hcp_zmod : (c_p : ZMod p) = 0 := by
      have := congrArg (redZLoc45 p) hcp_eq
      simp only [map_intCast, map_mul, map_natCast, ZMod.natCast_self, zero_mul] at this
      exact this
    exact hc_p ((ZMod.intCast_zmod_eq_zero_iff_dvd c_p p).mp hcp_zmod)
  have h_scale : ∀ v : Fin 4 → ℚ, v ≠ 0 →
      ∃ α : ℚ, 0 < α ∧ ∀ i : Fin 4, (rkummerScaleInt45 v i : ℚ) = α * v i := by
    intro v hv
    let L : ℕ := (v 0).den * (v 1).den * (v 2).den * (v 3).den
    let w : Fin 4 → ℤ := fun i => (v i).num * ((L / (v i).den : ℕ) : ℤ)
    let g : ℕ := rkummerGcd45 w
    have hL_pos : 0 < L := by
      have h0 : 0 < (v 0).den := (v 0).pos
      have h1 : 0 < (v 1).den := (v 1).pos
      have h2 : 0 < (v 2).den := (v 2).pos
      have h3 : 0 < (v 3).den := (v 3).pos
      positivity
    have hdvd_L : ∀ i : Fin 4, (v i).den ∣ L := by
      intro i; fin_cases i
      · exact ⟨(v 1).den * (v 2).den * (v 3).den, by dsimp [L]; ring⟩
      · exact ⟨(v 0).den * (v 2).den * (v 3).den, by dsimp [L]; ring⟩
      · exact ⟨(v 0).den * (v 1).den * (v 3).den, by dsimp [L]; ring⟩
      · exact ⟨(v 0).den * (v 1).den * (v 2).den, by dsimp [L]; ring⟩
    have hw_eq : ∀ i : Fin 4, (w i : ℚ) = (L : ℚ) * v i := by
      intro i
      dsimp only [w]
      have hd_ne : ((v i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v i).den_nz
      have hdiv_eq : ((L / (v i).den : ℕ) : ℚ) = (L : ℚ) / ((v i).den : ℚ) := by
        rw [Nat.cast_div (hdvd_L i) hd_ne]
      rw [Int.cast_mul, Int.cast_natCast, hdiv_eq]
      have hv_nd : ((v i).num : ℚ) / ((v i).den : ℚ) = v i := Rat.num_div_den (v i)
      conv_rhs => rw [← hv_nd]
      field_simp [hd_ne]
    have hg_pos : 0 < g := by
      by_contra h0
      have hg0 : g = 0 := by omega
      have h1 : Nat.gcd (w 0).natAbs (w 1).natAbs = 0 ∧
          Nat.gcd (w 2).natAbs (w 3).natAbs = 0 := Nat.gcd_eq_zero_iff.mp hg0
      have h01 := Nat.gcd_eq_zero_iff.mp h1.1
      have h23 := Nat.gcd_eq_zero_iff.mp h1.2
      have hw0 : ∀ i : Fin 4, w i = 0 := by
        intro i; fin_cases i
        · exact Int.natAbs_eq_zero.mp h01.1
        · exact Int.natAbs_eq_zero.mp h01.2
        · exact Int.natAbs_eq_zero.mp h23.1
        · exact Int.natAbs_eq_zero.mp h23.2
      apply hv
      funext i
      have hi := hw_eq i
      rw [hw0 i, Int.cast_zero] at hi
      exact (mul_eq_zero.mp hi.symm).resolve_left (Nat.cast_ne_zero.mpr hL_pos.ne')
    have hg_dvd : ∀ i : Fin 4, (g : ℤ) ∣ w i := by
      intro i
      apply Int.ofNat_dvd_left.mpr
      fin_cases i
      · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    refine ⟨(L : ℚ) / (g : ℚ), by positivity, fun i => ?_⟩
    have hsi : rkummerScaleInt45 v i = w i / (g : ℤ) := by
      dsimp only [rkummerScaleInt45]
      rw [if_neg hg_pos.ne']
    rw [hsi]
    have hg_ne : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hdiv_z : ((w i / (g : ℤ) : ℤ) : ℚ) = (w i : ℚ) / (g : ℚ) := by
      rcases hg_dvd i with ⟨t, ht⟩
      rw [ht, Int.mul_ediv_cancel_left _ (Int.ofNat_ne_zero.mpr hg_pos.ne')]
      push_cast
      field_simp [hg_ne]
    rw [hdiv_z, hw_eq i]
    ring
  set v : Fin 4 → ℚ := rkummerRat45 a b
  set k : Fin 4 → ℤ := rkummerScaleInt45 v
  rcases hbranch with hdeg_le1 | ⟨hdeg2, hpk0, hsimple⟩
  · have hdeg01 : a.natDegree = 0 ∨ a.natDegree = 1 := by omega
    rcases hdeg01 with hdeg0 | hdeg1
    · have hv_eq : v = ![0, 0, 0, 1] := by
        simp only [v, rkummerRat45, hdeg0, ↓reduceIte]
      have hv_ne : v ≠ 0 := by
        intro h0
        have := congrFun h0 3
        simp [hv_eq] at this
      obtain ⟨α, hα_pos, hα_eq⟩ := h_scale v hv_ne
      have hk0 : k 0 = 0 := by
        have h0 : (k 0 : ℚ) = α * v 0 := hα_eq 0
        rw [hv_eq] at h0; simp only [Matrix.cons_val_zero, mul_zero] at h0
        exact_mod_cast h0
      have hk1 : k 1 = 0 := by
        have h1 : (k 1 : ℚ) = α * v 1 := hα_eq 1
        rw [hv_eq] at h1; simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero] at h1
        exact_mod_cast h1
      have hk2 : k 2 = 0 := by
        have h2 : (k 2 : ℚ) = α * v 2 := hα_eq 2
        rw [hv_eq] at h2; change (k 2 : ℚ) = α * 0 at h2; rw [mul_zero] at h2
        exact_mod_cast h2
      have hk3_pos : (0 : ℤ) < k 3 := by
        have h3 : (k 3 : ℚ) = α * v 3 := hα_eq 3
        rw [hv_eq] at h3; change (k 3 : ℚ) = α * 1 at h3; rw [mul_one] at h3
        have : (0 : ℚ) < (k 3 : ℚ) := by linarith only [hα_pos, h3]
        exact_mod_cast this
      have hk3_abs : (k 3).natAbs = 1 := by
        have hp1 : rkummerGcd45 k = 1 := hprim
        simp only [rkummerGcd45, hk0, hk1, hk2, Int.natAbs_zero, Nat.gcd_zero_left] at hp1
        exact hp1
      have hk3 : k 3 = 1 := by omega
      have hd3 : rkummerDelta45 k 3 = 1 := by
        change rkummerDelta4_45 k = 1
        simp only [rkummerDelta4_45, hk0, hk1, hk2, hk3]
        norm_num
      have hp1 : (p : ℤ) ∣ 1 := hd3 ▸ hdelta 3
      exact hp.not_dvd_one (Int.ofNat_dvd.mp hp1)
    · set u : ℚ := -a.coeff 0
      set y₀ : ℚ := b.coeff 0
      have ha_eq : a = Polynomial.X - Polynomial.C u := by
        have h1 := hred.1.eq_X_add_C hdeg1
        simp only [u, map_neg, sub_neg_eq_add]
        exact h1
      have hb_eq : b = Polynomial.C y₀ := by
        apply Polynomial.eq_C_of_degree_le_zero
        have hda : a.degree = 1 := by
          rw [Polynomial.degree_eq_natDegree (hred.1.ne_zero), hdeg1]; rfl
        have hdb : b.degree < (1 : WithBot ℕ) := hda ▸ hred.2.2.1
        cases hd : b.degree with
        | bot => simp
        | coe n =>
          rw [hd] at hdb
          have hn : n < 1 := WithBot.coe_lt_coe.mp hdb
          have : n = 0 := by omega
          subst this
          exact le_refl _
      have hy0_sq : y₀ ^ 2 = (curvePoly45 ℚ).eval u := by
        have hdvd : Polynomial.X - Polynomial.C u ∣ curvePoly45 ℚ - b ^ 2 := ha_eq ▸ hred.2.2.2
        have hroot := Polynomial.dvd_iff_isRoot.mp hdvd
        simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, hb_eq,
          Polynomial.eval_C] at hroot
        linarith only [hroot]
      have hv_eq : v = ![0, 1, u, u ^ 2] := by
        simp only [v, rkummerRat45, hdeg1, Nat.one_ne_zero, ↓reduceIte, u]
      have hv_ne : v ≠ 0 := by
        intro h0
        have := congrFun h0 1
        simp [hv_eq] at this
      obtain ⟨α, hα_pos, hα_eq⟩ := h_scale v hv_ne
      have hk0 : k 0 = 0 := by
        have h0 : (k 0 : ℚ) = α * v 0 := hα_eq 0
        rw [hv_eq] at h0; simp only [Matrix.cons_val_zero, mul_zero] at h0
        exact_mod_cast h0
      have hk1_eq : (k 1 : ℚ) = α := by
        have h1 : (k 1 : ℚ) = α * v 1 := hα_eq 1
        rw [hv_eq] at h1; simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mul_one] at h1
        exact h1
      have hk1_pos : (0 : ℤ) < k 1 := by
        have : (0 : ℚ) < (k 1 : ℚ) := by linarith only [hα_pos, hk1_eq]
        exact_mod_cast this
      have hk2_q : (k 2 : ℚ) = (k 1 : ℚ) * u := by
        have h2 : (k 2 : ℚ) = α * v 2 := hα_eq 2
        rw [hv_eq] at h2; change (k 2 : ℚ) = α * u at h2
        rw [hk1_eq]; exact h2
      have hk3_q : (k 3 : ℚ) = (k 1 : ℚ) * u ^ 2 := by
        have h3 : (k 3 : ℚ) = α * v 3 := hα_eq 3
        rw [hv_eq] at h3; change (k 3 : ℚ) = α * u ^ 2 at h3
        rw [hk1_eq]; exact h3
      have hu_mul : u * (u.den : ℚ) = (u.num : ℚ) := Rat.mul_den_eq_num u
      have hclr2 : (u.den : ℤ) * k 2 = k 1 * u.num := by
        have hq2 : (u.den : ℚ) * (k 2 : ℚ) = (k 1 : ℚ) * (u.num : ℚ) := by
          rw [hk2_q]
          calc (u.den : ℚ) * ((k 1 : ℚ) * u) = (k 1 : ℚ) * (u * (u.den : ℚ)) := by ring
            _ = (k 1 : ℚ) * (u.num : ℚ) := by rw [hu_mul]
        exact_mod_cast hq2
      have hclr3 : (u.den : ℤ) ^ 2 * k 3 = k 1 * u.num ^ 2 := by
        have hq3 : (u.den : ℚ) ^ 2 * (k 3 : ℚ) = (k 1 : ℚ) * (u.num : ℚ) ^ 2 := by
          rw [hk3_q]
          calc (u.den : ℚ) ^ 2 * ((k 1 : ℚ) * u ^ 2) = (k 1 : ℚ) * (u * (u.den : ℚ)) ^ 2 := by ring
            _ = (k 1 : ℚ) * (u.num : ℚ) ^ 2 := by rw [hu_mul]
        exact_mod_cast hq3
      by_cases hp_uden : p ∣ u.den
      · have hp_not_unum : ¬ (p ∣ u.num.natAbs) := fun h =>
          hp.not_dvd_one (u.reduced.gcd_eq_one ▸ Nat.dvd_gcd h hp_uden)
        have hunum_ne : u.num.natAbs ≠ 0 := fun h => hp_not_unum (by simp [h])
        have hk1_ne : (k 1).natAbs ≠ 0 := by omega
        have hn3 : u.den ^ 2 * (k 3).natAbs = (k 1).natAbs * u.num.natAbs ^ 2 := by
          have := congrArg Int.natAbs hclr3
          simpa [Int.natAbs_mul, Int.natAbs_pow] using this
        have hk3_ne : (k 3).natAbs ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hn3
          rcases mul_eq_zero.mp hn3.symm with h1 | h2
          · exact hk1_ne h1
          · exact hunum_ne (eq_zero_of_pow_eq_zero h2)
        have hv_uden : 1 ≤ padicValNat p u.den :=
          one_le_padicValNat_of_dvd u.den_nz hp_uden
        have hv_unum : padicValNat p u.num.natAbs = 0 :=
          padicValNat.eq_zero_of_not_dvd hp_not_unum
        have hv3 := congrArg (padicValNat p) hn3
        rw [padicValNat.mul (pow_ne_zero 2 u.den_nz) hk3_ne,
          padicValNat.pow _ 2,
          padicValNat.mul hk1_ne (pow_ne_zero 2 hunum_ne),
          padicValNat.pow _ 2, hv_unum, mul_zero, add_zero] at hv3
        have hp_k1 : p ∣ (k 1).natAbs := by
          have hle : 1 ≤ padicValNat p (k 1).natAbs := by omega
          exact dvd_trans (dvd_pow_self p (by omega : padicValNat p (k 1).natAbs ≠ 0))
            pow_padicValNat_dvd
        have hp_k2 : p ∣ (k 2).natAbs := by
          by_cases hk2_0 : (k 2).natAbs = 0
          · rw [hk2_0]; exact dvd_zero p
          · have hn2 : u.den * (k 2).natAbs = (k 1).natAbs * u.num.natAbs := by
              have := congrArg Int.natAbs hclr2
              simpa [Int.natAbs_mul] using this
            have hv2 := congrArg (padicValNat p) hn2
            rw [padicValNat.mul u.den_nz hk2_0, padicValNat.mul hk1_ne hunum_ne,
              hv_unum, add_zero] at hv2
            have hle : 1 ≤ padicValNat p (k 2).natAbs := by omega
            exact dvd_trans (dvd_pow_self p (by omega : padicValNat p (k 2).natAbs ≠ 0))
              pow_padicValNat_dvd
        have hp_not_k3 : ¬ (p ∣ (k 3).natAbs) := by
          intro h3
          have hg : p ∣ rkummerGcd45 k := by
            dsimp only [rkummerGcd45]
            exact Nat.dvd_gcd (Nat.dvd_gcd (by simp [hk0]) hp_k1) (Nat.dvd_gcd hp_k2 h3)
          rw [show rkummerGcd45 k = 1 from hprim] at hg
          exact hp.not_dvd_one hg
        have hk1_z0 : (k 1 : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (k 1) p).mpr (Int.ofNat_dvd_left.mpr hp_k1)
        have hk2_z0 : (k 2 : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (k 2) p).mpr (Int.ofNat_dvd_left.mpr hp_k2)
        have hk3_zne : (k 3 : ZMod p) ≠ 0 := fun h0 =>
          hp_not_k3 (Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (k 3) p).mp h0))
        have hd3_z0 : (rkummerDelta4_45 k : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hdelta 3)
        simp only [rkummerDelta4_45, Int.cast_add, Int.cast_sub, Int.cast_mul,
          Int.cast_pow, Int.cast_ofNat, hk0, hk1_z0, hk2_z0,
          zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
          zero_pow (by norm_num : 4 ≠ 0), mul_zero, zero_mul, add_zero, zero_add,
          sub_zero] at hd3_z0
        exact hk3_zne (eq_zero_of_pow_eq_zero hd3_z0)
      · have hu_mem : u ∈ ZLoc45 p := hp_uden
        let uz : ZLoc45 p := ⟨u, hu_mem⟩
        have hpk1 : ¬ ((p : ℤ) ∣ k 1) := by
          intro h1
          have h1n : p ∣ (k 1).natAbs := Int.ofNat_dvd_left.mp h1
          have hn2 : u.den * (k 2).natAbs = (k 1).natAbs * u.num.natAbs := by
            have := congrArg Int.natAbs hclr2
            simpa [Int.natAbs_mul] using this
          have h2n : p ∣ (k 2).natAbs := by
            have : p ∣ u.den * (k 2).natAbs := hn2 ▸ dvd_mul_of_dvd_left h1n _
            exact (hp.dvd_mul.mp this).resolve_left hp_uden
          have hn3 : u.den ^ 2 * (k 3).natAbs = (k 1).natAbs * u.num.natAbs ^ 2 := by
            have := congrArg Int.natAbs hclr3
            simpa [Int.natAbs_mul, Int.natAbs_pow] using this
          have h3n : p ∣ (k 3).natAbs := by
            have : p ∣ u.den ^ 2 * (k 3).natAbs := hn3 ▸ dvd_mul_of_dvd_left h1n _
            exact (hp.dvd_mul.mp this).resolve_left (fun h => hp_uden (hp.dvd_of_dvd_pow h))
          have hg : p ∣ rkummerGcd45 k := by
            dsimp only [rkummerGcd45]
            exact Nat.dvd_gcd (Nat.dvd_gcd (by simp [hk0]) h1n) (Nat.dvd_gcd h2n h3n)
          rw [show rkummerGcd45 k = 1 from hprim] at hg
          exact hp.not_dvd_one hg
        have hk1_zne : (k 1 : ZMod p) ≠ 0 := fun h0 =>
          hpk1 ((ZMod.intCast_zmod_eq_zero_iff_dvd (k 1) p).mp h0)
        have huden_zne : (u.den : ZMod p) ≠ 0 := fun h0 =>
          hp_uden ((ZMod.natCast_eq_zero_iff u.den p).mp h0)
        have hclr2_z : (u.den : ZMod p) * (k 2 : ZMod p) = (k 1 : ZMod p) * (u.num : ZMod p) := by
          have := congrArg (Int.cast : ℤ → ZMod p) hclr2
          simpa using this
        have hk2_red : (k 2 : ZMod p) = (k 1 : ZMod p) * redZLoc45 p uz := by
          change (k 2 : ZMod p) = (k 1 : ZMod p) * ((u.num : ZMod p) * (u.den : ZMod p)⁻¹)
          have hmul := congrArg (· * (u.den : ZMod p)⁻¹) hclr2_z
          rw [mul_comm (u.den : ZMod p) (k 2 : ZMod p), mul_assoc, mul_inv_cancel₀ huden_zne,
            mul_one, mul_assoc] at hmul
          exact hmul
        have hlin' : -(r_p : ZMod p) * (k 1 : ZMod p) + (k 2 : ZMod p) = 0 := by
          have h1 : (r_p : ZMod p) ^ 2 * (k 0 : ZMod p) - (r_p : ZMod p) * (k 1 : ZMod p) +
              (k 2 : ZMod p) = 0 := hlin
          rw [hk0, Int.cast_zero, mul_zero] at h1
          linear_combination h1
        have hu_red : redZLoc45 p uz = (r_p : ZMod p) := by
          rw [hk2_red] at hlin'
          have hfac : (k 1 : ZMod p) * (redZLoc45 p uz - (r_p : ZMod p)) = 0 := by
            linear_combination hlin'
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hk1_zne)
        obtain ⟨e, he⟩ := h_eval_shift uz hu_red
        exact h_sq_absurd y₀ e (hy0_sq.trans he)
  · set s₁ : ℚ := -a.coeff 1
    set s₂ : ℚ := a.coeff 0
    set b₁ : ℚ := b.coeff 1
    set b₀ : ℚ := b.coeff 0
    set x₄ : ℚ := (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)
    have ha_eq : a = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ := by
      ext n
      match n with
      | 0 => simp [s₂]
      | 1 => simp [s₁]
      | 2 =>
        have hlc : a.coeff 2 = 1 := by rw [← hdeg2]; exact hred.1.leadingCoeff
        simp [hlc]
      | n + 3 =>
        have h0 : a.coeff (n + 3) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [h0]
    have hb_eq : b = Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀ := by
      have hda : a.degree = 2 := by
        rw [Polynomial.degree_eq_natDegree hred.1.ne_zero, hdeg2]; rfl
      have hdb : b.degree < (2 : WithBot ℕ) := hda ▸ hred.2.2.1
      ext n
      match n with
      | 0 => simp [b₀]
      | 1 => simp [b₁]
      | n + 2 =>
        have h0 : b.coeff (n + 2) = 0 :=
          (Polynomial.degree_lt_iff_coeff_zero b 2).mp hdb (n + 2) (by omega)
        simp [h0]
    have hv_eq : v = ![1, s₁, s₂, x₄] := by
      simp only [v, rkummerRat45, hdeg2, show (2 : ℕ) ≠ 0 by omega,
        show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, s₁, s₂, b₁, x₄]
    have hv_ne : v ≠ 0 := by
      intro h0
      have := congrFun h0 0
      simp [hv_eq] at this
    obtain ⟨α, hα_pos, hα_eq⟩ := h_scale v hv_ne
    have hk0_eq : (k 0 : ℚ) = α := by
      have h0 : (k 0 : ℚ) = α * v 0 := hα_eq 0
      rw [hv_eq] at h0; simp only [Matrix.cons_val_zero, mul_one] at h0; exact h0
    have hk0_ne : (k 0 : ℚ) ≠ 0 := by linarith only [hα_pos, hk0_eq]
    have hs1_eq : s₁ = (k 1 : ℚ) / (k 0 : ℚ) := by
      have h1 : (k 1 : ℚ) = α * v 1 := hα_eq 1
      rw [hv_eq] at h1; simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      rw [← hk0_eq] at h1; field_simp [hk0_ne]; linarith only [h1]
    have hs2_eq : s₂ = (k 2 : ℚ) / (k 0 : ℚ) := by
      have h2 : (k 2 : ℚ) = α * v 2 := hα_eq 2
      rw [hv_eq] at h2; change (k 2 : ℚ) = α * s₂ at h2
      rw [← hk0_eq] at h2; field_simp [hk0_ne]; linarith only [h2]
    have hx4_eq : x₄ = (k 3 : ℚ) / (k 0 : ℚ) := by
      have h3 : (k 3 : ℚ) = α * v 3 := hα_eq 3
      rw [hv_eq] at h3; change (k 3 : ℚ) = α * x₄ at h3
      rw [← hk0_eq] at h3; field_simp [hk0_ne]; linarith only [h3]
    obtain ⟨hs1_mem, hs1_red⟩ := hdiv_int_mem_red (k 1) (k 0) hpk0
    obtain ⟨hs2_mem, hs2_red⟩ := hdiv_int_mem_red (k 2) (k 0) hpk0
    obtain ⟨hx4_mem, _⟩ := hdiv_int_mem_red (k 3) (k 0) hpk0
    let s₁z : ZLoc45 p := ⟨s₁, hs1_eq ▸ hs1_mem⟩
    let s₂z : ZLoc45 p := ⟨s₂, hs2_eq ▸ hs2_mem⟩
    let x₄z : ZLoc45 p := ⟨x₄, hx4_eq ▸ hx4_mem⟩
    have hs1z_red : redZLoc45 p s₁z = (k 1 : ZMod p) * (k 0 : ZMod p)⁻¹ := by
      have : s₁z = ⟨(k 1 : ℚ) / (k 0 : ℚ), hs1_mem⟩ := Subtype.ext hs1_eq
      rw [this]; exact hs1_red
    have hs2z_red : redZLoc45 p s₂z = (k 2 : ZMod p) * (k 0 : ZMod p)⁻¹ := by
      have : s₂z = ⟨(k 2 : ℚ) / (k 0 : ℚ), hs2_mem⟩ := Subtype.ext hs2_eq
      rw [this]; exact hs2_red
    have hb1sq_eq : b₁ ^ 2 = 5 * (x₄ + s₁ * (s₁ ^ 2 - s₂ - 5)) := by
      dsimp only [x₄]; ring
    let b₁sqz : ZLoc45 p := (5 : ZLoc45 p) * (x₄z + s₁z * (s₁z ^ 2 - s₂z - (5 : ZLoc45 p)))
    have hb1sqz_val : b₁sqz.1 = b₁ ^ 2 := by
      rw [hb1sq_eq]; rfl
    let q₂ : ℚ := 5 * s₁
    let q₁ : ℚ := 5 * s₁ ^ 2 - 5 * s₂ - 25
    let q₀ : ℚ := s₁ * q₁ - s₂ * q₂ - b₁ ^ 2
    let q : Polynomial ℚ :=
      Polynomial.C 5 * Polynomial.X ^ 3 + Polynomial.C q₂ * Polynomial.X ^ 2 +
        Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀
    have hrem_zero : curvePoly45 ℚ - b ^ 2 - a * q = 0 := by
      apply Polynomial.eq_zero_of_dvd_of_degree_lt (p := a)
      · exact dvd_sub hred.2.2.2 (dvd_mul_right a q)
      · rw [Polynomial.degree_eq_natDegree hred.1.ne_zero, hdeg2]
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro n hn
        have hpoly : curvePoly45 ℚ - b ^ 2 - a * q =
            Polynomial.C (20 + q₀ * s₁ - q₁ * s₂ - 2 * b₁ * b₀) * Polynomial.X +
            Polynomial.C (25 - b₀ ^ 2 - q₀ * s₂) := by
          rw [ha_eq, hb_eq]
          simp only [curvePoly45, polyF45, q, q₀, q₁, q₂, Polynomial.C_sub, Polynomial.C_add,
            Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_ofNat]
          ring
        rw [hpoly]
        match n with
        | 0 => omega
        | 1 => omega
        | m + 2 =>
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
            Polynomial.coeff_C]
          norm_num
    have hfac_eq : curvePoly45 ℚ - b ^ 2 = a * q := sub_eq_zero.mp hrem_zero
    have hk0_zne : (k 0 : ZMod p) ≠ 0 := fun h0 =>
      hpk0 ((ZMod.intCast_zmod_eq_zero_iff_dvd (k 0) p).mp h0)
    let arp : ZLoc45 p := (r_p : ZLoc45 p) ^ 2 - s₁z * (r_p : ZLoc45 p) + s₂z
    have harp_val : arp.1 = a.eval (r_p : ℚ) := by
      rw [ha_eq]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      change (r_p : ℚ) ^ 2 - s₁ * (r_p : ℚ) + s₂ = _
      ring
    have harp_red : redZLoc45 p arp = 0 := by
      simp only [arp, map_add, map_sub, map_mul, map_pow, map_intCast, hs1z_red, hs2z_red]
      have hlin' : (r_p : ZMod p) ^ 2 * (k 0 : ZMod p) - (r_p : ZMod p) * (k 1 : ZMod p) +
          (k 2 : ZMod p) = 0 := hlin
      have hmul : ((r_p : ZMod p) ^ 2 - (k 1 : ZMod p) * (k 0 : ZMod p)⁻¹ * (r_p : ZMod p) +
          (k 2 : ZMod p) * (k 0 : ZMod p)⁻¹) * (k 0 : ZMod p) = 0 := by
        calc _ = (r_p : ZMod p) ^ 2 * (k 0 : ZMod p) -
              (r_p : ZMod p) * ((k 1 : ZMod p) * ((k 0 : ZMod p)⁻¹ * (k 0 : ZMod p))) +
              (k 2 : ZMod p) * ((k 0 : ZMod p)⁻¹ * (k 0 : ZMod p)) := by ring
          _ = (r_p : ZMod p) ^ 2 * (k 0 : ZMod p) - (r_p : ZMod p) * (k 1 : ZMod p) +
              (k 2 : ZMod p) := by rw [inv_mul_cancel₀ hk0_zne, mul_one, mul_one]
          _ = 0 := hlin'
      exact (mul_eq_zero.mp hmul).resolve_right hk0_zne
    have hw_mem : arp.1 / (p : ℚ) ∈ ZLoc45 p := hmem_div_p arp harp_red
    let wz : ZLoc45 p := ⟨arp.1 / (p : ℚ), hw_mem⟩
    let dz : ZLoc45 p := (2 : ZLoc45 p) * (r_p : ZLoc45 p) - s₁z
    have hdz_red : redZLoc45 p dz ≠ 0 := by
      intro h0
      simp only [dz, map_sub, map_mul, map_ofNat, map_intCast, hs1z_red] at h0
      have hmul : (2 * (r_p : ZMod p) - (k 1 : ZMod p) * (k 0 : ZMod p)⁻¹) * (k 0 : ZMod p) = 0 :=
          by
        rw [h0, zero_mul]
      rw [sub_mul, mul_assoc (k 1 : ZMod p), inv_mul_cancel₀ hk0_zne, mul_one] at hmul
      apply hsimple
      exact hmul
    obtain ⟨hd_ne0, hd_inv_mem⟩ := hinv_mem dz hdz_red
    let dinvz : ZLoc45 p := ⟨dz.1⁻¹, hd_inv_mem⟩
    let r₁z : ZLoc45 p := (r_p : ZLoc45 p) - (p : ZLoc45 p) * (wz * dinvz)
    have hr1_red : redZLoc45 p r₁z = (r_p : ZMod p) := by
      simp only [r₁z, map_sub, map_mul, map_intCast, map_natCast, ZMod.natCast_self,
        zero_mul, sub_zero]
    have ha_r1 : a.eval r₁z.1 = (p : ℚ) ^ 2 * (wz * dinvz).1 ^ 2 := by
      have hr1_val : r₁z.1 = (r_p : ℚ) - a.eval (r_p : ℚ) / dz.1 := by
        change (r_p : ℚ) - (p : ℚ) * (arp.1 / (p : ℚ) * dz.1⁻¹) = _
        rw [harp_val]
        field_simp [hp_ne0, hd_ne0]
      have hdz_val : dz.1 = 2 * (r_p : ℚ) - s₁ := rfl
      have hwd_val : (wz * dinvz).1 = a.eval (r_p : ℚ) / ((p : ℚ) * dz.1) := by
        change arp.1 / (p : ℚ) * dz.1⁻¹ = _
        rw [harp_val]
        ring
      rw [ha_eq] at hr1_val hwd_val ⊢
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hr1_val hwd_val ⊢
      rw [hr1_val, hwd_val]
      field_simp [hp_ne0, hd_ne0]
      rw [hdz_val]
      ring
    let q₂z : ZLoc45 p := (5 : ZLoc45 p) * s₁z
    let q₁z : ZLoc45 p := (5 : ZLoc45 p) * s₁z ^ 2 - (5 : ZLoc45 p) * s₂z - (25 : ZLoc45 p)
    let q₀z : ZLoc45 p := s₁z * q₁z - s₂z * q₂z - b₁sqz
    let qr1z : ZLoc45 p :=
      (5 : ZLoc45 p) * r₁z ^ 3 + q₂z * r₁z ^ 2 + q₁z * r₁z + q₀z
    have hqr1_val : qr1z.1 = q.eval r₁z.1 := by
      simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]
      change (5 : ℚ) * r₁z.1 ^ 3 + (5 * s₁) * r₁z.1 ^ 2 + (5 * s₁ ^ 2 - 5 * s₂ - 25) * r₁z.1 +
        (s₁ * (5 * s₁ ^ 2 - 5 * s₂ - 25) - s₂ * (5 * s₁) - b₁sqz.1) = _
      rw [hb1sqz_val]
    obtain ⟨e₀, he₀⟩ := h_eval_shift r₁z hr1_red
    let e_fin : ZLoc45 p := e₀ - (wz * dinvz) ^ 2 * qr1z
    have hb_sq : (b.eval r₁z.1) ^ 2 = (p : ℚ) * (c_p : ℚ) + (p : ℚ) ^ 2 * e_fin.1 := by
      have hev := congrArg (Polynomial.eval r₁z.1) hfac_eq
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul] at hev
      have hefin_val : e_fin.1 = e₀.1 - (wz * dinvz).1 ^ 2 * q.eval r₁z.1 := by
        change e₀.1 - (wz * dinvz).1 ^ 2 * qr1z.1 = _
        rw [hqr1_val]
      rw [hefin_val]
      linear_combination -hev + he₀ - q.eval r₁z.1 * ha_r1
    exact h_sq_absurd (b.eval r₁z.1) e_fin hb_sq

end SingmastersConjecture

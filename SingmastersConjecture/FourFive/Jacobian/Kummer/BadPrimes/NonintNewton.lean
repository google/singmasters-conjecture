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
theorem j45_kummer_bad_prime_nonint_newton (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hp5 : p ≠ 5) (r_p c_p : ℤ) (hc_p : ¬ ((p : ℤ) ∣ c_p))
    (hcurve_shift : ∃ P : Polynomial ℤ,
      (curvePoly45 ℤ).comp (Polynomial.C r_p + Polynomial.C (p : ℤ) * Polynomial.X) =
        Polynomial.C (c_p * (p : ℤ)) + Polynomial.C ((p : ℤ) ^ 2) * P)
    (a b : Polynomial ℚ) (hred : IsReducedMumford45 a b) (hdeg2 : a.natDegree = 2)
    (hprim : IsPrimTuple45 (rkummerScaleInt45 (rkummerRat45 a b)))
    (hkq : rkummerQuartic45 (rkummerScaleInt45 (rkummerRat45 a b)) = 0)
    (hk0 : (p : ℤ) ∣ rkummerScaleInt45 (rkummerRat45 a b) 0)
    (hdelta : ∀ i : Fin 4, (p : ℤ) ∣ rkummerDelta45 (rkummerScaleInt45 (rkummerRat45 a b)) i)
    (hlin : (r_p : ZMod p) ^ 2 * (rkummerScaleInt45 (rkummerRat45 a b) 0 : ZMod p) -
      (r_p : ZMod p) * (rkummerScaleInt45 (rkummerRat45 a b) 1 : ZMod p) +
      (rkummerScaleInt45 (rkummerRat45 a b) 2 : ZMod p) = 0) : False :=
by
  have _ := hp2
  have h_div_sq : ∀ (a b c : ℚ), a ≠ 0 → b ≠ 0 →
      (a ^ 2) * (c / (a * b)) ^ 2 = c ^ 2 / b ^ 2 := by
    intro a b c ha hb; field_simp
  have h_mul_div_mul : ∀ (a b c : ℚ), a ≠ 0 → c ≠ 0 →
      a * (b / (a * c)) = b / c := by
    intro a b c ha hc; field_simp
  have h_quad_newton : ∀ (α β γ x : ℚ), 2 * α * x - β ≠ 0 →
      α * (x - (α * x ^ 2 - β * x + γ) / (2 * α * x - β)) ^ 2 -
        β * (x - (α * x ^ 2 - β * x + γ) / (2 * α * x - β)) + γ =
      α * ((α * x ^ 2 - β * x + γ) / (2 * α * x - β)) ^ 2 := by
    intro α β γ x hne
    have hd : (2 * α * x - β) * ((α * x ^ 2 - β * x + γ) / (2 * α * x - β)) =
        α * x ^ 2 - β * x + γ := mul_div_cancel₀ _ hne
    linear_combination -hd
  have hp : p.Prime := Fact.out
  set k : Fin 4 → ℤ := rkummerScaleInt45 (rkummerRat45 a b)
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
  have hmem_div_p : ∀ (z : ZLoc45 p), redZLoc45 p z = 0 → z.1 / (p : ℚ) ∈ ZLoc45 p := by
    intro z hz
    have hd0 : (z.1.den : ZMod p) ≠ 0 := fun h0 =>
      z.2 ((ZMod.natCast_eq_zero_iff z.1.den p).mp h0)
    have hnum0 : (z.1.num : ZMod p) = 0 := by
      have h1 : (z.1.num : ZMod p) * (z.1.den : ZMod p)⁻¹ = 0 := hz
      exact (mul_eq_zero.mp h1).resolve_right (inv_ne_zero hd0)
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd z.1.num p).mp hnum0 with ⟨w, hw⟩
    have heq : z.1 / (p : ℚ) = (w : ℚ) / ((z.1.den : ℤ) : ℚ) := by
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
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
  have hinv_mem : ∀ (z : ZLoc45 p), redZLoc45 p z ≠ 0 → z.1 ≠ 0 ∧ z.1⁻¹ ∈ ZLoc45 p := by
    intro z hred
    have hz0 : z.1 ≠ 0 := by
      intro h0
      apply hred
      have : z = 0 := Subtype.ext h0
      rw [this, map_zero]
    have hnum_ne : (z.1.num : ZMod p) ≠ 0 := by
      intro h0
      apply hred
      change (z.1.num : ZMod p) * (z.1.den : ZMod p)⁻¹ = 0
      rw [h0, zero_mul]
    have hpn_z : ¬ ((p : ℤ) ∣ z.1.num) := fun h =>
      hnum_ne ((ZMod.intCast_zmod_eq_zero_iff_dvd z.1.num p).mpr h)
    have hpn : ¬ (p ∣ z.1.num.natAbs) := fun h => hpn_z (Int.ofNat_dvd_left.mpr h)
    have hinv_eq : z.1⁻¹ = ((z.1.den : ℤ) : ℚ) / (z.1.num : ℚ) := by
      have hnum : (z.1.num : ℚ) / (z.1.den : ℚ) = z.1 := Rat.num_div_den z.1
      conv_lhs => rw [← hnum]
      rw [inv_div]
      push_cast
      rfl
    exact ⟨hz0, hinv_eq ▸ hdiv_int_mem (z.1.den : ℤ) z.1.num hpn⟩
  have heval_shift : ∀ (r : ZLoc45 p), redZLoc45 p r = (r_p : ZMod p) →
      ∃ e₂ : ZLoc45 p, (curvePoly45 ℚ).eval r.1 = (p : ℚ) * (c_p : ℚ) + (p : ℚ) ^ 2 * e₂.1 := by
    intro r hr_red
    rcases hcurve_shift with ⟨P, hP⟩
    have hdiff_red : redZLoc45 p (r - (r_p : ZLoc45 p)) = 0 := by
      rw [map_sub, map_intCast, hr_red, sub_self]
    have hα_mem : (r.1 - (r_p : ℚ)) / (p : ℚ) ∈ ZLoc45 p :=
      hmem_div_p (r - (r_p : ZLoc45 p)) hdiff_red
    let α : ZLoc45 p := ⟨(r.1 - (r_p : ℚ)) / (p : ℚ), hα_mem⟩
    have hr_eq : r.1 = (r_p : ℚ) + (p : ℚ) * α.1 := by
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      change r.1 = (r_p : ℚ) + (p : ℚ) * ((r.1 - (r_p : ℚ)) / (p : ℚ))
      field_simp
      ring
    let e₂ : ZLoc45 p := Polynomial.eval₂ (Int.castRingHom (ZLoc45 p)) α P
    refine ⟨e₂, ?_⟩
    have he₂_val : e₂.1 = Polynomial.eval₂ (Int.castRingHom ℚ) α.1 P := by
      change (ZLoc45 p).subtype (Polynomial.eval₂ (Int.castRingHom (ZLoc45 p)) α P) = _
      rw [Polynomial.hom_eval₂]
      congr 1
    have hev := congrArg (Polynomial.eval₂ (Int.castRingHom ℚ) α.1) hP
    rw [Polynomial.eval₂_comp, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_C] at hev
    simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← he₂_val] at hev
    rw [← hr_eq] at hev
    have hlhs : Polynomial.eval₂ (Int.castRingHom ℚ) r.1 (curvePoly45 ℤ) =
        (curvePoly45 ℚ).eval r.1 := by
      simp only [curvePoly45, polyF45, Polynomial.eval₂_mul, Polynomial.eval₂_add,
        Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat,
        Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_ofNat]
    rw [hlhs] at hev
    linarith
  have hsq_ne : ∀ (x : ℚ) (e : ZLoc45 p),
      x ^ 2 = (p : ℚ) * (c_p : ℚ) + (p : ℚ) ^ 2 * e.1 → False := by
    intro x e hx2_eq
    have hx2_mem : x ^ 2 ∈ ZLoc45 p := by
      let rhsZ : ZLoc45 p := (p : ZLoc45 p) * (c_p : ZLoc45 p) + (p : ZLoc45 p) ^ 2 * e
      have hrhs_val : rhsZ.1 = x ^ 2 := by
        rw [hx2_eq]
        change (p : ℚ) * (c_p : ℚ) + (p : ℚ) ^ 2 * e.1 = _
        rfl
      exact hrhs_val ▸ rhsZ.2
    have hx_mem : x ∈ ZLoc45 p := hmem_sq x hx2_mem
    have hq_clr : (x.num : ℚ) ^ 2 * (e.1.den : ℚ) =
        (p : ℚ) * (x.den : ℚ) ^ 2 * ((c_p : ℚ) * (e.1.den : ℚ) + (p : ℚ) * (e.1.num : ℚ)) := by
      have h1 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
      have h2 : (e.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr e.1.den_nz
      have h3 := hx2_eq
      rw [← Rat.num_div_den x, ← Rat.num_div_den e.1] at h3
      field_simp at h3
      linarith
    have hz_clr : x.num ^ 2 * (e.1.den : ℤ) =
        (p : ℤ) * (x.den : ℤ) ^ 2 * (c_p * (e.1.den : ℤ) + (p : ℤ) * e.1.num) := by
      exact_mod_cast hq_clr
    have hp_xnum : (p : ℤ) ∣ x.num := by
      have hnat : p ∣ x.num.natAbs ^ 2 * e.1.den := by
        have h1 : (p : ℤ) ∣ x.num ^ 2 * (e.1.den : ℤ) :=
          ⟨(x.den : ℤ) ^ 2 * (c_p * (e.1.den : ℤ) + (p : ℤ) * e.1.num), by linarith [hz_clr]⟩
        have h2 := Int.ofNat_dvd_left.mp h1
        simpa [Int.natAbs_mul, Int.natAbs_pow] using h2
      rcases hp.dvd_mul.mp hnat with h1 | h2
      · exact Int.ofNat_dvd_left.mpr (hp.dvd_of_dvd_pow h1)
      · exact absurd h2 e.2
    rcases hp_xnum with ⟨w, hw⟩
    rw [hw] at hz_clr
    have hp_z_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
    have hcancel : (p : ℤ) * w ^ 2 * (e.1.den : ℤ) =
        (x.den : ℤ) ^ 2 * (c_p * (e.1.den : ℤ) + (p : ℤ) * e.1.num) := by
      apply mul_left_cancel₀ hp_z_ne
      linarith
    have hp_cp : (p : ℤ) ∣ c_p * (x.den : ℤ) ^ 2 * (e.1.den : ℤ) := by
      refine ⟨w ^ 2 * (e.1.den : ℤ) - (x.den : ℤ) ^ 2 * e.1.num, ?_⟩
      linarith
    have hnat_cp : p ∣ c_p.natAbs * x.den ^ 2 * e.1.den := by
      have h2 := Int.ofNat_dvd_left.mp hp_cp
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h2
    rcases hp.dvd_mul.mp hnat_cp with h1 | h2
    · rcases hp.dvd_mul.mp h1 with h1a | h1b
      · exact hc_p (Int.ofNat_dvd_left.mpr h1a)
      · exact hx_mem (hp.dvd_of_dvd_pow h1b)
    · exact e.2 h2
  set s₁ : ℚ := -a.coeff 1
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
      have hlt : a.natDegree < n + 3 := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, Polynomial.coeff_X_pow]
  have hb_eq : b = Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀ := by
    have ha_deg : a.degree = 2 := by
      rw [Polynomial.degree_eq_natDegree hred.1.ne_zero, hdeg2]; rfl
    have hb_lt : b.degree < 2 := ha_deg ▸ hred.2.2.1
    ext n
    match n with
    | 0 => simp [b₀]
    | 1 => simp [b₁]
    | n + 2 =>
      have hlt : b.degree < (n + 2 : ℕ) :=
        lt_of_lt_of_le hb_lt (by exact_mod_cast (by omega : 2 ≤ n + 2))
      simp [Polynomial.coeff_eq_zero_of_degree_lt hlt]
  have hv_eq : rkummerRat45 a b = ![1, s₁, s₂, x₄] := by
    simp [rkummerRat45, hdeg2, s₁, s₂, b₁, x₄]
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
    have hw0 : w 0 = (L : ℤ) := by simp [w, hv0_eq]
    have hg_ne : g ≠ 0 := by
      intro hg0
      have h1 : Nat.gcd (w 0).natAbs (w 1).natAbs = 0 := (Nat.gcd_eq_zero_iff.mp hg0).1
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
    have hdiv_eq : w i / (g : ℤ) = q := by rw [hq, Int.mul_ediv_cancel_left _ hg_zne]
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
  have hk0_eq : (k 0 : ℚ) = α := by
    have h0 := hα 0
    have hv0 : rkummerRat45 a b 0 = 1 := by rw [hv_eq]; rfl
    rw [hv0, mul_one] at h0
    exact h0
  have hk0_pos : 0 < k 0 := by exact_mod_cast (hk0_eq.symm ▸ hα_pos : (0 : ℚ) < (k 0 : ℚ))
  have hk0_qne : (k 0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hk0_pos)
  have hs1_eq : s₁ = (k 1 : ℚ) / (k 0 : ℚ) := by
    have h1 := hα 1
    have hv1 : rkummerRat45 a b 1 = s₁ := by rw [hv_eq]; rfl
    rw [hv1] at h1
    change (k 1 : ℚ) = α * s₁ at h1
    rw [hk0_eq, h1, mul_div_cancel_left₀ _ (ne_of_gt hα_pos)]
  have hs2_eq : s₂ = (k 2 : ℚ) / (k 0 : ℚ) := by
    have h2 := hα 2
    have hv2 : rkummerRat45 a b 2 = s₂ := by rw [hv_eq]; rfl
    rw [hv2] at h2
    change (k 2 : ℚ) = α * s₂ at h2
    rw [hk0_eq, h2, mul_div_cancel_left₀ _ (ne_of_gt hα_pos)]
  have hx4_eq : x₄ = (k 3 : ℚ) / (k 0 : ℚ) := by
    have h3 := hα 3
    have hv3 : rkummerRat45 a b 3 = x₄ := by rw [hv_eq]; rfl
    rw [hv3] at h3
    change (k 3 : ℚ) = α * x₄ at h3
    rw [hk0_eq, h3, mul_div_cancel_left₀ _ (ne_of_gt hα_pos)]
  have hk0_zmod : (k 0 : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (k 0) p).mpr hk0
  by_cases hk1 : (p : ℤ) ∣ k 1
  · have hk1_zmod : (k 1 : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (k 1) p).mpr hk1
    have hkq_z : (rkummerQuartic45 k : ZMod p) = 0 := by rw [hkq]; simp
    have hk2_pow : (k 2 : ZMod p) ^ 4 = 0 := by
      simp only [rkummerQuartic45, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
        Int.cast_ofNat, hk0_zmod, hk1_zmod, zero_pow (by norm_num : 4 ≠ 0),
        zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
        mul_zero, zero_mul, add_zero, zero_add, sub_zero] at hkq_z
      exact hkq_z
    have hk2_zmod : (k 2 : ZMod p) = 0 := eq_zero_of_pow_eq_zero hk2_pow
    have hk2 : (p : ℤ) ∣ k 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (k 2) p).mp hk2_zmod
    have hd3_z : (rkummerDelta4_45 k : ZMod p) = 0 := by
      have hd3 : (p : ℤ) ∣ rkummerDelta4_45 k := by simpa [rkummerDelta45] using hdelta 3
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd3
    have hk3_pow : (k 3 : ZMod p) ^ 4 = 0 := by
      simp only [rkummerDelta4_45, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
        Int.cast_ofNat, hk0_zmod, hk1_zmod, hk2_zmod, zero_pow (by norm_num : 4 ≠ 0),
        zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
        mul_zero, zero_mul, add_zero, zero_add, sub_zero] at hd3_z
      exact hd3_z
    have hk3 : (p : ℤ) ∣ k 3 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (k 3) p).mp (eq_zero_of_pow_eq_zero hk3_pow)
    have hgcd_dvd : p ∣ rkummerGcd45 k := by
      dsimp only [rkummerGcd45]
      exact Nat.dvd_gcd (Nat.dvd_gcd (Int.ofNat_dvd_left.mp hk0) (Int.ofNat_dvd_left.mp hk1))
        (Nat.dvd_gcd (Int.ofNat_dvd_left.mp hk2) (Int.ofNat_dvd_left.mp hk3))
    rw [show rkummerGcd45 k = 1 from hprim] at hgcd_dvd
    exact hp.not_dvd_one hgcd_dvd
  · have hk1_zmod : (k 1 : ZMod p) ≠ 0 := fun h0 =>
      hk1 ((ZMod.intCast_zmod_eq_zero_iff_dvd (k 1) p).mp h0)
    have hk0_nat_ne : (k 0).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (ne_of_gt hk0_pos)
    have hp_dvd_k0nat : p ∣ (k 0).natAbs := Int.ofNat_dvd_left.mp hk0
    set m : ℕ := padicValNat p (k 0).natAbs
    have hm_pos : 1 ≤ m := by
      rcases hp_dvd_k0nat with ⟨u, hu⟩
      have hu0 : u ≠ 0 := fun h0 => hk0_nat_ne (by simp [hu, h0])
      have : m = 1 + padicValNat p u := by
        simp only [m, hu, padicValNat.mul hp.ne_zero hu0, padicValNat_self]
      omega
    rcases pow_padicValNat_dvd (p := p) (n := (k 0).natAbs) with ⟨u₀, hu₀⟩
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hu₀
      exact hk0_nat_ne hu₀
    have hp_ndvd_u0 : ¬ (p ∣ u₀) := by
      rintro ⟨u₁, hu₁⟩
      have hu₁_ne : u₁ ≠ 0 := fun h0 => hu₀_ne (by simp [hu₁, h0])
      have hfac : (k 0).natAbs = p ^ (m + 1) * u₁ := by
        rw [hu₀, hu₁, pow_succ]; ring
      have hval : m = m + 1 + padicValNat p u₁ := by
        calc m = padicValNat p (p ^ (m + 1) * u₁) := by rw [← hfac]
          _ = padicValNat p (p ^ (m + 1)) + padicValNat p u₁ :=
              padicValNat.mul (pow_ne_zero _ hp.ne_zero) hu₁_ne
          _ = m + 1 + padicValNat p u₁ := by
            rw [padicValNat.pow p (m + 1), padicValNat_self, mul_one]
      omega
    have hk0_fac : k 0 = (p : ℤ) ^ m * (u₀ : ℤ) := by
      have h1 : ((k 0).natAbs : ℤ) = k 0 := Int.natAbs_of_nonneg (le_of_lt hk0_pos)
      rw [← h1, hu₀]
      push_cast
      rfl
    set N : ℤ := k 0 ^ 2 * k 3 + k 1 * (k 1 ^ 2 - k 0 * k 2 - 5 * k 0 ^ 2)
    have hb1_clr : (k 0 : ℚ) ^ 3 * b₁ ^ 2 = ((5 * N : ℤ) : ℚ) := by
      have hb1sq : b₁ ^ 2 = 5 * (x₄ + s₁ * (s₁ ^ 2 - s₂ - 5)) := by dsimp only [x₄]; ring
      rw [hb1sq, hx4_eq, hs1_eq, hs2_eq]
      push_cast [N]
      field_simp [hk0_qne]
    have hp_ndvd_5N : ¬ ((p : ℤ) ∣ 5 * N) := by
      intro hdvd
      have h5N_z : ((5 * N : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
      have hN_z : (N : ZMod p) = (k 1 : ZMod p) ^ 3 := by
        simp only [N, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
          hk0_zmod, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, zero_add, sub_zero]
        ring
      rw [Int.cast_mul, Int.cast_ofNat, hN_z] at h5N_z
      rcases mul_eq_zero.mp h5N_z with h5z | hk1z
      · have hp5_dvd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h5z)
        exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hp5_dvd)
      · exact hk1_zmod (eq_zero_of_pow_eq_zero hk1z)
    have h5N_ne : (5 * N).natAbs ≠ 0 := by
      intro h0
      apply hp_ndvd_5N
      rw [Int.natAbs_eq_zero.mp h0]
      exact dvd_zero _
    have hp_ndvd_5N_nat : ¬ (p ∣ (5 * N).natAbs) := fun h => hp_ndvd_5N (Int.ofNat_dvd_left.mpr h)
    have hzb1 : k 0 ^ 3 * b₁.num ^ 2 = (5 * N) * (b₁.den : ℤ) ^ 2 := by
      have hq : ((k 0 : ℚ) ^ 3 * (b₁.num : ℚ) ^ 2) = ((5 * N : ℤ) : ℚ) * (b₁.den : ℚ) ^ 2 := by
        have hdn : (b₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b₁.den_nz
        have h1 := hb1_clr
        rw [← Rat.num_div_den b₁] at h1
        field_simp at h1
        linarith
      exact_mod_cast hq
    have hnb1 : (k 0).natAbs ^ 3 * b₁.num.natAbs ^ 2 = (5 * N).natAbs * b₁.den ^ 2 := by
      have := congrArg Int.natAbs hzb1
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hb1_num_ne : b₁.num.natAbs ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num), mul_zero] at hnb1
      have : (5 * N).natAbs * b₁.den ^ 2 ≠ 0 := mul_ne_zero h5N_ne (pow_ne_zero 2 b₁.den_nz)
      exact this hnb1.symm
    have hval_eq : 3 * m + 2 * padicValNat p b₁.num.natAbs = 2 * padicValNat p b₁.den := by
      have h1 := congrArg (padicValNat p) hnb1
      rw [padicValNat.mul (pow_ne_zero 3 hk0_nat_ne) (pow_ne_zero 2 hb1_num_ne),
        padicValNat.mul h5N_ne (pow_ne_zero 2 b₁.den_nz),
        padicValNat.pow _ 3, padicValNat.pow _ 2,
        padicValNat.pow _ 2,
        padicValNat.eq_zero_of_not_dvd hp_ndvd_5N_nat, zero_add] at h1
      exact h1
    have hden_pos : 1 ≤ padicValNat p b₁.den := by omega
    have hp_dvd_b1den : p ∣ b₁.den :=
      dvd_trans (dvd_pow_self p (by omega)) pow_padicValNat_dvd
    have hp_ndvd_b1num : ¬ (p ∣ b₁.num.natAbs) := fun h1 =>
      hp.not_dvd_one (b₁.reduced.gcd_eq_one ▸ Nat.dvd_gcd h1 hp_dvd_b1den)
    have hnum_val0 : padicValNat p b₁.num.natAbs = 0 :=
      padicValNat.eq_zero_of_not_dvd hp_ndvd_b1num
    rw [hnum_val0, mul_zero, add_zero] at hval_eq
    set t : ℕ := m / 2
    have hm_eq : m = 2 * t := by omega
    have ht_pos : 1 ≤ t := by omega
    have hden_val : padicValNat p b₁.den = 3 * t := by omega
    rcases pow_padicValNat_dvd (p := p) (n := b₁.den) with ⟨v₀, hv₀⟩
    rw [hden_val] at hv₀
    have hv₀_ne : v₀ ≠ 0 := fun h0 => b₁.den_nz (by simp [hv₀, h0])
    have hp_ndvd_v0 : ¬ (p ∣ v₀) := by
      rintro ⟨v₁, hv₁⟩
      have hv₁_ne : v₁ ≠ 0 := fun h0 => hv₀_ne (by simp [hv₁, h0])
      have hfac : b₁.den = p ^ (3 * t + 1) * v₁ := by rw [hv₀, hv₁, pow_succ]; ring
      have hval : 3 * t = 3 * t + 1 + padicValNat p v₁ := by
        calc 3 * t = padicValNat p b₁.den := hden_val.symm
          _ = padicValNat p (p ^ (3 * t + 1) * v₁) := by rw [hfac]
          _ = padicValNat p (p ^ (3 * t + 1)) + padicValNat p v₁ :=
              padicValNat.mul (pow_ne_zero _ hp.ne_zero) hv₁_ne
          _ = 3 * t + 1 + padicValNat p v₁ := by
              rw [padicValNat.pow p (3 * t + 1), padicValNat_self, mul_one]
      omega
    have hp6t_b1sq_mem : (p : ℚ) ^ (6 * t) * b₁ ^ 2 ∈ ZLoc45 p := by
      have heq : (p : ℚ) ^ (6 * t) * b₁ ^ 2 = ((b₁.num ^ 2 : ℤ) : ℚ) / (((v₀ ^ 2 : ℕ) : ℤ) : ℚ) :=
          by
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hv0 : (v₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hv₀_ne
        have hb1_eq : b₁ = (b₁.num : ℚ) / ((p : ℚ) ^ (3 * t) * (v₀ : ℚ)) := by
          calc b₁ = (b₁.num : ℚ) / (b₁.den : ℚ) := (Rat.num_div_den b₁).symm
            _ = (b₁.num : ℚ) / ((p : ℚ) ^ (3 * t) * (v₀ : ℚ)) := by rw [hv₀]; push_cast; rfl
        have hpow : (p : ℚ) ^ (6 * t) = ((p : ℚ) ^ (3 * t)) ^ 2 := by
          rw [show 6 * t = 3 * t * 2 by omega, pow_mul]
        calc (p : ℚ) ^ (6 * t) * b₁ ^ 2
            = ((p : ℚ) ^ (3 * t)) ^ 2 * ((b₁.num : ℚ) / ((p : ℚ) ^ (3 * t) * (v₀ : ℚ))) ^ 2 := by
                rw [hpow]
                exact congrArg (((p : ℚ) ^ (3 * t)) ^ 2 * · ^ 2) hb1_eq
          _ = (b₁.num : ℚ) ^ 2 / (v₀ : ℚ) ^ 2 :=
                h_div_sq ((p : ℚ) ^ (3 * t)) (v₀ : ℚ) (b₁.num : ℚ) (pow_ne_zero _ hp0) hv0
          _ = ((b₁.num ^ 2 : ℤ) : ℚ) / (((v₀ ^ 2 : ℕ) : ℤ) : ℚ) := by push_cast; rfl
      rw [heq]
      apply hdiv_int_mem (b₁.num ^ 2) ((v₀ ^ 2 : ℕ) : ℤ)
      simpa [Int.natAbs_pow] using fun h => hp_ndvd_v0 (hp.dvd_of_dvd_pow h)
    let p6tb1sq : ZLoc45 p := ⟨(p : ℚ) ^ (6 * t) * b₁ ^ 2, hp6t_b1sq_mem⟩
    have hc1_mem : (k 1 : ℚ) / (u₀ : ℚ) ∈ ZLoc45 p :=
      hdiv_int_mem (k 1) (u₀ : ℤ) (by simpa using hp_ndvd_u0)
    have hc2_mem : (k 2 : ℚ) / (u₀ : ℚ) ∈ ZLoc45 p :=
      hdiv_int_mem (k 2) (u₀ : ℤ) (by simpa using hp_ndvd_u0)
    let c₁ : ZLoc45 p := ⟨(k 1 : ℚ) / (u₀ : ℚ), hc1_mem⟩
    let c₂ : ZLoc45 p := ⟨(k 2 : ℚ) / (u₀ : ℚ), hc2_mem⟩
    have hp2t_s1 : (p : ℚ) ^ (2 * t) * s₁ = c₁.1 := by
      change (p : ℚ) ^ (2 * t) * s₁ = (k 1 : ℚ) / (u₀ : ℚ)
      rw [hs1_eq, hk0_fac, hm_eq, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_natCast]
      exact h_mul_div_mul ((p : ℚ) ^ (2 * t)) (k 1 : ℚ) (u₀ : ℚ)
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)) (Nat.cast_ne_zero.mpr hu₀_ne)
    have hp2t_s2 : (p : ℚ) ^ (2 * t) * s₂ = c₂.1 := by
      change (p : ℚ) ^ (2 * t) * s₂ = (k 2 : ℚ) / (u₀ : ℚ)
      rw [hs2_eq, hk0_fac, hm_eq, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_natCast]
      exact h_mul_div_mul ((p : ℚ) ^ (2 * t)) (k 2 : ℚ) (u₀ : ℚ)
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)) (Nat.cast_ne_zero.mpr hu₀_ne)
    have hu0_zmod : (u₀ : ZMod p) ≠ 0 := fun h0 =>
      hp_ndvd_u0 ((ZMod.natCast_eq_zero_iff u₀ p).mp h0)
    have hc1_mul : c₁ * (u₀ : ZLoc45 p) = (k 1 : ZLoc45 p) := by
      apply Subtype.ext
      change (k 1 : ℚ) / (u₀ : ℚ) * (u₀ : ℚ) = (k 1 : ℚ)
      exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hu₀_ne)
    have hc2_mul : c₂ * (u₀ : ZLoc45 p) = (k 2 : ZLoc45 p) := by
      apply Subtype.ext
      change (k 2 : ℚ) / (u₀ : ℚ) * (u₀ : ℚ) = (k 2 : ℚ)
      exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hu₀_ne)
    have hc1_red_mul : redZLoc45 p c₁ * (u₀ : ZMod p) = (k 1 : ZMod p) := by
      have := congrArg (redZLoc45 p) hc1_mul
      simpa using this
    have hc2_red_mul : redZLoc45 p c₂ * (u₀ : ZMod p) = (k 2 : ZMod p) := by
      have := congrArg (redZLoc45 p) hc2_mul
      simpa using this
    have hc1_red_ne : redZLoc45 p c₁ ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hc1_red_mul
      exact hk1_zmod hc1_red_mul.symm
    have hc2_sub_red : redZLoc45 p (c₂ - (r_p : ZLoc45 p) * c₁) = 0 := by
      apply mul_right_cancel₀ hu0_zmod
      rw [zero_mul, map_sub, map_mul, map_intCast, sub_mul, mul_assoc, hc2_red_mul, hc1_red_mul]
      have hlin' : -((r_p : ZMod p) * (k 1 : ZMod p)) + (k 2 : ZMod p) = 0 := by
        have h0 : (r_p : ZMod p) ^ 2 * (k 0 : ZMod p) - (r_p : ZMod p) * (k 1 : ZMod p) +
            (k 2 : ZMod p) = 0 := hlin
        rw [hk0_zmod, mul_zero, zero_sub] at h0
        exact h0
      linear_combination hlin'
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
    have hq_scaled_mem : ∀ r0 : ZLoc45 p, (p : ℚ) ^ (6 * t) * q.eval r0.1 ∈ ZLoc45 p := by
      intro r0
      let pz : ZLoc45 p := (p : ZLoc45 p)
      let p2t : ZLoc45 p := pz ^ (2 * t)
      let q_val : ZLoc45 p :=
        5 * p2t ^ 3 * r0 ^ 3 + 5 * p2t ^ 2 * c₁ * r0 ^ 2 +
          (5 * p2t * c₁ ^ 2 - 5 * p2t ^ 2 * c₂ - 25 * p2t ^ 3) * r0 +
          (5 * c₁ ^ 3 - 10 * p2t * c₁ * c₂ - 25 * p2t ^ 2 * c₁ - p6tb1sq)
      have heq : (p : ℚ) ^ (6 * t) * q.eval r0.1 = q_val.1 := by
        simp only [q, q₂, q₁, q₀, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, q_val, p2t, pz, p6tb1sq]
        change (p : ℚ) ^ (6 * t) * _ =
          5 * ((p : ℚ) ^ (2 * t)) ^ 3 * r0.1 ^ 3 + 5 * ((p : ℚ) ^ (2 * t)) ^ 2 * c₁.1 * r0.1 ^ 2 +
            (5 * (p : ℚ) ^ (2 * t) * c₁.1 ^ 2 - 5 * ((p : ℚ) ^ (2 * t)) ^ 2 * c₂.1 -
              25 * ((p : ℚ) ^ (2 * t)) ^ 3) * r0.1 +
            (5 * c₁.1 ^ 3 - 10 * (p : ℚ) ^ (2 * t) * c₁.1 * c₂.1 -
              25 * ((p : ℚ) ^ (2 * t)) ^ 2 * c₁.1 - (p : ℚ) ^ (6 * t) * b₁ ^ 2)
        have h6 : (p : ℚ) ^ (6 * t) = ((p : ℚ) ^ (2 * t)) ^ 3 := by rw [← pow_mul]; ring_nf
        rw [h6, ← hp2t_s1, ← hp2t_s2]
        ring
      rw [heq]
      exact q_val.2
    let A : ℚ → ℚ := fun x => (p : ℚ) ^ (2 * t) * x ^ 2 - c₁.1 * x + c₂.1
    let Ap : ℚ → ℚ := fun x => 2 * (p : ℚ) ^ (2 * t) * x - c₁.1
    let rseq : ℕ → ℚ := fun n => Nat.recOn n (r_p : ℚ) (fun _ rj => rj - A rj / Ap rj)
    have hp_red0 : redZLoc45 p (p : ZLoc45 p) = 0 := by
      rw [map_natCast]; exact ZMod.natCast_self p
    have hnewton : ∀ j : ℕ, ∃ (hr : rseq j ∈ ZLoc45 p) (y : ZLoc45 p),
        redZLoc45 p ⟨rseq j, hr⟩ = (r_p : ZMod p) ∧ A (rseq j) = (p : ℚ) ^ (j + 1) * y.1 := by
      intro j
      induction j with
      | zero =>
        have hr0 : rseq 0 ∈ ZLoc45 p := (r_p : ZLoc45 p).2
        have hA0_mem : A (rseq 0) ∈ ZLoc45 p := by
          let A0z : ZLoc45 p := (p : ZLoc45 p) ^ (2 * t) * (r_p : ZLoc45 p) ^ 2 -
              c₁ * (r_p : ZLoc45 p) + c₂
          have hval : A0z.1 = A (rseq 0) := by
            dsimp only [A, rseq, A0z]
            change (p : ℚ) ^ (2 * t) * (r_p : ℚ) ^ 2 - c₁.1 * (r_p : ℚ) + c₂.1 = _
            rfl
          exact hval ▸ A0z.2
        have hA0_red : redZLoc45 p ⟨A (rseq 0), hA0_mem⟩ = 0 := by
          have hsub : (⟨A (rseq 0), hA0_mem⟩ : ZLoc45 p) =
              (p : ZLoc45 p) ^ (2 * t) * (r_p : ZLoc45 p) ^ 2 + (c₂ - (r_p : ZLoc45 p) * c₁) := by
            apply Subtype.ext
            change (p : ℚ) ^ (2 * t) * (r_p : ℚ) ^ 2 - c₁.1 * (r_p : ℚ) + c₂.1 =
              (p : ℚ) ^ (2 * t) * (r_p : ℚ) ^ 2 + (c₂.1 - (r_p : ℚ) * c₁.1)
            ring
          rw [hsub, map_add, map_mul, map_pow, hp_red0, zero_pow (by omega), zero_mul, zero_add,
            hc2_sub_red]
        have hy0_mem : A (rseq 0) / (p : ℚ) ∈ ZLoc45 p := hmem_div_p ⟨A (rseq 0), hA0_mem⟩ hA0_red
        refine ⟨hr0, ⟨A (rseq 0) / (p : ℚ), hy0_mem⟩, ?_, ?_⟩
        · change redZLoc45 p (r_p : ZLoc45 p) = (r_p : ZMod p)
          exact map_intCast (redZLoc45 p) r_p
        · have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
          rw [pow_one]
          exact (mul_div_cancel₀ _ hp0).symm
      | succ j ih =>
        rcases ih with ⟨hrj, yj, hred_j, hAj⟩
        let rjz : ZLoc45 p := ⟨rseq j, hrj⟩
        let Apz : ZLoc45 p := 2 * (p : ZLoc45 p) ^ (2 * t) * rjz - c₁
        have hApz_val : Apz.1 = Ap (rseq j) := by
          change 2 * (p : ℚ) ^ (2 * t) * rseq j - c₁.1 = _
          rfl
        have hAp_red : redZLoc45 p Apz ≠ 0 := by
          have h1 : redZLoc45 p Apz = -redZLoc45 p c₁ := by
            simp only [Apz, map_sub, map_mul, map_pow, hp_red0, zero_pow (by omega : 2 * t ≠ 0),
              mul_zero, zero_mul, zero_sub]
          rw [h1]
          exact neg_ne_zero.mpr hc1_red_ne
        rcases hinv_mem Apz hAp_red with ⟨hAp_ne_raw, hAp_inv_mem⟩
        have hAp_ne : Ap (rseq j) ≠ 0 := hApz_val ▸ hAp_ne_raw
        let invAp : ZLoc45 p := ⟨(Ap (rseq j))⁻¹, hApz_val ▸ hAp_inv_mem⟩
        let hstep : ZLoc45 p := (p : ZLoc45 p) ^ (j + 1) * (yj * invAp)
        have hhstep_val : hstep.1 = A (rseq j) / Ap (rseq j) := by
          change (p : ℚ) ^ (j + 1) * (yj.1 * (Ap (rseq j))⁻¹) = _
          rw [div_eq_mul_inv, hAj, mul_assoc]
        let rnext : ZLoc45 p := rjz - hstep
        have hrnext_val : rnext.1 = rseq (j + 1) := by
          change rseq j - hstep.1 = rseq j - A (rseq j) / Ap (rseq j)
          rw [hhstep_val]
        let ynext : ZLoc45 p := (p : ZLoc45 p) ^ (2 * t + j) * (yj * invAp) ^ 2
        refine ⟨hrnext_val ▸ rnext.2, ynext, ?_, ?_⟩
        · have hsub : (⟨rseq (j + 1), hrnext_val ▸ rnext.2⟩ : ZLoc45 p) = rnext :=
            Subtype.ext hrnext_val.symm
          rw [hsub]
          simp only [rnext, hstep, map_sub, map_mul, map_pow, hp_red0,
            zero_pow (by omega : j + 1 ≠ 0), zero_mul, sub_zero]
          exact hred_j
        · have htaylor : A (rseq (j + 1)) = (p : ℚ) ^ (2 * t) * (A (rseq j) / Ap (rseq j)) ^ 2 :=
            h_quad_newton ((p : ℚ) ^ (2 * t)) c₁.1 c₂.1 (rseq j) hAp_ne
          rw [htaylor, ← hhstep_val]
          change (p : ℚ) ^ (2 * t) * ((p : ℚ) ^ (j + 1) * (yj.1 * (Ap (rseq j))⁻¹)) ^ 2 =
            (p : ℚ) ^ (j + 1 + 1) * ((p : ℚ) ^ (2 * t + j) * (yj.1 * (Ap (rseq j))⁻¹) ^ 2)
          rw [mul_pow, ← pow_mul]
          have hexp : (p : ℚ) ^ (2 * t) * (p : ℚ) ^ ((j + 1) * 2) =
              (p : ℚ) ^ (j + 1 + 1) * (p : ℚ) ^ (2 * t + j) := by
            rw [← pow_add, ← pow_add]
            congr 1
            omega
          calc (p : ℚ) ^ (2 * t) * ((p : ℚ) ^ ((j + 1) * 2) * (yj.1 * (Ap (rseq j))⁻¹) ^ 2)
              = ((p : ℚ) ^ (2 * t) * (p : ℚ) ^ ((j + 1) * 2)) * (yj.1 * (Ap (rseq j))⁻¹) ^ 2 := by
                ring
            _ = ((p : ℚ) ^ (j + 1 + 1) * (p : ℚ) ^ (2 * t + j)) * (yj.1 * (Ap (rseq j))⁻¹) ^ 2 :=
              by rw [hexp]
            _ = _ := by ring
    rcases hnewton (8 * t + 1) with ⟨hrN, yN, hrN_red, hAN⟩
    let rNz : ZLoc45 p := ⟨rseq (8 * t + 1), hrN⟩
    rcases heval_shift rNz hrN_red with ⟨e₂, hFN⟩
    let qN : ZLoc45 p := ⟨(p : ℚ) ^ (6 * t) * q.eval rNz.1, hq_scaled_mem rNz⟩
    let e₁ : ZLoc45 p := yN * qN
    have haq : a.eval rNz.1 * q.eval rNz.1 = (p : ℚ) ^ 2 * e₁.1 := by
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have ha_A : (p : ℚ) ^ (2 * t) * a.eval rNz.1 = A rNz.1 := by
        rw [ha_eq]
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, A]
        rw [← hp2t_s1, ← hp2t_s2]
        ring
      have hAN' : (p : ℚ) ^ (2 * t) * a.eval rNz.1 = (p : ℚ) ^ (8 * t + 2) * yN.1 := by
        rw [ha_A]; exact hAN
      have ha_val : a.eval rNz.1 = (p : ℚ) ^ (6 * t + 2) * yN.1 := by
        apply mul_left_cancel₀ (pow_ne_zero (2 * t) hp0)
        rw [hAN', ← mul_assoc, ← pow_add]
        congr 2
        omega
      rw [ha_val]
      change (p : ℚ) ^ (6 * t + 2) * yN.1 * q.eval rNz.1 =
        (p : ℚ) ^ 2 * (yN.1 * ((p : ℚ) ^ (6 * t) * q.eval rNz.1))
      rw [pow_add]
      ring
    have hevN := congrArg (Polynomial.eval rNz.1) hdiv_poly
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul] at hevN
    have hb_sq : (b.eval rNz.1) ^ 2 = (p : ℚ) * (c_p : ℚ) + (p : ℚ) ^ 2 * (e₂ - e₁).1 := by
      change (b.eval rNz.1) ^ 2 = (p : ℚ) * (c_p : ℚ) + (p : ℚ) ^ 2 * (e₂.1 - e₁.1)
      linarith [hevN, hFN, haq]
    exact hsq_ne (b.eval rNz.1) (e₂ - e₁) hb_sq

end SingmastersConjecture

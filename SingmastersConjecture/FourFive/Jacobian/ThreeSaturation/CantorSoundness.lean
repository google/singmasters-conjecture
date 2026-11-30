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
theorem j45_cantor_soundness_mod_q (q : ℕ) [Fact q.Prime] [Fact ((5 : ZMod q) ≠ 0)]
    (h_mum : J45MumfordRep (ZMod q)) :
    ∀ (p₁ p₂ : List (ZMod q) × List (ZMod q)) (D₁ D₂ : J45 (ZMod q)),
      IsReducedMumford45 (lPoly45ToPoly p₁.1) (lPoly45ToPoly p₁.2) →
      IsReducedMumford45 (lPoly45ToPoly p₂.1) (lPoly45ToPoly p₂.2) →
      j45ClassOfIdeal D₁ (j45MumfordIdeal (lPoly45ToPoly p₁.1) (lPoly45ToPoly p₁.2)) →
      j45ClassOfIdeal D₂ (j45MumfordIdeal (lPoly45ToPoly p₂.1) (lPoly45ToPoly p₂.2)) →
      let p₃ := lPoly45CantorAdd q p₁ p₂
      IsReducedMumford45 (lPoly45ToPoly p₃.1) (lPoly45ToPoly p₃.2) ∧
      j45ClassOfIdeal (D₁ + D₂) (j45MumfordIdeal (lPoly45ToPoly p₃.1) (lPoly45ToPoly p₃.2)) := by
  let toP : List (ZMod q) → Polynomial (ZMod q) := lPoly45ToPoly
  have htop_nil : toP [] = 0 := rfl
  have htop_cons : ∀ (c : ZMod q) (cs : List (ZMod q)),
      toP (c :: cs) = Polynomial.C c + Polynomial.X * toP cs := fun _ _ => rfl
  have hdegF : (curvePoly45 (ZMod q)).natDegree = 5 := by
    have h5 : (5 : ZMod q) ≠ 0 := Fact.out
    have hX5 : (Polynomial.C (5 : ZMod q) * Polynomial.X ^ 5).natDegree = 5 := by
      rw [Polynomial.natDegree_C_mul h5, Polynomial.natDegree_X_pow]
    have h3 : (Polynomial.C (-25 : ZMod q) * Polynomial.X ^ 3).natDegree ≤ 3 :=
      (Polynomial.natDegree_mul_le).trans (by
        rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_pow_le 3)
    have h1 : (Polynomial.C (20 : ZMod q) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_mul_le).trans (by
        rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_le)
    have h0 : (Polynomial.C (25 : ZMod q)).natDegree ≤ 0 := by rw [Polynomial.natDegree_C]
    have h31 : (Polynomial.C (-25 : ZMod q) * Polynomial.X ^ 3 +
        Polynomial.C (20 : ZMod q) * Polynomial.X).natDegree ≤ 3 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le h3 (le_trans h1 (by omega)))
    have hlow : (Polynomial.C (-25 : ZMod q) * Polynomial.X ^ 3 +
        Polynomial.C (20 : ZMod q) * Polynomial.X + Polynomial.C (25 : ZMod q)).natDegree < 5 := by
      have h310 := (Polynomial.natDegree_add_le _ _).trans (max_le h31 (le_trans h0 (by omega)))
      omega
    have heq : curvePoly45 (ZMod q) = Polynomial.C (5 : ZMod q) * Polynomial.X ^ 5 +
        (Polynomial.C (-25 : ZMod q) * Polynomial.X ^ 3 +
          Polynomial.C (20 : ZMod q) * Polynomial.X + Polynomial.C (25 : ZMod q)) := by
      simp only [curvePoly45, polyF45, map_neg, map_ofNat]
      ring
    rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hX5]
  have htop_norm : ∀ l : List (ZMod q), toP (lPoly45Norm l) = toP l := by
    intro l
    induction l with
    | nil => rfl
    | cons c cs ih =>
      dsimp only [lPoly45Norm]
      split_ifs with h
      · rw [htop_nil, htop_cons, h.2, map_zero, zero_add, ← ih, h.1, htop_nil, mul_zero]
      · rw [htop_cons, htop_cons, ih]
  have hnorm_idem : ∀ l : List (ZMod q), lPoly45Norm (lPoly45Norm l) = lPoly45Norm l := by
    intro l
    induction l with
    | nil => rfl
    | cons c cs ih =>
      dsimp only [lPoly45Norm]
      split_ifs with h
      · rfl
      · dsimp only [lPoly45Norm]
        rw [ih]
        exact if_neg h
  have hnorm_tail : ∀ (c : ZMod q) (cs : List (ZMod q)),
      lPoly45Norm (c :: cs) = c :: cs → lPoly45Norm cs = cs := by
    intro c cs h
    dsimp only [lPoly45Norm] at h
    split_ifs at h
    exact (List.cons.inj h).2
  have hnorm_nil_iff : ∀ l : List (ZMod q), lPoly45Norm l = l → (l = [] ↔ toP l = 0) := by
    intro l hnorm
    constructor
    · rintro rfl; rfl
    · induction l with
      | nil => intro _; rfl
      | cons c cs ih =>
        intro h0
        have hc0 : c = 0 := by
          have := congrArg (fun p : Polynomial (ZMod q) => p.coeff 0) h0
          simpa [htop_cons] using this
        have hcs0 : toP cs = 0 := by
          rw [htop_cons, hc0, map_zero, zero_add] at h0
          exact (mul_eq_zero.mp h0).resolve_left Polynomial.X_ne_zero
        have hcs_nil : cs = [] := ih (hnorm_tail c cs hnorm) hcs0
        subst hcs_nil; subst hc0
        simp [lPoly45Norm] at hnorm
  have hnorm_lead_deg : ∀ l : List (ZMod q), lPoly45Norm l = l → l ≠ [] →
      lPoly45Lead l ≠ 0 ∧ (toP l).natDegree + 1 = l.length ∧
      (toP l).leadingCoeff = lPoly45Lead l := by
    intro l
    induction l with
    | nil => intro _ h; exact absurd rfl h
    | cons c cs ih =>
      intro hnorm _
      cases cs with
      | nil =>
        have hc_ne : c ≠ 0 := by
          intro hc0; subst hc0; simp [lPoly45Norm] at hnorm
        refine ⟨hc_ne, ?_, ?_⟩
        · simp [toP, lPoly45ToPoly]
        · simp [toP, lPoly45ToPoly, lPoly45Lead]
      | cons d ds =>
        have hdnorm : lPoly45Norm (d :: ds) = d :: ds := hnorm_tail c (d :: ds) hnorm
        rcases ih hdnorm (List.cons_ne_nil _ _) with ⟨hlead_ne, hdeg, hlc⟩
        have hp_ne : toP (d :: ds) ≠ 0 := fun h0 =>
          List.cons_ne_nil d ds ((hnorm_nil_iff (d :: ds) hdnorm).mpr h0)
        have hX_ne : Polynomial.X * toP (d :: ds) ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hp_ne
        have hX_deg : (Polynomial.X * toP (d :: ds)).natDegree = (toP (d :: ds)).natDegree + 1 :=
          Polynomial.natDegree_X_mul hp_ne
        have hdeg_lt : (Polynomial.C c).natDegree < (Polynomial.X * toP (d :: ds)).natDegree := by
          rw [Polynomial.natDegree_C, hX_deg]; omega
        have hdeg_lt' : (Polynomial.C c).degree < (Polynomial.X * toP (d :: ds)).degree := by
          rw [Polynomial.degree_eq_natDegree hX_ne]
          exact lt_of_le_of_lt Polynomial.degree_C_le
            (by exact_mod_cast (by omega : 0 < (Polynomial.X * toP (d :: ds)).natDegree))
        refine ⟨hlead_ne, ?_, ?_⟩
        · rw [htop_cons, Polynomial.natDegree_add_eq_right_of_natDegree_lt hdeg_lt, hX_deg, hdeg]
          simp
        · rw [htop_cons, Polynomial.leadingCoeff_add_of_degree_lt hdeg_lt',
            Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul, hlc]
          rfl
  have htop_addAux : ∀ a b : List (ZMod q), toP (lPoly45AddAux a b) = toP a + toP b := by
    intro a
    induction a with
    | nil => intro b; simp [lPoly45AddAux, htop_nil]
    | cons x xs ih =>
      intro b
      cases b with
      | nil => simp [lPoly45AddAux, htop_nil]
      | cons y ys =>
        dsimp only [lPoly45AddAux]
        rw [htop_cons, htop_cons, htop_cons, ih ys, map_add]
        ring
  have htop_add : ∀ a b : List (ZMod q), toP (lPoly45Add a b) = toP a + toP b := fun a b => by
    rw [lPoly45Add, htop_norm, htop_addAux]
  have htop_map_neg : ∀ a : List (ZMod q), toP (a.map (- ·)) = -toP a := by
    intro a
    induction a with
    | nil => simp [htop_nil]
    | cons x xs ih =>
      simp only [List.map_cons, htop_cons, ih, map_neg]
      ring
  have htop_neg : ∀ a : List (ZMod q), toP (lPoly45Neg a) = -toP a := fun a => by
    rw [lPoly45Neg, htop_norm, htop_map_neg]
  have htop_sub : ∀ a b : List (ZMod q), toP (lPoly45Sub a b) = toP a - toP b := fun a b => by
    rw [lPoly45Sub, htop_add, htop_neg, sub_eq_add_neg]
  have htop_map_scale : ∀ (c : ZMod q) (a : List (ZMod q)),
      toP (a.map (c * ·)) = Polynomial.C c * toP a := by
    intro c a
    induction a with
    | nil => simp [htop_nil]
    | cons x xs ih =>
      simp only [List.map_cons, htop_cons, ih, map_mul]
      ring
  have htop_scale : ∀ (c : ZMod q) (a : List (ZMod q)),
      toP (lPoly45Scale c a) = Polynomial.C c * toP a := fun c a => by
    rw [lPoly45Scale, htop_norm, htop_map_scale]
  have htop_shift : ∀ (n : ℕ) (a : List (ZMod q)),
      toP (lPoly45Shift n a) = Polynomial.X ^ n * toP a := by
    intro n a
    induction n with
    | zero => rw [lPoly45Shift, htop_norm, pow_zero, one_mul]
    | succ n ih =>
      rw [lPoly45Shift, htop_norm, htop_cons, map_zero, zero_add, ih, pow_succ']
      ring
  have htop_mulAux : ∀ a b : List (ZMod q), toP (lPoly45MulAux a b) = toP a * toP b := by
    intro a
    induction a with
    | nil => intro b; simp [lPoly45MulAux, htop_nil]
    | cons x xs ih =>
      intro b
      rw [lPoly45MulAux, htop_addAux, htop_map_scale, htop_cons, map_zero, zero_add, ih b,
          htop_cons]
      ring
  have htop_mul : ∀ a b : List (ZMod q), toP (lPoly45Mul a b) = toP a * toP b := fun a b => by
    rw [lPoly45Mul, htop_norm, htop_mulAux]
  have htop_monic : ∀ a : List (ZMod q), toP a ≠ 0 →
      (toP (lPoly45Monic a)).Monic ∧
      toP (lPoly45Monic a) = Polynomial.C ((toP a).leadingCoeff)⁻¹ * toP a ∧
      lPoly45Norm (lPoly45Monic a) = lPoly45Monic a := by
    intro a ha_ne
    have ha'_norm : lPoly45Norm (lPoly45Norm a) = lPoly45Norm a := hnorm_idem a
    have ha'_ne : lPoly45Norm a ≠ [] := fun h0 =>
      ha_ne (by rw [← htop_norm a, h0]; rfl)
    rcases hnorm_lead_deg (lPoly45Norm a) ha'_norm ha'_ne with ⟨_, _, hlc⟩
    rw [htop_norm] at hlc
    have heq : toP (lPoly45Monic a) = Polynomial.C ((toP a).leadingCoeff)⁻¹ * toP a := by
      dsimp only [lPoly45Monic]
      rw [htop_scale, htop_norm, hlc]
    refine ⟨?_, heq, hnorm_idem _⟩
    rw [Polynomial.Monic.def, heq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀]
    exact Polynomial.leadingCoeff_ne_zero.mpr ha_ne
  have htop_curveF : toP (lPoly45CurveF q) = curvePoly45 (ZMod q) := by
    rw [lPoly45CurveF, htop_norm]
    simp only [toP, lPoly45ToPoly, List.foldr_cons, List.foldr_nil, curvePoly45, polyF45,
      map_ofNat, map_neg, map_zero]
    ring
  have hdivModAux : ∀ (fuel : ℕ) (a b : List (ZMod q)),
      lPoly45Norm a = a → lPoly45Norm b = b → b ≠ [] → a.length < fuel →
      let r := lPoly45DivModAux fuel a b
      lPoly45Norm r.2 = r.2 ∧ toP a = toP b * toP r.1 + toP r.2 ∧ r.2.length < b.length := by
    intro fuel
    induction fuel with
    | zero => intro a _ _ _ _ hlt; omega
    | succ fuel ih =>
      intro a b ha_norm hb_norm hb_ne hlen
      dsimp only [lPoly45DivModAux]
      split_ifs with h
      · rcases h with rfl | hlt
        · exact absurd rfl hb_ne
        · exact ⟨ha_norm, by simp [htop_nil], hlt⟩
      · push Not at h
        rcases h with ⟨_, hble⟩
        have ha_ne : a ≠ [] := by
          intro h0; subst h0
          have hpos := List.length_pos_of_ne_nil hb_ne
          simp only [List.length_nil] at hble
          omega
        rcases hnorm_lead_deg a ha_norm ha_ne with ⟨ha_lead_ne, ha_deg, ha_lc⟩
        rcases hnorm_lead_deg b hb_norm hb_ne with ⟨hb_lead_ne, hb_deg, hb_lc⟩
        let c : ZMod q := lPoly45Lead a * (lPoly45Lead b)⁻¹
        let sh : ℕ := a.length - b.length
        let term : List (ZMod q) := lPoly45Shift sh [c]
        let aNext : List (ZMod q) := lPoly45Sub a (lPoly45Mul term b)
        have hterm_top : toP term = Polynomial.C c * Polynomial.X ^ sh := by
          dsimp only [term]
          rw [htop_shift, htop_cons, htop_nil, mul_zero, add_zero, mul_comm]
        have haNext_top : toP aNext = toP a - Polynomial.C c * Polynomial.X ^ sh * toP b := by
          dsimp only [aNext]
          rw [htop_sub, htop_mul, hterm_top]
        have haNext_norm : lPoly45Norm aNext = aNext := hnorm_idem _
        have haNext_len : aNext.length < a.length := by
          by_cases hnil : aNext = []
          · rw [hnil]; exact List.length_pos_of_ne_nil ha_ne
          · rcases hnorm_lead_deg aNext haNext_norm hnil with ⟨_, hnext_deg, _⟩
            have hnext_ne : toP aNext ≠ 0 := fun h0 =>
              hnil ((hnorm_nil_iff aNext haNext_norm).mpr h0)
            have hcoeff0 : ∀ k : ℕ, a.length - 1 ≤ k → (toP aNext).coeff k = 0 := by
              intro k hk
              rw [haNext_top, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul]
              have hk_ge_sh : sh ≤ k := by omega
              have hsplit : k = (k - sh) + sh := by omega
              have hXcoeff : (Polynomial.X ^ sh * toP b).coeff k = (toP b).coeff (k - sh) := by
                conv_lhs => rw [hsplit]
                rw [Polynomial.coeff_X_pow_mul]
              rw [hXcoeff]
              by_cases hkeq : k = a.length - 1
              · have ha_d : (toP a).natDegree = a.length - 1 := by omega
                have hb_d : (toP b).natDegree = b.length - 1 := by omega
                have hks : k - sh = (toP b).natDegree := by omega
                rw [hks, hkeq, ← ha_d, Polynomial.coeff_natDegree, ha_lc,
                  Polynomial.coeff_natDegree, hb_lc]
                dsimp only [c]
                rw [mul_assoc, inv_mul_cancel₀ hb_lead_ne, mul_one, sub_self]
              · have hgt_a : (toP a).natDegree < k := by omega
                have hgt_b : (toP b).natDegree < k - sh := by omega
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt_a,
                  Polynomial.coeff_eq_zero_of_natDegree_lt hgt_b, mul_zero, sub_self]
            have hnd_lt : (toP aNext).natDegree < a.length - 1 := by
              by_contra hge
              push Not at hge
              have h0 := hcoeff0 (toP aNext).natDegree hge
              rw [Polynomial.coeff_natDegree] at h0
              exact Polynomial.leadingCoeff_ne_zero.mpr hnext_ne h0
            omega
        rcases ih aNext b haNext_norm hb_norm hb_ne (by omega) with ⟨hr_norm, hr_eq, hr_len⟩
        refine ⟨hr_norm, ?_, hr_len⟩
        rw [haNext_top] at hr_eq
        rw [htop_add, hterm_top]
        linear_combination hr_eq
  have hdivMod : ∀ a b : List (ZMod q), toP b ≠ 0 →
      let r := lPoly45DivMod a b
      lPoly45Norm r.2 = r.2 ∧ toP a = toP b * toP r.1 + toP r.2 ∧
      r.2.length < (lPoly45Norm b).length ∧ (toP r.2).degree < (toP b).degree := by
    intro a b hb_ne
    have hb'_ne : lPoly45Norm b ≠ [] := fun h0 => hb_ne (by rw [← htop_norm b, h0]; rfl)
    rcases hdivModAux ((lPoly45Norm a).length + 1) (lPoly45Norm a) (lPoly45Norm b)
        (hnorm_idem a) (hnorm_idem b) hb'_ne (Nat.lt_succ_self _) with ⟨hr_norm, hr_eq, hr_len⟩
    rw [htop_norm, htop_norm] at hr_eq
    refine ⟨hr_norm, hr_eq, hr_len, ?_⟩
    let r := lPoly45DivMod a b
    have hr_norm' : lPoly45Norm r.2 = r.2 := hr_norm
    have hr_len' : r.2.length < (lPoly45Norm b).length := hr_len
    by_cases hr0 : r.2 = []
    · have htop0 : toP r.2 = 0 := by rw [hr0]; rfl
      rw [htop0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hb_ne]
      exact WithBot.bot_lt_coe _
    · have hr_top_ne : toP r.2 ≠ 0 := fun h0 => hr0 ((hnorm_nil_iff r.2 hr_norm').mpr h0)
      rcases hnorm_lead_deg r.2 hr_norm' hr0 with ⟨_, hr_deg, _⟩
      rcases hnorm_lead_deg (lPoly45Norm b) (hnorm_idem b) hb'_ne with ⟨_, hb_deg, _⟩
      rw [htop_norm] at hb_deg
      have hlt_nd : (toP r.2).natDegree < (toP b).natDegree := by omega
      rw [Polynomial.degree_eq_natDegree hr_top_ne, Polynomial.degree_eq_natDegree hb_ne]
      exact WithBot.coe_lt_coe.mpr hlt_nd
  have hdivMod_exact : ∀ a b : List (ZMod q), toP b ≠ 0 → toP b ∣ toP a →
      toP a = toP b * toP (lPoly45DivMod a b).1 := by
    intro a b hb_ne hdvd
    rcases hdivMod a b hb_ne with ⟨_, heq, _, hdeg⟩
    have hrem_dvd : toP b ∣ toP (lPoly45DivMod a b).2 := by
      have : toP (lPoly45DivMod a b).2 = toP a - toP b * toP (lPoly45DivMod a b).1 := by
        linear_combination -heq
      rw [this]
      exact dvd_sub hdvd (dvd_mul_right _ _)
    have hrem0 : toP (lPoly45DivMod a b).2 = 0 :=
      Polynomial.eq_zero_of_dvd_of_degree_lt hrem_dvd hdeg
    rw [hrem0, add_zero] at heq
    exact heq
  have hxgcdAux : ∀ (fuel : ℕ) (r0 r1 s0 s1 t0 t1 : List (ZMod q))
      (A B : Polynomial (ZMod q)),
      lPoly45Norm r0 = r0 → lPoly45Norm r1 = r1 → r0 ≠ [] → r1.length < fuel →
      toP r0 = toP s0 * A + toP t0 * B → toP r1 = toP s1 * A + toP t1 * B →
      (∀ d : Polynomial (ZMod q), d ∣ toP r0 ∧ d ∣ toP r1 ↔ d ∣ A ∧ d ∣ B) →
      let g := lPoly45XgcdAux fuel r0 r1 s0 s1 t0 t1
      lPoly45Norm g.1 = g.1 ∧ (toP g.1).Monic ∧
      toP g.1 = toP g.2.1 * A + toP g.2.2 * B ∧ toP g.1 ∣ A ∧ toP g.1 ∣ B := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ _ _ _ _ _ _ _ hlt; omega
    | succ fuel ih =>
      intro r0 r1 s0 s1 t0 t1 A B hr0_norm hr1_norm hr0_ne hlen hbez0 hbez1 hcomm
      dsimp only [lPoly45XgcdAux]
      split_ifs with hr1_nil
      · rcases hnorm_lead_deg r0 hr0_norm hr0_ne with ⟨hlead_ne, _, hlc⟩
        have hinv : Polynomial.C (lPoly45Lead r0)⁻¹ * Polynomial.C (lPoly45Lead r0) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hlead_ne, map_one]
        have hAB : toP r0 ∣ A ∧ toP r0 ∣ B :=
          (hcomm (toP r0)).mp ⟨dvd_refl _, by rw [hr1_nil, htop_nil]; exact dvd_zero _⟩
        refine ⟨hnorm_idem _, ?_, ?_, ?_, ?_⟩
        · rw [htop_scale, Polynomial.Monic.def, Polynomial.leadingCoeff_mul,
            Polynomial.leadingCoeff_C,
            hlc, inv_mul_cancel₀ hlead_ne]
        · rw [htop_scale, htop_scale, htop_scale, hbez0]
          ring
        · rw [htop_scale]
          rcases hAB.1 with ⟨u, hu⟩
          refine ⟨Polynomial.C (lPoly45Lead r0) * u, ?_⟩
          linear_combination hu - (toP r0 * u) * hinv
        · rw [htop_scale]
          rcases hAB.2 with ⟨u, hu⟩
          refine ⟨Polynomial.C (lPoly45Lead r0) * u, ?_⟩
          linear_combination hu - (toP r0 * u) * hinv
      · have hr1_top_ne : toP r1 ≠ 0 := fun h0 => hr1_nil ((hnorm_nil_iff r1 hr1_norm).mpr h0)
        rcases hdivMod r0 r1 hr1_top_ne with ⟨hq_norm, hq_eq, hq_len, _⟩
        rw [hr1_norm] at hq_len
        set qr := lPoly45DivMod r0 r1
        have hbez2 : toP qr.2 =
            toP (lPoly45Sub s0 (lPoly45Mul qr.1 s1)) * A +
            toP (lPoly45Sub t0 (lPoly45Mul qr.1 t1)) * B := by
          rw [htop_sub, htop_mul, htop_sub, htop_mul]
          linear_combination -hq_eq + hbez0 - toP qr.1 * hbez1
        have hcomm2 : ∀ d : Polynomial (ZMod q), d ∣ toP r1 ∧ d ∣ toP qr.2 ↔ d ∣ A ∧ d ∣ B := by
          intro d
          rw [← hcomm d]
          constructor
          · rintro ⟨hd1, hd2⟩
            exact ⟨by rw [hq_eq]; exact dvd_add (dvd_mul_of_dvd_left hd1 _) hd2, hd1⟩
          · rintro ⟨hd0, hd1⟩
            have hrem : toP qr.2 = toP r0 - toP r1 * toP qr.1 := by linear_combination -hq_eq
            exact ⟨hd1, by rw [hrem]; exact dvd_sub hd0 (dvd_mul_of_dvd_left hd1 _)⟩
        exact ih r1 qr.2 s1 (lPoly45Sub s0 (lPoly45Mul qr.1 s1))
          t1 (lPoly45Sub t0 (lPoly45Mul qr.1 t1)) A B
          hr1_norm hq_norm hr1_nil (by omega) hbez1 hbez2 hcomm2
  have hxgcd : ∀ a b : List (ZMod q), toP a ≠ 0 →
      let g := lPoly45Xgcd a b
      lPoly45Norm g.1 = g.1 ∧ (toP g.1).Monic ∧
      toP g.1 = toP g.2.1 * toP a + toP g.2.2 * toP b ∧
      toP g.1 ∣ toP a ∧ toP g.1 ∣ toP b := by
    intro a b ha_ne
    have ha'_ne : lPoly45Norm a ≠ [] := fun h0 => ha_ne (by rw [← htop_norm a, h0]; rfl)
    have h1 : toP [1] = 1 := by simp [toP, lPoly45ToPoly]
    exact hxgcdAux ((lPoly45Norm b).length + 1) (lPoly45Norm a) (lPoly45Norm b)
      [1] [] [] [1] (toP a) (toP b) (hnorm_idem a) (hnorm_idem b) ha'_ne (Nat.lt_succ_self _)
      (by rw [htop_norm, h1, htop_nil]; ring)
      (by rw [htop_norm, h1, htop_nil]; ring)
      (by intro d; rw [htop_norm, htop_norm])
  let S := nonZeroDivisors (CoordRing45 (ZMod q))
  let K := FractionRing (CoordRing45 (ZMod q))
  have hval_mul : ∀ U V : (FractionalIdeal S K)ˣ,
      ((U * V : (FractionalIdeal S K)ˣ) : FractionalIdeal S K) =
        (U : FractionalIdeal S K) * (V : FractionalIdeal S K) := fun _ _ => rfl
  have hunits_ext : ∀ {M : Type} {inst : Monoid M} (U V : @Units M inst),
      @Units.val M inst U = @Units.val M inst V → U = V := by
    intro M inst U V h
    let : Monoid M := inst
    exact Units.ext h
  let σ : CoordRing45 (ZMod q) →+* CoordRing45 (ZMod q) :=
    { toFun := fun w => ⟨w.re, -w.im⟩
      map_one' := by
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_one]
        · simp only [QuadraticAlgebra.im_one, neg_zero]
      map_mul' := fun x y => by
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul]; ring
        · simp only [QuadraticAlgebra.im_mul]; ring
      map_zero' := by
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_zero]
        · simp only [QuadraticAlgebra.im_zero, neg_zero]
      map_add' := fun x y => by
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_add]
        · simp only [QuadraticAlgebra.im_add]; ring }
  have hσ_re0 : ∀ p : Polynomial (ZMod q), σ ⟨p, 0⟩ = ⟨p, 0⟩ := fun p =>
    QuadraticAlgebra.ext rfl neg_zero
  have hreassoc_ideal : ∀ I₁ I₂ J₁ J₂ : Ideal (CoordRing45 (ZMod q)),
      (I₁ * I₂) * (J₁ * J₂) = (I₁ * J₁) * (I₂ * J₂) := fun I₁ I₂ J₁ J₂ => by
    calc (I₁ * I₂) * (J₁ * J₂)
        = I₁ * (I₂ * (J₁ * J₂)) := @Ideal.mul_assoc _ _ I₁ I₂ (J₁ * J₂)
      _ = I₁ * ((I₂ * J₁) * J₂) := by rw [← @Ideal.mul_assoc _ _ I₂ J₁ J₂]
      _ = I₁ * ((J₁ * I₂) * J₂) := by rw [@Ideal.mul_comm _ _ I₂ J₁]
      _ = I₁ * (J₁ * (I₂ * J₂)) := by rw [@Ideal.mul_assoc _ _ J₁ I₂ J₂]
      _ = (I₁ * J₁) * (I₂ * J₂) := (@Ideal.mul_assoc _ _ I₁ J₁ (I₂ * J₂)).symm
  have hideal_mul_mono : ∀ A₁ A₂ B₁ B₂ : Ideal (CoordRing45 (ZMod q)),
      A₁ ≤ A₂ → B₁ ≤ B₂ → A₁ * B₁ ≤ A₂ * B₂ := fun A₁ A₂ B₁ B₂ hA hB x hx =>
    Submodule.mul_induction_on hx
      (fun a ha b hb => Ideal.mul_mem_mul (hA ha) (hB hb))
      (fun _ _ hx hy => Ideal.add_mem _ hx hy)
  have hideal_map_mono : ∀ I J : Ideal (CoordRing45 (ZMod q)),
      I ≤ J → Ideal.map σ I ≤ Ideal.map σ J := fun I J hIJ => by
    rw [Ideal.map, Ideal.map, Ideal.span_le]
    rintro _ ⟨w, hw, rfl⟩
    exact Ideal.subset_span ⟨w, hIJ hw, rfl⟩
  have hmap_mum : ∀ a b : Polynomial (ZMod q),
      Ideal.map σ (j45MumfordIdeal a b) = j45MumfordIdeal a (-b) := by
    intro a b
    rw [j45MumfordIdeal, j45MumfordIdeal, Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨w, hw, rfl⟩
      rcases hw with rfl | rfl
      · rw [hσ_re0 a]; exact Ideal.subset_span (Set.mem_insert _ _)
      · have h2 : σ ⟨-b, 1⟩ = -⟨-(-b), 1⟩ := by
          apply QuadraticAlgebra.ext
          · simp only [σ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
              QuadraticAlgebra.re_neg, neg_neg]
          · simp only [σ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
              QuadraticAlgebra.im_neg]
        rw [h2]
        exact neg_mem (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · rw [Ideal.span_le]
      intro w hw
      rcases hw with rfl | rfl
      · exact Ideal.subset_span ⟨⟨a, 0⟩, Set.mem_insert _ _, hσ_re0 a⟩
      · have h2 : (⟨-(-b), 1⟩ : CoordRing45 (ZMod q)) = -(σ ⟨-b, 1⟩) := by
          apply QuadraticAlgebra.ext
          · simp only [σ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
              QuadraticAlgebra.re_neg]
          · simp only [σ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
              QuadraticAlgebra.im_neg, neg_neg]
        rw [h2]
        exact neg_mem (Ideal.subset_span
          ⟨⟨-b, 1⟩, Set.mem_insert_of_mem _ (Set.mem_singleton _), rfl⟩)
  have hspan_cong : ∀ a b₁ b₂ k : Polynomial (ZMod q), b₁ - b₂ = a * k →
      j45MumfordIdeal a b₁ = j45MumfordIdeal a b₂ := by
    intro a b₁ b₂ k hk
    have h1 : (⟨-b₁, 1⟩ : CoordRing45 (ZMod q)) = ⟨-k, 0⟩ * ⟨a, 0⟩ + ⟨-b₂, 1⟩ := by
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, mul_zero, add_zero]
        linear_combination -hk
      · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, mul_zero, zero_mul, add_zero,
          zero_add]
    have h2 : (⟨-b₂, 1⟩ : CoordRing45 (ZMod q)) = ⟨k, 0⟩ * ⟨a, 0⟩ + ⟨-b₁, 1⟩ := by
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, mul_zero, add_zero]
        linear_combination hk
      · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, mul_zero, zero_mul, add_zero,
          zero_add]
    apply le_antisymm
    · rw [j45MumfordIdeal, Ideal.span_le]
      rintro w (rfl | rfl)
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · rw [h1]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · rw [j45MumfordIdeal, Ideal.span_le]
      rintro w (rfl | rfl)
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · rw [h2]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hconj_eq : ∀ (I J : Ideal (CoordRing45 (ZMod q))) (c : CoordRing45 (ZMod q)),
      c ≠ 0 → I ≤ J →
      I * Ideal.map σ I = Ideal.span {c} → J * Ideal.map σ J = Ideal.span {c} → I = J := by
    intro I J c hc hIJ hI hJ
    have hmul_le : Ideal.span {c} * J ≤ Ideal.span {c} * I := by
      calc Ideal.span {c} * J = I * Ideal.map σ I * J := by rw [hI]
        _ = I * (Ideal.map σ I * J) := @Ideal.mul_assoc _ _ I (Ideal.map σ I) J
        _ ≤ I * (Ideal.map σ J * J) :=
            hideal_mul_mono _ _ _ _ le_rfl (hideal_mul_mono _ _ _ _ (hideal_map_mono I J hIJ)
              le_rfl)
        _ = I * (J * Ideal.map σ J) := by rw [@Ideal.mul_comm _ _ (Ideal.map σ J) J]
        _ = I * Ideal.span {c} := by rw [hJ]
        _ = Ideal.span {c} * I := @Ideal.mul_comm _ _ I (Ideal.span {c})
    have hcI : ∀ z ∈ Ideal.span {c} * I, ∃ y ∈ I, z = c * y := by
      intro z hz
      refine Submodule.mul_induction_on hz ?_ ?_
      · intro r hr y hy
        rcases Ideal.mem_span_singleton.mp hr with ⟨u, rfl⟩
        exact ⟨u * y, I.mul_mem_left u hy, by ring⟩
      · rintro x₁ x₂ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
        exact ⟨y₁ + y₂, I.add_mem hy₁ hy₂, by ring⟩
    apply le_antisymm hIJ
    intro x hx
    have hcx : c * x ∈ Ideal.span {c} * I :=
      hmul_le (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton c)) hx)
    rcases hcI (c * x) hcx with ⟨y, hy, hxy⟩
    exact (mul_left_cancel₀ hc hxy) ▸ hy
  have hspan_unit_eq : ∀ c u : CoordRing45 (ZMod q),
      IsUnit u → Ideal.span {u * c} = Ideal.span {c} := by
    intro c u hu
    rcases hu with ⟨v, rfl⟩
    apply le_antisymm
    · rw [Ideal.span_le]; intro x hx
      rw [Set.mem_singleton_iff] at hx; rw [hx]
      exact Ideal.mul_mem_left _ v.val (Ideal.subset_span (Set.mem_singleton _))
    · rw [Ideal.span_le]; intro x hx
      rw [Set.mem_singleton_iff] at hx
      have hvc : x = v.inv * (v.val * c) := by rw [hx, ← mul_assoc, v.inv_val, one_mul]
      rw [hvc]
      exact Ideal.mul_mem_left _ v.inv (Ideal.subset_span (Set.mem_singleton _))
  have hunit_of_mum : ∀ a b : Polynomial (ZMod q), a.Monic → a ∣ curvePoly45 (ZMod q) - b ^ 2 →
      ∃ U : (FractionalIdeal S K)ˣ,
        (U : FractionalIdeal S K) = (j45MumfordIdeal a b : FractionalIdeal S K) := by
    intro a b ha hdvd
    have ha_ne : (⟨a, 0⟩ : CoordRing45 (ZMod q)) ≠ 0 :=
      fun h0 => ha.ne_zero (congrArg QuadraticAlgebra.re h0)
    have hamap_ne : algebraMap (CoordRing45 (ZMod q)) K ⟨a, 0⟩ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ha_ne
    let If : FractionalIdeal S K := (j45MumfordIdeal a b : FractionalIdeal S K)
    let Jf : FractionalIdeal S K :=
      (j45MumfordIdeal a (-b) : FractionalIdeal S K) *
        FractionalIdeal.spanSingleton S (algebraMap (CoordRing45 (ZMod q)) K ⟨a, 0⟩)⁻¹
    have hmul : If * Jf = 1 := by
      dsimp only [If, Jf]
      rw [← mul_assoc, ← FractionalIdeal.coeIdeal_mul, h_mum.2.2.1 a b ha hdvd,
        FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton,
        mul_inv_cancel₀ hamap_ne, FractionalIdeal.spanSingleton_one]
    exact ⟨Units.mkOfMulEqOne If Jf hmul, rfl⟩
  have hunit_of_span : ∀ c : CoordRing45 (ZMod q), c ≠ 0 →
      ∃ U : (FractionalIdeal S K)ˣ,
        (U : FractionalIdeal S K) = (Ideal.span {c} : FractionalIdeal S K) ∧
        ClassGroup.mk K U = 1 := by
    intro c hc
    have hcmap_ne : algebraMap (CoordRing45 (ZMod q)) K c ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hc
    let U : (FractionalIdeal S K)ˣ :=
      Units.mkOfMulEqOne (FractionalIdeal.spanSingleton S (algebraMap (CoordRing45 (ZMod q)) K c))
        (FractionalIdeal.spanSingleton S (algebraMap (CoordRing45 (ZMod q)) K c)⁻¹)
        (by rw [FractionalIdeal.spanSingleton_mul_spanSingleton, mul_inv_cancel₀ hcmap_ne,
              FractionalIdeal.spanSingleton_one])
    have hcoe : (U : FractionalIdeal S K) = (Ideal.span {c} : FractionalIdeal S K) :=
      (FractionalIdeal.coeIdeal_span_singleton c).symm
    refine ⟨U, hcoe, ?_⟩
    exact (ClassGroup.mk_eq_one_of_coe_ideal hcoe).mpr ⟨c, hc, rfl⟩
  have h_cantor_comp : ∀ (a₁ b₁ a₂ b₂ d s₁ s₂ s₃ a₃ b₀ b₃ k₃ : Polynomial (ZMod q))
      (D₁ D₂ : J45 (ZMod q)),
      IsReducedMumford45 a₁ b₁ → IsReducedMumford45 a₂ b₂ →
      j45ClassOfIdeal D₁ (j45MumfordIdeal a₁ b₁) →
      j45ClassOfIdeal D₂ (j45MumfordIdeal a₂ b₂) →
      d.Monic → d ∣ a₁ → d ∣ a₂ → d ∣ b₁ + b₂ →
      s₁ * a₁ + s₂ * a₂ + s₃ * (b₁ + b₂) = d →
      a₃.Monic → d * d * a₃ = a₁ * a₂ →
      d * b₀ = s₁ * a₁ * b₂ + s₂ * a₂ * b₁ + s₃ * (b₁ * b₂ + curvePoly45 (ZMod q)) →
      b₃.degree < a₃.degree → b₀ - b₃ = a₃ * k₃ →
      a₃.natDegree ≤ 4 ∧ a₃ ∣ curvePoly45 (ZMod q) - b₃ ^ 2 ∧
      j45ClassOfIdeal (D₁ + D₂) (j45MumfordIdeal a₃ b₃) := by
    intro a₁ b₁ a₂ b₂ d s₁ s₂ s₃ a₃ b₀ b₃ k₃ D₁ D₂
      hred₁ hred₂ hcl₁ hcl₂ hd_monic hd_a1 hd_a2 hd_b12 hbez ha3_monic ha3_mul hb0_mul hb3_deg
        hb0_sub_b3
    set F := curvePoly45 (ZMod q)
    have ha3_deg_le4 : a₃.natDegree ≤ 4 := by
      have h1 : (d * d).natDegree + a₃.natDegree = (a₁ * a₂).natDegree := by
        rw [← Polynomial.natDegree_mul (mul_ne_zero hd_monic.ne_zero hd_monic.ne_zero)
            ha3_monic.ne_zero, ha3_mul]
      have h2 : (a₁ * a₂).natDegree = a₁.natDegree + a₂.natDegree :=
        Polynomial.natDegree_mul hred₁.1.ne_zero hred₂.1.ne_zero
      have := hred₁.2.1; have := hred₂.2.1
      omega
    rcases hred₁.2.2.2 with ⟨q₁, hq₁⟩
    rcases hred₂.2.2.2 with ⟨q₂, hq₂⟩
    change F - b₁ ^ 2 = a₁ * q₁ at hq₁
    change F - b₂ ^ 2 = a₂ * q₂ at hq₂
    have hdb0_sub_b1 : d * (b₀ - b₁) = a₁ * (s₁ * (b₂ - b₁) + s₃ * q₁) := by
      linear_combination hb0_mul + b₁ * hbez + s₃ * hq₁
    have hdb0_sub_b2 : d * (b₀ - b₂) = a₂ * (s₂ * (b₁ - b₂) + s₃ * q₂) := by
      linear_combination hb0_mul + b₂ * hbez + s₃ * hq₂
    have hda3_dvd_a2 : d * a₃ ∣ a₂ * (b₀ - b₁) := by
      refine ⟨s₁ * (b₂ - b₁) + s₃ * q₁, ?_⟩
      apply mul_left_cancel₀ hd_monic.ne_zero
      linear_combination a₂ * hdb0_sub_b1 - (s₁ * (b₂ - b₁) + s₃ * q₁) * ha3_mul
    have hda3_dvd_a1 : d * a₃ ∣ a₁ * (b₀ - b₂) := by
      refine ⟨s₂ * (b₁ - b₂) + s₃ * q₂, ?_⟩
      apply mul_left_cancel₀ hd_monic.ne_zero
      linear_combination a₁ * hdb0_sub_b2 - (s₂ * (b₁ - b₂) + s₃ * q₂) * ha3_mul
    have hda3_dvd_rem : d * a₃ ∣ F + b₁ * b₂ - (b₁ + b₂) * b₀ := by
      refine ⟨s₁ * q₂ + s₂ * q₁, ?_⟩
      apply mul_left_cancel₀ hd_monic.ne_zero
      have hid : d * (F + b₁ * b₂ - (b₁ + b₂) * b₀) = a₁ * a₂ * (s₁ * q₂ + s₂ * q₁) := by
        linear_combination -(F + b₁ * b₂) * hbez - (b₁ + b₂) * hb0_mul + s₁ * a₁ * hq₂ +
          s₂ * a₂ * hq₁
      linear_combination hid - (s₁ * q₂ + s₂ * q₁) * ha3_mul
    have ha3_dvd_Fb0 : a₃ ∣ F - b₀ ^ 2 := by
      rcases hda3_dvd_rem with ⟨w0, hw0⟩
      refine ⟨d * w0 - (s₁ * (b₂ - b₁) + s₃ * q₁) * (s₂ * (b₁ - b₂) + s₃ * q₂), ?_⟩
      apply mul_left_cancel₀ (mul_ne_zero hd_monic.ne_zero hd_monic.ne_zero)
      have h1 : d * d * (F - b₀ ^ 2) =
          d * d * (F + b₁ * b₂ - (b₁ + b₂) * b₀) - (d * (b₀ - b₁)) * (d * (b₀ - b₂)) := by ring
      linear_combination h1 + d * d * hw0 -
        (d * (b₀ - b₁)) * hdb0_sub_b2 - (a₂ * (s₂ * (b₁ - b₂) + s₃ * q₂)) * hdb0_sub_b1 +
        ((s₁ * (b₂ - b₁) + s₃ * q₁) * (s₂ * (b₁ - b₂) + s₃ * q₂)) * ha3_mul
    have ha3_dvd_Fb3 : a₃ ∣ F - b₃ ^ 2 := by
      rcases ha3_dvd_Fb0 with ⟨w, hw⟩
      refine ⟨w + k₃ * (b₀ + b₃), ?_⟩
      linear_combination hw + (b₀ + b₃) * hb0_sub_b3
    have hcomp_ideal :
        j45MumfordIdeal a₁ b₁ * j45MumfordIdeal a₂ b₂ =
          Ideal.span {(⟨d, 0⟩ : CoordRing45 (ZMod q))} * j45MumfordIdeal a₃ b₃ := by
      rw [← hspan_cong a₃ b₀ b₃ k₃ hb0_sub_b3]
      let I_comp := j45MumfordIdeal a₁ b₁ * j45MumfordIdeal a₂ b₂
      let J_comp := Ideal.span {(⟨d, 0⟩ : CoordRing45 (ZMod q))} * j45MumfordIdeal a₃ b₀
      have hmem_J : ∀ (p q_pol : Polynomial (ZMod q)),
          d * a₃ ∣ p → d ∣ q_pol →
          (⟨p, 0⟩ : CoordRing45 (ZMod q)) + ⟨q_pol, 0⟩ * ⟨-b₀, 1⟩ ∈ J_comp := by
        intro p q_pol hp hq_pol
        rcases hp with ⟨u, hu⟩
        rcases hq_pol with ⟨v, hv⟩
        have h1 : (⟨p, 0⟩ : CoordRing45 (ZMod q)) = ⟨d, 0⟩ * (⟨u, 0⟩ * ⟨a₃, 0⟩) := by
          apply QuadraticAlgebra.ext
          · simp only [QuadraticAlgebra.re_mul, mul_zero, add_zero]
            linear_combination hu
          · simp only [QuadraticAlgebra.im_mul, mul_zero, zero_mul, add_zero]
        have h2 : (⟨q_pol, 0⟩ : CoordRing45 (ZMod q)) * ⟨-b₀, 1⟩ =
            ⟨d, 0⟩ * (⟨v, 0⟩ * ⟨-b₀, 1⟩) := by
          apply QuadraticAlgebra.ext
          · simp only [QuadraticAlgebra.re_mul, mul_zero]
            linear_combination (-b₀) * hv
          · simp only [QuadraticAlgebra.im_mul, mul_zero, zero_mul, add_zero, mul_one]
            linear_combination hv
        rw [h1, h2]
        exact Ideal.add_mem _
          (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))))
          (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
            (Ideal.mul_mem_left _ _
              (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
      have hIJ : I_comp ≤ J_comp := by
        dsimp only [I_comp, j45MumfordIdeal]
        rw [Ideal.span_mul_span, Ideal.span_le]
        rintro _ ⟨x, hx, y, hy, rfl⟩
        dsimp only
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · have h1 : (⟨a₁, 0⟩ : CoordRing45 (ZMod q)) * ⟨a₂, 0⟩ =
              ⟨d, 0⟩ * (⟨d, 0⟩ * ⟨a₃, 0⟩) := by
            apply QuadraticAlgebra.ext
            · simp only [QuadraticAlgebra.re_mul, mul_zero, add_zero]
              linear_combination -ha3_mul
            · simp only [QuadraticAlgebra.im_mul, mul_zero, zero_mul, add_zero]
          rw [h1]
          exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        · have h2 : (⟨a₁, 0⟩ : CoordRing45 (ZMod q)) * ⟨-b₂, 1⟩ =
              ⟨a₁ * (b₀ - b₂), 0⟩ + ⟨a₁, 0⟩ * ⟨-b₀, 1⟩ := by
            apply QuadraticAlgebra.ext
            · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, mul_zero]
              ring
            · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, mul_zero, zero_mul,
                add_zero, zero_add]
          rw [h2]; exact hmem_J _ _ hda3_dvd_a1 hd_a1
        · have h3 : (⟨-b₁, 1⟩ : CoordRing45 (ZMod q)) * ⟨a₂, 0⟩ =
              ⟨a₂ * (b₀ - b₁), 0⟩ + ⟨a₂, 0⟩ * ⟨-b₀, 1⟩ := by
            apply QuadraticAlgebra.ext
            · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, mul_zero, add_zero]
              ring
            · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, mul_zero, zero_mul,
                add_zero, zero_add]
              ring
          rw [h3]; exact hmem_J _ _ hda3_dvd_a2 hd_a2
        · have h4 : (⟨-b₁, 1⟩ : CoordRing45 (ZMod q)) * ⟨-b₂, 1⟩ =
              ⟨F + b₁ * b₂ - (b₁ + b₂) * b₀, 0⟩ + ⟨-(b₁ + b₂), 0⟩ * ⟨-b₀, 1⟩ := by
            apply QuadraticAlgebra.ext
            · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, mul_zero]
              ring
            · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, mul_zero, zero_mul,
                add_zero, zero_add]
              ring
          rw [h4]; exact hmem_J _ _ hda3_dvd_rem (dvd_neg.mpr hd_b12)
      have hc_ne : (⟨a₁ * a₂, 0⟩ : CoordRing45 (ZMod q)) ≠ 0 :=
        fun h0 => (mul_ne_zero hred₁.1.ne_zero hred₂.1.ne_zero) (congrArg QuadraticAlgebra.re h0)
      have hI_conj : I_comp * Ideal.map σ I_comp = Ideal.span {(⟨a₁ * a₂,
          0⟩ : CoordRing45 (ZMod q))} := by
        dsimp only [I_comp]
        rw [Ideal.map_mul, hmap_mum, hmap_mum, hreassoc_ideal,
          h_mum.2.2.1 a₁ b₁ hred₁.1 hred₁.2.2.2, h_mum.2.2.1 a₂ b₂ hred₂.1 hred₂.2.2.2,
          Ideal.span_singleton_mul_span_singleton]
        have hprod : (⟨a₁, 0⟩ : CoordRing45 (ZMod q)) * ⟨a₂, 0⟩ = ⟨a₁ * a₂, 0⟩ := by
          apply QuadraticAlgebra.ext
          · simp only [QuadraticAlgebra.re_mul, mul_zero, add_zero]
          · simp only [QuadraticAlgebra.im_mul, mul_zero, zero_mul, add_zero]
        rw [hprod]
      have hJ_conj : J_comp * Ideal.map σ J_comp = Ideal.span {(⟨a₁ * a₂,
          0⟩ : CoordRing45 (ZMod q))} := by
        dsimp only [J_comp]
        rw [Ideal.map_mul, hmap_mum, Ideal.map_span, Set.image_singleton, hσ_re0 d, hreassoc_ideal,
          Ideal.span_singleton_mul_span_singleton,
          h_mum.2.2.1 a₃ b₀ ha3_monic ha3_dvd_Fb0, Ideal.span_singleton_mul_span_singleton]
        have hprod : (⟨d, 0⟩ : CoordRing45 (ZMod q)) * ⟨d, 0⟩ * ⟨a₃, 0⟩ = ⟨a₁ * a₂, 0⟩ := by
          apply QuadraticAlgebra.ext
          · simp only [QuadraticAlgebra.re_mul, mul_zero, add_zero]
            linear_combination ha3_mul
          · simp only [QuadraticAlgebra.im_mul, mul_zero, zero_mul, add_zero]
        rw [hprod]
      exact hconj_eq I_comp J_comp ⟨a₁ * a₂, 0⟩ hc_ne hIJ hI_conj hJ_conj
    rcases hcl₁ with ⟨U₁, hU₁_coe, hD₁⟩
    rcases hcl₂ with ⟨U₂, hU₂_coe, hD₂⟩
    rcases hunit_of_mum a₃ b₃ ha3_monic ha3_dvd_Fb3 with ⟨U₃, hU₃_coe⟩
    have hd_el_ne : (⟨d, 0⟩ : CoordRing45 (ZMod q)) ≠ 0 :=
      fun h0 => hd_monic.ne_zero (congrArg QuadraticAlgebra.re h0)
    rcases hunit_of_span ⟨d, 0⟩ hd_el_ne with ⟨Ud, hUd_coe, hUd_mk⟩
    have hU12_val : ((U₁ * U₂ : (FractionalIdeal S K)ˣ) : FractionalIdeal S K) =
        ((Ud * U₃ : (FractionalIdeal S K)ˣ) : FractionalIdeal S K) := by
      rw [hval_mul, hval_mul, hU₁_coe, hU₂_coe, hUd_coe, hU₃_coe,
        ← FractionalIdeal.coeIdeal_mul, ← FractionalIdeal.coeIdeal_mul, hcomp_ideal]
    have hU12_eq : U₁ * U₂ = Ud * U₃ := hunits_ext (U₁ * U₂) (Ud * U₃) hU12_val
    have hD12_eq : D₁ + D₂ = Additive.ofMul (ClassGroup.mk K U₃) := by
      rw [hD₁, hD₂, ← ofMul_mul, ← map_mul, hU12_eq, map_mul, hUd_mk, one_mul]
    exact ⟨ha3_deg_le4, ha3_dvd_Fb3, ⟨U₃, hU₃_coe, hD12_eq⟩⟩
  have h_cantor_red : ∀ (a₃ b₃ qRaw a' b' k' : Polynomial (ZMod q)) (D : J45 (ZMod q)),
      a₃.Monic → 3 ≤ a₃.natDegree → a₃.natDegree ≤ 4 →
      b₃.degree < a₃.degree → a₃ ∣ curvePoly45 (ZMod q) - b₃ ^ 2 →
      j45ClassOfIdeal D (j45MumfordIdeal a₃ b₃) →
      curvePoly45 (ZMod q) - b₃ ^ 2 = a₃ * qRaw →
      a'.Monic → a' = Polynomial.C qRaw.leadingCoeff⁻¹ * qRaw →
      b'.degree < a'.degree → -b' - b₃ = a' * k' →
      IsReducedMumford45 a' b' ∧ j45ClassOfIdeal D (j45MumfordIdeal a' b') := by
    intro a₃ b₃ qRaw a' b' k' D
      ha3_monic ha3_deg_ge3 ha3_deg_le4 hb3_deg ha3_dvd_Fb3 hcl3 hqRaw_mul ha'_monic ha'_scale
        hb'_deg hb'_cong
    set F := curvePoly45 (ZMod q)
    have hFb3_ne_and_deg : F - b₃ ^ 2 ≠ 0 ∧ (F - b₃ ^ 2).natDegree ≤ a₃.natDegree + 2 := by
      by_cases hb3_0 : b₃ = 0
      · rw [hb3_0, zero_pow (by norm_num : 2 ≠ 0), sub_zero]
        refine ⟨fun h0 => by rw [h0, Polynomial.natDegree_zero] at hdegF; omega, by omega⟩
      · have hb3_lt : b₃.natDegree < a₃.natDegree := by
          rw [Polynomial.degree_eq_natDegree hb3_0,
              Polynomial.degree_eq_natDegree ha3_monic.ne_zero] at hb3_deg
          exact WithBot.coe_lt_coe.mp hb3_deg
        have hb3sq_deg : (b₃ ^ 2).natDegree = 2 * b₃.natDegree := Polynomial.natDegree_pow b₃ 2
        by_cases hcmp : 2 * b₃.natDegree < 5
        · have hlt : (b₃ ^ 2).natDegree < F.natDegree := by omega
          have hdeg : (F - b₃ ^ 2).natDegree = 5 := by
            rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hdegF]
          exact ⟨fun h0 => by rw [h0, Polynomial.natDegree_zero] at hdeg; omega, by omega⟩
        · have hgt : F.natDegree < (b₃ ^ 2).natDegree := by omega
          have hdeg : (F - b₃ ^ 2).natDegree = 2 * b₃.natDegree := by
            rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt hgt, hb3sq_deg]
          exact ⟨fun h0 => by rw [h0, Polynomial.natDegree_zero] at hdeg; omega, by omega⟩
    have hqRaw_ne : qRaw ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hqRaw_mul
      exact hFb3_ne_and_deg.1 hqRaw_mul
    set lam : ZMod q := qRaw.leadingCoeff
    have hlam_ne : lam ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hqRaw_ne
    have hFb3_fac : F - b₃ ^ 2 = Polynomial.C lam * (a₃ * a') := by
      rw [hqRaw_mul, ha'_scale]
      have hinv : Polynomial.C lam * Polynomial.C lam⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hlam_ne, map_one]
      linear_combination -(a₃ * qRaw) * hinv
    have ha'_deg_le2 : a'.natDegree ≤ 2 := by
      have h1 : a'.natDegree = qRaw.natDegree := by
        rw [ha'_scale, Polynomial.natDegree_C_mul (inv_ne_zero hlam_ne)]
      have h2 : a₃.natDegree + qRaw.natDegree = (F - b₃ ^ 2).natDegree := by
        rw [← Polynomial.natDegree_mul ha3_monic.ne_zero hqRaw_ne, ← hqRaw_mul]
      omega
    have ha'_dvd_Fb3 : a' ∣ F - b₃ ^ 2 := ⟨Polynomial.C lam * a₃, by linear_combination hFb3_fac⟩
    have ha'_dvd_Fb' : a' ∣ F - b' ^ 2 := by
      rcases ha'_dvd_Fb3 with ⟨w, hw⟩
      refine ⟨w + k' * (b' - b₃), ?_⟩
      linear_combination hw + (b' - b₃) * hb'_cong
    have hred' : IsReducedMumford45 a' b' := ⟨ha'_monic, ha'_deg_le2, hb'_deg, ha'_dvd_Fb'⟩
    have hred_ideal : j45MumfordIdeal a₃ b₃ * j45MumfordIdeal a' (-b') =
        Ideal.span {(⟨-b₃, 1⟩ : CoordRing45 (ZMod q))} := by
      rw [hspan_cong a' (-b') b₃ k' hb'_cong]
      let I_red := j45MumfordIdeal a₃ b₃ * j45MumfordIdeal a' b₃
      let J_red := Ideal.span {(⟨-b₃, 1⟩ : CoordRing45 (ZMod q))}
      have hIJ : I_red ≤ J_red := by
        dsimp only [I_red, J_red, j45MumfordIdeal]
        rw [Ideal.span_mul_span, Ideal.span_le]
        rintro _ ⟨x, hx, y, hy, rfl⟩
        dsimp only
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · have h1 : (⟨a₃, 0⟩ : CoordRing45 (ZMod q)) * ⟨a', 0⟩ =
              ⟨Polynomial.C lam⁻¹ * b₃, Polynomial.C lam⁻¹⟩ * ⟨-b₃, 1⟩ := by
            apply QuadraticAlgebra.ext
            · simp only [QuadraticAlgebra.re_mul, mul_zero, add_zero, mul_one]
              have hinv : Polynomial.C lam⁻¹ * Polynomial.C lam = 1 := by
                rw [← map_mul, inv_mul_cancel₀ hlam_ne, map_one]
              change a₃ * a' = Polynomial.C lam⁻¹ * b₃ * -b₃ + F * Polynomial.C lam⁻¹
              linear_combination -(Polynomial.C lam⁻¹) * hFb3_fac - (a₃ * a') * hinv
            · simp only [QuadraticAlgebra.im_mul, mul_zero, zero_mul, add_zero]
              ring
          rw [h1]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
        · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
      have hc_ne : (⟨a₃ * a', 0⟩ : CoordRing45 (ZMod q)) ≠ 0 :=
        fun h0 => (mul_ne_zero ha3_monic.ne_zero ha'_monic.ne_zero) (congrArg QuadraticAlgebra.re
          h0)
      have hI_conj : I_red * Ideal.map σ I_red = Ideal.span {(⟨a₃ * a',
          0⟩ : CoordRing45 (ZMod q))} := by
        dsimp only [I_red]
        rw [Ideal.map_mul, hmap_mum, hmap_mum, hreassoc_ideal,
          h_mum.2.2.1 a₃ b₃ ha3_monic ha3_dvd_Fb3, h_mum.2.2.1 a' b₃ ha'_monic ha'_dvd_Fb3,
          Ideal.span_singleton_mul_span_singleton]
        have hprod : (⟨a₃, 0⟩ : CoordRing45 (ZMod q)) * ⟨a', 0⟩ = ⟨a₃ * a', 0⟩ := by
          apply QuadraticAlgebra.ext
          · simp only [QuadraticAlgebra.re_mul, mul_zero, add_zero]
          · simp only [QuadraticAlgebra.im_mul, mul_zero, zero_mul, add_zero]
        rw [hprod]
      have hJ_conj : J_red * Ideal.map σ J_red = Ideal.span {(⟨a₃ * a',
          0⟩ : CoordRing45 (ZMod q))} := by
        dsimp only [J_red]
        rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_mul_span_singleton]
        have hmul_eq : (⟨-b₃, 1⟩ : CoordRing45 (ZMod q)) * σ ⟨-b₃, 1⟩ =
            ⟨-Polynomial.C lam, 0⟩ * ⟨a₃ * a', 0⟩ := by
          apply QuadraticAlgebra.ext
          · simp only [σ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
              QuadraticAlgebra.re_mul, mul_zero, add_zero, mul_neg, mul_one, neg_mul, neg_neg]
            change b₃ * b₃ + -F = -(Polynomial.C lam * (a₃ * a'))
            linear_combination -hFb3_fac
          · simp only [σ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
              QuadraticAlgebra.im_mul, mul_zero, zero_mul, add_zero]
            ring
        rw [hmul_eq]
        have hu_lam : IsUnit (⟨-Polynomial.C lam, 0⟩ : CoordRing45 (ZMod q)) := by
          refine ⟨⟨⟨-Polynomial.C lam, 0⟩, ⟨-Polynomial.C lam⁻¹, 0⟩, ?_, ?_⟩, rfl⟩
          · apply QuadraticAlgebra.ext
            · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one, neg_mul, mul_neg,
                neg_neg, mul_zero, add_zero]
              rw [← map_mul, mul_inv_cancel₀ hlam_ne, map_one]
            · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one, mul_zero, zero_mul,
                add_zero]
          · apply QuadraticAlgebra.ext
            · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one, neg_mul, mul_neg,
                neg_neg, mul_zero, add_zero]
              rw [← map_mul, inv_mul_cancel₀ hlam_ne, map_one]
            · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one, mul_zero, zero_mul,
                add_zero]
        exact hspan_unit_eq ⟨a₃ * a', 0⟩ ⟨-Polynomial.C lam, 0⟩ hu_lam
      exact hconj_eq I_red J_red ⟨a₃ * a', 0⟩ hc_ne hIJ hI_conj hJ_conj
    rcases hcl3 with ⟨U₃, hU₃_coe, hD3⟩
    rcases hunit_of_mum a' b' ha'_monic ha'_dvd_Fb' with ⟨U', hU'_coe⟩
    have ha'_dvd_Fnegb' : a' ∣ F - (-b') ^ 2 := by simpa [neg_sq] using ha'_dvd_Fb'
    rcases hunit_of_mum a' (-b') ha'_monic ha'_dvd_Fnegb' with ⟨U'_neg, hU'_neg_coe⟩
    have hb3_el_ne : (⟨-b₃, 1⟩ : CoordRing45 (ZMod q)) ≠ 0 :=
      fun h0 => one_ne_zero (congrArg QuadraticAlgebra.im h0)
    have ha'_el_ne : (⟨a', 0⟩ : CoordRing45 (ZMod q)) ≠ 0 :=
      fun h0 => ha'_monic.ne_zero (congrArg QuadraticAlgebra.re h0)
    have hmk_3 : ClassGroup.mk K (U₃ * U'_neg) = 1 := by
      have hcoe : ((U₃ * U'_neg : (FractionalIdeal S K)ˣ) : FractionalIdeal S K) =
          ((Ideal.span {(⟨-b₃, 1⟩ : CoordRing45 (ZMod q))} : Ideal (CoordRing45 (ZMod q))) :
            FractionalIdeal S K) := by
        rw [hval_mul, hU₃_coe, hU'_neg_coe, ← FractionalIdeal.coeIdeal_mul, hred_ideal]
      exact (ClassGroup.mk_eq_one_of_coe_ideal hcoe).mpr ⟨⟨-b₃, 1⟩, hb3_el_ne, rfl⟩
    have hmk_p : ClassGroup.mk K (U' * U'_neg) = 1 := by
      have hcoe : ((U' * U'_neg : (FractionalIdeal S K)ˣ) : FractionalIdeal S K) =
          ((Ideal.span {(⟨a', 0⟩ : CoordRing45 (ZMod q))} : Ideal (CoordRing45 (ZMod q))) :
            FractionalIdeal S K) := by
        rw [hval_mul, hU'_coe, hU'_neg_coe, ← FractionalIdeal.coeIdeal_mul,
          h_mum.2.2.1 a' b' ha'_monic ha'_dvd_Fb']
      exact (ClassGroup.mk_eq_one_of_coe_ideal hcoe).mpr ⟨⟨a', 0⟩, ha'_el_ne, rfl⟩
    have hmk_eq : ClassGroup.mk K U₃ = ClassGroup.mk K U' := by
      rw [map_mul] at hmk_3 hmk_p
      exact mul_right_cancel (hmk_3.trans hmk_p.symm)
    exact ⟨hred', ⟨U', hU'_coe, hD3.trans (congrArg Additive.ofMul hmk_eq)⟩⟩
  have hbez_comb : ∀ a₁ a₂ b₁ b₂ d₁ e₁ e₂ d c₁ c₂ : Polynomial (ZMod q),
      d₁ = e₁ * a₁ + e₂ * a₂ → d = c₁ * d₁ + c₂ * (b₁ + b₂) →
      (c₁ * e₁) * a₁ + (c₁ * e₂) * a₂ + c₂ * (b₁ + b₂) = d :=
    fun _ _ _ _ _ _ _ _ c₁ _ h1 h2 => by linear_combination -h2 - c₁ * h1
  have hb12F_lem : ∀ a₁ b₁ b₂ q₁ F : Polynomial (ZMod q),
      F - b₁ ^ 2 = a₁ * q₁ → b₁ * b₂ + F = b₁ * (b₁ + b₂) + a₁ * q₁ :=
    fun _ _ _ _ _ h => by linear_combination h
  have hsub_of_add : ∀ x y z : Polynomial (ZMod q), x = y + z → x - z = y :=
    fun _ _ _ h => by linear_combination h
  have hneg_sub_of_add : ∀ x y z : Polynomial (ZMod q), -x = y + z → -z - x = y :=
    fun _ _ _ h => by linear_combination h
  have h_red_unfold : ∀ (a₃L b₃L : List (ZMod q)) (P : List (ZMod q) × List (ZMod q) → Prop),
      (∀ qRawL a'L b'L : List (ZMod q),
        qRawL = (lPoly45DivMod (lPoly45Sub (lPoly45CurveF q) (lPoly45Mul b₃L b₃L)) a₃L).1 →
        a'L = lPoly45Monic qRawL →
        b'L = (lPoly45DivMod (lPoly45Neg b₃L) a'L).2 →
        P (a'L, b'L)) →
      P (let a' :=
        lPoly45Monic (lPoly45DivMod (lPoly45Sub (lPoly45CurveF q) (lPoly45Mul b₃L b₃L)) a₃L).1
         let b' := (lPoly45DivMod (lPoly45Neg b₃L) a').2
         (a', b')) := by
    intro a₃L b₃L P h
    let qRawL := (lPoly45DivMod (lPoly45Sub (lPoly45CurveF q) (lPoly45Mul b₃L b₃L)) a₃L).1
    let a'L := lPoly45Monic qRawL
    let b'L := (lPoly45DivMod (lPoly45Neg b₃L) a'L).2
    exact h qRawL a'L b'L rfl rfl rfl
  have h_step_red : ∀ (a₃L b₃L : List (ZMod q)) (D : J45 (ZMod q)),
      lPoly45Norm a₃L = a₃L → (toP a₃L).Monic → (toP a₃L).natDegree ≤ 4 →
      (toP b₃L).degree < (toP a₃L).degree → toP a₃L ∣ curvePoly45 (ZMod q) - toP b₃L ^ 2 →
      j45ClassOfIdeal D (j45MumfordIdeal (toP a₃L) (toP b₃L)) →
      let P : List (ZMod q) × List (ZMod q) → Prop := fun res =>
        IsReducedMumford45 (toP res.1) (toP res.2) ∧
        j45ClassOfIdeal D (j45MumfordIdeal (toP res.1) (toP res.2))
      P (if a₃L.length ≤ 3 then (a₃L, b₃L) else
        let a' :=
            lPoly45Monic (lPoly45DivMod (lPoly45Sub (lPoly45CurveF q) (lPoly45Mul b₃L b₃L)) a₃L).1
        let b' := (lPoly45DivMod (lPoly45Neg b₃L) a').2
        (a', b')) := by
    intro a₃L b₃L D ha3_norm ha3_monic ha3_le4 hb3_deg ha3_dvd_Fb3 hcl3
    set P : List (ZMod q) × List (ZMod q) → Prop := fun res =>
      IsReducedMumford45 (toP res.1) (toP res.2) ∧
      j45ClassOfIdeal D (j45MumfordIdeal (toP res.1) (toP res.2))
    have ha3_neL : a₃L ≠ [] := fun h0 => ha3_monic.ne_zero (by rw [h0]; rfl)
    rcases hnorm_lead_deg a₃L ha3_norm ha3_neL with ⟨_, ha3_len, _⟩
    split_ifs with hlen3
    · dsimp only [P]
      exact ⟨⟨ha3_monic, by omega, hb3_deg, ha3_dvd_Fb3⟩, hcl3⟩
    · refine h_red_unfold a₃L b₃L P fun qRawL a'L b'L hqRawL ha'L hb'L => ?_
      have hnum_top : toP (lPoly45Sub (lPoly45CurveF q) (lPoly45Mul b₃L b₃L)) =
          curvePoly45 (ZMod q) - toP b₃L ^ 2 := by
        rw [htop_sub, htop_curveF, htop_mul, sq]
      have hqRaw_mul : curvePoly45 (ZMod q) - toP b₃L ^ 2 = toP a₃L * toP qRawL := by
        rw [hqRawL, ← hnum_top]
        exact hdivMod_exact _ a₃L ha3_monic.ne_zero (hnum_top.symm ▸ ha3_dvd_Fb3)
      have hqRaw_ne : toP qRawL ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hqRaw_mul
        have hFeq : curvePoly45 (ZMod q) = toP b₃L ^ 2 := sub_eq_zero.mp hqRaw_mul
        have h5eq : 5 = 2 * (toP b₃L).natDegree := by
          rw [← hdegF, hFeq, Polynomial.natDegree_pow]
        omega
      rcases htop_monic qRawL hqRaw_ne with ⟨ha'_monic, ha'_scale, _⟩
      rw [← ha'L] at ha'_monic ha'_scale
      rcases hdivMod (lPoly45Neg b₃L) a'L ha'_monic.ne_zero with ⟨_, hb'_eq, _, hb'_deg⟩
      rw [← hb'L, htop_neg] at hb'_eq
      rw [← hb'L] at hb'_deg
      have hb'_cong : -toP b'L - toP b₃L = toP a'L * toP (lPoly45DivMod (lPoly45Neg b₃L) a'L).1 :=
        hneg_sub_of_add _ _ _ hb'_eq
      dsimp only [P]
      exact h_cantor_red (toP a₃L) (toP b₃L) (toP qRawL) (toP a'L) (toP b'L)
        (toP (lPoly45DivMod (lPoly45Neg b₃L) a'L).1)
        D ha3_monic (by omega) ha3_le4 hb3_deg ha3_dvd_Fb3 hcl3 hqRaw_mul
        ha'_monic ha'_scale hb'_deg hb'_cong
  have h_cantor_unfold : ∀ (p₁ p₂ : List (ZMod q) × List (ZMod q))
      (P : List (ZMod q) × List (ZMod q) → Prop),
      (∀ (a₁ b₁ a₂ b₂ : List (ZMod q))
         (g₁ : List (ZMod q) × List (ZMod q) × List (ZMod q))
         (d₁ e₁ e₂ : List (ZMod q))
         (g₂ : List (ZMod q) × List (ZMod q) × List (ZMod q))
         (d c₁ c₂ s₁ s₂ s₃ a₃ bNum b₃ : List (ZMod q)),
         a₁ = lPoly45Norm p₁.1 →
         b₁ = lPoly45Norm p₁.2 →
         a₂ = lPoly45Norm p₂.1 →
         b₂ = lPoly45Norm p₂.2 →
         g₁ = lPoly45Xgcd a₁ a₂ →
         d₁ = g₁.1 → e₁ = g₁.2.1 → e₂ = g₁.2.2 →
         g₂ = lPoly45Xgcd d₁ (lPoly45Add b₁ b₂) →
         d = g₂.1 → c₁ = g₂.2.1 → c₂ = g₂.2.2 →
         s₁ = lPoly45Mul c₁ e₁ →
         s₂ = lPoly45Mul c₁ e₂ →
         s₃ = c₂ →
         a₃ = lPoly45Monic (lPoly45DivMod (lPoly45Mul a₁ a₂) (lPoly45Mul d d)).1 →
         bNum = lPoly45Add
           (lPoly45Add (lPoly45Mul (lPoly45Mul s₁ a₁) b₂) (lPoly45Mul (lPoly45Mul s₂ a₂) b₁))
           (lPoly45Mul s₃ (lPoly45Add (lPoly45Mul b₁ b₂) (lPoly45CurveF q))) →
         b₃ = (lPoly45DivMod (lPoly45DivMod bNum d).1 a₃).2 →
         P (if a₃.length ≤ 3 then (a₃, b₃) else
             let a' :=
                 lPoly45Monic (lPoly45DivMod (lPoly45Sub (lPoly45CurveF q) (lPoly45Mul b₃ b₃)) a₃).1
             let b' := (lPoly45DivMod (lPoly45Neg b₃) a').2
             (a', b'))) →
      P (lPoly45CantorAdd q p₁ p₂) := by
    intro p₁ p₂ P h
    let a₁ := lPoly45Norm p₁.1
    let b₁ := lPoly45Norm p₁.2
    let a₂ := lPoly45Norm p₂.1
    let b₂ := lPoly45Norm p₂.2
    let g₁ := lPoly45Xgcd a₁ a₂
    let d₁ := g₁.1
    let e₁ := g₁.2.1
    let e₂ := g₁.2.2
    let g₂ := lPoly45Xgcd d₁ (lPoly45Add b₁ b₂)
    let d := g₂.1
    let c₁ := g₂.2.1
    let c₂ := g₂.2.2
    let s₁ := lPoly45Mul c₁ e₁
    let s₂ := lPoly45Mul c₁ e₂
    let s₃ := c₂
    let a₃ := lPoly45Monic (lPoly45DivMod (lPoly45Mul a₁ a₂) (lPoly45Mul d d)).1
    let bNum :=
      lPoly45Add
        (lPoly45Add (lPoly45Mul (lPoly45Mul s₁ a₁) b₂) (lPoly45Mul (lPoly45Mul s₂ a₂) b₁))
        (lPoly45Mul s₃ (lPoly45Add (lPoly45Mul b₁ b₂) (lPoly45CurveF q)))
    let b₃ := (lPoly45DivMod (lPoly45DivMod bNum d).1 a₃).2
    exact h a₁ b₁ a₂ b₂ g₁ d₁ e₁ e₂ g₂ d c₁ c₂ s₁ s₂ s₃ a₃ bNum b₃
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro p₁ p₂ D₁ D₂ hred₁ hred₂ hcl₁ hcl₂
  let P : List (ZMod q) × List (ZMod q) → Prop := fun res =>
    IsReducedMumford45 (toP res.1) (toP res.2) ∧
    j45ClassOfIdeal (D₁ + D₂) (j45MumfordIdeal (toP res.1) (toP res.2))
  change P (lPoly45CantorAdd q p₁ p₂)
  refine h_cantor_unfold p₁ p₂ P fun a₁ b₁ a₂ b₂ g₁ d₁ e₁ e₂ g₂ d c₁ c₂ s₁ s₂ s₃ a₃ bNum b₃
    ha₁ hb₁ ha₂ hb₂ hg₁ hd₁ he₁ he₂ hg₂ hd hc₁ hc₂ hs₁ hs₂ hs₃ ha₃ hbNum hb₃ => ?_
  have hred₁' : IsReducedMumford45 (toP a₁) (toP b₁) := by
    rw [ha₁, hb₁, htop_norm, htop_norm]; exact hred₁
  have hred₂' : IsReducedMumford45 (toP a₂) (toP b₂) := by
    rw [ha₂, hb₂, htop_norm, htop_norm]; exact hred₂
  have hcl₁' : j45ClassOfIdeal D₁ (j45MumfordIdeal (toP a₁) (toP b₁)) := by
    rw [ha₁, hb₁, htop_norm, htop_norm]; exact hcl₁
  have hcl₂' : j45ClassOfIdeal D₂ (j45MumfordIdeal (toP a₂) (toP b₂)) := by
    rw [ha₂, hb₂, htop_norm, htop_norm]; exact hcl₂
  rcases hxgcd a₁ a₂ hred₁'.1.ne_zero with ⟨_, hd₁_monic, hd₁_bez, hd₁_a1, hd₁_a2⟩
  rw [← hg₁, ← hd₁] at hd₁_monic hd₁_a1 hd₁_a2
  rw [← hg₁, ← hd₁, ← he₁, ← he₂] at hd₁_bez
  rcases hxgcd d₁ (lPoly45Add b₁ b₂) hd₁_monic.ne_zero with ⟨_, hd_monic, hd_bez, hd_d1, hd_b12⟩
  rw [← hg₂, ← hd, ← hc₁, ← hc₂, htop_add] at hd_bez
  rw [← hg₂, ← hd, htop_add] at hd_b12
  rw [← hg₂, ← hd] at hd_monic hd_d1
  have hs1_top : toP s₁ = toP c₁ * toP e₁ := by rw [hs₁, htop_mul]
  have hs2_top : toP s₂ = toP c₁ * toP e₂ := by rw [hs₂, htop_mul]
  have hd_a1 : toP d ∣ toP a₁ := dvd_trans hd_d1 hd₁_a1
  have hd_a2 : toP d ∣ toP a₂ := dvd_trans hd_d1 hd₁_a2
  have hbez : toP s₁ * toP a₁ + toP s₂ * toP a₂ + toP s₃ * (toP b₁ + toP b₂) = toP d := by
    rw [hs1_top, hs2_top, hs₃]
    exact hbez_comb _ _ _ _ _ _ _ _ _ _ hd₁_bez hd_bez
  have hd2_ne : toP (lPoly45Mul d d) ≠ 0 := by
    rw [htop_mul]; exact mul_ne_zero hd_monic.ne_zero hd_monic.ne_zero
  have hd2_dvd : toP (lPoly45Mul d d) ∣ toP (lPoly45Mul a₁ a₂) := by
    rw [htop_mul, htop_mul]; exact mul_dvd_mul hd_a1 hd_a2
  have ha3Raw_eq : toP a₁ * toP a₂ =
      toP d * toP d * toP (lPoly45DivMod (lPoly45Mul a₁ a₂) (lPoly45Mul d d)).1 := by
    have h := hdivMod_exact (lPoly45Mul a₁ a₂) (lPoly45Mul d d) hd2_ne hd2_dvd
    rw [htop_mul, htop_mul] at h
    exact h
  have ha3Raw_monic : (toP (lPoly45DivMod (lPoly45Mul a₁ a₂) (lPoly45Mul d d)).1).Monic := by
    have hlc1 : (toP a₁ * toP a₂).leadingCoeff = 1 := (hred₁'.1.mul hred₂'.1).leadingCoeff
    have hlc2 : (toP d * toP d *
        toP (lPoly45DivMod (lPoly45Mul a₁ a₂) (lPoly45Mul d d)).1).leadingCoeff =
        (toP (lPoly45DivMod (lPoly45Mul a₁ a₂) (lPoly45Mul d d)).1).leadingCoeff := by
      rw [Polynomial.leadingCoeff_mul, (hd_monic.mul hd_monic).leadingCoeff, one_mul]
    rw [Polynomial.Monic.def, ← hlc2, ← ha3Raw_eq, hlc1]
  rcases htop_monic _ ha3Raw_monic.ne_zero with ⟨ha3_monic, ha3_scale, ha3_norm⟩
  rw [← ha₃] at ha3_monic ha3_scale ha3_norm
  have ha3_mul : toP d * toP d * toP a₃ = toP a₁ * toP a₂ := by
    rw [ha3_scale, ha3Raw_monic.leadingCoeff, inv_one, map_one, one_mul, ha3Raw_eq]
  have hbNum_top : toP bNum = toP s₁ * toP a₁ * toP b₂ + toP s₂ * toP a₂ * toP b₁ +
      toP s₃ * (toP b₁ * toP b₂ + curvePoly45 (ZMod q)) := by
    rw [hbNum, htop_add, htop_add, htop_mul, htop_mul, htop_mul, htop_mul, htop_mul,
      htop_add, htop_mul, htop_curveF]
  have hd_dvd_bNum : toP d ∣ toP bNum := by
    rcases hred₁'.2.2.2 with ⟨q₁, hq₁⟩
    have hb12F : toP d ∣ toP b₁ * toP b₂ + curvePoly45 (ZMod q) := by
      rw [hb12F_lem _ _ _ _ _ hq₁]
      exact dvd_add (dvd_mul_of_dvd_right hd_b12 _) (dvd_mul_of_dvd_left hd_a1 _)
    rw [hbNum_top]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd_a1 _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd_a2 _) _)) (dvd_mul_of_dvd_right hb12F _)
  have hb0_mul : toP d * toP (lPoly45DivMod bNum d).1 =
      toP s₁ * toP a₁ * toP b₂ + toP s₂ * toP a₂ * toP b₁ +
        toP s₃ * (toP b₁ * toP b₂ + curvePoly45 (ZMod q)) := by
    rw [← hbNum_top]
    exact (hdivMod_exact bNum d hd_monic.ne_zero hd_dvd_bNum).symm
  rcases hdivMod (lPoly45DivMod bNum d).1 a₃ ha3_monic.ne_zero with ⟨_, hb3_eq, _, hb3_deg⟩
  rw [← hb₃] at hb3_eq hb3_deg
  have hb0_sub_b3 : toP (lPoly45DivMod bNum d).1 - toP b₃ =
      toP a₃ * toP (lPoly45DivMod (lPoly45DivMod bNum d).1 a₃).1 :=
    hsub_of_add _ _ _ hb3_eq
  rcases h_cantor_comp (toP a₁) (toP b₁) (toP a₂) (toP b₂) (toP d)
      (toP s₁) (toP s₂) (toP s₃) (toP a₃) (toP (lPoly45DivMod bNum d).1)
      (toP b₃) (toP (lPoly45DivMod (lPoly45DivMod bNum d).1 a₃).1)
      D₁ D₂ hred₁' hred₂' hcl₁' hcl₂' hd_monic hd_a1 hd_a2 hd_b12 hbez ha3_monic ha3_mul
      hb0_mul hb3_deg hb0_sub_b3 with ⟨ha3_le4, ha3_dvd_Fb3, hcl3⟩
  exact h_step_red a₃ b₃ (D₁ + D₂) ha3_norm ha3_monic ha3_le4 hb3_deg ha3_dvd_Fb3 hcl3

end SingmastersConjecture

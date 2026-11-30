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
public import SingmastersConjecture.FourFive.Jacobian.Kummer.BiquadDegLeOne.DiagAndZero
public import SingmastersConjecture.FourFive.Jacobian.Kummer.BiquadDegLeOne.Deg3CompReduce
public import SingmastersConjecture.FourFive.Jacobian.Kummer.BiquadDegLeOne.Deg1Deg1
public import SingmastersConjecture.FourFive.Jacobian.Kummer.BiquadDegLeOne.Coprime
public import SingmastersConjecture.FourFive.Jacobian.Kummer.BiquadDegLeOne.SharedDistinctScaled
public import SingmastersConjecture.FourFive.Jacobian.Kummer.BiquadDegLeOne.SharedDouble

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 2000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_kummer_biquadratic_deg_le_one (h_mum : J45MumfordRep ℚ)
    (hirred : Irreducible (polyF45 ℚ))
    (h_quartic : ∀ D : J45 ℚ, rkummerQuartic45 (rkummerMap45 h_mum D) = 0)
    (h_zero : ∀ D : J45 ℚ,
      (rkummerMap45 h_mum D = ![0, 0, 0, 1] ∨ rkummerMap45 h_mum D = -![0, 0, 0, 1]) ↔ D = 0)
    (h_neg : ∀ D : J45 ℚ, rkummerMap45 h_mum (-D) = rkummerMap45 h_mum D)
    (h_dup : ∀ D : J45 ℚ,
      rkummerMap45 h_mum ((2 : ℕ) • D) = rkummerPrimDouble45 (rkummerMap45 h_mum D) ∨
      rkummerMap45 h_mum ((2 : ℕ) • D) = -rkummerPrimDouble45 (rkummerMap45 h_mum D))
    (D₁ D₂ : J45 ℚ)
    (hcase : (j45MumfordPair45 h_mum D₁).1.natDegree ≤ 1 ∨
             (j45MumfordPair45 h_mum D₂).1.natDegree ≤ 1 ∨
             D₁ = D₂ ∨ D₁ = -D₂) :
    ∃ lam : ℚ, ∀ i j : Fin 4,
      ((rkummerMap45 h_mum (D₁ + D₂) i : ℚ) * (rkummerMap45 h_mum (D₁ - D₂) j : ℚ) +
       (rkummerMap45 h_mum (D₁ + D₂) j : ℚ) * (rkummerMap45 h_mum (D₁ - D₂) i : ℚ)) =
        2 * lam * rkummerBiquad45 i j
          (fun t => (rkummerMap45 h_mum D₁ t : ℚ))
          (fun t => (rkummerMap45 h_mum D₂ t : ℚ)) := by
  rcases j45_mumford_deg3_comp_and_reduce h_mum with
    ⟨hs2_scale, ⟨hs2_pair, hs2_inj⟩, hs2_comp, hs2_sub, hs2_deg3⟩
  have hSym_symm : ∀ (X Y : Fin 4 → ℚ) (a b c d : Fin 4),
      rkummerSymPair45 Y X a b c d = rkummerSymPair45 X Y a b c d := by
    intro X Y a b c d
    simp only [rkummerSymPair45]
    ring
  have hDiag_symm : ∀ (X Y : Fin 4 → ℚ) (a b : Fin 4),
      rkummerDiagPair45 Y X a b = rkummerDiagPair45 X Y a b := by
    intro X Y a b
    simp only [rkummerDiagPair45]
    ring
  have hSym_scale : ∀ (c₁ c₂ : ℚ) (X Y : Fin 4 → ℚ) (a b c d : Fin 4),
      rkummerSymPair45 (fun t => c₁ * X t) (fun t => c₂ * Y t) a b c d =
        c₁ ^ 2 * c₂ ^ 2 * rkummerSymPair45 X Y a b c d := by
    intro c₁ c₂ X Y a b c d
    simp only [rkummerSymPair45]
    ring
  have hDiag_scale : ∀ (c₁ c₂ : ℚ) (X Y : Fin 4 → ℚ) (a b : Fin 4),
      rkummerDiagPair45 (fun t => c₁ * X t) (fun t => c₂ * Y t) a b =
        c₁ ^ 2 * c₂ ^ 2 * rkummerDiagPair45 X Y a b := by
    intro c₁ c₂ X Y a b
    simp only [rkummerDiagPair45]
    ring
  have hbiquad_symm : ∀ (i j : Fin 4) (X Y : Fin 4 → ℚ),
      rkummerBiquad45 i j Y X = rkummerBiquad45 i j X Y := by
    intro i j X Y
    fin_cases i <;> fin_cases j <;>
      simp only [rkummerBiquad45, rkummerB11_45, rkummerB12_45, rkummerB13_45, rkummerB14_45,
        rkummerB22_45, rkummerB23_45, rkummerB24_45, rkummerB33_45, rkummerB34_45, rkummerB44_45,
        hSym_symm, hDiag_symm]
  have hbiquad_scale : ∀ (i j : Fin 4) (c₁ c₂ : ℚ) (X Y : Fin 4 → ℚ),
      rkummerBiquad45 i j (fun t => c₁ * X t) (fun t => c₂ * Y t) =
        c₁ ^ 2 * c₂ ^ 2 * rkummerBiquad45 i j X Y := by
    intro i j c₁ c₂ X Y
    have hm_push : ∀ (a x : ℚ), (c₁ ^ 2 * c₂ ^ 2) * (a * x) = a * ((c₁ ^ 2 * c₂ ^ 2) * x) :=
      fun a x => by ring
    fin_cases i <;> fin_cases j <;>
      simp only [rkummerBiquad45, rkummerB11_45, rkummerB12_45, rkummerB13_45, rkummerB14_45,
        rkummerB22_45, rkummerB23_45, rkummerB24_45, rkummerB33_45, rkummerB34_45, rkummerB44_45,
        hSym_scale, hDiag_scale, mul_add, mul_sub, hm_push]
  let Target : J45 ℚ → J45 ℚ → Prop := fun A B =>
    ∃ lam : ℚ, ∀ i j : Fin 4,
      ((rkummerMap45 h_mum (A + B) i : ℚ) * (rkummerMap45 h_mum (A - B) j : ℚ) +
       (rkummerMap45 h_mum (A + B) j : ℚ) * (rkummerMap45 h_mum (A - B) i : ℚ)) =
        2 * lam * rkummerBiquad45 i j
          (fun t => (rkummerMap45 h_mum A t : ℚ))
          (fun t => (rkummerMap45 h_mum B t : ℚ))
  have htarget_symm : ∀ A B : J45 ℚ, Target B A → Target A B := by
    rintro A B ⟨lam, hlam⟩
    refine ⟨lam, fun i j => ?_⟩
    have hadd : A + B = B + A := add_comm A B
    have hsub : A - B = -(B - A) := (neg_sub B A).symm
    rw [hadd, hsub, h_neg (B - A), hbiquad_symm i j]
    exact hlam i j
  have htarget_neg_right : ∀ A B : J45 ℚ, Target A (-B) → Target A B := by
    rintro A B ⟨lam, hlam⟩
    refine ⟨lam, fun i j => ?_⟩
    have hadd : A + (-B) = A - B := sub_eq_add_neg A B |>.symm
    have hsub : A - (-B) = A + B := sub_neg_eq_add A B
    have h := hlam i j
    rw [hadd, hsub, h_neg B] at h
    rw [← h]
    ring
  have htarget_of_scaled : ∀ (A B : J45 ℚ) (x y z w : Fin 4 → ℚ)
      (αx αy αz αw lam0 : ℚ),
      αx ≠ 0 → αy ≠ 0 →
      (∀ t : Fin 4, (rkummerMap45 h_mum A t : ℚ) = αx * x t) →
      (∀ t : Fin 4, (rkummerMap45 h_mum B t : ℚ) = αy * y t) →
      (∀ t : Fin 4, (rkummerMap45 h_mum (A + B) t : ℚ) = αz * z t) →
      (∀ t : Fin 4, (rkummerMap45 h_mum (A - B) t : ℚ) = αw * w t) →
      (∀ i j : Fin 4, z i * w j + z j * w i = 2 * lam0 * rkummerBiquad45 i j x y) →
      Target A B := by
    intro A B x y z w αx αy αz αw lam0 hαx hαy hx hy hz hw hid
    refine ⟨(αz * αw * lam0) / (αx ^ 2 * αy ^ 2), fun i j => ?_⟩
    have hx_fun : (fun t => (rkummerMap45 h_mum A t : ℚ)) = fun t => αx * x t := funext hx
    have hy_fun : (fun t => (rkummerMap45 h_mum B t : ℚ)) = fun t => αy * y t := funext hy
    rw [hz i, hw j, hz j, hw i, hx_fun, hy_fun, hbiquad_scale i j αx αy x y]
    have h1 : (αz * z i) * (αw * w j) + (αz * z j) * (αw * w i) =
        αz * αw * (z i * w j + z j * w i) := by ring
    rw [h1, hid i j]
    field_simp [hαx, hαy]
  have hy_ne_zero : ∀ v y : ℚ, y ^ 2 = (curvePoly45 ℚ).eval v → y ≠ 0 := by
    intro v y hy hy0
    rw [hy0, zero_pow (by norm_num)] at hy
    have hev : (curvePoly45 ℚ).eval v = 5 * (polyF45 ℚ).eval v := by
      simp only [curvePoly45, Polynomial.eval_mul, Polynomial.eval_ofNat]
    have hF0 : (polyF45 ℚ).eval v = 0 := by linarith only [hy, hev]
    have hdvd : Polynomial.X - Polynomial.C v ∣ polyF45 ℚ := Polynomial.dvd_iff_isRoot.mpr hF0
    rcases hdvd with ⟨q, hq⟩
    rcases hirred.isUnit_or_isUnit hq with hu | hu
    · have h1 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_X_sub_C] at h1
      omega
    · have hq0 : q ≠ 0 := hu.ne_zero
      have hqdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hfdeg : (polyF45 ℚ).natDegree = 5 := by
        simp only [polyF45]
        compute_degree!
      have hmul := congrArg Polynomial.natDegree hq
      rw [hfdeg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero v) hq0,
        Polynomial.natDegree_X_sub_C, hqdeg] at hmul
      omega
  have hdeg0_eq_zero : ∀ D : J45 ℚ, (j45MumfordPair45 h_mum D).1.natDegree = 0 → D = 0 := by
    intro D h0
    have hrat : rkummerRat45 (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 =
        ![0, 0, 0, 1] := by
      simp only [rkummerRat45, h0, ↓reduceIte]
    have hmap : rkummerMap45 h_mum D = ![0, 0, 0, 1] := by
      have hrat_cast : rkummerRat45 (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 =
          fun i => ((![0, 0, 0, 1] : Fin 4 → ℤ) i : ℚ) := by
        rw [hrat]
        ext i
        fin_cases i <;> rfl
      have hden : ∀ i : Fin 4, ((![0, 0, 0, 1] : Fin 4 → ℤ) i : ℚ).den = 1 := fun i =>
        Rat.den_intCast _
      have hnum : ∀ i : Fin 4, ((![0, 0, 0, 1] : Fin 4 → ℤ) i : ℚ).num =
          (![0, 0, 0, 1] : Fin 4 → ℤ) i := fun i => Rat.num_intCast _
      simp only [rkummerMap45, hrat_cast, rkummerScaleInt45, hden, hnum, mul_one,
        Nat.div_one, Nat.cast_one, show rkummerGcd45 ![0, 0, 0, 1] = 1 by decide,
        one_ne_zero, ↓reduceIte, Int.ediv_one]
    exact (h_zero D).mp (Or.inl hmap)
  have hdeg1_unpack : ∀ (p : Polynomial ℚ × Polynomial ℚ),
      IsReducedMumford45 p.1 p.2 → p.1.natDegree = 1 →
      let u := -p.1.coeff 0
      let y := p.2.coeff 0
      p.1 = Polynomial.X - Polynomial.C u ∧
      p.2 = Polynomial.C y ∧
      y ^ 2 = (curvePoly45 ℚ).eval u ∧
      rkummerRat45 p.1 p.2 = ![0, 1, u, u ^ 2] := by
    intro p hred hdeg1
    dsimp only
    set u : ℚ := -p.1.coeff 0
    set y : ℚ := p.2.coeff 0
    have hp1 : p.1 = Polynomial.X - Polynomial.C u := by
      have h := Polynomial.Monic.eq_X_add_C hred.1 hdeg1
      rw [h]
      simp only [u, Polynomial.C_neg, sub_neg_eq_add]
    have hp2 : p.2 = Polynomial.C y := by
      have hp1_deg : p.1.degree = (1 : ℕ) := by
        rw [Polynomial.degree_eq_natDegree hred.1.ne_zero, hdeg1]
      have hlt : p.2.degree < (1 : ℕ) := by
        rw [← hp1_deg]
        exact hred.2.2.1
      have hcz := (Polynomial.degree_lt_iff_coeff_zero p.2 1).mp hlt
      ext m
      by_cases hm : m = 0
      · subst hm; exact (Polynomial.coeff_C_zero).symm
      · rw [Polynomial.coeff_C, if_neg hm]
        exact hcz m (Nat.pos_of_ne_zero hm)
    have hy : y ^ 2 = (curvePoly45 ℚ).eval u := by
      have hdvd : Polynomial.X - Polynomial.C u ∣ curvePoly45 ℚ - p.2 ^ 2 := by
        rw [← hp1]
        exact hred.2.2.2
      have hroot := Polynomial.dvd_iff_isRoot.mp hdvd
      rw [Polynomial.IsRoot.def, hp2, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_C] at hroot
      linarith only [hroot]
    have hrat : rkummerRat45 p.1 p.2 = ![0, 1, u, u ^ 2] := by
      simp only [rkummerRat45, hdeg1, one_ne_zero, ↓reduceIte, u]
    exact ⟨hp1, hp2, hy, hrat⟩
  have hk_scale : ∀ D : J45 ℚ,
      ∃ α : ℚ, α ≠ 0 ∧ ∀ i : Fin 4,
        (rkummerMap45 h_mum D i : ℚ) =
          α * rkummerRat45 (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 i :=
    fun D => hs2_scale _ (hs2_pair D).2.1
  have hsolve_deg2_le1 : ∀ (A B : J45 ℚ), A ≠ B → A ≠ -B →
      (j45MumfordPair45 h_mum B).1.natDegree ≤ 1 → Target A B := by
    intro A B hAB_ne hAB_neg hB_le1
    set pA := j45MumfordPair45 h_mum A
    set pB := j45MumfordPair45 h_mum B
    have hA_red : IsReducedMumford45 pA.1 pA.2 := (hs2_pair A).1
    have hB_red : IsReducedMumford45 pB.1 pB.2 := (hs2_pair B).1
    by_cases hA_deg0 : pA.1.natDegree = 0
    · exact j45_biquad_diag_and_zero h_mum h_quartic h_zero h_neg h_dup A B
        (Or.inl (hdeg0_eq_zero A hA_deg0))
    by_cases hB_deg0 : pB.1.natDegree = 0
    · exact j45_biquad_diag_and_zero h_mum h_quartic h_zero h_neg h_dup A B
        (Or.inr (Or.inl (hdeg0_eq_zero B hB_deg0)))
    have hB_deg1 : pB.1.natDegree = 1 := by omega
    rcases hdeg1_unpack pB hB_red hB_deg1 with ⟨hpB_1, hpB_2, hy₂, hratB⟩
    set v : ℚ := -pB.1.coeff 0
    set y₂ : ℚ := pB.2.coeff 0
    have hy₂_ne : y₂ ≠ 0 := hy_ne_zero v y₂ hy₂
    have hA_deg_cases : pA.1.natDegree = 1 ∨ pA.1.natDegree = 2 := by
      have := hA_red.2.1
      omega
    rcases hA_deg_cases with hA_deg1 | hA_deg2
    · rcases hdeg1_unpack pA hA_red hA_deg1 with ⟨hpA_1, hpA_2, hy₁, hratA⟩
      set u₁ : ℚ := -pA.1.coeff 0
      set y₁ : ℚ := pA.2.coeff 0
      have huv_ne : u₁ ≠ v := by
        intro huv
        have hy_sq : y₁ ^ 2 = y₂ ^ 2 := by rw [hy₁, huv, hy₂]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with hpos | hneg
        · apply hAB_ne
          apply hs2_inj A B
          exact Prod.ext (by rw [hpA_1, hpB_1, huv]) (by rw [hpA_2, hpB_2, hpos])
        · apply hAB_neg
          apply hs2_inj A (-B)
          have hnegB := (hs2_pair B).2.2
          rw [hnegB]
          exact Prod.ext (by rw [hpA_1, hpB_1, huv])
            (by rw [hpA_2, hpB_2, hneg, map_neg])
      rcases j45_biquad_deg1_deg1_algebra u₁ v y₁ y₂ huv_ne hy₁ hy₂ with
        ⟨⟨hred_p, hred_m⟩, ⟨hdvd1p, hdvd2p, hdvd1m, hdvd2m⟩, hid⟩
      have hpair_add : j45MumfordPair45 h_mum (A + B) =
          ((Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C v),
           Polynomial.C ((y₁ - y₂) / (u₁ - v)) * Polynomial.X +
             Polynomial.C ((u₁ * y₂ - v * y₁) / (u₁ - v))) :=
        hs2_comp A B _ _ hred_p (by rw [hpA_1, hpB_1]) (by rw [hpA_1, hpA_2]; exact hdvd1p)
          (by rw [hpB_1, hpB_2]; exact hdvd2p)
      have hpair_sub : j45MumfordPair45 h_mum (A - B) =
          ((Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C v),
           Polynomial.C ((y₁ + y₂) / (u₁ - v)) * Polynomial.X +
             Polynomial.C ((-u₁ * y₂ - v * y₁) / (u₁ - v))) := by
        rw [sub_eq_add_neg]
        have hnegB := (hs2_pair B).2.2
        exact hs2_comp A (-B) _ _ hred_m
          (by rw [hpA_1, hnegB, hpB_1])
          (by rw [hpA_1, hpA_2]; exact hdvd1m)
          (by rw [hnegB, hpB_1, hpB_2]; exact hdvd2m)
      rcases hk_scale A with ⟨αx, hαx, hx⟩
      rcases hk_scale B with ⟨αy, hαy, hy⟩
      rcases hk_scale (A + B) with ⟨αz, _, hz⟩
      rcases hk_scale (A - B) with ⟨αw, _, hw⟩
      rw [hratA] at hx
      rw [hratB] at hy
      rw [hpair_add] at hz
      rw [hpair_sub] at hw
      dsimp only at hz hw
      have hratA' : rkummerRat45 (Polynomial.X - Polynomial.C u₁) (Polynomial.C y₁) =
          ![0, 1, u₁, u₁ ^ 2] := by
        rw [← hpA_1, ← hpA_2]; exact hratA
      have hratB' : rkummerRat45 (Polynomial.X - Polynomial.C v) (Polynomial.C y₂) =
          ![0, 1, v, v ^ 2] := by
        rw [← hpB_1, ← hpB_2]; exact hratB
      rw [hratA', hratB'] at hid
      exact htarget_of_scaled A B
        ![0, 1, u₁, u₁ ^ 2]
        ![0, 1, v, v ^ 2]
        (rkummerRat45 ((Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C v))
          (Polynomial.C ((y₁ - y₂) / (u₁ - v)) * Polynomial.X +
            Polynomial.C ((u₁ * y₂ - v * y₁) / (u₁ - v))))
        (rkummerRat45 ((Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C v))
          (Polynomial.C ((y₁ + y₂) / (u₁ - v)) * Polynomial.X +
            Polynomial.C ((-u₁ * y₂ - v * y₁) / (u₁ - v))))
        αx αy αz αw (1 / (u₁ - v) ^ 2) hαx hαy hx hy hz hw hid
    · by_cases hav : pA.1.eval v = 0
      · have hpA_quad : pA.1 = Polynomial.X ^ 2 -
            Polynomial.C (-pA.1.coeff 1) * Polynomial.X + Polynomial.C (pA.1.coeff 0) := by
          ext m
          have hlc : pA.1.coeff 2 = 1 := by
            have := hA_red.1.coeff_natDegree
            rwa [hA_deg2] at this
          have hc0 : (Polynomial.X ^ 2 - Polynomial.C (-pA.1.coeff 1) * Polynomial.X +
              Polynomial.C (pA.1.coeff 0) : Polynomial ℚ).coeff m =
              ((if m = 2 then 1 else 0) - if 1 = m then -pA.1.coeff 1 else 0) +
                if m = 0 then pA.1.coeff 0 else 0 := by
            simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
              Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C, mul_ite,
              mul_one, mul_zero]
          rw [hc0]
          rcases eq_or_ne m 0 with rfl | hm0
          · simp only [↓reduceIte, show (0 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 0 by decide,
              sub_zero, zero_add]
          rcases eq_or_ne m 1 with rfl | hm1
          · simp only [↓reduceIte, if_neg hm0, show (1 : ℕ) ≠ 2 by decide, add_zero, zero_sub,
              neg_neg]
          rcases eq_or_ne m 2 with rfl | hm2
          · simp only [↓reduceIte, if_neg hm0, if_neg (Ne.symm hm1), hlc, sub_zero, add_zero]
          · have hdeg2' : pA.1.natDegree = 2 := hA_deg2
            have hz : pA.1.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            simp only [hz, if_neg hm2, if_neg (Ne.symm hm1), if_neg hm0, sub_zero, add_zero]
        let s₁ : ℚ := -pA.1.coeff 1
        let s₂ : ℚ := pA.1.coeff 0
        let u : ℚ := s₁ - v
        have hs2_eq : s₂ = v * u := by
          have hev := hav
          rw [hpA_quad] at hev
          simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hev
          dsimp only [u, s₁, s₂]
          linarith only [hev]
        have hpA_fac : pA.1 = (Polynomial.X - Polynomial.C v) * (Polynomial.X - Polynomial.C u) :=
            by
          rw [hpA_quad]
          change Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ = _
          rw [hs2_eq]
          have hs1_eq : s₁ = v + u := by dsimp only [u, s₁]; ring
          rw [hs1_eq, Polynomial.C_add, Polynomial.C_mul, sq, add_mul, sub_mul, mul_sub, mul_sub,
            mul_comm Polynomial.X (Polynomial.C u)]
          abel
        have hpA_v_sq : (pA.2.eval v) ^ 2 = y₂ ^ 2 := by
          have hdvd_v : Polynomial.X - Polynomial.C v ∣ curvePoly45 ℚ - pA.2 ^ 2 :=
            dvd_trans (⟨Polynomial.X - Polynomial.C u, hpA_fac⟩) hA_red.2.2.2
          have hroot := Polynomial.dvd_iff_isRoot.mp hdvd_v
          rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow] at hroot
          linarith only [hroot, hy₂]
        have hsolve_shared : ∀ (B' : J45 ℚ) (y₂' : ℚ),
            (j45MumfordPair45 h_mum B').1 = Polynomial.X - Polynomial.C v →
            (j45MumfordPair45 h_mum B').2 = Polynomial.C y₂' →
            y₂' ^ 2 = (curvePoly45 ℚ).eval v →
            y₂' ≠ 0 →
            pA.2.eval v = y₂' →
            Target A B' := by
          intro B' y₂' hpB'1 hpB'2 hy₂' hy₂'_ne hb1_v
          by_cases huv : u = v
          · have hpA_sq : pA.1 = (Polynomial.X - Polynomial.C v) ^ 2 := by
              rw [hpA_fac, huv, sq]
            rcases j45_biquad_deg2_deg1_shared_double_algebra pA.1 pA.2 hA_red hA_deg2 v y₂'
                hy₂' hy₂'_ne hpA_sq hb1_v with
              ⟨_, ⟨hd_ne, hA_cub⟩, hH_poly, ⟨hdvd1, hdvd2, hdvdA⟩, ⟨hdvd_b, hmod⟩, hid⟩
            let F_v : ℚ := (curvePoly45 ℚ).eval v
            let F_v' : ℚ := (curvePoly45 ℚ).derivative.eval v
            let F_v'' : ℚ := (curvePoly45 ℚ).derivative.derivative.eval v
            let d_den : ℚ := 8 * y₂' ^ 3
            let H_C : Polynomial ℚ :=
              Polynomial.C (8 * F_v ^ 2) +
              Polynomial.C (4 * F_v * F_v') * (Polynomial.X - Polynomial.C v) +
              Polynomial.C (2 * F_v * F_v'' - F_v' ^ 2) * (Polynomial.X - Polynomial.C v) ^ 2
            let c₂ := H_C.coeff 2
            let c₁ := H_C.coeff 1
            let c₀ := H_C.coeff 0
            let E₁ := 3 * v
            let E₂ := 3 * v ^ 2
            let E₃ := v ^ 3
            let z_vec : Fin 4 → ℚ :=
              ![5 * d_den ^ 2, c₂ ^ 2 - 5 * d_den ^ 2 * E₁,
                -25 * d_den ^ 2 - 2 * c₂ * c₁ - E₁ * (c₂ ^ 2 - 5 * d_den ^ 2 * E₁) -
                  5 * d_den ^ 2 * E₂,
                5 * E₁ * E₂ * d_den ^ 2 - E₂ * c₂ ^ 2 + c₁ ^ 2]
            have hadd := hs2_deg3 A B' (pA.1 * (Polynomial.X - Polynomial.C v)) H_C
              E₁ E₂ E₃ c₂ c₁ c₀ d_den hA_cub hH_poly hd_ne
              (by rw [hpB'1]) hdvd1 (by rw [hpB'1, hpB'2]; exact hdvd2) hdvdA
            have hsub_pair : j45MumfordPair45 h_mum (A - B') =
                (Polynomial.X - Polynomial.C v, Polynomial.C y₂') := by
              have hsub1 := hs2_sub A B' (Polynomial.X - Polynomial.C v)
                (Polynomial.monic_X_sub_C v) (by rw [Polynomial.natDegree_X_sub_C]; omega)
                (by rw [hpB'1, ← sq]; exact hpA_sq)
                (by rw [hpB'1, hpB'2]; exact hdvd_b)
              rw [hmod] at hsub1
              exact hsub1
            rcases hk_scale A with ⟨αx, hαx, hx⟩
            rcases hk_scale B' with ⟨αy, hαy, hy⟩
            rcases hadd with ⟨αz, _, hz⟩
            rcases hk_scale (A - B') with ⟨αw, _, hw⟩
            have hratB' : rkummerRat45 (Polynomial.X - Polynomial.C v) (Polynomial.C y₂') =
                ![0, 1, v, v ^ 2] := by
              simp only [rkummerRat45, Polynomial.natDegree_X_sub_C, one_ne_zero, ↓reduceIte,
                Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
                zero_sub, neg_neg]
            rw [hpB'1, hpB'2, hratB'] at hy
            rw [hsub_pair, hratB'] at hw
            exact htarget_of_scaled A B' (rkummerRat45 pA.1 pA.2) ![0, 1, v, v ^ 2]
              z_vec ![0, 1, v, v ^ 2] αx αy αz αw
              (400 * F_v ^ 2) hαx hαy hx hy hz hw hid
          · rcases j45_biquad_deg2_deg1_shared_distinct_scaled_algebra pA.1 pA.2 hA_red hA_deg2 u v
              y₂'
                huv hy₂' hy₂'_ne hpA_fac hb1_v with
              ⟨_, ⟨hd_ne, hA_cub⟩, hH_poly, ⟨hdvd1, hdvd2, hdvdA⟩, ⟨hdvd_b, hmod⟩, hid⟩
            let y₁ : ℚ := pA.2.eval u
            let F_v : ℚ := (curvePoly45 ℚ).eval v
            let F_v' : ℚ := (curvePoly45 ℚ).derivative.eval v
            let d_den : ℚ := 2 * y₂' * (u - v) ^ 2
            let H_B : Polynomial ℚ :=
              Polynomial.C (2 * F_v * (u - v) ^ 2) +
              Polynomial.C (F_v' * (u - v) ^ 2) * (Polynomial.X - Polynomial.C v) +
              Polynomial.C (2 * y₂' * y₁ - 2 * F_v - F_v' * (u - v)) *
                (Polynomial.X - Polynomial.C v) ^ 2
            let c₂ := H_B.coeff 2
            let c₁ := H_B.coeff 1
            let c₀ := H_B.coeff 0
            let E₁ := u + 2 * v
            let E₂ := 2 * u * v + v ^ 2
            let E₃ := u * v ^ 2
            let z_vec : Fin 4 → ℚ :=
              ![5 * d_den ^ 2, c₂ ^ 2 - 5 * d_den ^ 2 * E₁,
                -25 * d_den ^ 2 - 2 * c₂ * c₁ - E₁ * (c₂ ^ 2 - 5 * d_den ^ 2 * E₁) -
                  5 * d_den ^ 2 * E₂,
                5 * E₁ * E₂ * d_den ^ 2 - E₂ * c₂ ^ 2 + c₁ ^ 2]
            have hadd := hs2_deg3 A B' (pA.1 * (Polynomial.X - Polynomial.C v)) H_B
              E₁ E₂ E₃ c₂ c₁ c₀ d_den hA_cub hH_poly hd_ne
              (by rw [hpB'1]) hdvd1 (by rw [hpB'1, hpB'2]; exact hdvd2) hdvdA
            have hsub_pair : j45MumfordPair45 h_mum (A - B') =
                (Polynomial.X - Polynomial.C u, Polynomial.C y₁) := by
              have hsub1 := hs2_sub A B' (Polynomial.X - Polynomial.C u)
                (Polynomial.monic_X_sub_C u) (by rw [Polynomial.natDegree_X_sub_C]; omega)
                (by rw [hpB'1]; exact hpA_fac)
                (by rw [hpB'1, hpB'2]; exact hdvd_b)
              rw [hmod] at hsub1
              exact hsub1
            rcases hk_scale A with ⟨αx, hαx, hx⟩
            rcases hk_scale B' with ⟨αy, hαy, hy⟩
            rcases hadd with ⟨αz, _, hz⟩
            rcases hk_scale (A - B') with ⟨αw, _, hw⟩
            have hratB' : rkummerRat45 (Polynomial.X - Polynomial.C v) (Polynomial.C y₂') =
                ![0, 1, v, v ^ 2] := by
              simp only [rkummerRat45, Polynomial.natDegree_X_sub_C, one_ne_zero, ↓reduceIte,
                Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
                zero_sub, neg_neg]
            rw [hpB'1, hpB'2, hratB'] at hy
            have hratU : rkummerRat45 (Polynomial.X - Polynomial.C u) (Polynomial.C y₁) =
                ![0, 1, u, u ^ 2] := by
              simp only [rkummerRat45, Polynomial.natDegree_X_sub_C, one_ne_zero, ↓reduceIte,
                Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
                zero_sub, neg_neg]
            rw [hsub_pair, hratU] at hw
            exact htarget_of_scaled A B' (rkummerRat45 pA.1 pA.2) ![0, 1, v, v ^ 2]
              z_vec ![0, 1, u, u ^ 2] αx αy αz αw
              (25 * (u - v) ^ 4) hαx hαy hx hy hz hw hid
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hpA_v_sq with hpos | hneg
        · exact hsolve_shared B y₂ hpB_1 hpB_2 hy₂ hy₂_ne hpos
        · apply htarget_neg_right
          have hnegB := (hs2_pair B).2.2
          refine hsolve_shared (-B) (-y₂)
            (by rw [hnegB]; exact hpB_1)
            (by rw [hnegB, hpB_2, map_neg])
            (by rw [neg_sq]; exact hy₂)
            (neg_ne_zero.mpr hy₂_ne)
            hneg
      · rcases j45_biquad_deg2_deg1_coprime_algebra pA.1 pA.2 hA_red hA_deg2 v y₂ hy₂ hav with
          ⟨hA_cub, ⟨hHp_poly, hHm_poly⟩, ⟨hdvd1p, hdvd2p, hdvdAp⟩,
           ⟨hdvd1m, hdvd2m, hdvdAm⟩, hid⟩
        let s₁ : ℚ := -pA.1.coeff 1
        let s₂ : ℚ := pA.1.coeff 0
        let av : ℚ := pA.1.eval v
        let E₁ : ℚ := s₁ + v
        let E₂ : ℚ := s₂ + s₁ * v
        let E₃ : ℚ := s₂ * v
        let H_p : Polynomial ℚ := Polynomial.C av * pA.2 + Polynomial.C (y₂ - pA.2.eval v) * pA.1
        let H_m : Polynomial ℚ := Polynomial.C av * pA.2 + Polynomial.C (-y₂ - pA.2.eval v) * pA.1
        let c₂p := H_p.coeff 2
        let c₁p := H_p.coeff 1
        let c₀p := H_p.coeff 0
        let c₂m := H_m.coeff 2
        let c₁m := H_m.coeff 1
        let c₀m := H_m.coeff 0
        let z_vec : Fin 4 → ℚ :=
          ![5 * av ^ 2, c₂p ^ 2 - 5 * av ^ 2 * E₁,
            -25 * av ^ 2 - 2 * c₂p * c₁p - E₁ * (c₂p ^ 2 - 5 * av ^ 2 * E₁) - 5 * av ^ 2 * E₂,
            5 * E₁ * E₂ * av ^ 2 - E₂ * c₂p ^ 2 + c₁p ^ 2]
        let w_vec : Fin 4 → ℚ :=
          ![5 * av ^ 2, c₂m ^ 2 - 5 * av ^ 2 * E₁,
            -25 * av ^ 2 - 2 * c₂m * c₁m - E₁ * (c₂m ^ 2 - 5 * av ^ 2 * E₁) - 5 * av ^ 2 * E₂,
            5 * E₁ * E₂ * av ^ 2 - E₂ * c₂m ^ 2 + c₁m ^ 2]
        have hadd := hs2_deg3 A B (pA.1 * (Polynomial.X - Polynomial.C v)) H_p
          E₁ E₂ E₃ c₂p c₁p c₀p av hA_cub hHp_poly hav
          (by rw [hpB_1]) hdvd1p (by rw [hpB_1, hpB_2]; exact hdvd2p) hdvdAp
        have hnegB := (hs2_pair B).2.2
        have hsub_add := hs2_deg3 A (-B) (pA.1 * (Polynomial.X - Polynomial.C v)) H_m
          E₁ E₂ E₃ c₂m c₁m c₀m av hA_cub hHm_poly hav
          (by rw [hnegB, hpB_1]) hdvd1m (by rw [hnegB, hpB_1, hpB_2]; exact hdvd2m) hdvdAm
        rw [← sub_eq_add_neg] at hsub_add
        rcases hk_scale A with ⟨αx, hαx, hx⟩
        rcases hk_scale B with ⟨αy, hαy, hy⟩
        rcases hadd with ⟨αz, _, hz⟩
        rcases hsub_add with ⟨αw, _, hw⟩
        rw [hratB] at hy
        exact htarget_of_scaled A B (rkummerRat45 pA.1 pA.2) ![0, 1, v, v ^ 2] z_vec w_vec
          αx αy αz αw (25 * av ^ 2) hαx hαy hx hy hz hw hid
  by_cases hdiag : D₁ = D₂ ∨ D₁ = -D₂
  · exact j45_biquad_diag_and_zero h_mum h_quartic h_zero h_neg h_dup D₁ D₂
      (Or.inr (Or.inr hdiag))
  · have hne1 : D₁ ≠ D₂ := fun h => hdiag (Or.inl h)
    have hne2 : D₁ ≠ -D₂ := fun h => hdiag (Or.inr h)
    rcases hcase with h1 | h2 | h3 | h4
    · exact htarget_symm D₁ D₂
        (hsolve_deg2_le1 D₂ D₁ hne1.symm (fun h => hne2 (by rw [h, neg_neg])) h1)
    · exact hsolve_deg2_le1 D₁ D₂ hne1 hne2 h2
    · exact absurd h3 hne1
    · exact absurd h4 hne2

end SingmastersConjecture

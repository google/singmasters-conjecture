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
theorem j45_reduction_hom_mod_q (h_mumQ : J45MumfordRep ℚ)
    (q : ℕ) [Fact q.Prime] [Fact ((5 : ZMod q) ≠ 0)]
    (h_sat : ∀ a b : Polynomial ℚ, IsReducedMumford45 a b →
      ∃ a₀ : Polynomial (ZLoc45 q),
        a₀.map (redZLoc45 q) ≠ 0 ∧
        Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a b) *
          Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a (-b)) =
        Ideal.span {⟨a₀, 0⟩}) :
    ∃ red : J45 ℚ →+ J45 (ZMod q),
      j45ClassOfIdeal (red P1_45)
        (j45MumfordIdeal (Polynomial.X - Polynomial.C (-2 : ZMod q)) (Polynomial.C 5)) ∧
      j45ClassOfIdeal (red P2_45)
        (j45MumfordIdeal (Polynomial.X - Polynomial.C (-1 : ZMod q)) (Polynomial.C 5)) ∧
      j45ClassOfIdeal (red P3_45)
        (j45MumfordIdeal (Polynomial.X - Polynomial.C (0 : ZMod q)) (Polynomial.C 5)) ∧
      j45ClassOfIdeal (red P4_45)
        (j45MumfordIdeal (Polynomial.X - Polynomial.C (1 : ZMod q)) (Polynomial.C 5)) :=
by
  have locToQ_inj : Function.Injective (coordRing45LocToQ q) := by
    intro z₁ z₂ h
    have hre : z₁.re.map (ZLoc45 q).subtype = z₂.re.map (ZLoc45 q).subtype :=
        congrArg QuadraticAlgebra.re h
    have him : z₁.im.map (ZLoc45 q).subtype = z₂.im.map (ZLoc45 q).subtype :=
        congrArg QuadraticAlgebra.im h
    exact QuadraticAlgebra.ext
      (Polynomial.map_injective _ (Subring.subtype_injective (ZLoc45 q)) hre)
      (Polynomial.map_injective _ (Subring.subtype_injective (ZLoc45 q)) him)
  have cr_clear : ∀ x : CoordRing45 ℚ, ∃ (k : ℕ) (x₁ : CoordRing45Loc q),
      (q : CoordRing45 ℚ) ^ k * x = coordRing45LocToQ q x₁ := by
    have rat_clear : ∀ y : ℚ, ∃ k : ℕ, ¬ q ∣ ((q : ℚ) ^ k * y).den := by
      have hq_prime : q.Prime := Fact.out
      have hq_ne0 : q ≠ 0 := hq_prime.ne_zero
      have hstrong : ∀ d : ℕ, ∀ y : ℚ, y.den ≤ d → ∃ k : ℕ, ¬ q ∣ ((q : ℚ) ^ k * y).den := by
        intro d
        induction d using Nat.strong_induction_on with
        | h d ih =>
          intro y hyd
          by_cases hq : q ∣ y.den
          · rcases hq with ⟨m, hm⟩
            have hm_ne : m ≠ 0 := by
              intro h0
              rw [h0, mul_zero] at hm
              exact y.den_nz hm
            have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_ne
            have hm_lt : m < y.den := by rw [hm]; nlinarith [hq_prime.one_lt]
            let y' : ℚ := (q : ℚ) * y
            have hy'_eq : y' = Rat.divInt y.num (m : ℤ) := by
              have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_ne0
              have hm_q : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
              calc y' = (q : ℚ) * y := rfl
                _ = (q : ℚ) * ((y.num : ℚ) / (y.den : ℚ)) :=
                    congrArg ((q : ℚ) * ·) (Rat.num_div_den y).symm
                _ = (q : ℚ) * ((y.num : ℚ) / ((q * m : ℕ) : ℚ)) := by rw [hm]
                _ = (y.num : ℚ) / ((m : ℤ) : ℚ) := by push_cast; field_simp
                _ = Rat.divInt y.num (m : ℤ) := (Rat.divInt_eq_div _ _).symm
            have hy'_dvd : y'.den ∣ m := by
              rw [hy'_eq]
              exact Int.natCast_dvd_natCast.mp (Rat.den_dvd y.num (m : ℤ))
            have hy'_le : y'.den ≤ m := Nat.le_of_dvd hm_pos hy'_dvd
            rcases ih y'.den (lt_of_le_of_lt hy'_le (lt_of_lt_of_le hm_lt hyd)) y' le_rfl with ⟨k,
                hk⟩
            refine ⟨k + 1, ?_⟩
            rwa [show (q : ℚ) ^ (k + 1) * y = (q : ℚ) ^ k * y' by dsimp only [y']; ring]
          · exact ⟨0, by simpa using hq⟩
      intro y
      exact hstrong y.den y le_rfl
    have poly_clear : ∀ p : Polynomial ℚ, ∃ (k : ℕ) (p₀ : Polynomial (ZLoc45 q)),
        p₀.map (ZLoc45 q).subtype = Polynomial.C ((q : ℚ) ^ k) * p := by
      have hq_prime : q.Prime := Fact.out
      intro p
      let kf : ℕ → ℕ := fun n => Classical.choose (rat_clear (p.coeff n))
      have hkf : ∀ n : ℕ, ¬ q ∣ ((q : ℚ) ^ (kf n) * p.coeff n).den :=
        fun n => Classical.choose_spec (rat_clear (p.coeff n))
      let k : ℕ := p.support.sup kf
      have hmem_coeff : ∀ n ∈ p.support, ¬ q ∣ ((q : ℚ) ^ k * p.coeff n).den := by
        intro n hn
        have hle : kf n ≤ k := Finset.le_sup hn
        have hsplit : (q : ℚ) ^ k * p.coeff n =
            (q : ℚ) ^ (k - kf n) * ((q : ℚ) ^ (kf n) * p.coeff n) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
        rw [hsplit]
        have hqmem : ((q : ℚ) ^ (k - kf n)) ∈ ZLoc45 q :=
          (ZLoc45 q).pow_mem (by
            change ¬ q ∣ ((q : ℚ).den)
            rw [Rat.den_natCast]
            exact hq_prime.not_dvd_one) (k - kf n)
        exact (ZLoc45 q).mul_mem hqmem (hkf n)
      let p₀ : Polynomial (ZLoc45 q) := ∑ n ∈ p.support,
        Polynomial.monomial n (if hn : n ∈ p.support then ⟨(q : ℚ) ^ k * p.coeff n,
          hmem_coeff n hn⟩ else 0)
      refine ⟨k, p₀, ?_⟩
      ext m
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      simp only [p₀, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hm : m ∈ p.support
      · rw [Finset.sum_eq_single m]
        · simp [hm]
        · intro b _ hbm; simp [hbm]
        · intro hnm; exact absurd hm hnm
      · rw [Finset.sum_eq_zero]
        · simp [Polynomial.notMem_support_iff.mp hm]
        · intro b hb
          have hbm : b ≠ m := fun h => hm (h ▸ hb)
          simp [hbm]
    intro x
    rcases poly_clear x.re with ⟨k₁, r₁, hr₁⟩
    rcases poly_clear x.im with ⟨k₂, s₁, hs₁⟩
    let k : ℕ := max k₁ k₂
    let r₀ : Polynomial (ZLoc45 q) := Polynomial.C ((q : ZLoc45 q) ^ (k - k₁)) * r₁
    let s₀ : Polynomial (ZLoc45 q) := Polynomial.C ((q : ZLoc45 q) ^ (k - k₂)) * s₁
    refine ⟨k, ⟨r₀, s₀⟩, ?_⟩
    have hqpow : (q : CoordRing45 ℚ) ^ k = ⟨Polynomial.C ((q : ℚ) ^ k), 0⟩ := by
      have h1 : (q : CoordRing45 ℚ) = ⟨Polynomial.C (q : ℚ), 0⟩ := by
        apply QuadraticAlgebra.ext
        · rw [QuadraticAlgebra.re_natCast, Polynomial.C_eq_natCast]
        · rw [QuadraticAlgebra.im_natCast]
      rw [h1]
      induction k with
      | zero => exact QuadraticAlgebra.ext QuadraticAlgebra.re_one QuadraticAlgebra.im_one
      | succ n ihn =>
        rw [pow_succ, ihn, pow_succ]
        apply QuadraticAlgebra.ext
        · simp
        · simp
    rw [hqpow]
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_mul, mul_zero, zero_mul, add_zero, coordRing45LocToQ,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, r₀, Polynomial.map_mul, Polynomial.map_C]
      calc Polynomial.C ((q : ℚ) ^ k) * x.re
          = Polynomial.C ((q : ℚ) ^ (k - k₁)) * (Polynomial.C ((q : ℚ) ^ k₁) * x.re) := by
              rw [← mul_assoc, ← map_mul, ← pow_add, Nat.sub_add_cancel (le_max_left k₁ k₂)]
        _ = Polynomial.C ((ZLoc45 q).subtype ((q : ZLoc45 q) ^ (k - k₁))) *
              Polynomial.map (ZLoc45 q).subtype r₁ := by
              rw [hr₁, show (ZLoc45 q).subtype ((q : ZLoc45 q) ^ (k - k₁)) =
                  (q : ℚ) ^ (k - k₁) by simp]
    · simp only [QuadraticAlgebra.im_mul, mul_zero, zero_mul, add_zero, coordRing45LocToQ,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, s₀, Polynomial.map_mul, Polynomial.map_C]
      calc Polynomial.C ((q : ℚ) ^ k) * x.im
          = Polynomial.C ((q : ℚ) ^ (k - k₂)) * (Polynomial.C ((q : ℚ) ^ k₂) * x.im) := by
              rw [← mul_assoc, ← map_mul, ← pow_add, Nat.sub_add_cancel (le_max_right k₁ k₂)]
        _ = Polynomial.C ((ZLoc45 q).subtype ((q : ZLoc45 q) ^ (k - k₂))) *
              Polynomial.map (ZLoc45 q).subtype s₁ := by
              rw [hs₁, show (ZLoc45 q).subtype ((q : ZLoc45 q) ^ (k - k₂)) =
                  (q : ℚ) ^ (k - k₂) by simp]
  obtain ⟨locToMod_ker_w, locA_strip⟩ :
      (∀ z : CoordRing45Loc q, coordRing45LocToMod q z = 0 →
        ∃ z' : CoordRing45Loc q, z = (q : CoordRing45Loc q) * z') ∧
      (∀ z : CoordRing45Loc q, z ≠ 0 →
        ∃ (k : ℕ) (z₀ : CoordRing45Loc q), coordRing45LocToMod q z₀ ≠ 0 ∧ z =
          (q : CoordRing45Loc q) ^ k * z₀) := by
    have redZ_ker : ∀ x : ZLoc45 q, redZLoc45 q x = 0 →
        ∃ y : ZLoc45 q, x = (q : ZLoc45 q) * y ∧ (x ≠ 0 → y.1.num.natAbs < x.1.num.natAbs) := by
      have hq_prime : q.Prime := Fact.out
      have hq_gt1 : 1 < q := hq_prime.one_lt
      have hq_ne0 : q ≠ 0 := hq_prime.ne_zero
      intro x hx0
      have hden_ne : (x.1.den : ZMod q) ≠ 0 :=
        fun h0 => x.2 ((ZMod.natCast_eq_zero_iff x.1.den q).mp h0)
      have hinv_ne : ((x.1.den : ZMod q))⁻¹ ≠ 0 := inv_ne_zero hden_ne
      have hnum_zmod : (x.1.num : ZMod q) = 0 := by
        have hmul : (x.1.num : ZMod q) * ((x.1.den : ZMod q))⁻¹ = 0 := hx0
        exact (mul_eq_zero.mp hmul).resolve_right hinv_ne
      have hq_dvd_num : (q : ℤ) ∣ x.1.num :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd x.1.num q).mp hnum_zmod
      rcases hq_dvd_num with ⟨m, hm⟩
      let y_rat : ℚ := Rat.divInt m (x.1.den : ℤ)
      have hy_dvd : y_rat.den ∣ x.1.den := by
        dsimp only [y_rat]
        exact Int.natCast_dvd_natCast.mp (Rat.den_dvd m (x.1.den : ℤ))
      have hy_mem : ¬ q ∣ y_rat.den := fun hdvd => x.2 (dvd_trans hdvd hy_dvd)
      have hxy_rat : x.1 = (q : ℚ) * y_rat := by
        calc x.1 = (x.1.num : ℚ) / (x.1.den : ℚ) := (Rat.num_div_den x.1).symm
          _ = ((q : ℤ) * m : ℤ) / (x.1.den : ℚ) := by rw [hm]
          _ = (q : ℚ) * ((m : ℚ) / (x.1.den : ℚ)) := by push_cast; ring
          _ = (q : ℚ) * y_rat := by dsimp only [y_rat]; rw [Rat.divInt_eq_div]; push_cast; rfl
      refine ⟨⟨y_rat, hy_mem⟩, ?_, ?_⟩
      · apply Subtype.ext
        change x.1 = ((q : ZLoc45 q) : ℚ) * y_rat
        rw [Subring.coe_natCast]
        exact hxy_rat
      · intro hxne
        have hx1_ne : x.1 ≠ 0 := fun h0 => hxne (Subtype.ext h0)
        have hy_ne : y_rat ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hxy_rat
          exact hx1_ne hxy_rat
        have hy_num_ne : y_rat.num ≠ 0 := by
          intro h0
          apply hy_ne
          rw [← Rat.num_div_den y_rat, h0]
          simp
        have hy_num_pos : 0 < y_rat.num.natAbs := Int.natAbs_pos.mpr hy_num_ne
        rcases hy_dvd with ⟨d, hd⟩
        have hd_ne : d ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hd
          exact x.1.den_nz hd
        have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd_ne
        have hq_rel : (x.1.num : ℚ) / (x.1.den : ℚ) =
            (q : ℚ) * ((y_rat.num : ℚ) / (y_rat.den : ℚ)) := by
          rw [Rat.num_div_den, Rat.num_div_den, hxy_rat]
        have hxden_ne : (x.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.1.den_nz
        have hyden_ne : (y_rat.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y_rat.den_nz
        have hclear_q : (x.1.num : ℚ) * (y_rat.den : ℚ) =
            (q : ℚ) * (y_rat.num : ℚ) * (x.1.den : ℚ) := by
          field_simp at hq_rel
          linarith
        have hclear_z : x.1.num * (y_rat.den : ℤ) =
            ((q : ℤ) * y_rat.num * (d : ℤ)) * (y_rat.den : ℤ) := by
          have h1 : x.1.num * (y_rat.den : ℤ) = (q : ℤ) * y_rat.num * (x.1.den : ℤ) := by
            exact_mod_cast hclear_q
          rw [h1, hd]
          push_cast
          ring
        have hyden_z_ne : (y_rat.den : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr y_rat.den_nz
        have hnum_eq : x.1.num = (q : ℤ) * y_rat.num * (d : ℤ) :=
          mul_right_cancel₀ hyden_z_ne hclear_z
        have habs_eq : x.1.num.natAbs = q * y_rat.num.natAbs * d := by
          have := congrArg Int.natAbs hnum_eq
          simpa [Int.natAbs_mul, mul_assoc] using this
        have hqd : q ≤ q * d := Nat.le_mul_of_pos_right q hd_pos
        change y_rat.num.natAbs < x.1.num.natAbs
        rw [habs_eq]
        nlinarith [hq_gt1, hy_num_pos, hqd]
    let locMeasure : CoordRing45Loc q → ℕ := fun w =>
      (∑ n ∈ w.re.support, (w.re.coeff n).1.num.natAbs) +
      (∑ n ∈ w.im.support, (w.im.coeff n).1.num.natAbs)
    have locToMod_ker : ∀ z : CoordRing45Loc q, coordRing45LocToMod q z = 0 →
        ∃ z' : CoordRing45Loc q, z = (q : CoordRing45Loc q) * z' ∧ (z ≠ 0 →
          locMeasure z' < locMeasure z) := by
      intro z hz0
      have hre0 : z.re.map (redZLoc45 q) = 0 := congrArg QuadraticAlgebra.re hz0
      have him0 : z.im.map (redZLoc45 q) = 0 := congrArg QuadraticAlgebra.im hz0
      have hre_c : ∀ n : ℕ, redZLoc45 q (z.re.coeff n) = 0 := fun n => by
        have := congrArg (fun p : Polynomial (ZMod q) => p.coeff n) hre0
        simpa [Polynomial.coeff_map] using this
      have him_c : ∀ n : ℕ, redZLoc45 q (z.im.coeff n) = 0 := fun n => by
        have := congrArg (fun p : Polynomial (ZMod q) => p.coeff n) him0
        simpa [Polynomial.coeff_map] using this
      let yRe : ℕ → ZLoc45 q := fun n => Classical.choose (redZ_ker (z.re.coeff n) (hre_c n))
      let yIm : ℕ → ZLoc45 q := fun n => Classical.choose (redZ_ker (z.im.coeff n) (him_c n))
      have hyRe_eq : ∀ n : ℕ, z.re.coeff n = (q : ZLoc45 q) * yRe n :=
        fun n => (Classical.choose_spec (redZ_ker (z.re.coeff n) (hre_c n))).1
      have hyRe_lt : ∀ n ∈ z.re.support, (yRe n).1.num.natAbs < (z.re.coeff n).1.num.natAbs :=
        fun n hn => (Classical.choose_spec (redZ_ker (z.re.coeff n) (hre_c n))).2
          (Polynomial.mem_support_iff.mp hn)
      have hyIm_eq : ∀ n : ℕ, z.im.coeff n = (q : ZLoc45 q) * yIm n :=
        fun n => (Classical.choose_spec (redZ_ker (z.im.coeff n) (him_c n))).1
      have hyIm_lt : ∀ n ∈ z.im.support, (yIm n).1.num.natAbs < (z.im.coeff n).1.num.natAbs :=
        fun n hn => (Classical.choose_spec (redZ_ker (z.im.coeff n) (him_c n))).2
          (Polynomial.mem_support_iff.mp hn)
      let r' : Polynomial (ZLoc45 q) := ∑ n ∈ z.re.support, Polynomial.monomial n (yRe n)
      let s' : Polynomial (ZLoc45 q) := ∑ n ∈ z.im.support, Polynomial.monomial n (yIm n)
      have hr'_coeff : ∀ m : ℕ, r'.coeff m = if m ∈ z.re.support then yRe m else 0 := by
        intro m
        simp only [r', Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        by_cases hm : m ∈ z.re.support
        · rw [if_pos hm, Finset.sum_eq_single m]
          · simp
          · intro b _ hbm; simp [hbm]
          · intro hnm; exact absurd hm hnm
        · rw [if_neg hm, Finset.sum_eq_zero]
          intro b hb
          have hbm : b ≠ m := fun h => hm (h ▸ hb)
          simp [hbm]
      have hs'_coeff : ∀ m : ℕ, s'.coeff m = if m ∈ z.im.support then yIm m else 0 := by
        intro m
        simp only [s', Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        by_cases hm : m ∈ z.im.support
        · rw [if_pos hm, Finset.sum_eq_single m]
          · simp
          · intro b _ hbm; simp [hbm]
          · intro hnm; exact absurd hm hnm
        · rw [if_neg hm, Finset.sum_eq_zero]
          intro b hb
          have hbm : b ≠ m := fun h => hm (h ▸ hb)
          simp [hbm]
      refine ⟨⟨r', s'⟩, ?_, ?_⟩
      · apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast,
            QuadraticAlgebra.im_natCast, zero_mul, mul_zero, add_zero, ← Polynomial.C_eq_natCast]
          ext m
          rw [Polynomial.coeff_C_mul, hr'_coeff m]
          by_cases hm : m ∈ z.re.support
          · rw [if_pos hm, hyRe_eq m]
          · rw [if_neg hm, mul_zero, Polynomial.notMem_support_iff.mp hm]
        · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast,
            QuadraticAlgebra.im_natCast, zero_mul, mul_zero, add_zero,
            ← Polynomial.C_eq_natCast]
          ext m
          rw [Polynomial.coeff_C_mul, hs'_coeff m]
          by_cases hm : m ∈ z.im.support
          · rw [if_pos hm, hyIm_eq m]
          · rw [if_neg hm, mul_zero, Polynomial.notMem_support_iff.mp hm]
      · intro hzne
        have hr'_supp : r'.support = z.re.support := by
          ext m
          rw [Polynomial.mem_support_iff, hr'_coeff m]
          by_cases hm : m ∈ z.re.support
          · rw [if_pos hm]
            have hc : (q : ZLoc45 q) * yRe m ≠ 0 := by
              rw [← hyRe_eq m]
              exact Polynomial.mem_support_iff.mp hm
            exact ⟨fun _ => hm, fun _ h0 => by rw [h0, mul_zero] at hc; exact hc rfl⟩
          · rw [if_neg hm]
            exact ⟨fun h0 => absurd rfl h0, fun h => absurd h hm⟩
        have hs'_supp : s'.support = z.im.support := by
          ext m
          rw [Polynomial.mem_support_iff, hs'_coeff m]
          by_cases hm : m ∈ z.im.support
          · rw [if_pos hm]
            have hc : (q : ZLoc45 q) * yIm m ≠ 0 := by
              rw [← hyIm_eq m]
              exact Polynomial.mem_support_iff.mp hm
            exact ⟨fun _ => hm, fun _ h0 => by rw [h0, mul_zero] at hc; exact hc rfl⟩
          · rw [if_neg hm]
            exact ⟨fun h0 => absurd rfl h0, fun h => absurd h hm⟩
        have hsum_re_le : (∑ m ∈ r'.support, (r'.coeff m).1.num.natAbs) ≤
            ∑ m ∈ z.re.support, (z.re.coeff m).1.num.natAbs := by
          rw [hr'_supp]
          refine Finset.sum_le_sum fun m hm => ?_
          rw [hr'_coeff m, if_pos hm]
          exact (hyRe_lt m hm).le
        have hsum_im_le : (∑ m ∈ s'.support, (s'.coeff m).1.num.natAbs) ≤
            ∑ m ∈ z.im.support, (z.im.coeff m).1.num.natAbs := by
          rw [hs'_supp]
          refine Finset.sum_le_sum fun m hm => ?_
          rw [hs'_coeff m, if_pos hm]
          exact (hyIm_lt m hm).le
        have hne_or : z.re ≠ 0 ∨ z.im ≠ 0 := by
          by_contra h0
          push Not at h0
          exact hzne (QuadraticAlgebra.ext h0.1 h0.2)
        dsimp only [locMeasure]
        rcases hne_or with hre_ne | him_ne
        · have hsupp : z.re.support.Nonempty := Polynomial.support_nonempty.mpr hre_ne
          have hlt : (∑ m ∈ r'.support, (r'.coeff m).1.num.natAbs) <
              ∑ m ∈ z.re.support, (z.re.coeff m).1.num.natAbs := by
            rw [hr'_supp]
            refine Finset.sum_lt_sum (fun m hm => ?_) ?_
            · rw [hr'_coeff m, if_pos hm]; exact (hyRe_lt m hm).le
            · rcases hsupp with ⟨m₀, hm₀⟩
              exact ⟨m₀, hm₀, by rw [hr'_coeff m₀, if_pos hm₀]; exact hyRe_lt m₀ hm₀⟩
          omega
        · have hsupp : z.im.support.Nonempty := Polynomial.support_nonempty.mpr him_ne
          have hlt : (∑ m ∈ s'.support, (s'.coeff m).1.num.natAbs) <
              ∑ m ∈ z.im.support, (z.im.coeff m).1.num.natAbs := by
            rw [hs'_supp]
            refine Finset.sum_lt_sum (fun m hm => ?_) ?_
            · rw [hs'_coeff m, if_pos hm]; exact (hyIm_lt m hm).le
            · rcases hsupp with ⟨m₀, hm₀⟩
              exact ⟨m₀, hm₀, by rw [hs'_coeff m₀, if_pos hm₀]; exact hyIm_lt m₀ hm₀⟩
          omega
    have locA_strip : ∀ z : CoordRing45Loc q, z ≠ 0 →
        ∃ (k : ℕ) (z₀ : CoordRing45Loc q), coordRing45LocToMod q z₀ ≠ 0 ∧ z =
          (q : CoordRing45Loc q) ^ k * z₀ := by
      have hstrong : ∀ N : ℕ, ∀ z : CoordRing45Loc q, z ≠ 0 → locMeasure z ≤ N →
          ∃ (k : ℕ) (z₀ : CoordRing45Loc q), coordRing45LocToMod q z₀ ≠ 0 ∧ z =
            (q : CoordRing45Loc q) ^ k * z₀ := by
        intro N
        induction N using Nat.strong_induction_on with
        | h N ih =>
          intro z hzne hμ
          by_cases hπ0 : coordRing45LocToMod q z = 0
          · rcases locToMod_ker z hπ0 with ⟨z', hz', hlt⟩
            have hz'_ne : z' ≠ 0 := by
              intro h0
              rw [h0, mul_zero] at hz'
              exact hzne hz'
            have hμ' : locMeasure z' < N := lt_of_lt_of_le (hlt hzne) hμ
            rcases ih (locMeasure z') hμ' z' hz'_ne le_rfl with ⟨k, z₀, hπ₀, hz₀⟩
            refine ⟨k + 1, z₀, hπ₀, ?_⟩
            rw [hz', hz₀, pow_succ', mul_assoc]
          · exact ⟨0, z, hπ0, by simp⟩
      intro z hzne
      exact hstrong (locMeasure z) z hzne le_rfl
    exact ⟨fun z hz => let ⟨z', hz', _⟩ := locToMod_ker z hz; ⟨z', hz'⟩, locA_strip⟩
  have alpha_scale : ∀ α : CoordRing45 ℚ, α ≠ 0 →
      ∃ α₀ : CoordRing45Loc q,
        coordRing45LocToMod q α₀ ≠ 0 ∧ Ideal.span {α} = Ideal.span {coordRing45LocToQ q α₀} := by
    intro α hα_ne
    have hq_ne0 : q ≠ 0 := (Fact.out : q.Prime).ne_zero
    let qinv : CoordRing45 ℚ := ⟨Polynomial.C ((q : ℚ)⁻¹), 0⟩
    have hqinv_mul : qinv * (q : CoordRing45 ℚ) = 1 := by
      apply QuadraticAlgebra.ext
      · simp only [qinv, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast,
          QuadraticAlgebra.im_natCast, QuadraticAlgebra.re_one, mul_zero, add_zero,
          ← Polynomial.C_eq_natCast, ← map_mul]
        rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hq_ne0), map_one]
      · simp only [qinv, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast,
          QuadraticAlgebra.im_natCast, QuadraticAlgebra.im_one, zero_mul, mul_zero, add_zero]
    have hqQ_ne0 : (q : CoordRing45 ℚ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hqinv_mul
      exact one_ne_zero hqinv_mul.symm
    rcases cr_clear α with ⟨k₁, α₁, hα₁⟩
    have hα₁_ne : α₁ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hα₁
      exact (mul_ne_zero (pow_ne_zero k₁ hqQ_ne0) hα_ne) hα₁
    rcases locA_strip α₁ hα₁_ne with ⟨k₂, α₀, hπ₀, hα₀⟩
    have hrel : (q : CoordRing45 ℚ) ^ k₁ * α = (q : CoordRing45 ℚ) ^ k₂ * coordRing45LocToQ q α₀ :=
        by
      rw [hα₁, hα₀, map_mul, map_pow, map_natCast]
    refine ⟨α₀, hπ₀, le_antisymm ?_ ?_⟩
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      refine ⟨qinv ^ k₁ * (q : CoordRing45 ℚ) ^ k₂, ?_⟩
      calc α = (qinv * (q : CoordRing45 ℚ)) ^ k₁ * α := by rw [hqinv_mul, one_pow, one_mul]
        _ = qinv ^ k₁ * ((q : CoordRing45 ℚ) ^ k₁ * α) := by rw [mul_pow, mul_assoc]
        _ = qinv ^ k₁ * ((q : CoordRing45 ℚ) ^ k₂ * coordRing45LocToQ q α₀) := by rw [hrel]
        _ = coordRing45LocToQ q α₀ * (qinv ^ k₁ * (q : CoordRing45 ℚ) ^ k₂) := by
              rw [← mul_assoc, mul_comm]
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      refine ⟨qinv ^ k₂ * (q : CoordRing45 ℚ) ^ k₁, ?_⟩
      calc coordRing45LocToQ q α₀
          = (qinv * (q : CoordRing45 ℚ)) ^ k₂ * coordRing45LocToQ q α₀ := by
              rw [hqinv_mul, one_pow, one_mul]
        _ = qinv ^ k₂ * ((q : CoordRing45 ℚ) ^ k₂ * coordRing45LocToQ q α₀) := by
              rw [mul_pow, mul_assoc]
        _ = qinv ^ k₂ * ((q : CoordRing45 ℚ) ^ k₁ * α) := by rw [← hrel]
        _ = α * (qinv ^ k₂ * (q : CoordRing45 ℚ) ^ k₁) := by rw [← mul_assoc, mul_comm]
  have ideal_clear : ∀ (W : Ideal (CoordRing45Loc q)) (x : CoordRing45 ℚ),
      x ∈ Ideal.map (coordRing45LocToQ q) W →
      ∃ (k : ℕ) (w : CoordRing45Loc q), w ∈ W ∧ (q : CoordRing45 ℚ) ^ k * x =
        coordRing45LocToQ q w := by
    intro W x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨w, hw, rfl⟩
      exact ⟨0, w, hw, by simp⟩
    | zero =>
      exact ⟨0, 0, W.zero_mem, by simp⟩
    | add y₁ y₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨k₁, w₁, hw₁, hy₁⟩
      rcases ih₂ with ⟨k₂, w₂, hw₂, hy₂⟩
      refine ⟨k₁ + k₂, (q : CoordRing45Loc q) ^ k₂ * w₁ + (q : CoordRing45Loc q) ^ k₁ * w₂,
        W.add_mem (W.mul_mem_left _ hw₁) (W.mul_mem_left _ hw₂), ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, map_natCast, ← hy₁, ← hy₂, pow_add, mul_add]
      congr 1
      · rw [mul_assoc, mul_left_comm ((q : CoordRing45 ℚ) ^ k₁)]
      · rw [mul_comm ((q : CoordRing45 ℚ) ^ k₁), mul_assoc,
          mul_left_comm ((q : CoordRing45 ℚ) ^ k₂)]
    | smul r y _ ih =>
      rcases ih with ⟨k, w, hw, hy⟩
      rcases cr_clear r with ⟨m, r₀, hr₀⟩
      refine ⟨m + k, r₀ * w, W.mul_mem_left r₀ hw, ?_⟩
      rw [smul_eq_mul, map_mul, ← hr₀, ← hy, pow_add, mul_assoc, mul_assoc]
      congr 1
      exact mul_left_comm _ _ _
  have ideal_map_comap : ∀ I : Ideal (CoordRing45 ℚ),
      Ideal.map (coordRing45LocToQ q) (Ideal.comap (coordRing45LocToQ q) I) = I := by
    intro I
    have hq_ne0 : q ≠ 0 := (Fact.out : q.Prime).ne_zero
    let qinv : CoordRing45 ℚ := ⟨Polynomial.C ((q : ℚ)⁻¹), 0⟩
    have hqinv_mul : qinv * (q : CoordRing45 ℚ) = 1 := by
      apply QuadraticAlgebra.ext
      · simp only [qinv, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast,
          QuadraticAlgebra.im_natCast, QuadraticAlgebra.re_one, mul_zero, add_zero,
          ← Polynomial.C_eq_natCast, ← map_mul]
        rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hq_ne0), map_one]
      · simp only [qinv, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast,
          QuadraticAlgebra.im_natCast, QuadraticAlgebra.im_one, zero_mul, mul_zero, add_zero]
    apply le_antisymm Ideal.map_comap_le
    intro x hx
    rcases cr_clear x with ⟨k, x₀, hx₀⟩
    have hx₀_mem : x₀ ∈ Ideal.comap (coordRing45LocToQ q) I := by
      rw [Ideal.mem_comap, ← hx₀]
      exact I.mul_mem_left _ hx
    have hpow_mem : (q : CoordRing45 ℚ) ^ k * x ∈
        Ideal.map (coordRing45LocToQ q) (Ideal.comap (coordRing45LocToQ q) I) := by
      rw [hx₀]
      exact Ideal.mem_map_of_mem _ hx₀_mem
    have hmul :=
        (Ideal.map (coordRing45LocToQ q) (Ideal.comap (coordRing45LocToQ q) I)).mul_mem_left
      (qinv ^ k) hpow_mem
    simpa [← mul_assoc, ← mul_pow, hqinv_mul] using hmul
  have prin_sat : ∀ (w₀ : CoordRing45Loc q), coordRing45LocToMod q w₀ ≠ 0 →
      Ideal.comap (coordRing45LocToQ q) (Ideal.span {coordRing45LocToQ q w₀}) = Ideal.span {w₀} :=
        by
    intro w₀ hw₀
    have hq_ne0 : q ≠ 0 := (Fact.out : q.Prime).ne_zero
    have : IsDomain (CoordRing45Loc q) :=
      Function.Injective.isDomain (coordRing45LocToQ q) locToQ_inj
    have hqA_ne0 : (q : CoordRing45Loc q) ≠ 0 := by
      intro h0
      have h1 := congrArg (coordRing45LocToQ q) h0
      rw [map_natCast, map_zero] at h1
      have hre := congrArg QuadraticAlgebra.re h1
      rw [QuadraticAlgebra.re_natCast, QuadraticAlgebra.re_zero, ← Polynomial.C_eq_natCast] at hre
      have hc0 := congrArg (fun p : Polynomial ℚ => p.coeff 0) hre
      simp only [Polynomial.coeff_C_zero, Polynomial.coeff_zero, Nat.cast_eq_zero] at hc0
      exact hq_ne0 hc0
    have hπ_q : coordRing45LocToMod q (q : CoordRing45Loc q) = 0 := by
      rw [map_natCast]
      apply QuadraticAlgebra.ext
      · rw [QuadraticAlgebra.re_natCast, QuadraticAlgebra.re_zero, ← Polynomial.C_eq_natCast,
          ZMod.natCast_self, map_zero]
      · rw [QuadraticAlgebra.im_natCast, QuadraticAlgebra.im_zero]
    apply le_antisymm
    · intro z hz
      rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hz
      rcases hz with ⟨t, ht⟩
      rcases cr_clear t with ⟨k, t₀, ht₀⟩
      have hrelQ : coordRing45LocToQ q ((q : CoordRing45Loc q) ^ k * z) =
          coordRing45LocToQ q (t₀ * w₀) := by
        rw [map_mul, map_pow, map_natCast, ht, mul_left_comm, ht₀, map_mul, mul_comm]
      have hrelA : (q : CoordRing45Loc q) ^ k * z = t₀ * w₀ := locToQ_inj hrelQ
      have hind : ∀ k' : ℕ, ∀ t' : CoordRing45Loc q,
          (q : CoordRing45Loc q) ^ k' * z = t' * w₀ → z ∈ Ideal.span {w₀} := by
        intro k'
        induction k' with
        | zero =>
          intro t' ht'
          rw [pow_zero, one_mul] at ht'
          rw [ht', Ideal.mem_span_singleton]
          exact ⟨t', mul_comm t' w₀⟩
        | succ k' ih =>
          intro t' ht'
          have hπ_eq : coordRing45LocToMod q t' * coordRing45LocToMod q w₀ = 0 := by
            have := congrArg (coordRing45LocToMod q) ht'
            rw [map_mul, map_mul, map_pow, hπ_q, zero_pow (Nat.succ_ne_zero k'), zero_mul] at this
            exact this.symm
          have hπ_t' : coordRing45LocToMod q t' = 0 := (mul_eq_zero.mp hπ_eq).resolve_right hw₀
          rcases locToMod_ker_w t' hπ_t' with ⟨t₁, ht₁⟩
          have hcancel : (q : CoordRing45Loc q) * ((q : CoordRing45Loc q) ^ k' * z) =
              (q : CoordRing45Loc q) * (t₁ * w₀) := by
            calc (q : CoordRing45Loc q) * ((q : CoordRing45Loc q) ^ k' * z)
                = (q : CoordRing45Loc q) ^ (k' + 1) * z := by rw [pow_succ', mul_assoc]
              _ = t' * w₀ := ht'
              _ = (q : CoordRing45Loc q) * (t₁ * w₀) := by rw [ht₁, mul_assoc]
          exact ih t₁ (mul_left_cancel₀ hqA_ne0 hcancel)
      exact hind k t₀ hrelA
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
      exact Ideal.subset_span rfl
  obtain ⟨conjLoc, hconj_idem, conj_comap, conj_sat⟩ :
      ∃ conjLoc : CoordRing45Loc q →+* CoordRing45Loc q,
        conjLoc.comp conjLoc = RingHom.id (CoordRing45Loc q) ∧
        (∀ a b : Polynomial ℚ,
          Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a (-b)) =
            Ideal.map conjLoc (Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a b))) ∧
        (∀ (W : Ideal (CoordRing45Loc q)) (c₀ : Polynomial (ZLoc45 q)),
          c₀.map (redZLoc45 q) ≠ 0 →
          W * Ideal.map conjLoc W = Ideal.span {⟨c₀, 0⟩} →
          ∀ z : CoordRing45Loc q, (q : CoordRing45Loc q) * z ∈ W → z ∈ W) := by
    let conjLoc_val : CoordRing45Loc q →+* CoordRing45Loc q :=
      { toFun := fun w => ⟨w.re, -w.im⟩
        map_one' := QuadraticAlgebra.ext rfl (by simp [QuadraticAlgebra.im_one])
        map_mul' := fun w₁ w₂ => by
          apply QuadraticAlgebra.ext
          · simp only [QuadraticAlgebra.re_mul]; ring
          · simp only [QuadraticAlgebra.im_mul]; ring
        map_zero' :=
          QuadraticAlgebra.ext rfl (by simp [QuadraticAlgebra.im_zero])
        map_add' := fun w₁ w₂ => by
          apply QuadraticAlgebra.ext
          · exact QuadraticAlgebra.re_add w₁ w₂
          · simp only [QuadraticAlgebra.im_add, neg_add] }
    let conjQ_val : CoordRing45 ℚ →+* CoordRing45 ℚ :=
      { toFun := fun w => ⟨w.re, -w.im⟩
        map_one' := QuadraticAlgebra.ext rfl (by simp [QuadraticAlgebra.im_one])
        map_mul' := fun w₁ w₂ => by
          apply QuadraticAlgebra.ext
          · simp only [QuadraticAlgebra.re_mul]; ring
          · simp only [QuadraticAlgebra.im_mul]; ring
        map_zero' :=
          QuadraticAlgebra.ext rfl (by simp [QuadraticAlgebra.im_zero])
        map_add' := fun w₁ w₂ => by
          apply QuadraticAlgebra.ext
          · exact QuadraticAlgebra.re_add w₁ w₂
          · simp only [QuadraticAlgebra.im_add, neg_add] }
    refine ⟨conjLoc_val, ?_, ?_, ?_⟩
    · ext1 w
      exact QuadraticAlgebra.ext rfl (neg_neg w.im)
    · intro a b
      have hσA_inv : ∀ w : CoordRing45Loc q, conjLoc_val (conjLoc_val w) = w :=
        fun w => QuadraticAlgebra.ext rfl (neg_neg w.im)
      have hσQ_inv : ∀ w : CoordRing45 ℚ, conjQ_val (conjQ_val w) = w :=
        fun w => QuadraticAlgebra.ext rfl (neg_neg w.im)
      have hσ_comm : ∀ w : CoordRing45Loc q,
          coordRing45LocToQ q (conjLoc_val w) = conjQ_val (coordRing45LocToQ q w) :=
        fun w => QuadraticAlgebra.ext rfl (by simp [coordRing45LocToQ, conjLoc_val, conjQ_val])
      have hσA_mem : ∀ (W : Ideal (CoordRing45Loc q)) (z : CoordRing45Loc q),
          z ∈ Ideal.map conjLoc_val W ↔ conjLoc_val z ∈ W := by
        intro W z
        have hsurj : Function.Surjective conjLoc_val := fun y => ⟨conjLoc_val y, hσA_inv y⟩
        rw [Ideal.mem_map_iff_of_surjective conjLoc_val hsurj]
        constructor
        · rintro ⟨w, hw, rfl⟩; rwa [hσA_inv]
        · intro hz; exact ⟨conjLoc_val z, hz, hσA_inv z⟩
      have hσQ_mem : ∀ (I : Ideal (CoordRing45 ℚ)) (w : CoordRing45 ℚ),
          w ∈ Ideal.map conjQ_val I ↔ conjQ_val w ∈ I := by
        intro I w
        have hsurj : Function.Surjective conjQ_val := fun y => ⟨conjQ_val y, hσQ_inv y⟩
        rw [Ideal.mem_map_iff_of_surjective conjQ_val hsurj]
        constructor
        · rintro ⟨x, hx, rfl⟩; rwa [hσQ_inv]
        · intro hw; exact ⟨conjQ_val w, hw, hσQ_inv w⟩
      have hσ_ideal : Ideal.map conjQ_val (j45MumfordIdeal a b) = j45MumfordIdeal a (-b) := by
        rw [j45MumfordIdeal, j45MumfordIdeal, Ideal.map_span, Set.image_pair]
        have h1 : conjQ_val ⟨a, 0⟩ = ⟨a, 0⟩ :=
          QuadraticAlgebra.ext rfl (by dsimp [conjQ_val]; exact neg_zero)
        have h2 : conjQ_val ⟨-b, 1⟩ = -(⟨b, 1⟩ : CoordRing45 ℚ) := by
          apply QuadraticAlgebra.ext <;> simp [conjQ_val]
        rw [h1, h2]
        apply le_antisymm <;> rw [Ideal.span_le] <;> rintro z (rfl | rfl) <;> rw [SetLike.mem_coe]
        · exact Ideal.subset_span (Set.mem_insert _ _)
        · have hmem := Submodule.neg_mem (Ideal.span {(⟨a, 0⟩ : CoordRing45 ℚ), ⟨-(-b), 1⟩})
            (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          simpa [neg_neg] using hmem
        · exact Ideal.subset_span (Set.mem_insert _ _)
        · have hmem := Submodule.neg_mem (Ideal.span {(⟨a, 0⟩ : CoordRing45 ℚ), -(⟨b,
            1⟩ : CoordRing45 ℚ)})
            (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          simpa [neg_neg] using hmem
      ext z
      rw [← hσ_ideal, Ideal.mem_comap, hσQ_mem, ← hσ_comm, hσA_mem, Ideal.mem_comap]
    · intro W c₀ hc₀ hprod z hqz
      have hq_ne0 : q ≠ 0 := (Fact.out : q.Prime).ne_zero
      have : IsDomain (CoordRing45Loc q) :=
        Function.Injective.isDomain (coordRing45LocToQ q) locToQ_inj
      have hqA_ne0 : (q : CoordRing45Loc q) ≠ 0 := by
        intro h0
        have h1 := congrArg (coordRing45LocToQ q) h0
        rw [map_natCast, map_zero] at h1
        have hre := congrArg QuadraticAlgebra.re h1
        rw [QuadraticAlgebra.re_natCast, QuadraticAlgebra.re_zero, ← Polynomial.C_eq_natCast] at hre
        have hc0 := congrArg (fun p : Polynomial ℚ => p.coeff 0) hre
        simp only [Polynomial.coeff_C_zero, Polynomial.coeff_zero, Nat.cast_eq_zero] at hc0
        exact hq_ne0 hc0
      have hπ_q : coordRing45LocToMod q (q : CoordRing45Loc q) = 0 := by
        rw [map_natCast]
        apply QuadraticAlgebra.ext
        · rw [QuadraticAlgebra.re_natCast, QuadraticAlgebra.re_zero, ← Polynomial.C_eq_natCast,
            ZMod.natCast_self, map_zero]
        · rw [QuadraticAlgebra.im_natCast, QuadraticAlgebra.im_zero]
      let cA : CoordRing45Loc q := ⟨c₀, 0⟩
      have hcA_π : coordRing45LocToMod q cA ≠ 0 := by
        intro h0
        have hre := congrArg QuadraticAlgebra.re h0
        rw [QuadraticAlgebra.re_zero] at hre
        exact hc₀ hre
      have hcA_ne : cA ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hcA_π
        exact hcA_π rfl
      have hzu : ∀ u ∈ Ideal.map conjLoc_val W, z * u ∈ Ideal.span {cA} := by
        intro u hu
        have hmul_mem : (q : CoordRing45Loc q) * (z * u) ∈ Ideal.span {cA} := by
          dsimp only [cA]
          rw [← hprod, ← mul_assoc]
          exact Ideal.mul_mem_mul hqz hu
        rw [Ideal.mem_span_singleton] at hmul_mem
        rcases hmul_mem with ⟨t, ht⟩
        have hπ_eq : coordRing45LocToMod q cA * coordRing45LocToMod q t = 0 := by
          have := congrArg (coordRing45LocToMod q) ht
          rw [map_mul, map_mul, hπ_q, zero_mul, map_mul] at this
          exact this.symm
        have hπ_t : coordRing45LocToMod q t = 0 := (mul_eq_zero.mp hπ_eq).resolve_left hcA_π
        rcases locToMod_ker_w t hπ_t with ⟨t', ht'⟩
        have hcancel : (q : CoordRing45Loc q) * (z * u) = (q : CoordRing45Loc q) * (cA * t') := by
          rw [ht, ht', mul_left_comm cA]
        have hzu_eq : z * u = cA * t' := mul_left_cancel₀ hqA_ne0 hcancel
        rw [hzu_eq, Ideal.mem_span_singleton]
        exact ⟨t', rfl⟩
      have hle1 : Ideal.span {z} * Ideal.map conjLoc_val W ≤ Ideal.span {cA} := by
        rw [Ideal.mul_le]
        intro a ha u hu
        rw [Ideal.mem_span_singleton] at ha
        rcases ha with ⟨r, rfl⟩
        rw [mul_right_comm z r u, mul_comm (z * u) r]
        exact Ideal.mul_mem_left _ r (hzu u hu)
      have hle2 : Ideal.span {z} * Ideal.span {cA} ≤ Ideal.span {cA} * W := by
        have h_reord : ∀ {R : Type} [CommRing R] (A B C : Ideal R),
            A * (B * C) = (A * C) * B := fun {R} _ A B C => by
          rw [mul_comm B C, ← mul_assoc]
        calc Ideal.span {z} * Ideal.span {cA}
            = Ideal.span {z} * (W * Ideal.map conjLoc_val W) := by dsimp only [cA]; rw [hprod]
          _ = (Ideal.span {z} * Ideal.map conjLoc_val W) * W := h_reord _ _ _
          _ ≤ Ideal.span {cA} * W := Ideal.mul_mono hle1 le_rfl
      have hzcA : z * cA ∈ Ideal.span {cA} * W :=
        hle2 (Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.subset_span rfl))
      let K : Ideal (CoordRing45Loc q) :=
        { carrier := {x : CoordRing45Loc q | ∃ w ∈ W, x = cA * w}
          zero_mem' := ⟨0, W.zero_mem, (mul_zero cA).symm⟩
          add_mem' := fun {x₁ x₂} ⟨w₁, hw₁, hx₁⟩ ⟨w₂, hw₂, hx₂⟩ =>
            ⟨w₁ + w₂, W.add_mem hw₁ hw₂, by rw [hx₁, hx₂, mul_add]⟩
          smul_mem' := fun r x ⟨w, hw, hx⟩ =>
            ⟨r * w, W.mul_mem_left r hw, by rw [smul_eq_mul, hx, mul_left_comm]⟩ }
      have hK : Ideal.span {cA} * W ≤ K := by
        rw [Ideal.mul_le]
        intro a ha w hw
        rw [Ideal.mem_span_singleton] at ha
        rcases ha with ⟨r, rfl⟩
        exact ⟨r * w, W.mul_mem_left r hw, mul_assoc cA r w⟩
      rcases hK hzcA with ⟨w', hw', hzw'⟩
      have hcz : cA * z = cA * w' := by rw [mul_comm cA z, hzw']
      rw [mul_left_cancel₀ hcA_ne hcz]
      exact hw'
  have mkU_generic : ∀ {R : Type} [CommRing R] [IsDomain R]
      (I J : Ideal R) (x : R), x ≠ 0 → I * J = Ideal.span {x} →
      ∃ U : (FractionalIdeal (nonZeroDivisors R) (FractionRing R))ˣ,
        (U : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) = I := by
    intro R _ _ I J x hx hIJ
    have hxmap : algebraMap R (FractionRing R) x ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hx
    refine ⟨Units.mkOfMulEqOne
      (I : FractionalIdeal (nonZeroDivisors R) (FractionRing R))
      (FractionalIdeal.spanSingleton (nonZeroDivisors R) (algebraMap R (FractionRing R) x)⁻¹ *
        (J : FractionalIdeal (nonZeroDivisors R) (FractionRing R)))
      ?_, rfl⟩
    rw [mul_left_comm, ← FractionalIdeal.coeIdeal_mul, hIJ,
      FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton,
      inv_mul_cancel₀ hxmap, FractionalIdeal.spanSingleton_one]
  have class_zero_of_top_generic : ∀ {R : Type} [CommRing R] [IsDomain R]
      (U : (FractionalIdeal (nonZeroDivisors R) (FractionRing R))ˣ),
      (U : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) =
        ((⊤ : Ideal R) : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) →
      Additive.ofMul (ClassGroup.mk (FractionRing R) U) = 0 := by
    intro R _ _ U hU
    have hU1 : U = 1 := @Units.ext _ _ U 1 (by rw [hU, FractionalIdeal.coeIdeal_top]; rfl)
    rw [hU1, map_one, ofMul_one]
  have class_mul_iff_ideal_mul : ∀ {R : Type} [CommRing R] [IsDomain R]
      (I₁ I₂ I₃ J₃ : Ideal R) (x₃ : R), x₃ ≠ 0 → I₃ * J₃ = Ideal.span {x₃} →
      ∀ (U₁ U₂ U₃ : (FractionalIdeal (nonZeroDivisors R) (FractionRing R))ˣ),
      (U₁ : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) = I₁ →
      (U₂ : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) = I₂ →
      (U₃ : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) = I₃ →
      (Additive.ofMul (ClassGroup.mk (FractionRing R) U₃) =
        Additive.ofMul (ClassGroup.mk (FractionRing R) U₁) +
          Additive.ofMul (ClassGroup.mk (FractionRing R) U₂) ↔
       ∃ α : R, α ≠ 0 ∧ I₁ * I₂ * J₃ = Ideal.span {α}) := by
    intro R _ _ I₁ I₂ I₃ J₃ x₃ hx₃ hIJ₃ U₁ U₂ U₃ hU₁ hU₂ hU₃
    rcases mkU_generic J₃ I₃ x₃ hx₃ (by rw [Ideal.mul_comm, hIJ₃]) with ⟨Ubar₃, hUbar₃⟩
    have hcoe₃ : ((U₃ * Ubar₃ : (FractionalIdeal (nonZeroDivisors R) (FractionRing R))ˣ) :
        FractionalIdeal (nonZeroDivisors R) (FractionRing R)) =
        ((I₃ * J₃ : Ideal R) : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) := by
      rw [Units.val_mul, FractionalIdeal.coeIdeal_mul, hU₃, hUbar₃]
    have hmk₃ : ClassGroup.mk (FractionRing R) (U₃ * Ubar₃) = 1 :=
      (ClassGroup.mk_eq_one_of_coe_ideal hcoe₃).mpr ⟨x₃, hx₃, hIJ₃⟩
    have hmk_inv : ClassGroup.mk (FractionRing R) Ubar₃ = (ClassGroup.mk (FractionRing R) U₃)⁻¹ :=
        by
      apply eq_inv_of_mul_eq_one_right
      rw [← map_mul]
      exact hmk₃
    have hcoe123 : ((U₁ * U₂ * Ubar₃ : (FractionalIdeal (nonZeroDivisors R) (FractionRing R))ˣ) :
        FractionalIdeal (nonZeroDivisors R) (FractionRing R)) =
        ((I₁ * I₂ * J₃ : Ideal R) : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) := by
      rw [Units.val_mul, Units.val_mul, hU₁, hU₂, hUbar₃,
        FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul]
    rw [← ClassGroup.mk_eq_one_of_coe_ideal hcoe123]
    constructor
    · intro hmk
      have hmk_add : ClassGroup.mk (FractionRing R) U₁ * ClassGroup.mk (FractionRing R) U₂ =
          ClassGroup.mk (FractionRing R) U₃ := by
        apply Additive.ofMul.injective
        rw [ofMul_mul, ← hmk]
      rw [map_mul, map_mul, hmk_add, hmk_inv, mul_inv_cancel]
    · intro hmk123
      have hmk_eq : ClassGroup.mk (FractionRing R) U₃ = ClassGroup.mk (FractionRing R) U₁ *
          ClassGroup.mk (FractionRing R) U₂ := by
        symm
        rw [← mul_inv_eq_one, ← hmk_inv, ← map_mul, ← map_mul]
        exact hmk123
      rw [hmk_eq, ofMul_mul]
  let ι_Z := (ZLoc45 q).subtype
  let π_Z := redZLoc45 q
  let ι_Q := coordRing45LocToQ q
  let π_q := coordRing45LocToMod q
  let rep : J45 ℚ → Polynomial ℚ × Polynomial ℚ :=
    fun D => Classical.choose (h_mumQ.2.2.2 D).exists
  have hrep : ∀ D : J45 ℚ,
      IsReducedMumford45 (rep D).1 (rep D).2 ∧
      j45ClassOfIdeal D (j45MumfordIdeal (rep D).1 (rep D).2) :=
    fun D => Classical.choose_spec (h_mumQ.2.2.2 D).exists
  let I_Q : J45 ℚ → Ideal (CoordRing45 ℚ) :=
    fun D => j45MumfordIdeal (rep D).1 (rep D).2
  let Ibar_Q : J45 ℚ → Ideal (CoordRing45 ℚ) :=
    fun D => j45MumfordIdeal (rep D).1 (-(rep D).2)
  let W_D : J45 ℚ → Ideal (CoordRing45Loc q) :=
    fun D => Ideal.comap ι_Q (I_Q D)
  let Wbar_D : J45 ℚ → Ideal (CoordRing45Loc q) :=
    fun D => Ideal.comap ι_Q (Ibar_Q D)
  let a₀ : J45 ℚ → Polynomial (ZLoc45 q) :=
    fun D => Classical.choose (h_sat (rep D).1 (rep D).2 (hrep D).1)
  have ha₀_ne : ∀ D : J45 ℚ, (a₀ D).map π_Z ≠ 0 :=
    fun D => (Classical.choose_spec (h_sat (rep D).1 (rep D).2 (hrep D).1)).1
  have hW_prod : ∀ D : J45 ℚ, W_D D * Wbar_D D = Ideal.span {⟨a₀ D, 0⟩} :=
    fun D => (Classical.choose_spec (h_sat (rep D).1 (rep D).2 (hrep D).1)).2
  let I_q : J45 ℚ → Ideal (CoordRing45 (ZMod q)) :=
    fun D => Ideal.map π_q (W_D D)
  let Ibar_q : J45 ℚ → Ideal (CoordRing45 (ZMod q)) :=
    fun D => Ideal.map π_q (Wbar_D D)
  let x₀ : J45 ℚ → CoordRing45 (ZMod q) :=
    fun D => ⟨(a₀ D).map π_Z, 0⟩
  have hx₀_ne : ∀ D : J45 ℚ, x₀ D ≠ 0 :=
    fun D h0 => ha₀_ne D (congrArg QuadraticAlgebra.re h0)
  have hIq_prod : ∀ D : J45 ℚ, I_q D * Ibar_q D = Ideal.span {x₀ D} := by
    intro D
    dsimp only [I_q, Ibar_q]
    rw [← Ideal.map_mul, hW_prod D, Ideal.map_span, Set.image_singleton]
    have hpi : π_q ⟨a₀ D, 0⟩ = x₀ D := by
      apply QuadraticAlgebra.ext
      · rfl
      · simp [π_q, coordRing45LocToMod, x₀]
    rw [hpi]
  obtain ⟨U_q, hU_q⟩ :
      ∃ U_q : J45 ℚ → (FractionalIdeal (nonZeroDivisors (CoordRing45 (ZMod q)))
        (FractionRing (CoordRing45 (ZMod q))))ˣ,
        ∀ D, (U_q D : FractionalIdeal (nonZeroDivisors (CoordRing45 (ZMod q)))
          (FractionRing (CoordRing45 (ZMod q)))) = I_q D := by
    have hex : ∀ D, ∃ U : (FractionalIdeal (nonZeroDivisors (CoordRing45 (ZMod q)))
        (FractionRing (CoordRing45 (ZMod q))))ˣ,
        (U : FractionalIdeal (nonZeroDivisors (CoordRing45 (ZMod q)))
          (FractionRing (CoordRing45 (ZMod q)))) = I_q D :=
      fun D => mkU_generic (I_q D) (Ibar_q D) (x₀ D) (hx₀_ne D) (hIq_prod D)
    exact ⟨fun D => Classical.choose (hex D), fun D => Classical.choose_spec (hex D)⟩
  obtain ⟨redFun, hred_of_pair, hred_zero, hred_U⟩ :
      ∃ redFun : J45 ℚ → J45 (ZMod q),
        (∀ (D : J45 ℚ) (a b : Polynomial ℚ),
          IsReducedMumford45 a b →
          j45ClassOfIdeal D (j45MumfordIdeal a b) →
          j45ClassOfIdeal (redFun D) (Ideal.map π_q (Ideal.comap ι_Q (j45MumfordIdeal a b)))) ∧
        redFun 0 = 0 ∧
        (∀ D, redFun D =
          Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 (ZMod q))) (U_q D))) := by
    refine ⟨fun D => Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 (ZMod q))) (U_q D)),
        ?_, ?_, fun _ => rfl⟩
    · intro D a b hred hcls
      have huniq : rep D = (a, b) := (h_mumQ.2.2.2 D).unique (hrep D) ⟨hred, hcls⟩
      refine ⟨U_q D, ?_, rfl⟩
      rw [hU_q D]
      dsimp only [I_q, W_D, I_Q]
      rw [huniq]
    · have h10_red : IsReducedMumford45 (1 : Polynomial ℚ) 0 :=
        ⟨Polynomial.monic_one, by simp, by simp, one_dvd _⟩
      have h10_top : j45MumfordIdeal (1 : Polynomial ℚ) 0 = ⊤ := by
        rw [Ideal.eq_top_iff_one]
        have h1_eq : (⟨(1 : Polynomial ℚ), 0⟩ : CoordRing45 ℚ) = 1 :=
          QuadraticAlgebra.ext rfl rfl
        rw [← h1_eq]
        exact Ideal.subset_span (Set.mem_insert _ _)
      have h10_cls : j45ClassOfIdeal (0 : J45 ℚ) (j45MumfordIdeal (1 : Polynomial ℚ) 0) := by
        refine ⟨1, ?_, by simp⟩
        rw [h10_top, FractionalIdeal.coeIdeal_top]
        rfl
      have huniq : rep 0 = (1, 0) := (h_mumQ.2.2.2 0).unique (hrep 0) ⟨h10_red, h10_cls⟩
      have hU0_top : (U_q 0 : FractionalIdeal (nonZeroDivisors (CoordRing45 (ZMod q)))
          (FractionRing (CoordRing45 (ZMod q)))) =
          ((⊤ : Ideal (CoordRing45 (ZMod q))) : FractionalIdeal
            (nonZeroDivisors (CoordRing45 (ZMod q))) (FractionRing (CoordRing45 (ZMod q)))) := by
        rw [hU_q 0]
        dsimp only [I_q, W_D, I_Q]
        rw [huniq, h10_top, Ideal.comap_top, Ideal.map_top]
      exact class_zero_of_top_generic (U_q 0) hU0_top
  have hred_add : ∀ D₁ D₂ : J45 ℚ, redFun (D₁ + D₂) = redFun D₁ + redFun D₂ := by
    intro D₁ D₂
    let D₃ : J45 ℚ := D₁ + D₂
    rcases (hrep D₁).2 with ⟨U₁, hU₁, hD₁⟩
    rcases (hrep D₂).2 with ⟨U₂, hU₂, hD₂⟩
    rcases (hrep D₃).2 with ⟨U₃, hU₃, hD₃⟩
    have ha₃_ne : (⟨(rep D₃).1, 0⟩ : CoordRing45 ℚ) ≠ 0 := by
      intro h0
      exact (hrep D₃).1.1.ne_zero (congrArg QuadraticAlgebra.re h0)
    have hI₃_prod : I_Q D₃ * Ibar_Q D₃ = Ideal.span {⟨(rep D₃).1, 0⟩} :=
      h_mumQ.2.2.1 (rep D₃).1 (rep D₃).2 (hrep D₃).1.1 (hrep D₃).1.2.2.2
    have hmk_eq : Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U₃) =
        Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U₁) +
          Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U₂) := by
      rw [← hD₁, ← hD₂, ← hD₃]
    rcases (class_mul_iff_ideal_mul (I_Q D₁) (I_Q D₂) (I_Q D₃) (Ibar_Q D₃)
        ⟨(rep D₃).1, 0⟩ ha₃_ne hI₃_prod U₁ U₂ U₃ hU₁ hU₂ hU₃).mp hmk_eq with ⟨α, hα_ne, hI123⟩
    rcases alpha_scale α hα_ne with ⟨α₀, hα₀_π, hspan_α⟩
    rw [hspan_α] at hI123
    let W : Ideal (CoordRing45Loc q) := W_D D₁ * W_D D₂ * Wbar_D D₃
    have hWbar₁ : Wbar_D D₁ = Ideal.map conjLoc (W_D D₁) :=
      conj_comap (rep D₁).1 (rep D₁).2
    have hWbar₂ : Wbar_D D₂ = Ideal.map conjLoc (W_D D₂) :=
      conj_comap (rep D₂).1 (rep D₂).2
    have hWbar₃ : Wbar_D D₃ = Ideal.map conjLoc (W_D D₃) :=
      conj_comap (rep D₃).1 (rep D₃).2
    have hσWbar₃ : Ideal.map conjLoc (Wbar_D D₃) = W_D D₃ := by
      rw [hWbar₃, Ideal.map_map, hconj_idem, Ideal.map_id]
    have hσW : Ideal.map conjLoc W = Wbar_D D₁ * Wbar_D D₂ * W_D D₃ := by
      dsimp only [W]
      rw [Ideal.map_mul, Ideal.map_mul, hWbar₁, hWbar₂, hσWbar₃]
    have hW_conj : W * Ideal.map conjLoc W =
        Ideal.span {⟨a₀ D₁ * a₀ D₂ * a₀ D₃, 0⟩} := by
      have hreord : W * Ideal.map conjLoc W =
          (W_D D₁ * Wbar_D D₁) * (W_D D₂ * Wbar_D D₂) * (W_D D₃ * Wbar_D D₃) := by
        have ideal_reord3 : ∀ {R : Type} [CommRing R] (A₁ A₂ A₃ B₁ B₂ B₃ : Ideal R),
            ((A₁ * A₂) * B₃) * ((B₁ * B₂) * A₃) =
            ((A₁ * B₁) * (A₂ * B₂)) * (A₃ * B₃) := by
          intro R _ A₁ A₂ A₃ B₁ B₂ B₃
          calc ((A₁ * A₂) * B₃) * ((B₁ * B₂) * A₃)
              = (A₁ * A₂) * (B₃ * ((B₁ * B₂) * A₃)) := by rw [mul_assoc]
            _ = (A₁ * A₂) * (((B₁ * B₂) * A₃) * B₃) := by rw [mul_comm B₃]
            _ = (A₁ * A₂) * ((B₁ * B₂) * (A₃ * B₃)) := by rw [mul_assoc (B₁ * B₂)]
            _ = ((A₁ * A₂) * (B₁ * B₂)) * (A₃ * B₃) := by rw [← mul_assoc]
            _ = (A₁ * (A₂ * (B₁ * B₂))) * (A₃ * B₃) := by rw [mul_assoc A₁]
            _ = (A₁ * ((B₁ * B₂) * A₂)) * (A₃ * B₃) := by rw [mul_comm A₂]
            _ = (A₁ * (B₁ * (B₂ * A₂))) * (A₃ * B₃) := by rw [mul_assoc B₁]
            _ = (A₁ * (B₁ * (A₂ * B₂))) * (A₃ * B₃) := by rw [mul_comm B₂]
            _ = ((A₁ * B₁) * (A₂ * B₂)) * (A₃ * B₃) := by rw [← mul_assoc A₁]
        dsimp only [W]
        rw [hσW]
        exact ideal_reord3 (W_D D₁) (W_D D₂) (W_D D₃) (Wbar_D D₁) (Wbar_D D₂) (Wbar_D D₃)
      rw [hreord, hW_prod D₁, hW_prod D₂, hW_prod D₃,
        Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton,
        show (⟨a₀ D₁, 0⟩ : CoordRing45Loc q) * ⟨a₀ D₂, 0⟩ * ⟨a₀ D₃, 0⟩ =
          ⟨a₀ D₁ * a₀ D₂ * a₀ D₃, 0⟩ from
          QuadraticAlgebra.ext (by simp) (by simp)]
    have ha123_ne : (a₀ D₁ * a₀ D₂ * a₀ D₃).map π_Z ≠ 0 := by
      rw [Polynomial.map_mul, Polynomial.map_mul]
      exact mul_ne_zero (mul_ne_zero (ha₀_ne D₁) (ha₀_ne D₂)) (ha₀_ne D₃)
    have hW_sat : ∀ z : CoordRing45Loc q, (q : CoordRing45Loc q) * z ∈ W → z ∈ W :=
      conj_sat W (a₀ D₁ * a₀ D₂ * a₀ D₃) ha123_ne hW_conj
    have hW_eq : W = Ideal.span {α₀} := by
      apply le_antisymm
      · intro w hw
        have hw_map : ι_Q w ∈ Ideal.map ι_Q W := Ideal.mem_map_of_mem ι_Q hw
        have hmap_le : Ideal.map ι_Q W ≤ Ideal.span {ι_Q α₀} := by
          rw [← hI123]
          dsimp only [W]
          rw [Ideal.map_mul, Ideal.map_mul]
          exact Ideal.mul_mono (Ideal.mul_mono Ideal.map_comap_le Ideal.map_comap_le)
              Ideal.map_comap_le
        rw [← prin_sat α₀ hα₀_π, Ideal.mem_comap]
        exact hmap_le hw_map
      · rw [Ideal.span_singleton_le_iff_mem]
        have hmap_eq : Ideal.map ι_Q W = Ideal.span {ι_Q α₀} := by
          dsimp only [W]
          rw [Ideal.map_mul, Ideal.map_mul, ideal_map_comap, ideal_map_comap,
            ideal_map_comap, hI123]
        have hmem_map : ι_Q α₀ ∈ Ideal.map ι_Q W := by
          rw [hmap_eq]
          exact Ideal.subset_span rfl
        rcases ideal_clear W (ι_Q α₀) hmem_map with ⟨k, w, hw, hkw⟩
        have hpow_mem : (q : CoordRing45Loc q) ^ k * α₀ ∈ W := by
          have hqeq : ι_Q ((q : CoordRing45Loc q) ^ k * α₀) = ι_Q w := by
            rw [map_mul, map_pow, map_natCast, hkw]
          rw [locToQ_inj hqeq]
          exact hw
        have hind : ∀ k' : ℕ, (q : CoordRing45Loc q) ^ k' * α₀ ∈ W → α₀ ∈ W := by
          intro k'
          induction k' with
          | zero => intro h; simpa using h
          | succ k' ih =>
            intro h
            rw [pow_succ', mul_assoc] at h
            exact ih (hW_sat _ h)
        exact hind k hpow_mem
    have hIq_123 : I_q D₁ * I_q D₂ * Ibar_q D₃ = Ideal.span {π_q α₀} := by
      dsimp only [I_q, Ibar_q]
      rw [← Ideal.map_mul, ← Ideal.map_mul]
      change Ideal.map π_q W = Ideal.span {π_q α₀}
      rw [hW_eq, Ideal.map_span, Set.image_singleton]
    have hres := (class_mul_iff_ideal_mul (I_q D₁) (I_q D₂) (I_q D₃) (Ibar_q D₃)
      (x₀ D₃) (hx₀_ne D₃) (hIq_prod D₃)
      (U_q D₁) (U_q D₂) (U_q D₃) (hU_q D₁) (hU_q D₂) (hU_q D₃)).mpr ⟨π_q α₀, hα₀_π, hIq_123⟩
    rw [hred_U D₃, hred_U D₁, hred_U D₂]
    exact hres
  let red : J45 ℚ →+ J45 (ZMod q) :=
    { toFun := redFun
      map_zero' := hred_zero
      map_add' := hred_add }
  have hred_pt : ∀ (u : ℤ)
      (hy : (5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval (u : ℚ))
      (hs : 2 * (5 : ℚ) ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval (u : ℚ) ≠ 0),
      j45ClassOfIdeal (red (j45Point (u : ℚ) 5 hy hs))
        (j45MumfordIdeal (Polynomial.X - Polynomial.C (u : ZMod q)) (Polynomial.C 5)) := by
    intro u hy hs
    let a : Polynomial ℚ := Polynomial.X - Polynomial.C (u : ℚ)
    let b : Polynomial ℚ := Polynomial.C (5 : ℚ)
    have hred_ab : IsReducedMumford45 a b := by
      refine ⟨Polynomial.monic_X_sub_C _, ?_, ?_, ?_⟩
      · dsimp only [a]; rw [Polynomial.natDegree_X_sub_C]; norm_num
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by rw [Polynomial.degree_X_sub_C]; decide)
      · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_C, ← hy, sub_self]
    have hcls_ab : j45ClassOfIdeal (j45Point (u : ℚ) 5 hy hs) (j45MumfordIdeal a b) :=
      ⟨j45PointUnit (u : ℚ) 5 hy hs, rfl, rfl⟩
    have hcomap_ab : Ideal.comap ι_Q (j45MumfordIdeal a b) =
        Ideal.span {(⟨Polynomial.X - Polynomial.C (u : ZLoc45 q), 0⟩ : CoordRing45Loc q),
          ⟨-Polynomial.C (5 : ZLoc45 q), 1⟩} := by
      apply le_antisymm
      · intro z hz
        rw [Ideal.mem_comap] at hz
        let z' : CoordRing45Loc q := z - ⟨z.im, 0⟩ * ⟨-Polynomial.C (5 : ZLoc45 q), 1⟩
        have hz'_eq : z' = ⟨z.re + z.im * Polynomial.C (5 : ZLoc45 q), 0⟩ := by
          apply QuadraticAlgebra.ext
          · simp only [z', QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul, mul_zero, zero_mul,
              add_zero]
            ring
          · simp only [z', QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul, mul_one, zero_mul,
              add_zero, sub_self]
        have hgen2_mem : (⟨-Polynomial.C (5 : ZLoc45 q), 1⟩ : CoordRing45Loc q) ∈
            Ideal.comap ι_Q (j45MumfordIdeal a b) := by
          rw [Ideal.mem_comap]
          have hι_gen2 : ι_Q ⟨-Polynomial.C (5 : ZLoc45 q), 1⟩ = ⟨-b, 1⟩ := by
            apply QuadraticAlgebra.ext
            · simp [ι_Q, coordRing45LocToQ, b, map_ofNat]
            · simp [ι_Q, coordRing45LocToQ]
          rw [hι_gen2]
          exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        have hz'_mem : ι_Q z' ∈ j45MumfordIdeal a b := by
          rw [← Ideal.mem_comap]
          exact Ideal.sub_mem _ hz (Ideal.mul_mem_left _ _ hgen2_mem)
        let ev : CoordRing45 ℚ →+* ℚ :=
          { toFun := fun w => w.re.eval (u : ℚ) + w.im.eval (u : ℚ) * (5 : ℚ)
            map_one' := by
              change (1 : Polynomial ℚ).eval (u : ℚ) + (0 : Polynomial ℚ).eval (u : ℚ) * 5 = 1
              simp
            map_mul' := fun w₁ w₂ => by
              simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Polynomial.eval_add,
                Polynomial.eval_mul, zero_mul, add_zero]
              linear_combination -(w₁.im.eval (u : ℚ) * w₂.im.eval (u : ℚ)) * hy
            map_zero' := by
              change (0 : Polynomial ℚ).eval (u : ℚ) + (0 : Polynomial ℚ).eval (u : ℚ) * 5 = 0
              simp
            map_add' := fun w₁ w₂ => by
              simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, Polynomial.eval_add]
              ring }
        have hker : j45MumfordIdeal a b ≤ RingHom.ker ev := by
          rw [j45MumfordIdeal, Ideal.span_le]
          rintro w (rfl | rfl) <;> simp [ev, a, b]
        have hev0 : ev (ι_Q z') = 0 := hker hz'_mem
        have hpoly_ev : ((z.re + z.im * Polynomial.C (5 : ZLoc45 q)).map ι_Z).eval (u : ℚ) = 0 := by
          have h1 : ι_Q z' = ⟨(z.re + z.im * Polynomial.C (5 : ZLoc45 q)).map ι_Z, 0⟩ := by
            rw [hz'_eq]
            apply QuadraticAlgebra.ext
            · rfl
            · simp [ι_Q, coordRing45LocToQ]
          rw [h1] at hev0
          simpa [ev] using hev0
        have hev_Z : (z.re + z.im * Polynomial.C (5 : ZLoc45 q)).eval (u : ZLoc45 q) = 0 := by
          apply Subring.subtype_injective (ZLoc45 q)
          rw [map_zero, ← Polynomial.eval_map_apply]
          have hiu : ι_Z (u : ZLoc45 q) = (u : ℚ) := map_intCast ι_Z u
          rwa [hiu]
        have hdvd : Polynomial.X - Polynomial.C (u : ZLoc45 q) ∣
            z.re + z.im * Polynomial.C (5 : ZLoc45 q) :=
          Polynomial.dvd_iff_isRoot.mpr hev_Z
        rcases hdvd with ⟨t, ht⟩
        have hz_comb : z = ⟨t, 0⟩ * ⟨Polynomial.X - Polynomial.C (u : ZLoc45 q), 0⟩ +
            ⟨z.im, 0⟩ * ⟨-Polynomial.C (5 : ZLoc45 q), 1⟩ := by
          apply QuadraticAlgebra.ext
          · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, mul_zero, zero_mul,
              add_zero]
            linear_combination ht
          · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, mul_zero, zero_mul,
              mul_one, add_zero, zero_add]
        rw [hz_comb]
        exact Ideal.add_mem _
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton
            _))))
      · rw [Ideal.span_le]
        rintro w (rfl | rfl) <;> rw [SetLike.mem_coe, Ideal.mem_comap]
        · have h1 : ι_Q ⟨Polynomial.X - Polynomial.C (u : ZLoc45 q), 0⟩ = ⟨a, 0⟩ := by
            apply QuadraticAlgebra.ext
            · simp [ι_Q, coordRing45LocToQ, a, map_intCast]
            · simp [ι_Q, coordRing45LocToQ]
          rw [h1]
          exact Ideal.subset_span (Set.mem_insert _ _)
        · have h2 : ι_Q ⟨-Polynomial.C (5 : ZLoc45 q), 1⟩ = ⟨-b, 1⟩ := by
            apply QuadraticAlgebra.ext
            · simp [ι_Q, coordRing45LocToQ, b, map_ofNat]
            · simp [ι_Q, coordRing45LocToQ]
          rw [h2]
          exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hmap_ab : Ideal.map π_q (Ideal.comap ι_Q (j45MumfordIdeal a b)) =
        j45MumfordIdeal (Polynomial.X - Polynomial.C (u : ZMod q)) (Polynomial.C 5) := by
      rw [hcomap_ab, Ideal.map_span, Set.image_pair, j45MumfordIdeal]
      have h1 : π_q ⟨Polynomial.X - Polynomial.C (u : ZLoc45 q), 0⟩ =
          ⟨Polynomial.X - Polynomial.C (u : ZMod q), 0⟩ := by
        apply QuadraticAlgebra.ext
        · simp [π_q, coordRing45LocToMod, map_intCast]
        · simp [π_q, coordRing45LocToMod]
      have h2 : π_q ⟨-Polynomial.C (5 : ZLoc45 q), 1⟩ = ⟨-Polynomial.C (5 : ZMod q), 1⟩ := by
        apply QuadraticAlgebra.ext
        · simp [π_q, coordRing45LocToMod, map_ofNat]
        · simp [π_q, coordRing45LocToMod]
      rw [h1, h2]
    have hres := hred_of_pair (j45Point (u : ℚ) 5 hy hs) a b hred_ab hcls_ab
    rwa [hmap_ab] at hres
  have hEvalF : ∀ x : ℚ, (curvePoly45 ℚ).eval x = 5 * (x ^ 5 - 5 * x ^ 3 + 4 * x + 5) := by
    intro x
    simp only [curvePoly45, polyF45, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
  have hj45_eq : ∀ (u₁ u₂ : ℚ)
      (h1 : (5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval u₁)
      (s1 : 2 * (5 : ℚ) ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval u₁ ≠ 0)
      (h2 : (5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval u₂)
      (s2 : 2 * (5 : ℚ) ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval u₂ ≠ 0),
      u₁ = u₂ → j45Point u₁ 5 h1 s1 = j45Point u₂ 5 h2 s2 := by
    rintro u _ h1 s1 h2 s2 rfl; rfl
  have hy_m2 : (5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval ((-2 : ℤ) : ℚ) := by rw [hEvalF]; norm_num
  have hy_m1 : (5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval ((-1 : ℤ) : ℚ) := by rw [hEvalF]; norm_num
  have hy_0 : (5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval ((0 : ℤ) : ℚ) := by rw [hEvalF]; norm_num
  have hy_1 : (5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval ((1 : ℤ) : ℚ) := by rw [hEvalF]; norm_num
  have hs_5 : ∀ x : ℚ, 2 * (5 : ℚ) ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval x ≠ 0 :=
    fun _ => Or.inl (by norm_num)
  have hP1 : j45ClassOfIdeal (red P1_45)
      (j45MumfordIdeal (Polynomial.X - Polynomial.C (-2 : ZMod q)) (Polynomial.C 5)) := by
    have h := hred_pt (-2) hy_m2 (hs_5 _)
    have hpt : j45Point ((-2 : ℤ) : ℚ) 5 hy_m2 (hs_5 _) = P1_45 :=
      hj45_eq _ _ _ _ _ _ (by norm_num)
    have hcast : ((-2 : ℤ) : ZMod q) = (-2 : ZMod q) := by push_cast; rfl
    rwa [hpt, hcast] at h
  have hP2 : j45ClassOfIdeal (red P2_45)
      (j45MumfordIdeal (Polynomial.X - Polynomial.C (-1 : ZMod q)) (Polynomial.C 5)) := by
    have h := hred_pt (-1) hy_m1 (hs_5 _)
    have hpt : j45Point ((-1 : ℤ) : ℚ) 5 hy_m1 (hs_5 _) = P2_45 :=
      hj45_eq _ _ _ _ _ _ (by norm_num)
    have hcast : ((-1 : ℤ) : ZMod q) = (-1 : ZMod q) := by push_cast; rfl
    rwa [hpt, hcast] at h
  have hP3 : j45ClassOfIdeal (red P3_45)
      (j45MumfordIdeal (Polynomial.X - Polynomial.C (0 : ZMod q)) (Polynomial.C 5)) := by
    have h := hred_pt 0 hy_0 (hs_5 _)
    have hpt : j45Point ((0 : ℤ) : ℚ) 5 hy_0 (hs_5 _) = P3_45 :=
      hj45_eq _ _ _ _ _ _ (by norm_num)
    have hcast : ((0 : ℤ) : ZMod q) = (0 : ZMod q) := by push_cast; rfl
    rwa [hpt, hcast] at h
  have hP4 : j45ClassOfIdeal (red P4_45)
      (j45MumfordIdeal (Polynomial.X - Polynomial.C (1 : ZMod q)) (Polynomial.C 5)) := by
    have h := hred_pt 1 hy_1 (hs_5 _)
    have hpt : j45Point ((1 : ℤ) : ℚ) 5 hy_1 (hs_5 _) = P4_45 :=
      hj45_eq _ _ _ _ _ _ (by norm_num)
    have hcast : ((1 : ℤ) : ZMod q) = (1 : ZMod q) := by push_cast; rfl
    rwa [hpt, hcast] at h
  exact ⟨red, hP1, hP2, hP3, hP4⟩

end SingmastersConjecture

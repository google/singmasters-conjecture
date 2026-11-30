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

set_option maxHeartbeats 1000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_saturation_case2_witness (q : ℕ) [Fact q.Prime]
    (a b : Polynomial ℚ) (hab : IsReducedMumford45 a b) (hdeg : a.natDegree = 2)
    (a₀ : Polynomial (ZLoc45 q)) (ha : a₀.map (ZLoc45 q).subtype = a)
    (hb_nint : b.coeff 1 ∉ ZLoc45 q ∨ b.coeff 0 ∉ ZLoc45 q) :
    a₀.map (redZLoc45 q) ≠ 0 ∧
    ∃ u : CoordRing45Loc q, coordRing45LocToMod q u = 1 ∧
      ⟨a₀, 0⟩ * u ∈ Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a b) *
        Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a (-b)) :=
by
  have hq_prime : Nat.Prime q := Fact.out
  have hq_ne0_nat : q ≠ 0 := hq_prime.ne_zero
  have hq_ne0_Q : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_ne0_nat
  have hsub_inj : Function.Injective (ZLoc45 q).subtype := Subtype.val_injective
  have ha₀_monic : a₀.Monic := by
    have hmap_monic : (a₀.map (ZLoc45 q).subtype).Monic := by
      rw [ha]
      exact hab.1
    exact Polynomial.monic_of_injective hsub_inj hmap_monic
  have ha₀_deg : a₀.natDegree = 2 := by
    rw [← Polynomial.natDegree_map_eq_of_injective hsub_inj a₀, ha, hdeg]
  let a₀_bar : Polynomial (ZMod q) := a₀.map (redZLoc45 q)
  have ha₀_bar_monic : a₀_bar.Monic := ha₀_monic.map (redZLoc45 q)
  have ha₀_bar_ne : a₀_bar ≠ 0 := ha₀_bar_monic.ne_zero
  have ha₀_bar_deg : a₀_bar.natDegree = 2 := by
    rw [ha₀_monic.natDegree_map (redZLoc45 q)]
    exact ha₀_deg
  set b₁ : ℚ := b.coeff 1
  set b₀ : ℚ := b.coeff 0
  have hb_eq : b = Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀ := by
    have hdegb : b.degree < (2 : WithBot ℕ) := by
      have hdega : a.degree = (2 : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hab.1.ne_zero, hdeg]
        rfl
      rw [← hdega]
      exact hab.2.2.1
    ext n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [b₀]
    · rcases eq_or_ne n 1 with rfl | hn1
      · simp [b₁]
      · have hn2 : 2 ≤ n := by omega
        have hcoeff0 : b.coeff n = 0 :=
          Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdegb (by exact_mod_cast hn2))
        rw [hcoeff0]
        simp [Polynomial.coeff_X, Polynomial.coeff_C, hn0, hn1.symm]
  have hpow_mem : ∀ (x : ℚ) (m : ℕ), x.den.factorization q ≤ m → (q : ℚ) ^ m * x ∈ ZLoc45 q := by
    intro x m hm
    set e := x.den.factorization q
    set d₀ := x.den / q ^ e
    have hfac_eq : q ^ e * d₀ = x.den := Nat.ordProj_mul_ordCompl_eq_self x.den q
    have hd₀_ndvd : ¬ q ∣ d₀ := Nat.not_dvd_ordCompl hq_prime x.den_nz
    have hd₀_ne0 : d₀ ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hfac_eq
      exact x.den_nz hfac_eq.symm
    set r := m - e
    have hm_eq : m = e + r := by omega
    have hz_eq : (q : ℚ) ^ m * x = Rat.divInt ((q : ℤ) ^ r * x.num) (d₀ : ℤ) := by
      have hdenQ : (x.den : ℚ) = (q : ℚ) ^ e * (d₀ : ℚ) := by exact_mod_cast hfac_eq.symm
      have hd₀Q : (d₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₀_ne0
      have hqeQ : (q : ℚ) ^ e ≠ 0 := pow_ne_zero e hq_ne0_Q
      calc (q : ℚ) ^ m * x
          = (q : ℚ) ^ (e + r) * ((x.num : ℚ) / (x.den : ℚ)) := by rw [hm_eq, Rat.num_div_den]
        _ = (q : ℚ) ^ (e + r) * ((x.num : ℚ) / ((q : ℚ) ^ e * (d₀ : ℚ))) := by rw [hdenQ]
        _ = (((q : ℤ) ^ r * x.num : ℤ) : ℚ) / (d₀ : ℚ) := by
            rw [pow_add]; push_cast; field_simp
        _ = (Rat.divInt ((q : ℤ) ^ r * x.num) (d₀ : ℤ) : ℚ) := (Rat.divInt_eq_div _ _).symm
    have hz_dvd : (Rat.divInt ((q : ℤ) ^ r * x.num) (d₀ : ℤ)).den ∣ d₀ :=
      Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
    change ¬ q ∣ ((q : ℚ) ^ m * x).den
    rw [hz_eq]
    exact fun hd => hd₀_ndvd (dvd_trans hd hz_dvd)
  have hpow_nint : ∀ x : ℚ, x ∉ ZLoc45 q →
      1 ≤ x.den.factorization q ∧
      ∀ hmem : (q : ℚ) ^ (x.den.factorization q) * x ∈ ZLoc45 q,
        redZLoc45 q ⟨(q : ℚ) ^ (x.den.factorization q) * x, hmem⟩ ≠ 0 := by
    intro x hx
    have hq_dvd_den : q ∣ x.den := by
      by_contra hnd
      exact hx hnd
    set e := x.den.factorization q
    have he_pos : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hq_prime x.den_nz hq_dvd_den
    refine ⟨he_pos, fun hmem => ?_⟩
    set d₀ := x.den / q ^ e
    have hfac_eq : q ^ e * d₀ = x.den := Nat.ordProj_mul_ordCompl_eq_self x.den q
    have hd₀_ne0 : d₀ ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hfac_eq
      exact x.den_nz hfac_eq.symm
    set z : ℚ := (q : ℚ) ^ e * x
    have hz_div : (z.num : ℚ) / (z.den : ℚ) = (x.num : ℚ) / (d₀ : ℚ) := by
      have hdenQ : (x.den : ℚ) = (q : ℚ) ^ e * (d₀ : ℚ) := by exact_mod_cast hfac_eq.symm
      have hd₀Q : (d₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₀_ne0
      have hqeQ : (q : ℚ) ^ e ≠ 0 := pow_ne_zero e hq_ne0_Q
      calc (z.num : ℚ) / (z.den : ℚ)
          = (q : ℚ) ^ e * x := Rat.num_div_den z
        _ = (q : ℚ) ^ e * ((x.num : ℚ) / (x.den : ℚ)) := by rw [Rat.num_div_den]
        _ = (q : ℚ) ^ e * ((x.num : ℚ) / ((q : ℚ) ^ e * (d₀ : ℚ))) := by rw [hdenQ]
        _ = (x.num : ℚ) / (d₀ : ℚ) := by field_simp
    have hzQ : (z.num : ℚ) * (d₀ : ℚ) = (x.num : ℚ) * (z.den : ℚ) := by
      have hdzQ : (z.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.den_nz
      have hd₀Q : (d₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₀_ne0
      field_simp at hz_div
      linarith
    have hzZ : z.num * (d₀ : ℤ) = x.num * (z.den : ℤ) := by exact_mod_cast hzQ
    have hz_mod : (z.num : ZMod q) * (d₀ : ZMod q) = (x.num : ZMod q) * (z.den : ZMod q) := by
      simpa using congrArg (Int.cast : ℤ → ZMod q) hzZ
    have hxnum_nz : (x.num : ZMod q) ≠ 0 := by
      intro h0
      have hd1 : (q : ℤ) ∣ x.num := (ZMod.intCast_zmod_eq_zero_iff_dvd x.num q).mp h0
      have hd2 : q ∣ x.num.natAbs := Int.natCast_dvd.mp hd1
      have hgcd : q ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd hd2 hq_dvd_den
      rw [x.reduced] at hgcd
      exact hq_prime.not_dvd_one hgcd
    have hzden_nz : (z.den : ZMod q) ≠ 0 := by
      intro h0
      exact hmem ((ZMod.natCast_eq_zero_iff z.den q).mp h0)
    intro hred0
    have hznum_nz : (z.num : ZMod q) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hz_mod
      rcases mul_eq_zero.mp hz_mod.symm with h | h
      · exact hxnum_nz h
      · exact hzden_nz h
    have hzden_inv_nz : ((z.den : ZMod q))⁻¹ ≠ 0 := inv_ne_zero hzden_nz
    apply mul_ne_zero hznum_nz hzden_inv_nz
    simpa [redZLoc45, z] using hred0
  set t₁ : ℕ := b₁.den.factorization q
  set t₀ : ℕ := b₀.den.factorization q
  set t : ℕ := max t₁ t₀
  have ht_pos : 1 ≤ t := by
    rcases hb_nint with hb1 | hb0
    · exact le_trans (hpow_nint b₁ hb1).1 (le_max_left t₁ t₀)
    · exact le_trans (hpow_nint b₀ hb0).1 (le_max_right t₁ t₀)
  have hc₁_mem : (q : ℚ) ^ t * b₁ ∈ ZLoc45 q := hpow_mem b₁ t (le_max_left t₁ t₀)
  have hc₀_mem : (q : ℚ) ^ t * b₀ ∈ ZLoc45 q := hpow_mem b₀ t (le_max_right t₁ t₀)
  let c₁ : ZLoc45 q := ⟨(q : ℚ) ^ t * b₁, hc₁_mem⟩
  let c₀ : ZLoc45 q := ⟨(q : ℚ) ^ t * b₀, hc₀_mem⟩
  have hc_nz : redZLoc45 q c₁ ≠ 0 ∨ redZLoc45 q c₀ ≠ 0 := by
    rcases le_total t₀ t₁ with hle | hle
    · have ht1_eq : t = t₁ := max_eq_left hle
      have ht1_pos : 1 ≤ t₁ := by omega
      have hb1_nint : b₁ ∉ ZLoc45 q := by
        intro hb1_in
        have hzero : t₁ = 0 := Nat.factorization_eq_zero_of_not_dvd hb1_in
        omega
      have hmem1 : (q : ℚ) ^ t₁ * b₁ ∈ ZLoc45 q := hpow_mem b₁ t₁ (le_refl t₁)
      have hne1 := (hpow_nint b₁ hb1_nint).2 hmem1
      have hceq : c₁ = ⟨(q : ℚ) ^ t₁ * b₁, hmem1⟩ := by
        apply Subtype.ext
        dsimp [c₁]
        rw [ht1_eq]
      rw [hceq]
      exact Or.inl hne1
    · have ht0_eq : t = t₀ := max_eq_right hle
      have ht0_pos : 1 ≤ t₀ := by omega
      have hb0_nint : b₀ ∉ ZLoc45 q := by
        intro hb0_in
        have hzero : t₀ = 0 := Nat.factorization_eq_zero_of_not_dvd hb0_in
        omega
      have hmem0 : (q : ℚ) ^ t₀ * b₀ ∈ ZLoc45 q := hpow_mem b₀ t₀ (le_refl t₀)
      have hne0 := (hpow_nint b₀ hb0_nint).2 hmem0
      have hceq : c₀ = ⟨(q : ℚ) ^ t₀ * b₀, hmem0⟩ := by
        apply Subtype.ext
        dsimp [c₀]
        rw [ht0_eq]
      rw [hceq]
      exact Or.inr hne0
  let b_A : Polynomial (ZLoc45 q) := Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀
  have hbA_map_Q : b_A.map (ZLoc45 q).subtype = Polynomial.C ((q : ℚ) ^ t) * b := by
    rw [hb_eq]
    simp only [b_A, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
    have hc1Q : (ZLoc45 q).subtype c₁ = (q : ℚ) ^ t * b₁ := rfl
    have hc0Q : (ZLoc45 q).subtype c₀ = (q : ℚ) ^ t * b₀ := rfl
    rw [hc1Q, hc0Q, Polynomial.C_mul, Polynomial.C_mul]
    ring
  let b_A_bar : Polynomial (ZMod q) := b_A.map (redZLoc45 q)
  have hbA_bar_eq : b_A_bar = Polynomial.C (redZLoc45 q c₁) * Polynomial.X +
      Polynomial.C (redZLoc45 q c₀) := by
    simp [b_A_bar, b_A]
  have hbA_bar_ne : b_A_bar ≠ 0 := by
    intro h0
    rcases hc_nz with h1 | h0'
    · apply h1
      have hcoeff := congrArg (fun p : Polynomial (ZMod q) => p.coeff 1) h0
      simpa [hbA_bar_eq] using hcoeff
    · apply h0'
      have hcoeff := congrArg (fun p : Polynomial (ZMod q) => p.coeff 0) h0
      simpa [hbA_bar_eq] using hcoeff
  have hbA_bar_deg : b_A_bar.natDegree ≤ 1 := by
    rw [hbA_bar_eq]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    · simp
  let qt : ZLoc45 q := (q : ZLoc45 q) ^ t
  have hqt_Q : (ZLoc45 q).subtype qt = (q : ℚ) ^ t := by
    simp [qt]
  let F_A : Polynomial (ZLoc45 q) := curvePoly45 (ZLoc45 q)
  have hFA_Q : F_A.map (ZLoc45 q).subtype = curvePoly45 ℚ := by
    simp [F_A, curvePoly45, polyF45, Polynomial.map_mul, Polynomial.map_add,
      Polynomial.map_sub, Polynomial.map_pow]
  let P : Polynomial (ZLoc45 q) := Polynomial.C (qt ^ 2) * F_A - b_A ^ 2
  let R₀ : Polynomial (ZLoc45 q) := P %ₘ a₀
  let Q₀ : Polynomial (ZLoc45 q) := P /ₘ a₀
  have hdiv : R₀ + a₀ * Q₀ = P := Polynomial.modByMonic_add_div P a₀
  have hR₀_map : R₀.map (ZLoc45 q).subtype = (P.map (ZLoc45 q).subtype) %ₘ a := by
    dsimp only [R₀]
    rw [Polynomial.map_modByMonic _ ha₀_monic, ha]
  have hP_map : P.map (ZLoc45 q).subtype = Polynomial.C (((q : ℚ) ^ t) ^ 2) * (curvePoly45 ℚ -
      b ^ 2) := by
    simp only [P, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      map_pow, hqt_Q, hFA_Q, hbA_map_Q]
    ring
  have hdvd_P : a ∣ P.map (ZLoc45 q).subtype := by
    rw [hP_map]
    exact dvd_mul_of_dvd_right hab.2.2.2 _
  have hR₀_map_zero : R₀.map (ZLoc45 q).subtype = 0 := by
    rw [hR₀_map]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hab.1).mpr hdvd_P
  have hR₀_zero : R₀ = 0 := by
    apply Polynomial.map_injective (ZLoc45 q).subtype hsub_inj
    rw [hR₀_map_zero, Polynomial.map_zero]
  have haQ : a₀ * Q₀ = Polynomial.C (qt ^ 2) * F_A - b_A ^ 2 := by
    have h := hdiv
    rw [hR₀_zero, zero_add] at h
    exact h
  let w : CoordRing45Loc q := ⟨-b_A, Polynomial.C qt⟩
  let wbar : CoordRing45Loc q := ⟨b_A, Polynomial.C qt⟩
  have hw_mem : w ∈ Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a b) := by
    rw [Ideal.mem_comap]
    have hq_eq : coordRing45LocToQ q w =
        ⟨Polynomial.C ((q : ℚ) ^ t), 0⟩ * ⟨-b, 1⟩ := by
      apply QuadraticAlgebra.ext
      · simp [coordRing45LocToQ, w, hbA_map_Q]
      · simp [coordRing45LocToQ, w, hqt_Q]
    rw [hq_eq]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hwbar_mem : wbar ∈ Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a (-b)) := by
    rw [Ideal.mem_comap]
    have hq_eq : coordRing45LocToQ q wbar =
        ⟨Polynomial.C ((q : ℚ) ^ t), 0⟩ * ⟨-(-b), 1⟩ := by
      apply QuadraticAlgebra.ext
      · simp [coordRing45LocToQ, wbar, hbA_map_Q]
      · simp [coordRing45LocToQ, wbar, hqt_Q]
    rw [hq_eq]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hww_eq : w * wbar = ⟨a₀, 0⟩ * ⟨Q₀, 0⟩ := by
    have hCqt : Polynomial.C (qt ^ 2) = Polynomial.C qt * Polynomial.C qt := by
      rw [sq, Polynomial.C_mul]
    apply QuadraticAlgebra.ext
    · simp only [w, wbar, QuadraticAlgebra.re_mul, mul_zero, add_zero]
      rw [haQ]
      dsimp only [F_A]
      rw [hCqt]
      ring
    · simp only [w, wbar, QuadraticAlgebra.im_mul, mul_zero, zero_mul, add_zero]
      ring
  have haQ_mem : (⟨a₀, 0⟩ : CoordRing45Loc q) * ⟨Q₀, 0⟩ ∈
      Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a b) *
        Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a (-b)) := by
    rw [← hww_eq]
    exact Ideal.mul_mem_mul hw_mem hwbar_mem
  have hqt_mod : redZLoc45 q qt = 0 := by
    dsimp only [qt]
    rw [map_pow, map_natCast, ZMod.natCast_self, zero_pow (by omega)]
  have hqt2_mod : redZLoc45 q (qt ^ 2) = 0 := by
    rw [map_pow, hqt_mod]
    norm_num
  let Q₀_bar : Polynomial (ZMod q) := Q₀.map (redZLoc45 q)
  have hbar_eq : a₀_bar * Q₀_bar = -(b_A_bar ^ 2) := by
    have hmap := congrArg (Polynomial.map (redZLoc45 q)) haQ
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_pow] at hmap
    rw [hqt2_mod, Polynomial.C_0, zero_mul, zero_sub] at hmap
    exact hmap
  have hQ₀_bar_ne : Q₀_bar ≠ 0 := by
    intro h0
    have hrhs_ne : -(b_A_bar ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hbA_bar_ne)
    rw [h0, mul_zero] at hbar_eq
    exact hrhs_ne hbar_eq.symm
  have hQ₀_bar_deg : Q₀_bar.natDegree = 0 := by
    have hdeg_eq := congrArg Polynomial.natDegree hbar_eq
    rw [Polynomial.natDegree_mul ha₀_bar_ne hQ₀_bar_ne, ha₀_bar_deg,
      Polynomial.natDegree_neg, Polynomial.natDegree_pow] at hdeg_eq
    omega
  let lam : ZMod q := Q₀_bar.coeff 0
  have hQ₀_bar_C : Q₀_bar = Polynomial.C lam :=
    Polynomial.eq_C_of_natDegree_eq_zero hQ₀_bar_deg
  have hlam_ne : lam ≠ 0 := by
    intro h0
    apply hQ₀_bar_ne
    rw [hQ₀_bar_C, h0, map_zero]
  let η : ZLoc45 q := ((lam⁻¹).val : ZLoc45 q)
  have hη_mod : redZLoc45 q η = lam⁻¹ := by
    dsimp only [η]
    rw [map_natCast, ZMod.natCast_zmod_val]
  let u : CoordRing45Loc q := ⟨Polynomial.C η * Q₀, 0⟩
  refine ⟨ha₀_bar_ne, u, ?_, ?_⟩
  · apply QuadraticAlgebra.ext
    · change (Polynomial.C η * Q₀).map (redZLoc45 q) = 1
      rw [Polynomial.map_mul, Polynomial.map_C, hη_mod]
      change Polynomial.C lam⁻¹ * Q₀_bar = 1
      rw [hQ₀_bar_C, ← Polynomial.C_mul, inv_mul_cancel₀ hlam_ne, Polynomial.C_1]
    · change (0 : Polynomial (ZLoc45 q)).map (redZLoc45 q) = 0
      simp
  · have hprod : (⟨a₀, 0⟩ : CoordRing45Loc q) * u = ⟨Polynomial.C η, 0⟩ * (⟨a₀, 0⟩ * ⟨Q₀, 0⟩) := by
      apply QuadraticAlgebra.ext
      · simp [u]
        ring
      · simp [u]
    rw [hprod]
    exact Ideal.mul_mem_left _ _ haQ_mem

end SingmastersConjecture

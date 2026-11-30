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
public import SingmastersConjecture.FourFive.Jacobian.ThreeSaturation.ColonReduction
public import SingmastersConjecture.FourFive.Jacobian.ThreeSaturation.IntegralWitness
public import SingmastersConjecture.FourFive.Jacobian.ThreeSaturation.Case2Witness
public import SingmastersConjecture.FourFive.Jacobian.ThreeSaturation.Case4Newton
public import SingmastersConjecture.FourFive.Jacobian.ThreeSaturation.Case4Witness

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 2000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_mumford_q_saturation (q : ℕ) [Fact q.Prime] [Fact ((5 : ZMod q) ≠ 0)]
    (h2 : (2 : ZMod q) ≠ 0) (hsf : Squarefree (polyF45 (ZMod q)))
    (a b : Polynomial ℚ) (hab : IsReducedMumford45 a b) :
    ∃ a₀ : Polynomial (ZLoc45 q),
      a₀.map (redZLoc45 q) ≠ 0 ∧
      Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a b) *
        Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a (-b)) =
      Ideal.span {⟨a₀, 0⟩} :=
by
  have hq_prime : Nat.Prime q := Fact.out
  have hq_ne0_nat : q ≠ 0 := hq_prime.ne_zero
  have hq_ne0_Q : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_ne0_nat
  have hq_prime_Z : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq_prime
  have hred_surj : Function.Surjective (redZLoc45 q) := by
    intro y
    exact ⟨(y.val : ZLoc45 q), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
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
  have hpow_gt_mod : ∀ (x : ℚ) (m : ℕ), x.den.factorization q < m →
      ∀ hmem : (q : ℚ) ^ m * x ∈ ZLoc45 q, redZLoc45 q ⟨(q : ℚ) ^ m * x, hmem⟩ = 0 := by
    intro x m hm hmem
    set e := x.den.factorization q
    set d₀ := x.den / q ^ e
    have hfac_eq : q ^ e * d₀ = x.den := Nat.ordProj_mul_ordCompl_eq_self x.den q
    have hd₀_ndvd : ¬ q ∣ d₀ := Nat.not_dvd_ordCompl hq_prime x.den_nz
    have hd₀_ne0 : d₀ ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hfac_eq
      exact x.den_nz hfac_eq.symm
    have hd₀_zmod : (d₀ : ZMod q) ≠ 0 := fun h0 =>
      hd₀_ndvd ((ZMod.natCast_eq_zero_iff d₀ q).mp h0)
    set r := m - e
    have hr_pos : 1 ≤ r := by omega
    have hm_eq : m = e + r := by omega
    set z : ℚ := (q : ℚ) ^ m * x
    have hz_div : (z.num : ℚ) / (z.den : ℚ) = ((q : ℤ) ^ r * x.num : ℚ) / (d₀ : ℚ) := by
      have hdenQ : (x.den : ℚ) = (q : ℚ) ^ e * (d₀ : ℚ) := by exact_mod_cast hfac_eq.symm
      have hd₀Q : (d₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₀_ne0
      have hqeQ : (q : ℚ) ^ e ≠ 0 := pow_ne_zero e hq_ne0_Q
      calc (z.num : ℚ) / (z.den : ℚ)
          = (q : ℚ) ^ m * x := Rat.num_div_den z
        _ = (q : ℚ) ^ (e + r) * ((x.num : ℚ) / (x.den : ℚ)) := by rw [hm_eq, Rat.num_div_den]
        _ = (q : ℚ) ^ (e + r) * ((x.num : ℚ) / ((q : ℚ) ^ e * (d₀ : ℚ))) := by rw [hdenQ]
        _ = ((q : ℤ) ^ r * x.num : ℚ) / (d₀ : ℚ) := by
            rw [pow_add]; push_cast; field_simp
    have hzQ : (z.num : ℚ) * (d₀ : ℚ) = ((q : ℤ) ^ r * x.num : ℚ) * (z.den : ℚ) := by
      have hdzQ : (z.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.den_nz
      have hd₀Q : (d₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₀_ne0
      field_simp at hz_div
      linarith
    have hzZ : z.num * (d₀ : ℤ) = ((q : ℤ) ^ r * x.num) * (z.den : ℤ) := by
      exact_mod_cast hzQ
    have hz_mod : (z.num : ZMod q) * (d₀ : ZMod q) =
        (((q : ZMod q) ^ r * (x.num : ZMod q)) * (z.den : ZMod q)) := by
      simpa using congrArg (Int.cast : ℤ → ZMod q) hzZ
    have hqr_mod : (q : ZMod q) ^ r = 0 := by
      rw [ZMod.natCast_self, zero_pow (by omega)]
    rw [hqr_mod, zero_mul, zero_mul] at hz_mod
    have hz_num_mod : (z.num : ZMod q) = 0 := by
      rcases mul_eq_zero.mp hz_mod with h0 | h0
      · exact h0
      · exact absurd h0 hd₀_zmod
    simp [redZLoc45, z, hz_num_mod]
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
  have hpow_int_zero : ∀ x : ℚ, x ∈ ZLoc45 q → x.den.factorization q = 0 :=
    fun x hx => Nat.factorization_eq_zero_of_not_dvd hx
  have hsq_mem : ∀ y₀ c : ℚ, y₀ ^ 2 = c → c ∈ ZLoc45 q → y₀ ∈ ZLoc45 q := by
    intro y₀ c hy hc hq_dvd
    have hyQ : ((y₀.num : ℚ) / (y₀.den : ℚ)) ^ 2 = (c.num : ℚ) / (c.den : ℚ) := by
      rw [Rat.num_div_den, Rat.num_div_den]; exact hy
    have hdy : (y₀.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y₀.den_nz
    have hdc : (c.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.den_nz
    have hq_eq : (y₀.num : ℚ) ^ 2 * (c.den : ℚ) = (c.num : ℚ) * (y₀.den : ℚ) ^ 2 := by
      field_simp at hyQ; linarith
    have hz_eq : y₀.num ^ 2 * (c.den : ℤ) = c.num * (y₀.den : ℤ) ^ 2 := by
      exact_mod_cast hq_eq
    have hdvd_rhs : (q : ℤ) ∣ y₀.num ^ 2 * (c.den : ℤ) := by
      rw [hz_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Int.natCast_dvd_natCast.mpr hq_dvd) (by norm_num)) _
    rcases Int.Prime.dvd_mul' hq_prime hdvd_rhs with hd1 | hd2
    · have hd_num : (q : ℤ) ∣ y₀.num := hq_prime_Z.dvd_of_dvd_pow hd1
      have hd_nat : q ∣ y₀.num.natAbs := Int.natCast_dvd.mp hd_num
      have hgcd : q ∣ Nat.gcd y₀.num.natAbs y₀.den := Nat.dvd_gcd hd_nat hq_dvd
      rw [y₀.reduced] at hgcd
      exact hq_prime.not_dvd_one hgcd
    · exact hc (Int.natCast_dvd_natCast.mp hd2)
  have hcase3_const : ∀ (k : ℕ) (a₀ : Polynomial (ZLoc45 q)),
      a₀.map (ZLoc45 q).subtype = Polynomial.C ((q : ℚ) ^ k) * a →
      ∀ (lam : ZMod q), lam ≠ 0 → a₀.map (redZLoc45 q) = Polynomial.C lam →
      ∃ a₀' : Polynomial (ZLoc45 q),
        a₀'.map (redZLoc45 q) ≠ 0 ∧
        Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a b) *
          Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a (-b)) =
        Ideal.span {⟨a₀', 0⟩} := by
    intro k a₀ ha₀_eq lam hlam ha₀_bar
    have ha₀_nz : a₀.map (redZLoc45 q) ≠ 0 := by
      rw [ha₀_bar]
      intro h0
      exact hlam (Polynomial.C_eq_zero.mp h0)
    rcases hred_surj lam⁻¹ with ⟨η, hη⟩
    let u : CoordRing45Loc q := ⟨Polynomial.C η * a₀, 0⟩
    have hu_mod : coordRing45LocToMod q u = 1 := by
      apply QuadraticAlgebra.ext
      · change (Polynomial.C η * a₀).map (redZLoc45 q) = 1
        rw [Polynomial.map_mul, Polynomial.map_C, hη, ha₀_bar, ← Polynomial.C_mul,
          inv_mul_cancel₀ hlam, Polynomial.C_1]
      · change (0 : Polynomial (ZLoc45 q)).map (redZLoc45 q) = 0
        simp
    have ha₀_in_I : (⟨a₀, 0⟩ : CoordRing45Loc q) ∈
        Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a b) := by
      rw [Ideal.mem_comap,
        show coordRing45LocToQ q ⟨a₀, 0⟩ = ⟨a₀.map (ZLoc45 q).subtype, 0⟩ by
          simp [coordRing45LocToQ],
        ha₀_eq]
      have hmul : (⟨Polynomial.C ((q : ℚ) ^ k) * a, 0⟩ : CoordRing45 ℚ) =
          ⟨Polynomial.C ((q : ℚ) ^ k), 0⟩ * ⟨a, 0⟩ := by
        apply QuadraticAlgebra.ext <;> simp
      rw [hmul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
    have ha₀_in_Ibar : (⟨a₀, 0⟩ : CoordRing45Loc q) ∈
        Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a (-b)) := by
      rw [Ideal.mem_comap,
        show coordRing45LocToQ q ⟨a₀, 0⟩ = ⟨a₀.map (ZLoc45 q).subtype, 0⟩ by
          simp [coordRing45LocToQ],
        ha₀_eq]
      have hmul : (⟨Polynomial.C ((q : ℚ) ^ k) * a, 0⟩ : CoordRing45 ℚ) =
          ⟨Polynomial.C ((q : ℚ) ^ k), 0⟩ * ⟨a, 0⟩ := by
        apply QuadraticAlgebra.ext <;> simp
      rw [hmul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
    have hu_mem : (⟨a₀, 0⟩ : CoordRing45Loc q) * u ∈
        Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a b) *
          Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a (-b)) := by
      have hprod : (⟨a₀, 0⟩ : CoordRing45Loc q) * u =
          ⟨Polynomial.C η, 0⟩ * ((⟨a₀, 0⟩ : CoordRing45Loc q) * ⟨a₀, 0⟩) := by
        apply QuadraticAlgebra.ext <;> simp [u]; ring
      rw [hprod]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul ha₀_in_I ha₀_in_Ibar)
    exact ⟨a₀, ha₀_nz, j45_saturation_colon_reduction q a b hab a₀ ha₀_nz ⟨k, ha₀_eq⟩
      ⟨u, hu_mod, hu_mem⟩⟩
  have hdeg_le : a.natDegree ≤ 2 := hab.2.1
  have hdeg_cases : a.natDegree = 0 ∨ a.natDegree = 1 ∨ a.natDegree = 2 := by omega
  rcases hdeg_cases with ha0 | ha1 | ha2
  · have ha_eq1 : a = 1 := (Polynomial.Monic.natDegree_eq_zero hab.1).mp ha0
    have hb_eq0 : b = 0 := by
      by_contra hb_ne
      have h0le : (0 : WithBot ℕ) ≤ b.degree := Polynomial.zero_le_degree_iff.mpr hb_ne
      have hlt : b.degree < 0 := by
        have := hab.2.2.1
        rw [ha_eq1, Polynomial.degree_one] at this
        exact this
      exact not_lt_of_ge h0le hlt
    have ha₀_nz : (1 : Polynomial (ZLoc45 q)).map (redZLoc45 q) ≠ 0 := by
      rw [Polynomial.map_one]
      exact one_ne_zero
    have ha₀_eq : (1 : Polynomial (ZLoc45 q)).map (ZLoc45 q).subtype =
        Polynomial.C ((q : ℚ) ^ 0) * a := by
      simp [ha_eq1]
    have h1_mod : coordRing45LocToMod q (1 : CoordRing45Loc q) = 1 := map_one _
    have h1_in_I : (⟨1, 0⟩ : CoordRing45Loc q) ∈
        Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a b) := by
      rw [Ideal.mem_comap,
        show coordRing45LocToQ q ⟨1, 0⟩ =
          (⟨(1 : Polynomial (ZLoc45 q)).map (ZLoc45 q).subtype, 0⟩ : CoordRing45 ℚ) by
          simp [coordRing45LocToQ],
        Polynomial.map_one, ← ha_eq1]
      exact Ideal.subset_span (Set.mem_insert _ _)
    have h1_in_Ibar : (⟨1, 0⟩ : CoordRing45Loc q) ∈
        Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a (-b)) := by
      rw [Ideal.mem_comap,
        show coordRing45LocToQ q ⟨1, 0⟩ =
          (⟨(1 : Polynomial (ZLoc45 q)).map (ZLoc45 q).subtype, 0⟩ : CoordRing45 ℚ) by
          simp [coordRing45LocToQ],
        Polynomial.map_one, ← ha_eq1]
      exact Ideal.subset_span (Set.mem_insert _ _)
    have h1_mem : (⟨1, 0⟩ : CoordRing45Loc q) * 1 ∈
        Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a b) *
          Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a (-b)) := by
      rw [mul_one]
      have h1sq : (⟨1, 0⟩ : CoordRing45Loc q) = ⟨1, 0⟩ * ⟨1, 0⟩ := by
        apply QuadraticAlgebra.ext <;> simp
      rw [h1sq]
      exact Ideal.mul_mem_mul h1_in_I h1_in_Ibar
    exact ⟨1, ha₀_nz, j45_saturation_colon_reduction q a b hab 1 ha₀_nz ⟨0, ha₀_eq⟩
      ⟨1, h1_mod, h1_mem⟩⟩
  · set u_rt : ℚ := -a.coeff 0
    set y₀ : ℚ := b.coeff 0
    have ha_eq : a = Polynomial.X - Polynomial.C u_rt := by
      ext n
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [u_rt]
      · rcases eq_or_ne n 1 with rfl | hn1
        · have hlc : a.coeff 1 = 1 := by
            simpa [Polynomial.leadingCoeff, ha1] using hab.1.leadingCoeff
          simp [hlc]
        · have hlt : a.natDegree < n := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
          simp [Polynomial.coeff_X, Polynomial.coeff_C, hn0, hn1.symm]
    have hb_eq : b = Polynomial.C y₀ := by
      have hdegb : b.degree < (1 : WithBot ℕ) := by
        have hdega : a.degree = (1 : WithBot ℕ) := by
          rw [Polynomial.degree_eq_natDegree hab.1.ne_zero, ha1]; rfl
        rw [← hdega]; exact hab.2.2.1
      have hb_le : b.degree ≤ 0 := by
        by_contra hlt
        have hb0 : b ≠ 0 := by intro h0; rw [h0, Polynomial.degree_zero] at hlt; exact hlt bot_le
        have hlt' : b.natDegree < 1 := (Polynomial.natDegree_lt_iff_degree_lt hb0).mpr hdegb
        have : b.degree ≤ 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mp (by omega)
        exact hlt this
      exact Polynomial.degree_le_zero_iff.mp hb_le
    have hy_sq : y₀ ^ 2 = (curvePoly45 ℚ).eval u_rt := by
      have hdvd : Polynomial.X - Polynomial.C u_rt ∣ curvePoly45 ℚ - (Polynomial.C y₀) ^ 2 := by
        rw [← ha_eq, ← hb_eq]
        exact hab.2.2.2
      have hrt : (curvePoly45 ℚ - (Polynomial.C y₀) ^ 2).eval u_rt = 0 :=
        Polynomial.dvd_iff_isRoot.mp hdvd
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C] at hrt
      linarith
    by_cases hu_mem : u_rt ∈ ZLoc45 q
    · have heval_mem : (curvePoly45 ℚ).eval u_rt ∈ ZLoc45 q := by
        simp only [curvePoly45, polyF45, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
        exact (ZLoc45 q).mul_mem (natCast_mem _ 5)
          ((ZLoc45 q).add_mem
            ((ZLoc45 q).add_mem
              ((ZLoc45 q).sub_mem ((ZLoc45 q).pow_mem hu_mem 5)
                ((ZLoc45 q).mul_mem (natCast_mem _ 5) ((ZLoc45 q).pow_mem hu_mem 3)))
              ((ZLoc45 q).mul_mem (natCast_mem _ 4) hu_mem))
            (natCast_mem _ 5))
      have hy_mem : y₀ ∈ ZLoc45 q := hsq_mem y₀ ((curvePoly45 ℚ).eval u_rt) hy_sq heval_mem
      let a₀ : Polynomial (ZLoc45 q) := Polynomial.X - Polynomial.C ⟨u_rt, hu_mem⟩
      let b_A : Polynomial (ZLoc45 q) := Polynomial.C ⟨y₀, hy_mem⟩
      have ha₀_map : a₀.map (ZLoc45 q).subtype = a := by
        rw [ha_eq]
        simp [a₀]
      have hb_map : b_A.map (ZLoc45 q).subtype = b := by
        rw [hb_eq]
        simp [b_A]
      have ⟨ha₀_nz, hu⟩ := j45_saturation_integral_witness q h2 hsf a b hab a₀ b_A ha₀_map hb_map
      have ha₀_eq : a₀.map (ZLoc45 q).subtype = Polynomial.C ((q : ℚ) ^ 0) * a := by
        simpa using ha₀_map
      exact ⟨a₀, ha₀_nz, j45_saturation_colon_reduction q a b hab a₀ ha₀_nz ⟨0, ha₀_eq⟩ hu⟩
    · set k := u_rt.den.factorization q
      have hk_spec := hpow_nint u_rt hu_mem
      have hku_mem : (q : ℚ) ^ k * u_rt ∈ ZLoc45 q := hpow_mem u_rt k (le_refl k)
      have hku_nz : redZLoc45 q ⟨(q : ℚ) ^ k * u_rt, hku_mem⟩ ≠ 0 := hk_spec.2 hku_mem
      let c₀ : ZLoc45 q := ⟨(q : ℚ) ^ k * u_rt, hku_mem⟩
      let a₀ : Polynomial (ZLoc45 q) := Polynomial.C ((q : ZLoc45 q) ^ k) * Polynomial.X -
          Polynomial.C c₀
      have ha₀_eq : a₀.map (ZLoc45 q).subtype = Polynomial.C ((q : ℚ) ^ k) * a := by
        rw [ha_eq]
        simp [a₀, c₀, mul_sub]
      have ha₀_bar : a₀.map (redZLoc45 q) = Polynomial.C (-redZLoc45 q c₀) := by
        simp [a₀, show k ≠ 0 by omega]
      exact hcase3_const k a₀ ha₀_eq (-redZLoc45 q c₀) (neg_ne_zero.mpr hku_nz) ha₀_bar
  · set s₁ : ℚ := -a.coeff 1
    set s₂ : ℚ := a.coeff 0
    set b₁ : ℚ := b.coeff 1
    set b₀ : ℚ := b.coeff 0
    have ha_eq : a = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ := by
      ext n
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [s₁, s₂]
      · rcases eq_or_ne n 1 with rfl | hn1
        · simp [s₁, s₂]
        · rcases eq_or_ne n 2 with rfl | hn2
          · have hlc : a.coeff 2 = 1 := by
              simpa [Polynomial.leadingCoeff, ha2] using hab.1.leadingCoeff
            simp [s₁, s₂, hlc]
          · have hlt : a.natDegree < n := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
            simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
              hn0, hn1.symm, hn2]
    have hb_eq : b = Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀ := by
      have hdegb : b.degree < (2 : WithBot ℕ) := by
        have hdega : a.degree = (2 : WithBot ℕ) := by
          rw [Polynomial.degree_eq_natDegree hab.1.ne_zero, ha2]; rfl
        rw [← hdega]; exact hab.2.2.1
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
    by_cases hs_mem : s₁ ∈ ZLoc45 q ∧ s₂ ∈ ZLoc45 q
    · let a₀ : Polynomial (ZLoc45 q) :=
        Polynomial.X ^ 2 - Polynomial.C ⟨s₁, hs_mem.1⟩ * Polynomial.X + Polynomial.C ⟨s₂, hs_mem.2⟩
      have ha₀_map : a₀.map (ZLoc45 q).subtype = a := by
        rw [ha_eq]
        simp [a₀]
      have ha₀_eq : a₀.map (ZLoc45 q).subtype = Polynomial.C ((q : ℚ) ^ 0) * a := by
        simpa using ha₀_map
      by_cases hb_mem : b₁ ∈ ZLoc45 q ∧ b₀ ∈ ZLoc45 q
      · let b_A : Polynomial (ZLoc45 q) :=
          Polynomial.C ⟨b₁, hb_mem.1⟩ * Polynomial.X + Polynomial.C ⟨b₀, hb_mem.2⟩
        have hb_map : b_A.map (ZLoc45 q).subtype = b := by
          rw [hb_eq]
          simp [b_A]
        have ⟨ha₀_nz, hu⟩ := j45_saturation_integral_witness q h2 hsf a b hab a₀ b_A ha₀_map hb_map
        exact ⟨a₀, ha₀_nz, j45_saturation_colon_reduction q a b hab a₀ ha₀_nz ⟨0, ha₀_eq⟩ hu⟩
      · have hb_nint : b.coeff 1 ∉ ZLoc45 q ∨ b.coeff 0 ∉ ZLoc45 q := by
          by_contra hneg
          push Not at hneg
          exact hb_mem hneg
        have ⟨ha₀_nz, hu⟩ := j45_saturation_case2_witness q a b hab ha2 a₀ ha₀_map hb_nint
        exact ⟨a₀, ha₀_nz, j45_saturation_colon_reduction q a b hab a₀ ha₀_nz ⟨0, ha₀_eq⟩ hu⟩
    · set k₁ := s₁.den.factorization q
      set k₂ := s₂.den.factorization q
      by_cases hk12 : k₁ < k₂
      · have hk2_pos : 1 ≤ k₂ := by omega
        have hk1_le : k₁ ≤ k₂ := le_of_lt hk12
        have hc₁_mem : (q : ℚ) ^ k₂ * s₁ ∈ ZLoc45 q := hpow_mem s₁ k₂ hk1_le
        have hc₀_mem : (q : ℚ) ^ k₂ * s₂ ∈ ZLoc45 q := hpow_mem s₂ k₂ (le_refl k₂)
        have hs₂_nint : s₂ ∉ ZLoc45 q := by
          intro hs2_in
          have hk2_zero : k₂ = 0 := hpow_int_zero s₂ hs2_in
          omega
        have hc₁_mod0 : redZLoc45 q ⟨(q : ℚ) ^ k₂ * s₁, hc₁_mem⟩ = 0 :=
          hpow_gt_mod s₁ k₂ hk12 hc₁_mem
        have hc₀_nz : redZLoc45 q ⟨(q : ℚ) ^ k₂ * s₂, hc₀_mem⟩ ≠ 0 :=
          (hpow_nint s₂ hs₂_nint).2 hc₀_mem
        let c₁ : ZLoc45 q := ⟨(q : ℚ) ^ k₂ * s₁, hc₁_mem⟩
        let c₀ : ZLoc45 q := ⟨(q : ℚ) ^ k₂ * s₂, hc₀_mem⟩
        let a₀ : Polynomial (ZLoc45 q) :=
          Polynomial.C ((q : ZLoc45 q) ^ k₂) * Polynomial.X ^ 2 -
            Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀
        have ha₀_eq : a₀.map (ZLoc45 q).subtype = Polynomial.C ((q : ℚ) ^ k₂) * a := by
          rw [ha_eq]
          simp [a₀, c₁, c₀, mul_add, mul_sub]
          ring
        have ha₀_bar : a₀.map (redZLoc45 q) = Polynomial.C (redZLoc45 q c₀) := by
          simp [a₀, show redZLoc45 q c₁ = 0 from hc₁_mod0, show k₂ ≠ 0 by omega]
        exact hcase3_const k₂ a₀ ha₀_eq (redZLoc45 q c₀) hc₀_nz ha₀_bar
      · have hk21 : k₂ ≤ k₁ := by omega
        have hs₁_nint : s₁ ∉ ZLoc45 q := by
          intro hs1_in
          have hk1_zero : k₁ = 0 := hpow_int_zero s₁ hs1_in
          have hk2_zero : k₂ = 0 := by omega
          have hs2_in : s₂ ∈ ZLoc45 q := by
            have := hpow_mem s₂ 0 (by omega)
            simpa using this
          exact hs_mem ⟨hs1_in, hs2_in⟩
        have hk1_spec := hpow_nint s₁ hs₁_nint
        have hk1_pos : 1 ≤ k₁ := hk1_spec.1
        have hc₁_mem : (q : ℚ) ^ k₁ * s₁ ∈ ZLoc45 q := hpow_mem s₁ k₁ (le_refl k₁)
        have hc₀_mem : (q : ℚ) ^ k₁ * s₂ ∈ ZLoc45 q := hpow_mem s₂ k₁ hk21
        let c₁ : ZLoc45 q := ⟨(q : ℚ) ^ k₁ * s₁, hc₁_mem⟩
        let c₀ : ZLoc45 q := ⟨(q : ℚ) ^ k₁ * s₂, hc₀_mem⟩
        have hc₁_nz : redZLoc45 q c₁ ≠ 0 := hk1_spec.2 hc₁_mem
        have hc₁_eq : (c₁ : ℚ) = (q : ℚ) ^ k₁ * (-a.coeff 1) := rfl
        have hc₀_eq : (c₀ : ℚ) = (q : ℚ) ^ k₁ * a.coeff 0 := rfl
        obtain ⟨r₂, y₂, e_rem, hr₂_mod, hy₂_eq, he_eq, he_mod⟩ :=
          j45_case4_newton_approximation q h2 a b hab ha2 k₁ hk1_pos c₁ c₀ hc₁_nz hc₁_eq hc₀_eq
        let a₀ : Polynomial (ZLoc45 q) :=
          Polynomial.C ((q : ZLoc45 q) ^ k₁) * Polynomial.X ^ 2 -
            Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀
        have ⟨ha₀_nz, hu⟩ :=
          j45_saturation_case4_witness q h2 hsf a b hab ha2 k₁ hk1_pos c₁ c₀ hc₁_nz
            hc₁_eq hc₀_eq r₂ y₂ e_rem hr₂_mod hy₂_eq he_eq he_mod a₀ rfl
        have ha₀_eq : a₀.map (ZLoc45 q).subtype = Polynomial.C ((q : ℚ) ^ k₁) * a := by
          rw [ha_eq]
          simp [a₀, c₁, c₀, mul_add, mul_sub]
          ring
        exact ⟨a₀, ha₀_nz, j45_saturation_colon_reduction q a b hab a₀ ha₀_nz ⟨k₁, ha₀_eq⟩ hu⟩

end SingmastersConjecture

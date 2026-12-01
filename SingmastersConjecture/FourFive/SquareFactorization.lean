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
public import SingmastersConjecture.FourFive.Quintic.Signature

/-!
# Pillar 2: Exact Square Factorization for Integral Points on `C_{4,5}`

Proves that `u - θ = (r - θ) β²` in `ℤ[θ]` for some `r ∈ {-2, -1, 0, 1, 2}`.
-/

@[expose] public section

namespace SingmastersConjecture

/-- Proves that `u - θ = (r - θ) β²` in `ℤ[θ]` for some `r ∈ {-2, -1, 0, 1, 2}`. -/
theorem integral_point_exact_square_factorization [Fact (Irreducible (polyF45 ℚ))]
    (h_ok : integralClosure ℤ K45 = ZTheta45)
    (_h_discr : NumberField.discr K45 = 848569)
    (h_pid : IsPrincipalIdealRing (NumberField.RingOfIntegers K45))
    (h_units : ∃ (u₁ u₂ : (NumberField.RingOfIntegers K45)ˣ),
      ((u₁ : NumberField.RingOfIntegers K45) : K45) = eps1_45 ∧
      ((u₂ : NumberField.RingOfIntegers K45) : K45) = eps2_45 ∧
      Algebra.norm ℚ eps1_45 = -1 ∧
      Algebra.norm ℚ eps2_45 = 1 ∧
      Subgroup.closure ({(-1 : (NumberField.RingOfIntegers K45)ˣ), u₁, u₂}) = ⊤)
    (u Z : ℤ) (hcurve : 5 * Z ^ 2 = u ^ 5 - 5 * u ^ 3 + 4 * u + 5)
    (r : ℤ) (hr : r ∈ ({-2, -1, 0, 1, 2} : Finset ℤ)) (hmod : (5 : ℤ) ∣ u - r) :
    ∃ β ∈ ZTheta45, (u : K45) - theta45 = ((r : K45) - theta45) * β ^ 2 :=
by
  classical
  have htheta_mem_O : theta45 ∈ integralClosure ℤ K45 := by
    rw [h_ok]; exact Algebra.subset_adjoin (Set.mem_singleton theta45)
  let θO : NumberField.RingOfIntegers K45 := ⟨theta45, htheta_mem_O⟩
  have hθO_eq : θO ^ 5 - 5 * θO ^ 3 + 4 * θO + 5 = 0 :=
    Subtype.ext QuinticAux.theta45_rel
  have hcofactor : ∀ a : ℤ,
      ((a ^ 5 - 5 * a ^ 3 + 4 * a + 5 : ℤ) : NumberField.RingOfIntegers K45) ∈
        Ideal.span {((a : NumberField.RingOfIntegers K45) - θO)} := fun a => by
    rw [Ideal.mem_span_singleton]
    refine ⟨(a : NumberField.RingOfIntegers K45) ^ 4 + a ^ 3 * θO + a ^ 2 * θO ^ 2 +
      a * θO ^ 3 + θO ^ 4 - 5 * (a ^ 2 + a * θO + θO ^ 2) + 4, ?_⟩
    push_cast; linear_combination hθO_eq
  have hZ_ne : Z ≠ 0 := fun hZ0 => by
    rw [hZ0] at hcurve
    have h0 : ((u ^ 5 - 5 * u ^ 3 + 4 * u + 5 : ℤ) : ZMod 2) = 0 := by
      rw [show u ^ 5 - 5 * u ^ 3 + 4 * u + 5 = 0 by linarith]; simp
    push_cast at h0
    exact (by decide : ∀ x : ZMod 2, x ^ 5 - 5 * x ^ 3 + 4 * x + 5 ≠ 0) (u : ZMod 2) h0
  have hZ_natAbs_ne : Z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hZ_ne
  have hr_val : ∀ r' ∈ ({-2, -1, 0, 1, 2} : Finset ℤ), r' ^ 5 - 5 * r' ^ 3 + 4 * r' + 5 = 5 := by
    intro r' hr'; simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  let α_u : NumberField.RingOfIntegers K45 := (u : NumberField.RingOfIntegers K45) - θO
  let α_r : NumberField.RingOfIntegers K45 := (r : NumberField.RingOfIntegers K45) - θO
  have hnorm_uQ : Algebra.norm ℚ ((u : K45) - theta45) = 5 * (Z : ℚ) ^ 2 := by
    have hcq : (u : ℚ) ^ 5 - 5 * u ^ 3 + 4 * u + 5 = 5 * (Z : ℚ) ^ 2 := by
      exact_mod_cast hcurve.symm
    rw [← hcq]; exact QuinticAux.norm_sub_K45 (u : ℚ)
  have hnorm_rQ : Algebra.norm ℚ ((r : K45) - theta45) = 5 := by
    have hrv : (r : ℚ) ^ 5 - 5 * r ^ 3 + 4 * r + 5 = 5 := by exact_mod_cast hr_val r hr
    rw [← hrv]; exact QuinticAux.norm_sub_K45 (r : ℚ)
  have hnorm_uZ : Algebra.norm ℤ α_u = 5 * Z ^ 2 := Int.cast_injective (α := ℚ) (by
    rw [Algebra.coe_norm_int, show (α_u : K45) = (u : K45) - theta45 from rfl, hnorm_uQ]
    push_cast; rfl)
  let J : Ideal (NumberField.RingOfIntegers K45) := Ideal.span {α_u}
  let p0 : Ideal (NumberField.RingOfIntegers K45) := Ideal.span {α_r}
  have hJ_norm : Ideal.absNorm J = 5 * Z.natAbs ^ 2 := by
    rw [Ideal.absNorm_span_singleton, hnorm_uZ]
    have hnn : (0 : ℤ) ≤ 5 * Z ^ 2 := by positivity
    zify [hnn]; rw [abs_of_nonneg hnn]; simp [sq_abs]
  have hp0_eq : p0 = Ideal.span {(5 : NumberField.RingOfIntegers K45), α_r} := by
    apply le_antisymm <;> rw [Ideal.span_le]
    · rintro x rfl; exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · rintro x (rfl | rfl)
      · have h5 := hcofactor r; rw [hr_val r hr] at h5; simpa [p0, α_r] using h5
      · exact Ideal.subset_span (Set.mem_singleton _)
  have hp0_props : p0.IsPrime ∧ p0 ≠ ⊥ ∧ Ideal.absNorm p0 = 5 := by
    have hdvd5 : ((5 : ℕ) : ℤ) ∣ r ^ 5 - 5 * r ^ 3 + 4 * r + 5 := by
      rw [hr_val r hr]; exact dvd_refl 5
    rcases QuinticAux.eval_zmod_K45 h_ok 5 r hdvd5 with ⟨_, _, _, _, hprime5⟩
    rcases hprime5 (by norm_num) with ⟨hmax, hnorm⟩
    have hmax' : p0.IsMaximal := by rw [hp0_eq]; exact hmax
    have hnorm' : Ideal.absNorm p0 = 5 := by rw [hp0_eq]; exact hnorm
    exact ⟨hmax'.isPrime, fun hbot => by
      rw [Ideal.absNorm_eq_zero_iff.mpr hbot] at hnorm'; omega, hnorm'⟩
  have hJ_le_p0 : J ≤ p0 := by
    rw [Ideal.span_singleton_le_iff_mem, hp0_eq]
    obtain ⟨k, hk⟩ := hmod
    have hu_eq : α_u = (k : NumberField.RingOfIntegers K45) * 5 + α_r := by
      have hkO : (u : NumberField.RingOfIntegers K45) - r = 5 * (k : NumberField.RingOfIntegers K45)
        := by exact_mod_cast hk
      dsimp only [α_u, α_r]; linear_combination hkO
    rw [hu_eq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hP_char : ∀ P : Ideal (NumberField.RingOfIntegers K45),
      P.IsPrime → P ≠ ⊥ → J ≤ P →
      Nat.Prime (Ideal.absNorm P) ∧
      P = Ideal.span {((Ideal.absNorm P : ℕ) : NumberField.RingOfIntegers K45), α_u} := by
    intro P hP_prime _ hJP
    have hαu_P : α_u ∈ P := hJP (Ideal.subset_span (Set.mem_singleton _))
    let JZ : Ideal ℤ := Ideal.under ℤ P
    have hJZ_prime : JZ.IsPrime := Ideal.IsPrime.under ℤ P
    have hf_in_JZ : u ^ 5 - 5 * u ^ 3 + 4 * u + 5 ∈ JZ := hJP (hcofactor u)
    have hf_ne_zero : u ^ 5 - 5 * u ^ 3 + 4 * u + 5 ≠ 0 := by rw [← hcurve]; positivity
    let q : ℕ := Ideal.absNorm JZ
    have hJZ_eq : Ideal.span {(q : ℤ)} = JZ := Int.ideal_span_absNorm_eq_self JZ
    have hq_ne_zero : (q : ℤ) ≠ 0 := fun hq0 => hf_ne_zero (by
      rw [← hJZ_eq, hq0, Ideal.mem_span_singleton, zero_dvd_iff] at hf_in_JZ; exact hf_in_JZ)
    have hq_prime : Nat.Prime q := by
      have hqp : Prime (q : ℤ) := by
        rw [← Ideal.span_singleton_prime hq_ne_zero, hJZ_eq]; exact hJZ_prime
      simpa using Int.prime_iff_natAbs_prime.mp hqp
    have hq_in_P : (q : NumberField.RingOfIntegers K45) ∈ P := by
      have hmem : algebraMap ℤ (NumberField.RingOfIntegers K45) (q : ℤ) ∈ P := by
        change (q : ℤ) ∈ JZ; rw [← hJZ_eq]; exact Ideal.subset_span (Set.mem_singleton _)
      simpa using hmem
    have hq_dvd_f : (q : ℤ) ∣ u ^ 5 - 5 * u ^ 3 + 4 * u + 5 := by
      rw [← hJZ_eq, Ideal.mem_span_singleton] at hf_in_JZ; exact hf_in_JZ
    rcases QuinticAux.eval_zmod_K45 h_ok q u hq_dvd_f with ⟨_, _, _, _, hprime_q⟩
    rcases hprime_q hq_prime with ⟨hmax_q, hnorm_q⟩
    have hP_eq : Ideal.span {(q : NumberField.RingOfIntegers K45), α_u} = P :=
      hmax_q.eq_of_le hP_prime.ne_top (Ideal.span_le.mpr (by
        rintro x (rfl | rfl) <;> [exact hq_in_P; exact hαu_P]))
    have hnormP : Ideal.absNorm P = q := by rw [← hP_eq]; exact hnorm_q
    exact ⟨hnormP ▸ hq_prime, by rw [hnormP]; exact hP_eq.symm⟩
  have hJ_fac_ex : ∃ I : Ideal (NumberField.RingOfIntegers K45), J = p0 * I ^ 2 := by
    have hJ_ne : J ≠ 0 := fun h0 => by
      have hn : Ideal.absNorm J = 0 := Ideal.absNorm_eq_zero_iff.mpr h0
      rw [hJ_norm] at hn
      have hpos : 0 < 5 * Z.natAbs ^ 2 := by positivity
      omega
    let M : Multiset (Ideal (NumberField.RingOfIntegers K45)) :=
      UniqueFactorizationMonoid.normalizedFactors J
    have hM_prod : M.prod = J := by
      rcases UniqueFactorizationMonoid.prod_normalizedFactors hJ_ne with ⟨uI, huI⟩
      have hu1 : (uI : Ideal (NumberField.RingOfIntegers K45)) = 1 := by
        rw [Ideal.one_eq_top]; exact Ideal.isUnit_iff.mp uI.isUnit
      rwa [hu1, mul_one] at huI
    have hM_props : ∀ P ∈ M, P.IsPrime ∧ P ≠ ⊥ ∧ J ≤ P := fun P hPM =>
      have hP := UniqueFactorizationMonoid.prime_of_normalized_factor P hPM
      ⟨Ideal.isPrime_of_prime hP, hP.ne_zero, Ideal.dvd_iff_le.mp (hM_prod ▸ Multiset.dvd_prod hPM)⟩
    have hM_norm_prime : ∀ P ∈ M, Nat.Prime (Ideal.absNorm P) := fun P hPM =>
      let ⟨h1, h2, h3⟩ := hM_props P hPM; (hP_char P h1 h2 h3).1
    have hM_inj : Set.InjOn (Ideal.absNorm : Ideal (NumberField.RingOfIntegers K45) → ℕ)
        {P | P ∈ M} := fun P₁ h1 P₂ h2 hneq => by
      let ⟨hp1, hne1, hle1⟩ := hM_props P₁ h1
      let ⟨hp2, hne2, hle2⟩ := hM_props P₂ h2
      rw [(hP_char P₁ hp1 hne1 hle1).2, (hP_char P₂ hp2 hne2 hle2).2, hneq]
    have hfact_multiset : ∀ N : Multiset ℕ, (∀ q ∈ N, Nat.Prime q) →
        N.prod ≠ 0 ∧ ∀ q : ℕ, Nat.Prime q → N.prod.factorization q = N.count q := by
      intro N
      refine Multiset.induction_on N (fun _ => ⟨by simp, fun _ _ => by simp⟩) fun a t ih hpr => ?_
      have ha := hpr a (Multiset.mem_cons_self _ _)
      obtain ⟨ht_ne, ht_f⟩ := ih fun q hq => hpr q (Multiset.mem_cons_of_mem hq)
      refine ⟨by rw [Multiset.prod_cons]; exact mul_ne_zero ha.ne_zero ht_ne, fun q hq => ?_⟩
      rw [Multiset.prod_cons, Nat.factorization_mul ha.ne_zero ht_ne, Finsupp.add_apply, ht_f q hq,
        Multiset.count_cons, ha.factorization, Finsupp.single_apply]
      by_cases haq : a = q
      · subst haq; simp [add_comm]
      · simp [haq, Ne.symm haq]
    have hMap_prod : (M.map Ideal.absNorm).prod = 5 * Z.natAbs ^ 2 := by
      rw [← map_multiset_prod Ideal.absNorm M, hM_prod, hJ_norm]
    have hMap_count : ∀ q : ℕ, Nat.Prime q →
        (M.map Ideal.absNorm).count q = (5 * Z.natAbs ^ 2).factorization q := fun q hq => by
      rw [← hMap_prod]
      exact ((hfact_multiset (M.map Ideal.absNorm) fun r hr => by
        rcases Multiset.mem_map.mp hr with ⟨P, hPM, rfl⟩; exact hM_norm_prime P hPM).2 q hq).symm
    have hfact_5Z2 : ∀ q : ℕ, Nat.Prime q → (5 * Z.natAbs ^ 2).factorization q =
        (if q = 5 then 1 else 0) + 2 * Z.natAbs.factorization q := fun q _ => by
      have h5p : Nat.Prime 5 := by norm_num
      rw [Nat.factorization_mul (by norm_num) (pow_ne_zero 2 hZ_natAbs_ne), Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, h5p.factorization,
        Finsupp.single_apply]
      by_cases hq5 : q = 5
      · subst hq5; simp
      · simp [hq5, Ne.symm hq5]
    have hp0_mem : p0 ∈ M := by
      have hcnt5 : (M.map Ideal.absNorm).count 5 = 1 + 2 * Z.natAbs.factorization 5 := by
        rw [hMap_count 5 (by norm_num), hfact_5Z2 5 (by norm_num)]; simp
      rcases Multiset.mem_map.mp (Multiset.count_pos.mp (by omega :
          0 < (M.map Ideal.absNorm).count 5)) with ⟨P, hPM, hPnorm⟩
      let ⟨hpP, hneP, hleP⟩ := hM_props P hPM
      have hP_eq : P = p0 := by
        rw [(hP_char P hpP hneP hleP).2,
          (hP_char p0 hp0_props.1 hp0_props.2.1 hJ_le_p0).2, hPnorm, hp0_props.2.2]
      exact hP_eq ▸ hPM
    have hcount_p0 : M.count p0 = 1 + 2 * Z.natAbs.factorization 5 := by
      rw [← Multiset.count_map_eq_count Ideal.absNorm M hM_inj p0 hp0_mem, hp0_props.2.2,
        hMap_count 5 (by norm_num), hfact_5Z2 5 (by norm_num)]; simp
    have hcount_other : ∀ P ∈ M, P ≠ p0 → M.count P = 2 * Z.natAbs.factorization (Ideal.absNorm P)
        := fun P hPM hne => by
      have hq_prime := hM_norm_prime P hPM
      have hq_ne5 : Ideal.absNorm P ≠ 5 := fun h5 => by
        let ⟨hpP, hneP, hleP⟩ := hM_props P hPM
        exact hne (by rw [(hP_char P hpP hneP hleP).2,
          (hP_char p0 hp0_props.1 hp0_props.2.1 hJ_le_p0).2, h5, hp0_props.2.2])
      rw [← Multiset.count_map_eq_count Ideal.absNorm M hM_inj P hPM, hMap_count _ hq_prime,
        hfact_5Z2 _ hq_prime, if_neg hq_ne5, zero_add]
    refine ⟨∏ P ∈ M.toFinset, P ^ (M.count P / 2), ?_⟩
    have hp0_fin : p0 ∈ M.toFinset := Multiset.mem_toFinset.mpr hp0_mem
    have hI2 : (∏ P ∈ M.toFinset, P ^ (M.count P / 2)) ^ 2 =
        ∏ P ∈ M.toFinset, P ^ (2 * (M.count P / 2)) := by
      rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun P _ => by rw [← pow_mul, mul_comm _ 2]
    symm
    calc p0 * (∏ P ∈ M.toFinset, P ^ (M.count P / 2)) ^ 2
        = p0 * (p0 ^ (2 * (M.count p0 / 2)) *
            ∏ P ∈ M.toFinset.erase p0, P ^ (2 * (M.count P / 2))) := by
          rw [hI2, ← Finset.mul_prod_erase M.toFinset (fun P => P ^ (2 * (M.count P / 2))) hp0_fin]
      _ = p0 ^ M.count p0 * ∏ P ∈ M.toFinset.erase p0, P ^ M.count P := by
          rw [← mul_assoc]; nth_rw 1 [← pow_one p0]
          rw [← pow_add, show 1 + 2 * (M.count p0 / 2) = M.count p0 by omega]
          congr 1; refine Finset.prod_congr rfl fun P hP => ?_
          have heven := hcount_other P (Multiset.mem_toFinset.mp (Finset.mem_erase.mp hP).2)
            (Finset.mem_erase.mp hP).1
          rw [show 2 * (M.count P / 2) = M.count P by omega]
      _ = ∏ P ∈ M.toFinset, P ^ M.count P :=
          Finset.mul_prod_erase M.toFinset (fun P => P ^ M.count P) hp0_fin
      _ = M.prod := (Finset.prod_multiset_count M).symm
      _ = J := hM_prod
  rcases hJ_fac_ex with ⟨I, hJ_fac⟩
  have : IsPrincipalIdealRing (NumberField.RingOfIntegers K45) := h_pid
  let γ : NumberField.RingOfIntegers K45 := Submodule.IsPrincipal.generator I
  have hI_eq : I = Ideal.span {γ} := (Submodule.IsPrincipal.span_singleton_generator I).symm
  have hspan_eq : Ideal.span {α_u} = Ideal.span {α_r * γ ^ 2} := by
    change J = Ideal.span {α_r * γ ^ 2}
    rw [hJ_fac, hI_eq]; dsimp only [p0]
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
  rcases Ideal.span_singleton_eq_span_singleton.mp hspan_eq.symm with ⟨w, hw⟩
  have hα_w : α_u = (w : NumberField.RingOfIntegers K45) * α_r * γ ^ 2 := by rw [← hw]; ring
  rcases h_units with ⟨u₁, u₂, hu₁_coe, hu₂_coe, hu₁_norm, hu₂_norm, hclosure⟩
  let bp : (NumberField.RingOfIntegers K45)ˣ → Bool → (NumberField.RingOfIntegers K45)ˣ :=
    fun g b => if b then g else 1
  have hbp_mul : ∀ g (d₁ d₂ : Bool), bp g d₁ * bp g d₂ = bp g (xor d₁ d₂) * (bp g (d₁ && d₂)) ^ 2 :=
    fun g d₁ d₂ => by cases d₁ <;> cases d₂ <;> simp [bp, sq]
  have hw_coset : ∃ (a b c : Bool) (s : (NumberField.RingOfIntegers K45)ˣ),
      w = bp (-1) a * bp u₁ b * bp u₂ c * s ^ 2 := by
    have hw_mem : w ∈ Subgroup.closure
        ({(-1 : (NumberField.RingOfIntegers K45)ˣ), u₁, u₂} :
          Set (NumberField.RingOfIntegers K45)ˣ) := by rw [hclosure]; trivial
    refine Subgroup.closure_induction (k := ({(-1 : (NumberField.RingOfIntegers K45)ˣ), u₁, u₂} :
        Set (NumberField.RingOfIntegers K45)ˣ))
      (p := fun x _ => ∃ (a b c : Bool) (s : (NumberField.RingOfIntegers K45)ˣ),
        x = bp (-1) a * bp u₁ b * bp u₂ c * s ^ 2) ?_ ⟨false, false, false, 1, by simp [bp]⟩ ?_ ?_
      hw_mem
    · rintro x (rfl | rfl | rfl)
      · exact ⟨true, false, false, 1, by simp [bp]⟩
      · exact ⟨false, true, false, 1, by simp [bp]⟩
      · exact ⟨false, false, true, 1, by simp [bp]⟩
    · rintro x y _ _ ⟨a₁, b₁, c₁, s₁, rfl⟩ ⟨a₂, b₂, c₂, s₂, rfl⟩
      refine ⟨xor a₁ a₂, xor b₁ b₂, xor c₁ c₂,
        bp (-1) (a₁ && a₂) * bp u₁ (b₁ && b₂) * bp u₂ (c₁ && c₂) * s₁ * s₂, ?_⟩
      calc (bp (-1) a₁ * bp u₁ b₁ * bp u₂ c₁ * s₁ ^ 2) *
            (bp (-1) a₂ * bp u₁ b₂ * bp u₂ c₂ * s₂ ^ 2)
          = (bp (-1) a₁ * bp (-1) a₂) * (bp u₁ b₁ * bp u₁ b₂) *
            (bp u₂ c₁ * bp u₂ c₂) * (s₁ ^ 2 * s₂ ^ 2) := by ac_rfl
        _ = (bp (-1) (xor a₁ a₂) * bp (-1) (a₁ && a₂) ^ 2) *
            (bp u₁ (xor b₁ b₂) * bp u₁ (b₁ && b₂) ^ 2) *
            (bp u₂ (xor c₁ c₂) * bp u₂ (c₁ && c₂) ^ 2) * (s₁ ^ 2 * s₂ ^ 2) := by
            rw [hbp_mul (-1) a₁ a₂, hbp_mul u₁ b₁ b₂, hbp_mul u₂ c₁ c₂]
        _ = _ := by simp only [mul_pow]; ac_rfl
    · rintro x _ ⟨a, b, c, s, rfl⟩
      let η := bp (-1) a * bp u₁ b * bp u₂ c
      refine ⟨a, b, c, η⁻¹ * s⁻¹, ?_⟩
      change (η * s ^ 2)⁻¹ = η * (η⁻¹ * s⁻¹) ^ 2
      calc (η * s ^ 2)⁻¹ = (η * η⁻¹) * η⁻¹ * (s⁻¹) ^ 2 := by
            rw [mul_inv, inv_pow, mul_inv_cancel, one_mul]
        _ = η * (η⁻¹ * s⁻¹) ^ 2 := by rw [mul_pow, sq η⁻¹]; ac_rfl
  rcases hw_coset with ⟨a, b, c, s, hw_eq⟩
  let η := bp (-1) a * bp u₁ b * bp u₂ c
  let β₀ : NumberField.RingOfIntegers K45 := (s : NumberField.RingOfIntegers K45) * γ
  have hα_eq : α_u = (η : NumberField.RingOfIntegers K45) * α_r * β₀ ^ 2 := by
    rw [hα_w, hw_eq]; dsimp only [η, β₀]; push_cast; ring
  have hK_eq : (u : K45) - theta45 =
      ((η : NumberField.RingOfIntegers K45) : K45) * ((r : K45) - theta45) * (β₀ : K45) ^ 2 := by
    have h := congrArg (algebraMap (NumberField.RingOfIntegers K45) K45) hα_eq
    simp only [α_u, α_r, θO, map_mul, map_pow] at h; exact h
  have hnorm_eq : 5 * (Z : ℚ) ^ 2 =
      Algebra.norm ℚ ((η : NumberField.RingOfIntegers K45) : K45) * 5 *
        (Algebra.norm ℚ (β₀ : K45)) ^ 2 := by
    have h := congrArg (Algebra.norm ℚ) hK_eq
    rw [map_mul, map_mul, map_pow, hnorm_uQ, hnorm_rQ] at h; exact h
  have hnorm_neg1 : Algebra.norm ℚ (-1 : K45) = -1 := by
    rw [show (-1 : K45) = algebraMap ℚ K45 (-1) by simp, Algebra.norm_algebraMap,
      QuinticAux.finrank_K45]; norm_num
  have hZq_pos : (0 : ℚ) < (Z : ℚ) ^ 2 := by
    have : (Z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hZ_ne; positivity
  have h_neg_norm : Algebra.norm ℚ ((η : NumberField.RingOfIntegers K45) : K45) = -1 → False :=
    fun h => by rw [h] at hnorm_eq; nlinarith [sq_nonneg (Algebra.norm ℚ (β₀ : K45))]
  have hu₁_O : (u₁ : NumberField.RingOfIntegers K45) =
      θO ^ 4 + 2 * θO ^ 3 - 2 * θO ^ 2 - 4 * θO - 3 := Subtype.ext (by
    change ((u₁ : NumberField.RingOfIntegers K45) : K45) = _
    rw [hu₁_coe]; simp only [eps1_45, θO]; rfl)
  have hu₂_O : (u₂ : NumberField.RingOfIntegers K45) =
      θO ^ 4 + 2 * θO ^ 3 - 2 * θO ^ 2 - 5 * θO - 3 := Subtype.ext (by
    change ((u₂ : NumberField.RingOfIntegers K45) : K45) = _
    rw [hu₂_coe]; simp only [eps2_45, θO]; rfl)
  have hmod5_kill : ∀ r' ∈ ({-2, -1, 0, 1, 2} : Finset ℤ), r' ≠ r →
      ∃ φ : NumberField.RingOfIntegers K45 →+* ZMod 5,
        φ θO = (r' : ZMod 5) ∧ φ (η : NumberField.RingOfIntegers K45) * (φ β₀) ^ 2 = 1 := by
    intro r' hr' hne
    rcases QuinticAux.eval_zmod_K45 h_ok 5 r'
      (by rw [hr_val r' hr']; exact dvd_refl 5) with ⟨φ, hφ_theta, _⟩
    change φ θO = (r' : ZMod 5) at hφ_theta
    refine ⟨φ, hφ_theta, ?_⟩
    have hmap := congrArg φ hα_eq
    simp only [α_u, α_r, map_mul, map_sub, map_pow, map_intCast, hφ_theta] at hmap
    have hur5 : (u : ZMod 5) = (r : ZMod 5) := sub_eq_zero.mp (by
      have h0 : ((u - r : ℤ) : ZMod 5) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (u - r) 5).mpr (by simpa using hmod)
      push_cast at h0; exact h0)
    rw [hur5] at hmap
    have hdiff_ne : (r : ZMod 5) - (r' : ZMod 5) ≠ 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr hr'
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        rcases hr' with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact mul_left_cancel₀ hdiff_ne (by linear_combination -hmap)
  have hnsq2 : ∀ x : ZMod 5, (2 : ZMod 5) * x ^ 2 ≠ 1 := by decide
  have hnsq3 : ∀ x : ZMod 5, (3 : ZMod 5) * x ^ 2 ≠ 1 := by decide
  have hkill_two : ∀ r₁ r₂ : ℤ, r₁ ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) →
      r₂ ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) → r₁ ≠ r₂ →
      (∀ φ : NumberField.RingOfIntegers K45 →+* ZMod 5,
        (φ θO = (r₁ : ZMod 5) ∨ φ θO = (r₂ : ZMod 5)) →
        φ (η : NumberField.RingOfIntegers K45) = 2 ∨
        φ (η : NumberField.RingOfIntegers K45) = 3) → False := by
    intro r₁ r₂ h1 h2 hne hval
    have hsq : ∀ r' (hr' : r' ∈ ({-2, -1, 0, 1, 2} : Finset ℤ)) (hne' : r' ≠ r)
        (h_or : ∀ φ : NumberField.RingOfIntegers K45 →+* ZMod 5, φ θO = (r' : ZMod 5) →
          φ (η : NumberField.RingOfIntegers K45) = 2 ∨
          φ (η : NumberField.RingOfIntegers K45) = 3), False := fun r' hr' hne' h_or => by
      obtain ⟨φ, hφθ, h1'⟩ := hmod5_kill r' hr' hne'
      rcases h_or φ hφθ with hv | hv <;> rw [hv] at h1'
      · exact hnsq2 (φ β₀) h1'
      · exact hnsq3 (φ β₀) h1'
    by_cases hrr : r = r₁
    · exact hsq r₂ h2 (by omega) fun φ hφ => hval φ (Or.inr hφ)
    · exact hsq r₁ h1 (fun h => hrr h.symm) fun φ hφ => hval φ (Or.inl hφ)
  cases a <;> cases b <;> cases c
  · rw [show ((η : NumberField.RingOfIntegers K45) : K45) = 1 by simp [η, bp], one_mul] at hK_eq
    exact ⟨(β₀ : K45), h_ok ▸ β₀.2, hK_eq⟩
  · exact False.elim (hkill_two 0 1 (by decide) (by decide) (by omega) fun φ hφ => by
      rw [show (η : NumberField.RingOfIntegers K45) = u₂ from by simp [η, bp], hu₂_O]
      rcases hφ with h | h <;> simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, h] <;>
        decide)
  · exact False.elim (h_neg_norm (by simp [η, bp, hu₁_coe, hu₁_norm]))
  · exact False.elim (h_neg_norm (by
      have hcoe : ((η : NumberField.RingOfIntegers K45) : K45) = eps1_45 * eps2_45 := by
        simp [η, bp, hu₁_coe, hu₂_coe]
      rw [hcoe, map_mul, hu₁_norm, hu₂_norm]; norm_num))
  · exact False.elim (h_neg_norm (by
      rw [show ((η : NumberField.RingOfIntegers K45) : K45) = -1 by simp [η, bp], hnorm_neg1]))
  · exact False.elim (h_neg_norm (by
      have hcoe : ((η : NumberField.RingOfIntegers K45) : K45) = (-1) * eps2_45 := by
        simp [η, bp, hu₂_coe]
      rw [hcoe, map_mul, hnorm_neg1, hu₂_norm]; norm_num))
  · exact False.elim (hkill_two (-2) (-1) (by decide) (by decide) (by omega) fun φ hφ => by
      rw [show (η : NumberField.RingOfIntegers K45) = -u₁ from by simp [η, bp], hu₁_O]
      rcases hφ with h | h <;>
        simp only [map_neg, map_sub, map_add, map_mul, map_pow, map_ofNat, h] <;> decide)
  · exact False.elim (hkill_two (-2) (-1) (by decide) (by decide) (by omega) fun φ hφ => by
      rw [show (η : NumberField.RingOfIntegers K45) = -u₁ * u₂ from by simp [η, bp], hu₁_O, hu₂_O]
      rcases hφ with h | h <;>
        simp only [map_neg, map_sub, map_add, map_mul, map_pow, map_ofNat, h] <;> decide)

end SingmastersConjecture

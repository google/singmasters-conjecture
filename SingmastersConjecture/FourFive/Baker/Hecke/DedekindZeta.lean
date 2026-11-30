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

@[expose] public section

namespace SingmastersConjecture

theorem dedekind_zeta_tsum_le (N : Type) [Field N] [NumberField N]
    (s : ℝ) (hs : 1 < s) :
    ∑' I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers N)),
      ENNReal.ofReal (((Ideal.absNorm (I : Ideal (NumberField.RingOfIntegers N)) : ℝ)) ^ (-s)) ≤
    ENNReal.ofReal ((s / (s - 1)) ^ (Module.finrank ℚ N)) :=
by
  classical
  let R := NumberField.RingOfIntegers N
  let D : ℕ := Module.finrank ℚ N
  have hD_pos : 0 < D := Module.finrank_pos (R := ℚ) (M := N)
  let p_of : Ideal R → ℕ := fun P => Ideal.absNorm (Ideal.under ℤ P)
  let f_of : Ideal R → ℕ := fun P => (Ideal.span {(p_of P : ℤ)}).inertiaDeg' P
  have hprime_props : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ →
      Nat.Prime (p_of P) ∧
      Ideal.under ℤ P = Ideal.span {(p_of P : ℤ)} ∧
      P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p_of P : ℤ)}) R ∧
      Ideal.absNorm P = (p_of P) ^ (f_of P) ∧
      0 < f_of P := by
    intro P hP hP_ne
    have : P.IsPrime := hP
    have : NeZero P := ⟨by simpa [Ideal.zero_eq_bot] using hP_ne⟩
    have hp : Nat.Prime (p_of P) := Nat.absNorm_under_prime P
    let g : ℤ := Submodule.IsPrincipal.generator (Ideal.under ℤ P)
    have hg : Ideal.span {g} = Ideal.under ℤ P :=
      Submodule.IsPrincipal.span_singleton_generator (Ideal.under ℤ P)
    have hp_eq : p_of P = g.natAbs := by
      change Ideal.absNorm (Ideal.under ℤ P) = g.natAbs
      rw [← hg, Ideal.absNorm_span_singleton (S := ℤ) g, Algebra.norm_self ℤ]
      rfl
    have h_under : Ideal.under ℤ P = Ideal.span {(p_of P : ℤ)} := by
      rw [← hg, hp_eq]
      exact Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs g)
    have : P.LiesOver (Ideal.span {(p_of P : ℤ)}) := Ideal.LiesOver.mk h_under.symm
    have habs : Ideal.absNorm P = (p_of P) ^ (f_of P) :=
      Ideal.absNorm_eq_pow_inertiaDeg' P hp
    have hp_irred : Irreducible (p_of P : ℤ) := (Nat.prime_iff_prime_int.mp hp).irreducible
    have : (Ideal.span {(p_of P : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hp_irred
    have hpI_ne : (Ideal.span {(p_of P : ℤ)} : Ideal ℤ) ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot, Int.natCast_eq_zero]
      exact hp.ne_zero
    have hf_pos : 0 < f_of P := Ideal.inertiaDeg'_pos (Ideal.span {(p_of P : ℤ)}) P
    have hmem : P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p_of P : ℤ)}) R :=
      (IsDedekindDomain.mem_primesOverFinset_iff hpI_ne R).mpr ⟨hP, inferInstance⟩
    exact ⟨hp, h_under, hmem, habs, hf_pos⟩
  have hcard : ∀ p : ℕ, Nat.Prime p →
      (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) R).card ≤ D := by
    intro p hp
    let pI : Ideal ℤ := Ideal.span {(p : ℤ)}
    have hp_irred : Irreducible (p : ℤ) := (Nat.prime_iff_prime_int.mp hp).irreducible
    have : pI.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp_irred
    have hpI_ne : pI ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot, Int.natCast_eq_zero]
      exact hp.ne_zero
    let : Fintype (pI.primesOver R) :=
      Fintype.ofFinset (IsDedekindDomain.primesOverFinset pI R)
        (fun Q => IsDedekindDomain.mem_primesOverFinset_iff hpI_ne R)
    have hterm : ∀ Q : pI.primesOver R,
        1 ≤ Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ := by
      intro Q
      have : Q.1.IsPrime := Q.2.1
      have he_pos : 0 < Q.1.ramificationIdx ℤ := Ideal.ramificationIdx_pos Q.1 ℤ
      have hf_pos : 0 < Q.1.inertiaDeg ℤ := Ideal.inertiaDeg_pos Q.1 ℤ
      exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero he_pos.ne' hf_pos.ne')
    have hsum_le : (IsDedekindDomain.primesOverFinset pI R).card ≤
        ∑ Q : pI.primesOver R, Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ := by
      calc (IsDedekindDomain.primesOverFinset pI R).card
          = Fintype.card (pI.primesOver R) := (Fintype.card_ofFinset _ _).symm
        _ = ∑ _Q : pI.primesOver R, (1 : ℕ) := by simp
        _ ≤ ∑ Q : pI.primesOver R, Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ :=
            Finset.sum_le_sum fun Q _ => hterm Q
    have hsum_eq : ∑ Q : pI.primesOver R, Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ = D := by
      rw [Ideal.sum_ramification_inertia_eq_finrank]
      exact NumberField.RingOfIntegers.rank N
    exact hsum_eq ▸ hsum_le
  let φ_at : ℕ → Ideal R → Fin D := fun p P =>
    if h : Nat.Prime p ∧ P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) R then
      Fin.castLE (hcard p h.1)
        ((IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) R).equivFin ⟨P, h.2⟩)
    else
      ⟨0, hD_pos⟩
  let φ : Ideal R → Fin D := fun P => φ_at (p_of P) P
  have hφ_sep : ∀ P Q : Ideal R, P.IsPrime → P ≠ ⊥ → Q.IsPrime → Q ≠ ⊥ →
      p_of P = p_of Q → φ P = φ Q → P = Q := by
    intro P Q hP hP_ne hQ hQ_ne hp_eq hφ_eq
    have hP_props := hprime_props P hP hP_ne
    have hQ_props := hprime_props Q hQ hQ_ne
    have hcondP : Nat.Prime (p_of P) ∧
        P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p_of P : ℤ)}) R :=
      ⟨hP_props.1, hP_props.2.2.1⟩
    have hcondQ : Nat.Prime (p_of P) ∧
        Q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p_of P : ℤ)}) R := by
      rw [hp_eq]
      exact ⟨hQ_props.1, hQ_props.2.2.1⟩
    dsimp only [φ] at hφ_eq
    rw [← hp_eq] at hφ_eq
    dsimp only [φ_at] at hφ_eq
    rw [dif_pos hcondP, dif_pos hcondQ] at hφ_eq
    have h1 := Fin.castLE_injective (hcard (p_of P) hcondP.1) hφ_eq
    have h2 :=
      ((IsDedekindDomain.primesOverFinset (Ideal.span {(p_of P : ℤ)}) R).equivFin).injective h1
    exact congrArg Subtype.val h2
  let M : nonZeroDivisors (Ideal R) → Multiset (Ideal R) := fun I =>
    UniqueFactorizationMonoid.normalizedFactors (I : Ideal R)
  have hM_mem : ∀ (I : nonZeroDivisors (Ideal R)) (P : Ideal R), P ∈ M I →
      P.IsPrime ∧ P ≠ ⊥ := by
    intro I P hP
    have hpr : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
    exact ⟨Ideal.isPrime_of_prime hpr, by simpa [Ideal.zero_eq_bot] using hpr.ne_zero⟩
  have hM_prod : ∀ I : nonZeroDivisors (Ideal R), (M I).prod = (I : Ideal R) := by
    intro I
    have hI_ne : (I : Ideal R) ≠ 0 := nonZeroDivisors.ne_zero I.2
    exact associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI_ne)
  let Θ_nat : nonZeroDivisors (Ideal R) → Fin D → ℕ := fun I j =>
    ∏ P ∈ (M I).toFinset.filter (fun P => φ P = j), (Ideal.absNorm P) ^ ((M I).count P)
  have hΘ_pos : ∀ (I : nonZeroDivisors (Ideal R)) (j : Fin D), 0 < Θ_nat I j := by
    intro I j
    refine Finset.prod_pos fun P hP => ?_
    have hPM : P ∈ M I := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hP).1
    obtain ⟨hP_pr, hP_ne⟩ := hM_mem I P hPM
    obtain ⟨hp, _, _, habs, _⟩ := hprime_props P hP_pr hP_ne
    rw [habs]
    exact pow_pos (pow_pos hp.pos _) _
  let Θ : nonZeroDivisors (Ideal R) → (Fin D → ℕ+) := fun I j => ⟨Θ_nat I j, hΘ_pos I j⟩
  have hΘ_norm : ∀ I : nonZeroDivisors (Ideal R),
      Ideal.absNorm (I : Ideal R) = ∏ j : Fin D, (Θ I j : ℕ) := by
    intro I
    symm
    calc ∏ j : Fin D, (Θ I j : ℕ)
        = ∏ j ∈ (Finset.univ : Finset (Fin D)),
            ∏ P ∈ (M I).toFinset.filter (fun P => φ P = j),
              (Ideal.absNorm P) ^ ((M I).count P) := rfl
      _ = ∏ P ∈ (M I).toFinset, (Ideal.absNorm P) ^ ((M I).count P) :=
          Finset.prod_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      _ = Ideal.absNorm (∏ P ∈ (M I).toFinset, P ^ ((M I).count P)) := by
          rw [map_prod]
          exact Finset.prod_congr rfl fun P _ => (map_pow Ideal.absNorm P _).symm
      _ = Ideal.absNorm ((M I).prod) := by rw [Finset.prod_multiset_count]
      _ = Ideal.absNorm (I : Ideal R) := by rw [hM_prod I]
  have hΘ_val : ∀ (I : nonZeroDivisors (Ideal R)) (P : Ideal R),
      P.IsPrime → P ≠ ⊥ →
      (Θ_nat I (φ P)).factorization (p_of P) = (M I).count P * f_of P := by
    intro I P hP hP_ne
    let S := (M I).toFinset.filter (fun Q => φ Q = φ P)
    have hfac_prod : (Θ_nat I (φ P)).factorization (p_of P) =
        ∑ Q ∈ S, ((Ideal.absNorm Q) ^ ((M I).count Q)).factorization (p_of P) := by
      change (∏ Q ∈ S, (Ideal.absNorm Q) ^ ((M I).count Q)).factorization (p_of P) = _
      rw [Nat.factorization_prod]
      · exact Finsupp.finsetSum_apply _ _ _
      · intro Q hQ
        have hQM : Q ∈ M I := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hQ).1
        obtain ⟨hQ_pr, hQ_ne⟩ := hM_mem I Q hQM
        obtain ⟨hq, _, _, habs, _⟩ := hprime_props Q hQ_pr hQ_ne
        rw [habs]
        exact pow_ne_zero _ (pow_ne_zero _ hq.ne_zero)
    rw [hfac_prod]
    have hterm_val : ∀ Q ∈ S,
        ((Ideal.absNorm Q) ^ ((M I).count Q)).factorization (p_of P) =
          if Q = P then (M I).count P * f_of P else 0 := by
      intro Q hQ
      have hQ_mem := Finset.mem_filter.mp hQ
      have hQM : Q ∈ M I := Multiset.mem_toFinset.mp hQ_mem.1
      have hφQ : φ Q = φ P := hQ_mem.2
      obtain ⟨hQ_pr, hQ_ne⟩ := hM_mem I Q hQM
      obtain ⟨hq, _, _, habs, _⟩ := hprime_props Q hQ_pr hQ_ne
      rw [habs, ← pow_mul, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        hq.factorization, Finsupp.single_apply]
      by_cases hQP : Q = P
      · subst hQP
        simp [mul_comm]
      · have hp_ne : p_of Q ≠ p_of P := fun hp_eq =>
          hQP (hφ_sep Q P hQ_pr hQ_ne hP hP_ne hp_eq hφQ)
        simp [hQP, hp_ne]
    rw [Finset.sum_congr rfl hterm_val]
    by_cases hPS : P ∈ S
    · rw [Finset.sum_eq_single_of_mem P hPS]
      · simp
      · intro Q _ hQP
        simp [hQP]
    · rw [Finset.sum_eq_zero]
      · have hP_not_M : P ∉ M I := by
          intro hPM
          exact hPS (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hPM, rfl⟩)
        rw [Multiset.count_eq_zero.mpr hP_not_M, zero_mul]
      · intro Q hQ
        have hQP : Q ≠ P := fun h => hPS (h ▸ hQ)
        simp [hQP]
  have hΘ_inj : Function.Injective Θ := by
    intro I₁ I₂ hEq
    have hnat : ∀ j : Fin D, Θ_nat I₁ j = Θ_nat I₂ j := fun j =>
      congrArg (fun f : Fin D → ℕ+ => (f j : ℕ)) hEq
    have hM_eq : M I₁ = M I₂ := by
      ext P
      by_cases hP : P.IsPrime ∧ P ≠ ⊥
      · have hv1 := hΘ_val I₁ P hP.1 hP.2
        have hv2 := hΘ_val I₂ P hP.1 hP.2
        have hfp : 0 < f_of P := (hprime_props P hP.1 hP.2).2.2.2.2
        have hmul : (M I₁).count P * f_of P = (M I₂).count P * f_of P := by
          rw [← hv1, ← hv2, hnat (φ P)]
        exact Nat.mul_right_cancel hfp hmul
      · have h1 : P ∉ M I₁ := fun hm => hP (hM_mem I₁ P hm)
        have h2 : P ∉ M I₂ := fun hm => hP (hM_mem I₂ P hm)
        rw [Multiset.count_eq_zero.mpr h1, Multiset.count_eq_zero.mpr h2]
    apply Subtype.ext
    rw [← hM_prod I₁, ← hM_prod I₂, hM_eq]
  have htsum_prod_pow : ∀ (n : ℕ) (g : ℕ+ → ENNReal),
      ∑' m : Fin n → ℕ+, ∏ j : Fin n, g (m j) = (∑' k : ℕ+, g k) ^ n := by
    intro n g
    induction n with
    | zero =>
      rw [tsum_fintype (L := SummationFilter.unconditional _), Fintype.sum_unique,
        Fin.prod_univ_zero, pow_zero]
    | succ n ih =>
      rw [← Equiv.tsum_eq (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ+))]
      have hterm : ∀ p : ℕ+ × (Fin n → ℕ+),
          ∏ j : Fin (n + 1), g (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ+) p j) =
            g p.1 * ∏ j : Fin n, g (p.2 j) := by
        intro p
        rw [Fin.prod_univ_succ]
        simp [Fin.consEquiv]
      simp_rw [hterm]
      rw [ENNReal.tsum_prod']
      simp_rw [ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_mul_right, ih, ← pow_succ']
  have h1d : ∑' n : ℕ+, ENNReal.ofReal (((n : ℕ) : ℝ) ^ (-s)) ≤ ENNReal.ofReal (s / (s - 1)) := by
    have hs_pos : 0 < s := by linarith
    have hs1_pos : 0 < s - 1 := by linarith
    rw [← Equiv.tsum_eq Equiv.pnatEquivNat.symm]
    have hcoe : ∀ k : ℕ, (((Equiv.pnatEquivNat.symm k : ℕ+) : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
      intro k
      simp [Equiv.pnatEquivNat_symm_apply]
    simp_rw [hcoe]
    refine ENNReal.tsum_le_of_sum_range_le fun M => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    cases M with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      positivity
    | succ m =>
      have hstep : ∀ k : ℕ,
          ((k + 2 : ℕ) : ℝ) ^ (-s) ≤
            (((k + 1 : ℕ) : ℝ) ^ (1 - s) - ((k + 2 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) := by
        intro k
        set a : ℝ := ((k + 1 : ℕ) : ℝ)
        set b : ℝ := ((k + 2 : ℕ) : ℝ)
        have ha : 0 < a := by positivity
        have hb : 0 < b := by positivity
        have hba : b = a + 1 := by
          dsimp only [a, b]
          push_cast
          ring
        have hlog : Real.log (a / b) ≤ -(1 / b) := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
          have h2 : a / b - 1 = -(1 / b) := by
            field_simp [hb.ne']
            linarith
          linarith
        have hmul_log : (s - 1) / b ≤ Real.log (a / b) * (1 - s) := by
          have h1 : Real.log (a / b) * (1 - s) ≥ -(1 / b) * (1 - s) :=
            mul_le_mul_of_nonpos_right hlog (by linarith)
          have h2 : -(1 / b) * (1 - s) = (s - 1) / b := by ring
          linarith
        have hexp : (s - 1) / b + 1 ≤ a ^ (1 - s) / b ^ (1 - s) := by
          calc (s - 1) / b + 1
              ≤ Real.exp ((s - 1) / b) := Real.add_one_le_exp _
            _ ≤ Real.exp (Real.log (a / b) * (1 - s)) := Real.exp_le_exp.mpr hmul_log
            _ = (a / b) ^ (1 - s) := (Real.rpow_def_of_pos (div_pos ha hb) (1 - s)).symm
            _ = a ^ (1 - s) / b ^ (1 - s) := Real.div_rpow ha.le hb.le (1 - s)
        have hbpow_pos : 0 < b ^ (1 - s) := Real.rpow_pos_of_pos hb _
        have hclear : ((s - 1) / b + 1) * b ^ (1 - s) ≤ a ^ (1 - s) := by
          have := mul_le_mul_of_nonneg_right hexp hbpow_pos.le
          rwa [div_mul_cancel₀ _ hbpow_pos.ne'] at this
        have hsub1 : b ^ (1 - s) / b = b ^ (-s) := by
          rw [← Real.rpow_sub_one hb.ne' (1 - s)]
          congr 1
          ring
        have hrew : ((s - 1) / b + 1) * b ^ (1 - s) = (s - 1) * b ^ (-s) + b ^ (1 - s) := by
          calc ((s - 1) / b + 1) * b ^ (1 - s)
              = (s - 1) * (b ^ (1 - s) / b) + b ^ (1 - s) := by ring
            _ = (s - 1) * b ^ (-s) + b ^ (1 - s) := by rw [hsub1]
        rw [hrew] at hclear
        rw [le_div_iff₀ hs1_pos]
        linarith
      rw [Finset.sum_range_succ']
      have h0 : ((0 + 1 : ℕ) : ℝ) ^ (-s) = 1 := by simp
      rw [h0]
      have hsum_le : ∑ k ∈ Finset.range m, ((k + 1 + 1 : ℕ) : ℝ) ^ (-s) ≤
          ∑ k ∈ Finset.range m,
            (((k + 1 : ℕ) : ℝ) ^ (1 - s) - ((k + 2 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) :=
        Finset.sum_le_sum fun k _ => hstep k
      have htele : ∑ k ∈ Finset.range m,
            (((k + 1 : ℕ) : ℝ) ^ (1 - s) - ((k + 2 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) =
          (1 - ((m + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) := by
        rw [← Finset.sum_div]
        congr 1
        have hsub := Finset.sum_range_sub' (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (1 - s)) m
        rw [show ((0 + 1 : ℕ) : ℝ) ^ (1 - s) = 1 by simp] at hsub
        exact hsub
      have hpos_m : 0 < ((m + 1 : ℕ) : ℝ) ^ (1 - s) :=
        Real.rpow_pos_of_pos (by positivity) _
      have hfrac : (1 - ((m + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) ≤ 1 / (s - 1) := by
        apply div_le_div_of_nonneg_right _ hs1_pos.le
        linarith
      have hfinal : 1 / (s - 1) + 1 = s / (s - 1) := by
        field_simp [hs1_pos.ne']
        ring
      linarith
  have hterm_eq : ∀ I : nonZeroDivisors (Ideal R),
      ENNReal.ofReal (((Ideal.absNorm (I : Ideal R) : ℝ)) ^ (-s)) =
        ∏ j : Fin D, ENNReal.ofReal ((((Θ I j : ℕ) : ℝ)) ^ (-s)) := by
    intro I
    rw [hΘ_norm I, Nat.cast_prod, ← Real.finsetProd_rpow _ _ (fun j _ => Nat.cast_nonneg _),
      ENNReal.ofReal_prod_of_nonneg (fun j _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  change ∑' I : nonZeroDivisors (Ideal R),
      ENNReal.ofReal (((Ideal.absNorm (I : Ideal R) : ℝ)) ^ (-s)) ≤
    ENNReal.ofReal ((s / (s - 1)) ^ D)
  simp_rw [hterm_eq]
  calc ∑' I : nonZeroDivisors (Ideal R),
        ∏ j : Fin D, ENNReal.ofReal ((((Θ I j : ℕ) : ℝ)) ^ (-s))
      ≤ ∑' m : Fin D → ℕ+,
        ∏ j : Fin D, ENNReal.ofReal ((((m j : ℕ) : ℝ)) ^ (-s)) :=
        ENNReal.tsum_comp_le_tsum_of_injective hΘ_inj
          (fun m : Fin D → ℕ+ => ∏ j : Fin D, ENNReal.ofReal ((((m j : ℕ) : ℝ)) ^ (-s)))
    _ = (∑' n : ℕ+, ENNReal.ofReal (((n : ℕ) : ℝ) ^ (-s))) ^ D :=
        htsum_prod_pow D (fun n : ℕ+ => ENNReal.ofReal (((n : ℕ) : ℝ) ^ (-s)))
    _ ≤ (ENNReal.ofReal (s / (s - 1))) ^ D := by
        gcongr
    _ = ENNReal.ofReal ((s / (s - 1)) ^ D) :=
        (ENNReal.ofReal_pow (div_nonneg (by linarith) (by linarith)) D).symm

end SingmastersConjecture

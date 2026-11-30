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

set_option maxHeartbeats 1000000 in
-- Ported monolithic proof from LEMMA proof graph.
theorem relative_unit_basis_and_regulator_bound (F N : Type) [Field F] [NumberField F]
    [Field N] [NumberField N] [Algebra F N] [IsScalarTower ℚ F N]
    (hwF : NumberField.Units.torsionOrder F = 2)
    (hwN : NumberField.Units.torsionOrder N = 2)
    (ι : N ≃ₐ[F] N)
    (hι_inv : ∀ x, ι (ι x) = x)
    (hι_norm : ∀ x, algebraMap F N (Algebra.norm F x) = x * ι x)
    (vPlus : Fin 6 → NumberField.InfinitePlace N)
    (hv_bij : Function.Bijective (Sum.elim vPlus (fun i => (vPlus i).comap ι.toRingHom)))
    (hv_mult : ∀ i, ((vPlus i).comap (algebraMap F N)).mult = (vPlus i).mult)
    (hv_Fbij : Function.Bijective (fun i => (vPlus i).comap (algebraMap F N))) :
    ∃ μ₀ : Fin 6 → (NumberField.RingOfIntegers N)ˣ,
      (∀ k, Algebra.norm F ((μ₀ k : NumberField.RingOfIntegers N) : N) = 1) ∧
      let W₀ : Matrix (Fin 6) (Fin 6) ℝ :=
        Matrix.of fun j k =>
          ((vPlus j).mult : ℝ) * Real.log (vPlus j ((μ₀ k : NumberField.RingOfIntegers N) : N))
      0 < |W₀.det| ∧
      |W₀.det| ≤ 2 * NumberField.Units.regulator N / NumberField.Units.regulator F :=
by
  have h_s1 : NumberField.Units.rank F = 5 →
      let j : (NumberField.RingOfIntegers F)ˣ →* (NumberField.RingOfIntegers N)ˣ :=
        Units.map (NumberField.RingOfIntegers.mapRingHom (algebraMap F N)).toMonoidHom
      ∃ normU : (NumberField.RingOfIntegers N)ˣ →* (NumberField.RingOfIntegers F)ˣ,
        (∀ μ, ((normU μ : NumberField.RingOfIntegers F) : F) =
          Algebra.norm F ((μ : NumberField.RingOfIntegers N) : N)) ∧
        (∀ η, normU (j η) = η ^ 2) ∧
        1 ≤ (j.range ⊔ normU.ker).index ∧
        (j.range ⊔ normU.ker).index ≤ 64 := by
    clear hwN hι_inv vPlus hv_bij hv_mult hv_Fbij
    classical
    intro hrkF j
    have htorsion_iff : ∀ x : (NumberField.RingOfIntegers F)ˣ,
        x ∈ NumberField.Units.torsion F ↔ x = 1 ∨ x = -1 := by
      intro x
      rw [← NumberField.Units.rootsOfUnity_eq_torsion F, hwF, mem_rootsOfUnity]
      constructor
      · intro hx
        have hsq : ((x : NumberField.RingOfIntegers F)) ^ 2 = 1 := by
          have h1 := congrArg
            (fun u : (NumberField.RingOfIntegers F)ˣ => (u : NumberField.RingOfIntegers F)) hx
          simpa using h1
        rcases sq_eq_one_iff.mp hsq with h1 | hm1
        · exact Or.inl (Units.ext h1)
        · exact Or.inr (Units.ext hm1)
      · rintro (rfl | rfl) <;> simp
    have hj_coe : ∀ η : (NumberField.RingOfIntegers F)ˣ,
        ((j η : NumberField.RingOfIntegers N) : N) =
          algebraMap F N ((η : NumberField.RingOfIntegers F) : F) := fun η =>
      NumberField.RingOfIntegers.mapRingHom_apply (algebraMap F N)
        (η : NumberField.RingOfIntegers F)
    have hnorm_int : ∀ x : NumberField.RingOfIntegers N,
        IsIntegral ℤ (Algebra.norm F (x : N)) := by
      intro x
      have hιx : IsIntegral ℤ (ι (x : N)) :=
        IsIntegral.map (ι.toRingHom.toIntAlgHom) x.2
      have hmul : IsIntegral ℤ ((x : N) * ι (x : N)) := x.2.mul hιx
      rw [← hι_norm (x : N)] at hmul
      exact (isIntegral_algHom_iff (algebraMap F N).toIntAlgHom (algebraMap F N).injective).mp hmul
    let normO : NumberField.RingOfIntegers N →* NumberField.RingOfIntegers F :=
      { toFun := fun x => ⟨Algebra.norm F (x : N), hnorm_int x⟩
        map_one' := by apply Subtype.ext; exact map_one (Algebra.norm F)
        map_mul' := fun x y => by
          apply Subtype.ext
          exact map_mul (Algebra.norm F) (x : N) (y : N) }
    let normU : (NumberField.RingOfIntegers N)ˣ →* (NumberField.RingOfIntegers F)ˣ :=
      Units.map normO
    have hnormU_coe : ∀ μ : (NumberField.RingOfIntegers N)ˣ,
        ((normU μ : NumberField.RingOfIntegers F) : F) =
          Algebra.norm F ((μ : NumberField.RingOfIntegers N) : N) := fun _ => rfl
    have hnormU_j : ∀ η : (NumberField.RingOfIntegers F)ˣ, normU (j η) = η ^ 2 := by
      intro η
      apply Units.ext
      apply Subtype.ext
      apply (algebraMap F N).injective
      change algebraMap F N ((normU (j η) : NumberField.RingOfIntegers F) : F) =
        algebraMap F N (((η ^ 2 : (NumberField.RingOfIntegers F)ˣ) : NumberField.RingOfIntegers
          F) : F)
      rw [hnormU_coe, hj_coe, hι_norm, ι.commutes]
      simp [sq, map_mul]
    let SF : Subgroup (NumberField.RingOfIntegers F)ˣ := (powMonoidHom 2).range
    let φ : (NumberField.RingOfIntegers N)ˣ →* ((NumberField.RingOfIntegers F)ˣ ⧸ SF) :=
      (QuotientGroup.mk' SF).comp normU
    have hker_eq : j.range ⊔ normU.ker = φ.ker := by
      ext x
      simp only [φ, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff, SF, MonoidHom.mem_range, powMonoidHom_apply]
      constructor
      · intro hx
        rcases Subgroup.mem_sup.mp hx with ⟨u, hu, μ, hμ, rfl⟩
        rcases hu with ⟨η, rfl⟩
        refine ⟨η, ?_⟩
        rw [map_mul, hnormU_j, MonoidHom.mem_ker.mp hμ, mul_one]
      · rintro ⟨η, hη⟩
        rw [Subgroup.mem_sup]
        refine ⟨j η, ⟨η, rfl⟩, (j η)⁻¹ * x, ?_, mul_inv_cancel_left (j η) x⟩
        rw [MonoidHom.mem_ker, map_mul, map_inv, hnormU_j, ← hη, inv_mul_cancel]
    let uF : Fin 5 → (NumberField.RingOfIntegers F)ˣ :=
      fun i => NumberField.Units.fundSystem F (i.cast hrkF.symm)
    let ψ : Bool × (Fin 5 → Bool) → ((NumberField.RingOfIntegers F)ˣ ⧸ SF) :=
      fun sb => QuotientGroup.mk
        ((if sb.1 then (-1 : (NumberField.RingOfIntegers F)ˣ) else 1) *
          ∏ i : Fin 5, if sb.2 i then uF i else 1)
    have hψ_surj : Function.Surjective ψ := by
      intro qx
      rcases QuotientGroup.mk_surjective qx with ⟨x, rfl⟩
      rcases (NumberField.Units.exist_unique_eq_mul_prod F x).exists with ⟨⟨ζ, e⟩, hx⟩
      let a : Fin 5 → ℤ := fun i => e (i.cast hrkF.symm)
      have hx' : x = (ζ : (NumberField.RingOfIntegers F)ˣ) * ∏ i : Fin 5, uF i ^ a i := by
        rw [hx]
        congr 1
        refine Fintype.prod_equiv (finCongr hrkF) _ _ ?_
        intro k
        change NumberField.Units.fundSystem F k ^ e k = uF (k.cast hrkF) ^ a (k.cast hrkF)
        simp only [uF, a, Fin.cast_cast, Fin.cast_eq_self]
      have hζ_cases : (ζ : (NumberField.RingOfIntegers F)ˣ) = 1 ∨
          (ζ : (NumberField.RingOfIntegers F)ˣ) = -1 :=
        (htorsion_iff ζ.1).mp ζ.2
      obtain ⟨s, hs⟩ : ∃ s : Bool,
          (if s then (-1 : (NumberField.RingOfIntegers F)ˣ) else 1) =
            (ζ : (NumberField.RingOfIntegers F)ˣ) := by
        rcases hζ_cases with h1 | hm1
        · exact ⟨false, by simp [h1]⟩
        · exact ⟨true, by simp [hm1]⟩
      let b : Fin 5 → Bool := fun i => decide (a i % 2 = 1)
      let t : (NumberField.RingOfIntegers F)ˣ := ∏ i : Fin 5, uF i ^ (a i / 2)
      have hfactor : ∀ i : Fin 5,
          uF i ^ a i = (if b i then uF i else 1) * (uF i ^ (a i / 2)) ^ 2 := by
        intro i
        have hdiv := Int.mul_ediv_add_emod (a i) 2
        have hmod_nn : 0 ≤ a i % 2 := Int.emod_nonneg (a i) (by norm_num)
        have hmod_lt : a i % 2 < 2 := Int.emod_lt_of_pos (a i) (by norm_num)
        have hmod_cases : a i % 2 = 0 ∨ a i % 2 = 1 := by omega
        rcases hmod_cases with h0 | h1
        · have ha : a i = 2 * (a i / 2) := by omega
          simp only [b, h0, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, one_mul]
          conv_lhs => rw [ha]
          rw [mul_comm, zpow_mul, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
        · have ha : a i = 1 + 2 * (a i / 2) := by omega
          simp only [b, h1, decide_true, ↓reduceIte]
          conv_lhs => rw [ha]
          rw [zpow_add, zpow_one, mul_comm (2 : ℤ), zpow_mul,
            show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
      have hx_decomp : x = ((if s then (-1 : (NumberField.RingOfIntegers F)ˣ) else 1) *
          ∏ i : Fin 5, if b i then uF i else 1) * t ^ 2 := by
        rw [hx', hs, Finset.prod_congr rfl (fun i _ => hfactor i), Finset.prod_mul_distrib,
          Finset.prod_pow, mul_assoc]
      refine ⟨(s, b), ?_⟩
      have ht2 : (QuotientGroup.mk (t ^ 2) : (NumberField.RingOfIntegers F)ˣ ⧸ SF) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr ⟨t, rfl⟩
      symm
      calc (QuotientGroup.mk x : (NumberField.RingOfIntegers F)ˣ ⧸ SF)
          = QuotientGroup.mk (((if s then (-1 : (NumberField.RingOfIntegers F)ˣ) else 1) *
              ∏ i : Fin 5, if b i then uF i else 1) * t ^ 2) := by rw [hx_decomp]
        _ = ψ (s, b) * QuotientGroup.mk (t ^ 2) := (QuotientGroup.mk' SF).map_mul _ _
        _ = ψ (s, b) * 1 := by rw [ht2]
        _ = ψ (s, b) := mul_one (ψ (s, b))
    have hQ_eq : (j.range ⊔ normU.ker).index = Nat.card φ.range := by
      rw [hker_eq, Subgroup.index_ker]
    have hfin_quot : Finite ((NumberField.RingOfIntegers F)ˣ ⧸ SF) :=
      Finite.of_surjective ψ hψ_surj
    have hcard_quot : Nat.card ((NumberField.RingOfIntegers F)ˣ ⧸ SF) ≤ 64 := by
      calc Nat.card ((NumberField.RingOfIntegers F)ˣ ⧸ SF)
          ≤ Nat.card (Bool × (Fin 5 → Bool)) := Nat.card_le_card_of_surjective ψ hψ_surj
        _ = Fintype.card (Bool × (Fin 5 → Bool)) := Nat.card_eq_fintype_card
        _ = 64 := by simp
    have hfin_range : Finite φ.range :=
      Finite.of_injective Subtype.val Subtype.val_injective
    refine ⟨normU, hnormU_coe, hnormU_j, ?_, ?_⟩
    · rw [hQ_eq]
      have : Nonempty φ.range := ⟨⟨1, 1, map_one φ⟩⟩
      exact Nat.card_pos
    · rw [hQ_eq]
      exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans hcard_quot
  have h_s2 : ∀ {G : Type} [CommGroup G] (T H₁ H₂ : Subgroup G) (m n : ℕ)
      (bG : Module.Basis (Fin (m + n)) ℤ (Additive (G ⧸ T)))
      (hinf : H₁ ⊓ H₂ ≤ T) (g₁ : Fin m → G)
      (hg₁_span : Subgroup.closure (Set.range g₁) ⊔ T = H₁)
      (hg₁_indep : ∀ a : Fin m → ℤ, (∏ i : Fin m, g₁ i ^ a i) ∈ T → a = 0)
      (hidx : (H₁ ⊔ H₂).index ≠ 0),
      ∃ g₂ : Fin n → G,
        (∀ k : Fin n, g₂ k ∈ H₂) ∧
        Subgroup.closure (Set.range (Sum.elim g₁ g₂)) ⊔ T = H₁ ⊔ H₂ := by
    clear hwF hwN ι hι_inv hι_norm vPlus hv_bij hv_mult hv_Fbij h_s1
    classical
    intro G _ T H₁ H₂ m n bG hinf g₁ hg₁_span hg₁_indep hidx
    let M := Additive (G ⧸ T)
    let q : G → M := fun x => Additive.ofMul (QuotientGroup.mk x)
    have hq_one : q 1 = 0 := by simp [q]
    have hq_mul : ∀ x y : G, q (x * y) = q x + q y := fun x y => by
      simp [q, QuotientGroup.mk_mul, ofMul_mul]
    have hq_inv : ∀ x : G, q x⁻¹ = -q x := fun x => by
      simp [q, QuotientGroup.mk_inv, ofMul_inv]
    have hq_zpow : ∀ (x : G) (c : ℤ), q (x ^ c) = c • q x := fun x c => by
      simp [q, QuotientGroup.mk_zpow, ofMul_zpow]
    have hq_pow : ∀ (x : G) (d : ℕ), q (x ^ d) = (d : ℤ) • q x := fun x d => by
      rw [← zpow_natCast, hq_zpow]
    have hq_zero_iff : ∀ x : G, q x = 0 ↔ x ∈ T := fun x => by
      dsimp only [q]
      rw [← ofMul_one, Additive.ofMul.injective.eq_iff, QuotientGroup.eq_one_iff]
    have hq_prod : ∀ {ι : Type} (s : Finset ι) (f : ι → G),
        q (∏ i ∈ s, f i) = ∑ i ∈ s, q (f i) := by
      intro ι s f
      refine Finset.induction_on s ?_ ?_
      · simp [hq_one]
      · intro a s ha ih
        rw [Finset.prod_insert ha, Finset.sum_insert ha, hq_mul, ih]
    have hq_prod_zpow : ∀ {ι : Type} (s : Finset ι) (f : ι → G) (c : ι → ℤ),
        q (∏ i ∈ s, f i ^ c i) = ∑ i ∈ s, c i • q (f i) := by
      intro ι s f c
      rw [hq_prod]
      exact Finset.sum_congr rfl fun i _ => hq_zpow (f i) (c i)
    have hq_surj : Function.Surjective q := fun x => by
      rcases QuotientGroup.mk_surjective (Additive.toMul x) with ⟨u, hu⟩
      exact ⟨u, by dsimp only [q]; rw [hu]; rfl⟩
    let P : Submodule ℤ M :=
      { carrier := {x | ∃ u ∈ H₁, q u = x}
        add_mem' := by rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩; exact
          ⟨u * v, H₁.mul_mem hu hv, hq_mul u v⟩
        zero_mem' := ⟨1, H₁.one_mem, hq_one⟩
        smul_mem' := by rintro c _ ⟨u, hu, rfl⟩; exact ⟨u ^ c, H₁.zpow_mem hu c, hq_zpow u c⟩ }
    let Qsub : Submodule ℤ M :=
      { carrier := {x | ∃ u ∈ H₂, q u = x}
        add_mem' := by rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩; exact
          ⟨u * v, H₂.mul_mem hu hv, hq_mul u v⟩
        zero_mem' := ⟨1, H₂.one_mem, hq_one⟩
        smul_mem' := by rintro c _ ⟨u, hu, rfl⟩; exact ⟨u ^ c, H₂.zpow_mem hu c, hq_zpow u c⟩ }
    have hT_le_H₁ : T ≤ H₁ := hg₁_span ▸ le_sup_right
    have hPQ : P ⊓ Qsub = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, hqeq⟩⟩
      have ht : u₁ * u₂⁻¹ ∈ T := by
        rw [← hq_zero_iff, hq_mul, hq_inv, hqeq, add_neg_cancel]
      have hu₂_H₁ : u₂ ∈ H₁ := by
        have h1 : (u₁ * u₂⁻¹)⁻¹ * u₁ ∈ H₁ := H₁.mul_mem (H₁.inv_mem (hT_le_H₁ ht)) hu₁
        simpa [mul_inv_rev, mul_assoc] using h1
      have hu₂_T : u₂ ∈ T := hinf ⟨hu₂_H₁, hu₂⟩
      rw [Submodule.mem_bot, ← hqeq, hq_zero_iff]
      exact hu₂_T
    let eP : Fin m → M := fun i => q (g₁ i)
    have heP_indep : LinearIndependent ℤ eP := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      have h0 : q (∏ i : Fin m, g₁ i ^ a i) = 0 := by
        rw [hq_prod_zpow]; exact ha
      have hzero : a = 0 := hg₁_indep a ((hq_zero_iff _).mp h0)
      intro i
      rw [hzero]
      rfl
    have heP_span : Submodule.span ℤ (Set.range eP) = P := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        have hsub : Subgroup.closure (Set.range g₁) ≤ H₁ := hg₁_span ▸ le_sup_left
        exact ⟨g₁ i, hsub (Subgroup.subset_closure ⟨i, rfl⟩), rfl⟩
      · rintro _ ⟨u, hu, rfl⟩
        rw [← hg₁_span, Subgroup.mem_sup] at hu
        rcases hu with ⟨w, hw, t, ht, rfl⟩
        rw [hq_mul, (hq_zero_iff t).mpr ht, add_zero]
        refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨i, rfl⟩
          exact Submodule.subset_span ⟨i, rfl⟩
        · rw [hq_one]; exact Submodule.zero_mem _
        · intro x y _ _ hx hy
          rw [hq_mul]; exact Submodule.add_mem _ hx hy
        · intro x _ hx
          rw [hq_inv]; exact Submodule.neg_mem _ hx
    let d : ℕ := (H₁ ⊔ H₂).index
    have hlagrange : ∀ x : M, (d : ℤ) • x ∈ P ⊔ Qsub := by
      intro x
      rcases hq_surj x with ⟨u, rfl⟩
      have hdvd : orderOf (QuotientGroup.mk u : G ⧸ (H₁ ⊔ H₂)) ∣ d := by
        dsimp only [d]
        rw [Subgroup.index_eq_card]
        exact orderOf_dvd_natCard _
      have hpow1 : (QuotientGroup.mk u : G ⧸ (H₁ ⊔ H₂)) ^ d = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp hdvd
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_sup] at hpow1
      rcases hpow1 with ⟨u₁, hu₁, u₂, hu₂, hmul⟩
      rw [← hq_pow, ← hmul, hq_mul]
      exact Submodule.add_mem_sup ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩
    have : Module.Finite ℤ M := Module.Finite.of_basis bG
    have : IsNoetherian ℤ M := isNoetherian_of_isNoetherianRing_of_finite ℤ M
    have : Module.Free ℤ M := Module.Free.of_basis bG
    have : Module.IsTorsionFree ℤ M := Module.Free.instIsTorsionFree ℤ M
    have : Module.Finite ℤ Qsub := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian Qsub)
    have : Module.IsTorsionFree ℤ Qsub := inferInstance
    rcases Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := Qsub) with ⟨r, bQ⟩
    let eQ : Fin r → M := fun k => (bQ k : M)
    have heQ_indep : LinearIndependent ℤ eQ :=
      bQ.linearIndependent.map' Qsub.subtype (Submodule.ker_subtype Qsub)
    have heQ_span : Submodule.span ℤ (Set.range eQ) = Qsub := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        exact (bQ k).2
      · intro x hx
        have hmem : (⟨x, hx⟩ : Qsub) ∈ Submodule.span ℤ (Set.range bQ) := by
          rw [bQ.span_eq]; trivial
        rcases (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem with ⟨c, hc⟩
        apply (Submodule.mem_span_range_iff_exists_fun ℤ).mpr
        refine ⟨c, ?_⟩
        have hval := congrArg Subtype.val hc
        simpa [eQ] using hval
    have hePQ_indep : LinearIndependent ℤ (Sum.elim eP eQ) := by
      rw [linearIndependent_sum]
      refine ⟨heP_indep, heQ_indep, ?_⟩
      change Disjoint (Submodule.span ℤ (Set.range eP)) (Submodule.span ℤ (Set.range eQ))
      rw [heP_span, heQ_span, disjoint_iff]
      exact hPQ
    have hr_le : r ≤ n := by
      have hcard := hePQ_indep.fintype_card_le_finrank
      rw [Module.finrank_eq_card_basis bG, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin] at hcard
      omega
    let S : Submodule ℤ M := P ⊔ Qsub
    have hS_span : Submodule.span ℤ (Set.range (Sum.elim eP eQ)) = S := by
      rw [Set.Sum.elim_range, Submodule.span_union, heP_span, heQ_span]
    let eS : Fin m ⊕ Fin r → S := fun idx =>
      ⟨Sum.elim eP eQ idx, hS_span ▸ Submodule.subset_span ⟨idx, rfl⟩⟩
    have heS_indep : LinearIndependent ℤ eS := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hval := congrArg Subtype.val hc
      have hval' : ∑ idx : Fin m ⊕ Fin r, c idx • Sum.elim eP eQ idx = 0 := by
        simpa [eS] using hval
      exact Fintype.linearIndependent_iff.mp hePQ_indep c hval'
    have heS_top : ⊤ ≤ Submodule.span ℤ (Set.range eS) := by
      intro x _
      have hx : (x : M) ∈ Submodule.span ℤ (Set.range (Sum.elim eP eQ)) := hS_span.symm ▸ x.2
      rcases (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx with ⟨c, hc⟩
      apply (Submodule.mem_span_range_iff_exists_fun ℤ).mpr
      refine ⟨c, Subtype.ext ?_⟩
      simpa [eS] using hc
    let bS : Module.Basis (Fin m ⊕ Fin r) ℤ S := Module.Basis.mk heS_indep heS_top
    have : Module.Finite ℤ S := Module.Finite.of_basis bS
    let w : Fin (m + n) → S := fun k => ⟨(d : ℤ) • bG k, hlagrange (bG k)⟩
    have hw_indep : LinearIndependent ℤ w := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hval := congrArg Subtype.val hc
      have hsum : (d : ℤ) • ∑ k : Fin (m + n), c k • bG k = 0 := by
        rw [Finset.smul_sum]
        have h1 : ∑ k : Fin (m + n), c k • ((d : ℤ) • bG k) = 0 := by
          simpa [w] using hval
        rw [← h1]
        exact Finset.sum_congr rfl fun k _ => smul_comm (d : ℤ) (c k) (bG k)
      have hd_ne : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hidx
      have hsum0 : ∑ k : Fin (m + n), c k • bG k = 0 :=
        (smul_eq_zero.mp hsum).resolve_left hd_ne
      exact Fintype.linearIndependent_iff.mp bG.linearIndependent c hsum0
    have hn_le : n ≤ r := by
      have hcard := hw_indep.fintype_card_le_finrank
      rw [Module.finrank_eq_card_basis bS, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin] at hcard
      omega
    have hr_eq : r = n := le_antisymm hr_le hn_le
    have hlifts : ∀ k : Fin n, ∃ u : G, u ∈ H₂ ∧ q u = eQ (k.cast hr_eq.symm) := fun k =>
      (bQ (k.cast hr_eq.symm)).2
    let g₂ : Fin n → G := fun k => Classical.choose (hlifts k)
    have hg₂_mem : ∀ k : Fin n, g₂ k ∈ H₂ := fun k => (Classical.choose_spec (hlifts k)).1
    have hg₂_q : ∀ k : Fin n, q (g₂ k) = eQ (k.cast hr_eq.symm) :=
      fun k => (Classical.choose_spec (hlifts k)).2
    refine ⟨g₂, hg₂_mem, ?_⟩
    apply le_antisymm
    · refine sup_le ?_ (hT_le_H₁.trans le_sup_left)
      rw [Subgroup.closure_le]
      rintro _ ⟨idx, rfl⟩
      cases idx with
      | inl i =>
        have hsub : Subgroup.closure (Set.range g₁) ≤ H₁ := hg₁_span ▸ le_sup_left
        exact (le_sup_left : H₁ ≤ H₁ ⊔ H₂) (hsub (Subgroup.subset_closure ⟨i, rfl⟩))
      | inr k =>
        exact (le_sup_right : H₂ ≤ H₁ ⊔ H₂) (hg₂_mem k)
    · intro u hu
      rcases Subgroup.mem_sup.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      have hqu : q (u₁ * u₂) ∈ S := by
        rw [hq_mul]
        exact Submodule.add_mem_sup ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩
      have hrange_eq : Set.range (fun idx : Fin m ⊕ Fin n => q (Sum.elim g₁ g₂ idx)) =
          Set.range (Sum.elim eP eQ) := by
        ext x
        constructor
        · rintro ⟨idx, rfl⟩
          cases idx with
          | inl i => exact ⟨Sum.inl i, rfl⟩
          | inr k => exact ⟨Sum.inr (k.cast hr_eq.symm), (hg₂_q k).symm⟩
        · rintro ⟨idx, rfl⟩
          cases idx with
          | inl i => exact ⟨Sum.inl i, rfl⟩
          | inr k =>
            refine ⟨Sum.inr (k.cast hr_eq), ?_⟩
            simp only [Sum.elim_inr, hg₂_q, Fin.cast_cast, Fin.cast_eq_self]
      rw [← hS_span, ← hrange_eq] at hqu
      rcases (Submodule.mem_span_range_iff_exists_fun ℤ).mp hqu with ⟨c, hc⟩
      let w_el : G := ∏ idx : Fin m ⊕ Fin n, (Sum.elim g₁ g₂ idx) ^ c idx
      have hw_cl : w_el ∈ Subgroup.closure (Set.range (Sum.elim g₁ g₂)) := by
        refine Subgroup.prod_mem _ fun idx _ => ?_
        exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self idx)) (c idx)
      have ht_T : w_el⁻¹ * (u₁ * u₂) ∈ T := by
        rw [← hq_zero_iff, hq_mul, hq_inv, hq_prod_zpow, hc, neg_add_cancel]
      rw [Subgroup.mem_sup]
      exact ⟨w_el, hw_cl, w_el⁻¹ * (u₁ * u₂), ht_T, mul_inv_cancel_left w_el (u₁ * u₂)⟩
  have h_s3 : ∀ (μ₀ : Fin 6 → (NumberField.RingOfIntegers N)ˣ)
      (hμ₀_norm : ∀ k, Algebra.norm F ((μ₀ k : NumberField.RingOfIntegers N) : N) = 1)
      (hrkF : NumberField.Units.rank F = 5)
      (e_idx : Fin 5 ⊕ Fin 6 ≃ Fin (NumberField.Units.rank N)),
      let j : (NumberField.RingOfIntegers F)ˣ →* (NumberField.RingOfIntegers N)ˣ :=
        Units.map (NumberField.RingOfIntegers.mapRingHom (algebraMap F N)).toMonoidHom
      let g : Fin (NumberField.Units.rank N) → (NumberField.RingOfIntegers N)ˣ :=
        fun idx => Sum.elim
          (fun i : Fin 5 => j (NumberField.Units.fundSystem F (i.cast hrkF.symm)))
            μ₀ (e_idx.symm idx)
      let W₀ : Matrix (Fin 6) (Fin 6) ℝ :=
        Matrix.of fun r k =>
          ((vPlus r).mult : ℝ) * Real.log (vPlus r ((μ₀ k : NumberField.RingOfIntegers N) : N))
      NumberField.Units.regOfFamily g = 32 * NumberField.Units.regulator F * |W₀.det| := by
    clear hwF hwN hι_inv h_s1 h_s2
    classical
    intro μ₀ hμ₀_norm hrkF e_idx j g W₀
    let uF : Fin 5 → (NumberField.RingOfIntegers F)ˣ :=
      fun i => NumberField.Units.fundSystem F (i.cast hrkF.symm)
    have hj_coe : ∀ η : (NumberField.RingOfIntegers F)ˣ,
        ((j η : NumberField.RingOfIntegers N) : N) =
          algebraMap F N ((η : NumberField.RingOfIntegers F) : F) := fun η =>
      NumberField.RingOfIntegers.mapRingHom_apply (algebraMap F N)
        (η : NumberField.RingOfIntegers F)
    let vMinus : Fin 6 → NumberField.InfinitePlace N := fun i => (vPlus i).comap ι.toRingHom
    let wF : Fin 6 → NumberField.InfinitePlace F := fun i => (vPlus i).comap (algebraMap F N)
    have hvMinus_mult : ∀ i : Fin 6, (vMinus i).mult = (vPlus i).mult := by
      intro i
      have hreal : (vMinus i).IsReal ↔ (vPlus i).IsReal := by
        change ((vPlus i).comap (ι.toRingEquiv : N →+* N)).IsReal ↔ (vPlus i).IsReal
        exact NumberField.InfinitePlace.isReal_comap_iff ι.toRingEquiv
      rcases NumberField.InfinitePlace.isReal_or_isComplex (vPlus i) with hr | hc
      · rw [NumberField.InfinitePlace.mult_isReal ⟨vPlus i, hr⟩,
          NumberField.InfinitePlace.mult_isReal ⟨vMinus i, hreal.mpr hr⟩]
      · have hnr : ¬ (vPlus i).IsReal :=
          NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr hc
        have hcm : (vMinus i).IsComplex :=
          NumberField.InfinitePlace.not_isReal_iff_isComplex.mp (mt hreal.mp hnr)
        rw [NumberField.InfinitePlace.mult_isComplex ⟨vPlus i, hc⟩,
          NumberField.InfinitePlace.mult_isComplex ⟨vMinus i, hcm⟩]
    have hvPlus_j : ∀ (i : Fin 6) (η : (NumberField.RingOfIntegers F)ˣ),
        vPlus i ((j η : NumberField.RingOfIntegers N) : N) =
          wF i ((η : NumberField.RingOfIntegers F) : F) := by
      intro i η
      rw [hj_coe, NumberField.InfinitePlace.comap_apply]
    have hvMinus_j : ∀ (i : Fin 6) (η : (NumberField.RingOfIntegers F)ˣ),
        vMinus i ((j η : NumberField.RingOfIntegers N) : N) =
          wF i ((η : NumberField.RingOfIntegers F) : F) := by
      intro i η
      rw [hj_coe]
      dsimp only [vMinus, wF]
      rw [NumberField.InfinitePlace.comap_apply, NumberField.InfinitePlace.comap_apply]
      change vPlus i (ι (algebraMap F N ((η : NumberField.RingOfIntegers F) : F))) = _
      rw [ι.commutes]
    have hlog_vMinus_μ₀ : ∀ (i k : Fin 6),
        Real.log (vMinus i ((μ₀ k : NumberField.RingOfIntegers N) : N)) =
          -Real.log (vPlus i ((μ₀ k : NumberField.RingOfIntegers N) : N)) := by
      intro i k
      let x : N := ((μ₀ k : NumberField.RingOfIntegers N) : N)
      have hmul1 : x * ι x = 1 := by
        rw [← hι_norm x, hμ₀_norm k, map_one]
      have hιx : ι x = x⁻¹ := eq_inv_of_mul_eq_one_right hmul1
      change Real.log ((vPlus i).comap ι.toRingHom x) = -Real.log (vPlus i x)
      rw [NumberField.InfinitePlace.comap_apply]
      change Real.log (vPlus i (ι x)) = -Real.log (vPlus i x)
      rw [hιx, map_inv₀, Real.log_inv]
    let e6 : Fin 5 ⊕ Fin 1 ≃ Fin 6 := finSumFinEquiv
    have he6_inl : ∀ i : Fin 5, e6 (Sum.inl i) = i.castSucc := fun i =>
      finSumFinEquiv_apply_left i
    have he6_inr : ∀ z : Fin 1, e6 (Sum.inr z) = Fin.last 5 := fun z => by
      rw [Fin.eq_zero z]
      rfl
    let eF : Fin 6 ≃ NumberField.InfinitePlace F := Equiv.ofBijective wF hv_Fbij
    let invF : Fin 5 → {w : NumberField.InfinitePlace F // w ≠ wF (Fin.last 5)} :=
      fun i => ⟨wF i.castSucc, fun h => Fin.castSucc_ne_last i (eF.injective h)⟩
    have hinvF_bij : Function.Bijective invF := by
      constructor
      · intro i₁ i₂ h
        exact Fin.castSucc_injective 5 (eF.injective (congrArg Subtype.val h))
      · rintro ⟨w, hw⟩
        have hi : eF.symm w ≠ Fin.last 5 := by
          intro h
          apply hw
          have h1 := congrArg eF h
          rw [Equiv.apply_symm_apply] at h1
          exact h1
        refine ⟨(eF.symm w).castPred hi, Subtype.ext ?_⟩
        change eF (((eF.symm w).castPred hi).castSucc) = w
        rw [Fin.castSucc_castPred, Equiv.apply_symm_apply]
    let eF_sub : {w : NumberField.InfinitePlace F // w ≠ wF (Fin.last 5)} ≃ Fin 5 :=
      (Equiv.ofBijective invF hinvF_bij).symm
    let eN : Fin 6 ⊕ Fin 6 ≃ NumberField.InfinitePlace N :=
      Equiv.ofBijective (Sum.elim vPlus vMinus) hv_bij
    let invN : Fin 5 ⊕ (Fin 5 ⊕ Fin 1) →
        {w : NumberField.InfinitePlace N // w ≠ vMinus (Fin.last 5)} := fun idx =>
      match idx with
      | Sum.inl i =>
        ⟨vPlus i.castSucc, fun h => by
          have h1 := eN.injective (show eN (Sum.inl i.castSucc) = eN (Sum.inr (Fin.last 5)) from h)
          cases h1⟩
      | Sum.inr (Sum.inl i) =>
        ⟨vMinus i.castSucc, fun h => by
          have h1 := eN.injective (show eN (Sum.inr i.castSucc) = eN (Sum.inr (Fin.last 5)) from h)
          exact Fin.castSucc_ne_last i (Sum.inr.inj h1)⟩
      | Sum.inr (Sum.inr _) =>
        ⟨vPlus (Fin.last 5), fun h => by
          have h1 := eN.injective
            (show eN (Sum.inl (Fin.last 5)) = eN (Sum.inr (Fin.last 5)) from h)
          cases h1⟩
    have hinvN_bij : Function.Bijective invN := by
      constructor
      · intro x y h
        have hval := congrArg Subtype.val h
        rcases x with i | (i | z) <;> rcases y with k | (k | w)
        · have h1 := eN.injective (show eN (Sum.inl i.castSucc) = eN (Sum.inl k.castSucc) from hval)
          exact congrArg Sum.inl (Fin.castSucc_injective 5 (Sum.inl.inj h1))
        · have h1 := eN.injective (show eN (Sum.inl i.castSucc) = eN (Sum.inr k.castSucc) from hval)
          cases h1
        · have h1 := eN.injective
            (show eN (Sum.inl i.castSucc) = eN (Sum.inl (Fin.last 5)) from hval)
          exact absurd (Sum.inl.inj h1) (Fin.castSucc_ne_last i)
        · have h1 := eN.injective (show eN (Sum.inr i.castSucc) = eN (Sum.inl k.castSucc) from hval)
          cases h1
        · have h1 := eN.injective (show eN (Sum.inr i.castSucc) = eN (Sum.inr k.castSucc) from hval)
          exact congrArg (fun t => Sum.inr (Sum.inl t)) (Fin.castSucc_injective 5 (Sum.inr.inj h1))
        · have h1 := eN.injective
            (show eN (Sum.inr i.castSucc) = eN (Sum.inl (Fin.last 5)) from hval)
          cases h1
        · have h1 := eN.injective
            (show eN (Sum.inl (Fin.last 5)) = eN (Sum.inl k.castSucc) from hval)
          exact absurd (Sum.inl.inj h1).symm (Fin.castSucc_ne_last k)
        · have h1 := eN.injective
            (show eN (Sum.inl (Fin.last 5)) = eN (Sum.inr k.castSucc) from hval)
          cases h1
        · rw [Fin.eq_zero z, Fin.eq_zero w]
      · rintro ⟨w, hw⟩
        rcases h : eN.symm w with i | i
        · have heq : vPlus i = w := by
            have h1 := congrArg eN h
            rw [Equiv.apply_symm_apply] at h1
            exact h1.symm
          by_cases hi : i = Fin.last 5
          · refine ⟨Sum.inr (Sum.inr 0), Subtype.ext ?_⟩
            change vPlus (Fin.last 5) = w
            rw [← hi, heq]
          · refine ⟨Sum.inl (i.castPred hi), Subtype.ext ?_⟩
            change vPlus (i.castPred hi).castSucc = w
            rw [Fin.castSucc_castPred, heq]
        · have heq : vMinus i = w := by
            have h1 := congrArg eN h
            rw [Equiv.apply_symm_apply] at h1
            exact h1.symm
          have hi : i ≠ Fin.last 5 := by
            intro hlast
            apply hw
            rw [← heq, hlast]
          refine ⟨Sum.inr (Sum.inl (i.castPred hi)), Subtype.ext ?_⟩
          change vMinus (i.castPred hi).castSucc = w
          rw [Fin.castSucc_castPred, heq]
    let eN_sub : {w : NumberField.InfinitePlace N // w ≠ vMinus (Fin.last 5)} ≃
        Fin 5 ⊕ (Fin 5 ⊕ Fin 1) :=
      (Equiv.ofBijective invN hinvN_bij).symm
    let A : Matrix (Fin 5) (Fin 5) ℝ :=
      Matrix.of fun r c =>
        ((vPlus c.castSucc).mult : ℝ) *
          Real.log (wF c.castSucc ((uF r : NumberField.RingOfIntegers F) : F))
    let aVec : Fin 5 → ℝ := fun r =>
      ((vPlus (Fin.last 5)).mult : ℝ) *
        Real.log (wF (Fin.last 5) ((uF r : NumberField.RingOfIntegers F) : F))
    let W : Matrix (Fin 5 ⊕ Fin 1) (Fin 5 ⊕ Fin 1) ℝ :=
      W₀.transpose.submatrix e6 e6
    let M₁₂ : Matrix (Fin 5) (Fin 5 ⊕ Fin 1) ℝ :=
      Matrix.of fun r c => Sum.elim (A r) (fun _ => aVec r) c
    let M₂₁ : Matrix (Fin 5 ⊕ Fin 1) (Fin 5) ℝ :=
      Matrix.of fun k i => W k (Sum.inl i)
    let M₂₂ : Matrix (Fin 5 ⊕ Fin 1) (Fin 5 ⊕ Fin 1) ℝ :=
      Matrix.of fun k c => Sum.elim (fun i => -W k (Sum.inl i)) (fun z => W k (Sum.inr z)) c
    let M : Matrix (Fin 5 ⊕ (Fin 5 ⊕ Fin 1)) (Fin 5 ⊕ (Fin 5 ⊕ Fin 1)) ℝ :=
      Matrix.fromBlocks A M₁₂ M₂₁ M₂₂
    have hregF_eq : NumberField.Units.regulator F = |A.det| := by
      rw [NumberField.Units.regulator_eq_det F (wF (Fin.last 5))
        (eF_sub.trans (finCongr hrkF.symm))]
      congr 1
      rw [← Matrix.det_submatrix_equiv_self eF_sub.symm]
      congr 1
      ext r c
      simp only [Matrix.submatrix_apply, Matrix.of_apply, A, Equiv.trans_apply,
        Equiv.apply_symm_apply, finCongr_apply, uF]
      change ((wF c.castSucc).mult : ℝ) *
          Real.log (wF c.castSucc ((NumberField.Units.fundSystem F (r.cast hrkF.symm) :
            NumberField.RingOfIntegers F) : F)) = _
      rw [hv_mult c.castSucc]
    have hW_det : W.det = W₀.det := by
      dsimp only [W]
      rw [Matrix.det_submatrix_equiv_self e6 W₀.transpose, Matrix.det_transpose]
    let e_full : {w : NumberField.InfinitePlace N // w ≠ vMinus (Fin.last 5)} ≃
        Fin (NumberField.Units.rank N) :=
      eN_sub.trans ((Equiv.sumCongr (Equiv.refl (Fin 5)) e6).trans e_idx)
    have hregN_eq : NumberField.Units.regOfFamily g = |M.det| := by
      rw [NumberField.Units.regOfFamily_eq_det g (vMinus (Fin.last 5)) e_full]
      congr 1
      rw [← Matrix.det_submatrix_equiv_self eN_sub.symm]
      congr 1
      ext r c
      simp only [Matrix.submatrix_apply, Matrix.of_apply, e_full, Equiv.trans_apply,
        Equiv.apply_symm_apply, g, Equiv.symm_apply_apply]
      rcases r with r | k <;> rcases c with i | (i | z)
      · simp only [Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl, Sum.elim_inl,
          M, Matrix.fromBlocks_apply₁₁, A, Matrix.of_apply, eN_sub, Equiv.symm_symm,
          Equiv.ofBijective_apply, invN]
        exact congrArg (fun x => ((vPlus i.castSucc).mult : ℝ) * Real.log x)
          (hvPlus_j i.castSucc (uF r))
      · simp only [Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl, Sum.elim_inl,
          M, Matrix.fromBlocks_apply₁₂, M₁₂, A, Matrix.of_apply, eN_sub, Equiv.symm_symm,
          Equiv.ofBijective_apply, invN]
        rw [hvMinus_mult i.castSucc, hvMinus_j i.castSucc (uF r)]
      · simp only [Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl, Sum.elim_inl,
          M, Matrix.fromBlocks_apply₁₂, M₁₂, aVec, Matrix.of_apply, eN_sub, Equiv.symm_symm,
          Equiv.ofBijective_apply, invN]
        exact congrArg (fun x => ((vPlus (Fin.last 5)).mult : ℝ) * Real.log x)
          (hvPlus_j (Fin.last 5) (uF r))
      · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr,
          M, Matrix.fromBlocks_apply₂₁, M₂₁, W, Matrix.submatrix_apply, Matrix.transpose_apply,
          W₀, Matrix.of_apply, he6_inl, eN_sub, Equiv.symm_symm, Equiv.ofBijective_apply, invN]
      · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr,
          M, Matrix.fromBlocks_apply₂₂, M₂₂, W, Matrix.submatrix_apply, Matrix.transpose_apply,
          W₀, Matrix.of_apply, he6_inl, Sum.elim_inl, eN_sub, Equiv.symm_symm,
          Equiv.ofBijective_apply, invN]
        change ((vMinus i.castSucc).mult : ℝ) *
            Real.log (vMinus i.castSucc ((μ₀ (e6 k) : NumberField.RingOfIntegers N) : N)) = _
        rw [hvMinus_mult i.castSucc, hlog_vMinus_μ₀ i.castSucc (e6 k), mul_neg]
      · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr,
          M, Matrix.fromBlocks_apply₂₂, M₂₂, W, Matrix.submatrix_apply, Matrix.transpose_apply,
          W₀, Matrix.of_apply, he6_inr, eN_sub, Equiv.symm_symm, Equiv.ofBijective_apply, invN]
    let E : Matrix (Fin 5 ⊕ Fin 1) (Fin 5) ℝ :=
      Matrix.of fun k c => Sum.elim (fun i => if i = c then (1 : ℝ) else 0) (fun _ => 0) k
    let C₁ : Matrix (Fin 5 ⊕ (Fin 5 ⊕ Fin 1)) (Fin 5 ⊕ (Fin 5 ⊕ Fin 1)) ℝ :=
      Matrix.fromBlocks (1 : Matrix (Fin 5) (Fin 5) ℝ) 0 E
        (1 : Matrix (Fin 5 ⊕ Fin 1) (Fin 5 ⊕ Fin 1) ℝ)
    have hC₁_det : C₁.det = 1 := by
      dsimp only [C₁]
      rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
    have hM₁₂_E : A * (1 : Matrix (Fin 5) (Fin 5) ℝ) + M₁₂ * E = (2 : ℝ) • A := by
      ext r c
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
        Fintype.sum_sum_type, M₁₂, E, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const_zero, add_zero]
      ring
    have hM₂₂_E : M₂₁ * (1 : Matrix (Fin 5) (Fin 5) ℝ) + M₂₂ * E = 0 := by
      ext k c
      simp only [Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply,
        Fintype.sum_sum_type, M₂₁, M₂₂, E, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const_zero, add_zero, add_neg_cancel]
    have hM_C₁ : M * C₁ = Matrix.fromBlocks ((2 : ℝ) • A) M₁₂ 0 M₂₂ := by
      dsimp only [M, C₁]
      rw [Matrix.fromBlocks_multiply, hM₁₂_E, hM₂₂_E, Matrix.mul_zero, Matrix.mul_zero,
        zero_add, zero_add, Matrix.mul_one, Matrix.mul_one]
    let sgn : Fin 5 ⊕ Fin 1 → ℝ := Sum.elim (fun _ => (-1 : ℝ)) (fun _ => (1 : ℝ))
    have hM₂₂_eq : M₂₂ = W * Matrix.diagonal sgn := by
      ext k c
      rw [Matrix.mul_diagonal]
      rcases c with i | z <;> simp [M₂₂, sgn]
    have hM_det : M.det = -32 * A.det * W₀.det := by
      have h1 : M.det = (M * C₁).det := by rw [Matrix.det_mul, hC₁_det, mul_one]
      rw [h1, hM_C₁, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Fintype.card_fin,
        hM₂₂_eq, Matrix.det_mul, Matrix.det_diagonal, Fintype.prod_sum_type]
      simp only [sgn, Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, hW_det]
      ring
    rw [hregN_eq, hregF_eq, hM_det, abs_mul, abs_mul]
    norm_num
  have hcardF : Fintype.card (NumberField.InfinitePlace F) = 6 := by
    have h := Fintype.card_of_bijective hv_Fbij
    simpa using h.symm
  have hrkF : NumberField.Units.rank F = 5 := by
    change Fintype.card (NumberField.InfinitePlace F) - 1 = 5
    omega
  have hcardN : Fintype.card (NumberField.InfinitePlace N) = 12 := by
    have h := Fintype.card_of_bijective hv_bij
    simpa using h.symm
  have hrkN : NumberField.Units.rank N = 11 := by
    change Fintype.card (NumberField.InfinitePlace N) - 1 = 11
    omega
  have htorsion_iff : ∀ (K : Type) [Field K] [NumberField K],
      NumberField.Units.torsionOrder K = 2 →
      ∀ x : (NumberField.RingOfIntegers K)ˣ,
        x ∈ NumberField.Units.torsion K ↔ x = 1 ∨ x = -1 := by
    intro K _ _ hw x
    rw [← NumberField.Units.rootsOfUnity_eq_torsion K, hw, mem_rootsOfUnity]
    constructor
    · intro hx
      have hsq : ((x : NumberField.RingOfIntegers K)) ^ 2 = 1 := by
        have h1 := congrArg
          (fun u : (NumberField.RingOfIntegers K)ˣ => (u : NumberField.RingOfIntegers K)) hx
        simpa using h1
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · exact Or.inl (Units.ext h1)
      · exact Or.inr (Units.ext hm1)
    · rintro (rfl | rfl) <;> simp
  let j : (NumberField.RingOfIntegers F)ˣ →* (NumberField.RingOfIntegers N)ˣ :=
    Units.map (NumberField.RingOfIntegers.mapRingHom (algebraMap F N)).toMonoidHom
  have hj_coe : ∀ η : (NumberField.RingOfIntegers F)ˣ,
      ((j η : NumberField.RingOfIntegers N) : N) =
        algebraMap F N ((η : NumberField.RingOfIntegers F) : F) := fun η =>
    NumberField.RingOfIntegers.mapRingHom_apply (algebraMap F N)
      (η : NumberField.RingOfIntegers F)
  have hj_inj : Function.Injective j := by
    apply Units.map_injective
    intro x y hxy
    have h1 := congrArg (fun z : NumberField.RingOfIntegers N => (z : N)) hxy
    simpa [NumberField.RingOfIntegers.mapRingHom_apply] using h1
  have hj_neg_one : j (-1) = -1 := by
    apply Units.ext
    apply Subtype.ext
    change ((j (-1) : NumberField.RingOfIntegers N) : N) =
      (((-1 : (NumberField.RingOfIntegers N)ˣ) : NumberField.RingOfIntegers N) : N)
    rw [hj_coe (-1)]
    simp
  obtain ⟨normU, hnormU_coe, hnormU_j, hQ_pos, hQ_le⟩ := h_s1 hrkF
  let uF : Fin 5 → (NumberField.RingOfIntegers F)ˣ :=
    fun i => NumberField.Units.fundSystem F (i.cast hrkF.symm)
  let g₁ : Fin 5 → (NumberField.RingOfIntegers N)ˣ := fun i => j (uF i)
  have hinf : j.range ⊓ normU.ker ≤ NumberField.Units.torsion N := by
    rintro _ ⟨⟨η, rfl⟩, hker⟩
    have hsq1 : η ^ 2 = 1 := by
      rw [← hnormU_j η]
      exact MonoidHom.mem_ker.mp hker
    have hsq_val : ((η : NumberField.RingOfIntegers F)) ^ 2 = 1 := by
      have h1 := congrArg
        (fun u : (NumberField.RingOfIntegers F)ˣ => (u : NumberField.RingOfIntegers F)) hsq1
      simpa using h1
    rw [htorsion_iff N hwN]
    rcases sq_eq_one_iff.mp hsq_val with h1 | hm1
    · left
      have hη : η = 1 := Units.ext h1
      rw [hη, map_one]
    · right
      have hη : η = -1 := Units.ext hm1
      rw [hη, hj_neg_one]
  have hg₁_span : Subgroup.closure (Set.range g₁) ⊔ NumberField.Units.torsion N = j.range := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rw [Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨uF i, rfl⟩
      · intro x hx
        rcases (htorsion_iff N hwN x).mp hx with rfl | rfl
        · exact ⟨1, map_one j⟩
        · exact ⟨-1, hj_neg_one⟩
    · rintro _ ⟨η, rfl⟩
      rcases (NumberField.Units.exist_unique_eq_mul_prod F η).exists with ⟨⟨ζ, e⟩, hη⟩
      let a : Fin 5 → ℤ := fun i => e (i.cast hrkF.symm)
      have hη' : η = (ζ : (NumberField.RingOfIntegers F)ˣ) * ∏ i : Fin 5, uF i ^ a i := by
        rw [hη]
        congr 1
        refine Fintype.prod_equiv (finCongr hrkF) _ _ ?_
        intro k
        change NumberField.Units.fundSystem F k ^ e k = uF (k.cast hrkF) ^ a (k.cast hrkF)
        simp only [uF, a, Fin.cast_cast, Fin.cast_eq_self]
      rw [Subgroup.mem_sup]
      refine ⟨∏ i : Fin 5, g₁ i ^ a i, ?_, j ζ.1, ?_, ?_⟩
      · refine Subgroup.prod_mem _ fun i _ => ?_
        exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self i)) (a i)
      · rw [htorsion_iff N hwN]
        rcases (htorsion_iff F hwF ζ.1).mp ζ.2 with h1 | hm1
        · left; rw [h1, map_one]
        · right; rw [hm1, hj_neg_one]
      · rw [hη', mul_comm, map_mul, map_prod]
        congr 1
        exact Finset.prod_congr rfl fun i _ => (map_zpow j (uF i) (a i)).symm
  have hg₁_indep : ∀ a : Fin 5 → ℤ,
      (∏ i : Fin 5, g₁ i ^ a i) ∈ NumberField.Units.torsion N → a = 0 := by
    intro a ha
    let u : (NumberField.RingOfIntegers F)ˣ := ∏ i : Fin 5, uF i ^ a i
    have hju : j u = ∏ i : Fin 5, g₁ i ^ a i := by
      dsimp only [u, g₁]
      rw [map_prod]
      exact Finset.prod_congr rfl fun i _ => map_zpow j (uF i) (a i)
    rw [← hju, htorsion_iff N hwN] at ha
    have hu_tor : u ∈ NumberField.Units.torsion F := by
      rw [htorsion_iff F hwF]
      rcases ha with h1 | hm1
      · left; exact hj_inj (by rw [h1, map_one])
      · right; exact hj_inj (by rw [hm1, hj_neg_one])
    let e : Fin (NumberField.Units.rank F) → ℤ := fun k => a (k.cast hrkF)
    let p1 : (NumberField.Units.torsion F) × (Fin (NumberField.Units.rank F) → ℤ) :=
      (⟨u, hu_tor⟩, 0)
    let p2 : (NumberField.Units.torsion F) × (Fin (NumberField.Units.rank F) → ℤ) :=
      (1, e)
    have hrep1 : u = (p1.1 : (NumberField.RingOfIntegers F)ˣ) *
        ∏ k : Fin (NumberField.Units.rank F),
          NumberField.Units.fundSystem F k ^ p1.2 k := by
      simp [p1]
    have hrep2 : u = (p2.1 : (NumberField.RingOfIntegers F)ˣ) *
        ∏ k : Fin (NumberField.Units.rank F),
          NumberField.Units.fundSystem F k ^ p2.2 k := by
      simp only [p2, OneMemClass.coe_one, one_mul]
      dsimp only [u]
      refine (Fintype.prod_equiv (finCongr hrkF) _ _ ?_).symm
      intro k
      change NumberField.Units.fundSystem F k ^ e k = uF (k.cast hrkF) ^ a (k.cast hrkF)
      simp only [uF, e, Fin.cast_cast, Fin.cast_eq_self]
    have huniq : p1 = p2 := (NumberField.Units.exist_unique_eq_mul_prod F u).unique hrep1 hrep2
    have he0 : e = 0 := (congrArg Prod.snd huniq).symm
    funext i
    have hi := congrFun he0 (i.cast hrkF.symm)
    simpa [e, Fin.cast_cast, Fin.cast_eq_self] using hi
  let : CommGroup (NumberField.RingOfIntegers N)ˣ := inferInstance
  let : CommGroup ((NumberField.RingOfIntegers N)ˣ ⧸ NumberField.Units.torsion N) := inferInstance
  let : AddCommGroup (Additive ((NumberField.RingOfIntegers N)ˣ ⧸ NumberField.Units.torsion N)) :=
    inferInstance
  let bG : Module.Basis (Fin (5 + 6)) ℤ
      (Additive ((NumberField.RingOfIntegers N)ˣ ⧸ NumberField.Units.torsion N)) :=
    (NumberField.Units.basisModTorsion N).reindex (finCongr hrkN)
  obtain ⟨μ₀, hμ₀_ker, hspan_all⟩ :=
    h_s2 (NumberField.Units.torsion N) j.range normU.ker 5 6 bG hinf g₁ hg₁_span hg₁_indep
      (Nat.pos_iff_ne_zero.mp hQ_pos)
  have hμ₀_norm : ∀ k : Fin 6,
      Algebra.norm F ((μ₀ k : NumberField.RingOfIntegers N) : N) = 1 := by
    intro k
    rw [← hnormU_coe (μ₀ k), MonoidHom.mem_ker.mp (hμ₀_ker k)]
    rfl
  let e_idx : Fin 5 ⊕ Fin 6 ≃ Fin (NumberField.Units.rank N) :=
    finSumFinEquiv.trans (finCongr hrkN.symm)
  let g : Fin (NumberField.Units.rank N) → (NumberField.RingOfIntegers N)ˣ :=
    fun idx => Sum.elim g₁ μ₀ (e_idx.symm idx)
  let W₀ : Matrix (Fin 6) (Fin 6) ℝ :=
    Matrix.of fun r k =>
      ((vPlus r).mult : ℝ) * Real.log (vPlus r ((μ₀ k : NumberField.RingOfIntegers N) : N))
  have hreg_div : NumberField.Units.regOfFamily g / NumberField.Units.regulator N =
      ((j.range ⊔ normU.ker).index : ℝ) := by
    have h := NumberField.Units.regOfFamily_div_regulator g
    have hrange : Set.range g = Set.range (Sum.elim g₁ μ₀) :=
      Function.Surjective.range_comp e_idx.symm.surjective (Sum.elim g₁ μ₀)
    rw [hrange, hspan_all] at h
    exact h
  have hreg_eq : NumberField.Units.regOfFamily g =
      32 * NumberField.Units.regulator F * |W₀.det| :=
    h_s3 μ₀ hμ₀_norm hrkF e_idx
  have hR_F : 0 < NumberField.Units.regulator F := NumberField.Units.regulator_pos F
  have hR_N : 0 < NumberField.Units.regulator N := NumberField.Units.regulator_pos N
  have hmain : 32 * NumberField.Units.regulator F * |W₀.det| =
      ((j.range ⊔ normU.ker).index : ℝ) * NumberField.Units.regulator N := by
    have h1 := (div_eq_iff hR_N.ne').mp hreg_div
    rw [hreg_eq] at h1
    exact h1
  have hQ_pos_r : (1 : ℝ) ≤ ((j.range ⊔ normU.ker).index : ℝ) := by exact_mod_cast hQ_pos
  have hQ_le_r : ((j.range ⊔ normU.ker).index : ℝ) ≤ 64 := by exact_mod_cast hQ_le
  have _ := hι_inv
  refine ⟨μ₀, hμ₀_norm, ?_, ?_⟩
  · change 0 < |W₀.det|
    nlinarith only [hmain, hR_F, hR_N, hQ_pos_r]
  · change |W₀.det| ≤ 2 * NumberField.Units.regulator N / NumberField.Units.regulator F
    rw [le_div_iff₀ hR_F]
    nlinarith only [hmain, hR_F, hR_N, hQ_le_r]

end SingmastersConjecture

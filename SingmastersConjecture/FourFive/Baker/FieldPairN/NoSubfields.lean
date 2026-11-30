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
public import SingmastersConjecture.FourFive.Baker.FieldPairN.Defs

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 2000000 in
-- Ported monolithic proof from LEMMA proof graph.
theorem f45_no_proper_subfields [Fact (Irreducible (polyGs45 ℚ))]
    (h₁ h₃ h₆ : Polynomial (ZMod 19))
    (hm₁ : h₁.Monic) (hm₃ : h₃.Monic) (hm₆ : h₆.Monic)
    (hd₁ : h₁.natDegree = 1) (hd₃ : h₃.natDegree = 3) (hd₆ : h₆.natDegree = 6)
    (hi₁ : Irreducible h₁) (hi₃ : Irreducible h₃) (hi₆ : Irreducible h₆)
    (hc₁₃ : IsCoprime h₁ h₃) (hc₁₆ : IsCoprime h₁ h₆) (hc₃₆ : IsCoprime h₃ h₆)
    (hfac : polyGs45 (ZMod 19) = h₁ * h₃ * h₆)
    (hs_int : IsIntegral ℤ s45)
    (h_25 : ∀ z : NumberField.RingOfIntegers F45,
      ∃ P : Polynomial ℤ, (25 : F45) * (z : F45) = Polynomial.aeval s45 P) :
    ∀ E : IntermediateField ℚ F45, E = ⊥ ∨ E = ⊤ :=
by
  classical
  have _ := hi₁
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have : Fact (Irreducible h₃) := ⟨hi₃⟩
  have : Fact (Irreducible h₆) := ⟨hi₆⟩
  have h19_zero : (19 : ZMod 19) = 0 := ZMod.natCast_self 19
  have h16_25 : (16 : ZMod 19) * (25 : ZMod 19) = 1 := by
    calc (16 : ZMod 19) * 25 = 21 * 19 + 1 := by norm_num
      _ = 21 * 0 + 1 := by rw [h19_zero]
      _ = 1 := by norm_num
  have hgsZ_deg : (polyGs45 ℤ).natDegree = 10 := by
    simp only [polyGs45]; compute_degree!
  have hgsZ_split : polyGs45 ℤ = Polynomial.X ^ 10 +
      (-(15 : Polynomial ℤ) * Polynomial.X ^ 8 + 63 * Polynomial.X ^ 6 -
       55 * Polynomial.X ^ 5 - 85 * Polynomial.X ^ 4 + 100 * Polynomial.X ^ 3 +
       36 * Polynomial.X ^ 2 - 45 * Polynomial.X - 25) := by
    simp only [polyGs45]; ring
  have hgsZ_tail_deg : (-(15 : Polynomial ℤ) * Polynomial.X ^ 8 + 63 * Polynomial.X ^ 6 -
      55 * Polynomial.X ^ 5 - 85 * Polynomial.X ^ 4 + 100 * Polynomial.X ^ 3 +
      36 * Polynomial.X ^ 2 - 45 * Polynomial.X - 25).natDegree < 10 := by
    compute_degree!
  have hgsZ_monic : (polyGs45 ℤ).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hgsZ_deg, hgsZ_split,
      Polynomial.coeff_add, Polynomial.coeff_X_pow_self,
      Polynomial.coeff_eq_zero_of_natDegree_lt hgsZ_tail_deg, add_zero]
  have hgsZ_ne_one : polyGs45 ℤ ≠ 1 := by
    intro h
    have := congrArg Polynomial.natDegree h
    rw [hgsZ_deg, Polynomial.natDegree_one] at this
    omega
  have hgsZ_mapQ : (polyGs45 ℤ).map (Int.castRingHom ℚ) = polyGs45 ℚ := by
    simp only [polyGs45, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
  have hgsZ_map19 : (polyGs45 ℤ).map (Int.castRingHom (ZMod 19)) = polyGs45 (ZMod 19) := by
    simp only [polyGs45, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
  have hgsQ_deg : (polyGs45 ℚ).natDegree = 10 := by
    rw [← hgsZ_mapQ, hgsZ_monic.natDegree_map, hgsZ_deg]
  have hgs19_deg : (polyGs45 (ZMod 19)).natDegree = 10 := by
    rw [← hgsZ_map19, hgsZ_monic.natDegree_map, hgsZ_deg]
  have hGs_ne : polyGs45 ℚ ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hgsQ_deg; omega
  have : FiniteDimensional ℚ F45 := (AdjoinRoot.powerBasis hGs_ne).finite
  have : CharZero F45 := charZero_of_injective_algebraMap (algebraMap ℚ F45).injective
  have : NumberField F45 := NumberField.mk
  have hdegF : Module.finrank ℚ F45 = 10 := by
    rw [(AdjoinRoot.powerBasis hGs_ne).finrank, AdjoinRoot.powerBasis_dim, hgsQ_deg]
  have hh₃_ne : h₃ ≠ 0 := hm₃.ne_zero
  have hh₆_ne : h₆ ≠ 0 := hm₆.ne_zero
  have : FiniteDimensional (ZMod 19) (AdjoinRoot h₃) := (AdjoinRoot.powerBasis hh₃_ne).finite
  have : FiniteDimensional (ZMod 19) (AdjoinRoot h₆) := (AdjoinRoot.powerBasis hh₆_ne).finite
  have hdim₃ : Module.finrank (ZMod 19) (AdjoinRoot h₃) = 3 := by
    rw [(AdjoinRoot.powerBasis hh₃_ne).finrank, AdjoinRoot.powerBasis_dim, hd₃]
  have hdim₆ : Module.finrank (ZMod 19) (AdjoinRoot h₆) = 6 := by
    rw [(AdjoinRoot.powerBasis hh₆_ne).finrank, AdjoinRoot.powerBasis_dim, hd₆]
  let B := ZMod 19 × AdjoinRoot h₃ × AdjoinRoot h₆
  have hB_dim : Module.finrank (ZMod 19) B = Module.finrank ℚ F45 := by
    change Module.finrank (ZMod 19) (ZMod 19 × (AdjoinRoot h₃ × AdjoinRoot h₆)) =
      Module.finrank ℚ F45
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, hdim₃, hdim₆, hdegF]
  have hs_root_Z : Polynomial.aeval s45 (polyGs45 ℤ) = 0 := by
    rw [← Polynomial.aeval_map_algebraMap ℚ s45 (polyGs45 ℤ)]
    have hmap : (polyGs45 ℤ).map (algebraMap ℤ ℚ) = polyGs45 ℚ := hgsZ_mapQ
    rw [hmap, Polynomial.aeval_def]
    exact AdjoinRoot.eval₂_root (polyGs45 ℚ)
  have hdvd_of_aeval_zero : ∀ D : Polynomial ℤ,
      Polynomial.aeval s45 D = (0 : F45) → polyGs45 ℤ ∣ D := by
    intro D hD
    set R := D %ₘ polyGs45 ℤ
    set Q := D /ₘ polyGs45 ℤ
    have hdiv : R + polyGs45 ℤ * Q = D := Polynomial.modByMonic_add_div D (polyGs45 ℤ)
    have hRdeg : R.natDegree < 10 := by
      rw [← hgsZ_deg]
      exact Polynomial.natDegree_modByMonic_lt D hgsZ_monic hgsZ_ne_one
    have hR_aeval : Polynomial.aeval s45 R = (0 : F45) := by
      have h0 : Polynomial.aeval s45 (R + polyGs45 ℤ * Q) = (0 : F45) := by rw [hdiv, hD]
      simp only [map_add, map_mul, hs_root_Z, zero_mul, add_zero] at h0
      exact h0
    have hRQ_dvd : polyGs45 ℚ ∣ R.map (Int.castRingHom ℚ) := by
      have hRQ_aeval : Polynomial.aeval s45 (R.map (Int.castRingHom ℚ)) = (0 : F45) := by
        have := Polynomial.aeval_map_algebraMap ℚ s45 R
        change Polynomial.aeval s45 (R.map (Int.castRingHom ℚ)) = Polynomial.aeval s45 R at this
        rw [this, hR_aeval]
      have hmk : AdjoinRoot.mk (polyGs45 ℚ) (R.map (Int.castRingHom ℚ)) = 0 := by
        rwa [← AdjoinRoot.aeval_eq (f := polyGs45 ℚ)]
      exact AdjoinRoot.mk_eq_zero.mp hmk
    have hR_zero : R = 0 := by
      by_contra hRne
      have hRQ_ne : R.map (Int.castRingHom ℚ) ≠ 0 := by
        intro h0
        apply hRne
        apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
        rw [h0, Polynomial.map_zero]
      have hle1 : (polyGs45 ℚ).natDegree ≤ (R.map (Int.castRingHom ℚ)).natDegree :=
        Polynomial.natDegree_le_of_dvd hRQ_dvd hRQ_ne
      have hle2 : (R.map (Int.castRingHom ℚ)).natDegree ≤ R.natDegree :=
        Polynomial.natDegree_map_le
      omega
    rw [hR_zero, zero_add] at hdiv
    exact ⟨Q, hdiv.symm⟩
  let r₁ : ZMod 19 := -h₁.coeff 0
  have hh₁_eq : h₁ = Polynomial.X - Polynomial.C r₁ := by
    have h1 := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hd₁)
    have hcoeff1 : h₁.coeff 1 = 1 := by
      rw [← hd₁]
      exact hm₁.leadingCoeff
    rw [hcoeff1, map_one, one_mul] at h1
    rw [h1, show r₁ = -h₁.coeff 0 from rfl, map_neg, sub_neg_eq_add]
  let αB : B := (r₁, AdjoinRoot.root h₃, AdjoinRoot.root h₆)
  have haeval_αB_iff : ∀ g : Polynomial (ZMod 19),
      Polynomial.aeval αB g = (0 : B) ↔ polyGs45 (ZMod 19) ∣ g := by
    intro g
    have hc1 : (Polynomial.aeval αB g).1 = g.eval r₁ := by
      have h := (Polynomial.aeval_algHom_apply
        (AlgHom.fst (ZMod 19) (ZMod 19) (AdjoinRoot h₃ × AdjoinRoot h₆)) αB g).symm
      change (Polynomial.aeval αB g).1 = Polynomial.aeval r₁ g at h
      rw [h, Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]
    have hc2 : (Polynomial.aeval αB g).2.1 = Polynomial.aeval (AdjoinRoot.root h₃) g :=
      (Polynomial.aeval_algHom_apply
        ((AlgHom.fst (ZMod 19) (AdjoinRoot h₃) (AdjoinRoot h₆)).comp
          (AlgHom.snd (ZMod 19) (ZMod 19) (AdjoinRoot h₃ × AdjoinRoot h₆))) αB g).symm
    have hc3 : (Polynomial.aeval αB g).2.2 = Polynomial.aeval (AdjoinRoot.root h₆) g :=
      (Polynomial.aeval_algHom_apply
        ((AlgHom.snd (ZMod 19) (AdjoinRoot h₃) (AdjoinRoot h₆)).comp
          (AlgHom.snd (ZMod 19) (ZMod 19) (AdjoinRoot h₃ × AdjoinRoot h₆))) αB g).symm
    have hprod_zero : Polynomial.aeval αB g = (0 : B) ↔
        g.eval r₁ = 0 ∧ Polynomial.aeval (AdjoinRoot.root h₃) g = 0 ∧
        Polynomial.aeval (AdjoinRoot.root h₆) g = 0 := by
      rw [Prod.ext_iff, Prod.ext_iff, hc1, hc2, hc3]
      rfl
    rw [hprod_zero, hfac]
    have hd1_iff : g.eval r₁ = 0 ↔ h₁ ∣ g := by
      rw [hh₁_eq, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    have hd3_iff : Polynomial.aeval (AdjoinRoot.root h₃) g = 0 ↔ h₃ ∣ g := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    have hd6_iff : Polynomial.aeval (AdjoinRoot.root h₆) g = 0 ↔ h₆ ∣ g := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    rw [hd1_iff, hd3_iff, hd6_iff]
    constructor
    · rintro ⟨d1, d3, d6⟩
      exact (hc₁₆.mul_left hc₃₆).mul_dvd (hc₁₃.mul_dvd d1 d3) d6
    · intro hdvd
      exact ⟨dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right h₁ h₃) h₆) hdvd,
             dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left h₃ h₁) h₆) hdvd,
             dvd_trans (dvd_mul_left h₆ (h₁ * h₃)) hdvd⟩
  let Pz : NumberField.RingOfIntegers F45 → Polynomial ℤ := fun z => Classical.choose (h_25 z)
  have hPz : ∀ z : NumberField.RingOfIntegers F45,
      (25 : F45) * (z : F45) = Polynomial.aeval s45 (Pz z) :=
    fun z => Classical.choose_spec (h_25 z)
  let Φfun : NumberField.RingOfIntegers F45 → B := fun z =>
    (16 : ZMod 19) • Polynomial.aeval αB ((Pz z).map (Int.castRingHom (ZMod 19)))
  have hΦ_eq : ∀ (z : NumberField.RingOfIntegers F45) (P : Polynomial ℤ),
      (25 : F45) * (z : F45) = Polynomial.aeval s45 P →
      Φfun z = (16 : ZMod 19) • Polynomial.aeval αB (P.map (Int.castRingHom (ZMod 19))) := by
    intro z P hP
    have hdiff0 : Polynomial.aeval s45 (Pz z - P) = (0 : F45) := by
      rw [map_sub, ← hPz z, ← hP, sub_self]
    have hdvdZ : polyGs45 ℤ ∣ Pz z - P := hdvd_of_aeval_zero _ hdiff0
    have hdvd19 : polyGs45 (ZMod 19) ∣ (Pz z - P).map (Int.castRingHom (ZMod 19)) := by
      rcases hdvdZ with ⟨Q, hQ⟩
      refine ⟨Q.map (Int.castRingHom (ZMod 19)), ?_⟩
      rw [← hgsZ_map19, ← Polynomial.map_mul, ← hQ]
    have haev_diff : Polynomial.aeval αB ((Pz z - P).map (Int.castRingHom (ZMod 19))) = (0 : B) :=
      (haeval_αB_iff _).mpr hdvd19
    rw [Polynomial.map_sub, map_sub, sub_eq_zero] at haev_diff
    simp only [Φfun, haev_diff]
  let Φ : NumberField.RingOfIntegers F45 →+* B :=
    { toFun := Φfun
      map_one' := by
        have h1 : (25 : F45) * ((1 : NumberField.RingOfIntegers F45) : F45) =
            Polynomial.aeval s45 (25 : Polynomial ℤ) := by
          rw [map_ofNat]; exact mul_one (25 : F45)
        rw [hΦ_eq 1 (25 : Polynomial ℤ) h1, Polynomial.map_ofNat, map_ofNat, Algebra.smul_def,
          ← map_ofNat (algebraMap (ZMod 19) B) 25, ← map_mul, h16_25, map_one]
      map_mul' := fun z₁ z₂ => by
        have hdiff0 : Polynomial.aeval s45
            ((25 : Polynomial ℤ) * Pz (z₁ * z₂) - Pz z₁ * Pz z₂) = (0 : F45) := by
          simp only [map_sub, map_mul, map_ofNat, ← hPz (z₁ * z₂), ← hPz z₁, ← hPz z₂,
            map_mul]
          ring
        have hdvdZ := hdvd_of_aeval_zero _ hdiff0
        have hdvd19 : polyGs45 (ZMod 19) ∣
            ((25 : Polynomial ℤ) * Pz (z₁ * z₂) - Pz z₁ * Pz z₂).map
              (Int.castRingHom (ZMod 19)) := by
          rcases hdvdZ with ⟨Q, hQ⟩
          refine ⟨Q.map (Int.castRingHom (ZMod 19)), ?_⟩
          rw [← hgsZ_map19, ← Polynomial.map_mul, ← hQ]
        have haev := (haeval_αB_iff _).mpr hdvd19
        simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat,
          map_sub, map_mul, map_ofNat, sub_eq_zero] at haev
        have hsc : (25 : ZMod 19) • Polynomial.aeval αB
          ((Pz (z₁ * z₂)).map (Int.castRingHom (ZMod 19))) =
            Polynomial.aeval αB ((Pz z₁).map (Int.castRingHom (ZMod 19))) *
            Polynomial.aeval αB ((Pz z₂).map (Int.castRingHom (ZMod 19))) := by
          rw [Algebra.smul_def, map_ofNat]
          exact haev
        dsimp only [Φfun]
        rw [smul_mul_smul_comm, ← hsc, smul_smul, mul_assoc, h16_25, mul_one]
      map_zero' := by
        have h0 : (25 : F45) * ((0 : NumberField.RingOfIntegers F45) : F45) =
            Polynomial.aeval s45 (0 : Polynomial ℤ) := by simp
        rw [hΦ_eq 0 0 h0]
        simp
      map_add' := fun z₁ z₂ => by
        have ha : (25 : F45) * ((z₁ + z₂ : NumberField.RingOfIntegers F45) : F45) =
            Polynomial.aeval s45 (Pz z₁ + Pz z₂) := by
          simp only [map_add, mul_add, hPz]
        rw [hΦ_eq (z₁ + z₂) (Pz z₁ + Pz z₂) ha]
        simp only [Φfun, Polynomial.map_add, map_add, smul_add] }
  have hker : ∀ z : NumberField.RingOfIntegers F45,
      Φ z = 0 ↔ ∃ y : NumberField.RingOfIntegers F45, z = 19 * y := by
    intro z
    constructor
    · intro hΦz
      have h0 : (16 : ZMod 19) • Polynomial.aeval αB ((Pz z).map (Int.castRingHom (ZMod 19))) = 0 :=
        hΦz
      have haev0 : Polynomial.aeval αB ((Pz z).map (Int.castRingHom (ZMod 19))) = 0 := by
        have h1 := congrArg ((25 : ZMod 19) • ·) h0
        rw [smul_smul, mul_comm (25 : ZMod 19) 16, h16_25, one_smul, smul_zero] at h1
        exact h1
      have hdvd19 : polyGs45 (ZMod 19) ∣ (Pz z).map (Int.castRingHom (ZMod 19)) :=
        (haeval_αB_iff _).mp haev0
      set R := Pz z %ₘ polyGs45 ℤ
      set Q := Pz z /ₘ polyGs45 ℤ
      have hdiv : R + polyGs45 ℤ * Q = Pz z := Polynomial.modByMonic_add_div (Pz z) (polyGs45 ℤ)
      have hRdeg : R.natDegree < 10 := by
        rw [← hgsZ_deg]
        exact Polynomial.natDegree_modByMonic_lt (Pz z) hgsZ_monic hgsZ_ne_one
      have hdvdR19 : polyGs45 (ZMod 19) ∣ R.map (Int.castRingHom (ZMod 19)) := by
        have hmap_div : R.map (Int.castRingHom (ZMod 19)) +
            polyGs45 (ZMod 19) * Q.map (Int.castRingHom (ZMod 19)) =
            (Pz z).map (Int.castRingHom (ZMod 19)) := by
          rw [← hgsZ_map19, ← Polynomial.map_mul, ← Polynomial.map_add, hdiv]
        have hsub : R.map (Int.castRingHom (ZMod 19)) =
            (Pz z).map (Int.castRingHom (ZMod 19)) -
            polyGs45 (ZMod 19) * Q.map (Int.castRingHom (ZMod 19)) :=
          eq_sub_of_add_eq hmap_div
        rw [hsub]
        exact dvd_sub hdvd19 (dvd_mul_right _ _)
      have hR19_zero : R.map (Int.castRingHom (ZMod 19)) = 0 := by
        by_contra hne
        have hle1 : (polyGs45 (ZMod 19)).natDegree ≤
            (R.map (Int.castRingHom (ZMod 19))).natDegree :=
          Polynomial.natDegree_le_of_dvd hdvdR19 hne
        have hle2 : (R.map (Int.castRingHom (ZMod 19))).natDegree ≤ R.natDegree :=
          Polynomial.natDegree_map_le
        omega
      have hcoeff_dvd : ∀ k : ℕ, (19 : ℤ) ∣ R.coeff k := by
        intro k
        have hk := congrArg (fun p : Polynomial (ZMod 19) => p.coeff k) hR19_zero
        simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at hk
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (R.coeff k) 19).mp hk
      let R' : Polynomial ℤ := ∑ k ∈ R.support, Polynomial.C (R.coeff k / 19) * Polynomial.X ^ k
      have hR_eq : Polynomial.C (19 : ℤ) * R' = R := by
        dsimp only [R']
        rw [Finset.mul_sum]
        conv_rhs => rw [Polynomial.as_sum_support_C_mul_X_pow R]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_assoc, ← map_mul, Int.mul_ediv_cancel' (hcoeff_dvd k)]
      let sO : NumberField.RingOfIntegers F45 := ⟨s45, hs_int⟩
      let w : NumberField.RingOfIntegers F45 := Polynomial.aeval sO R'
      have hw_coe : (w : F45) = Polynomial.aeval s45 R' :=
        (Polynomial.aeval_algHom_apply (integralClosure ℤ F45).val sO R').symm
      have h25w_F : (25 : F45) * (z : F45) = (19 : F45) * (w : F45) := by
        rw [hPz z, ← hdiv, ← hR_eq, map_add, map_mul, map_mul, hs_root_Z, zero_mul, add_zero,
          Polynomial.aeval_C, eq_intCast, Int.cast_ofNat, hw_coe]
      have h25w : (25 : NumberField.RingOfIntegers F45) * z = 19 * w := by
        apply Subtype.ext
        exact h25w_F
      refine ⟨4 * z - 3 * w, ?_⟩
      linear_combination -3 * h25w
    · rintro ⟨y, rfl⟩
      rw [map_mul, map_ofNat]
      have h19 : (19 : B) = (0 : B) := by
        rw [← map_ofNat (algebraMap (ZMod 19) B) 19, h19_zero, map_zero]
      rw [h19, zero_mul]
  have h_base_change : ∀ (K : Type) [Field K] [NumberField K]
      (ιK : Type) [Fintype ιK] [DecidableEq ιK]
      (b : Module.Basis ιK ℤ (NumberField.RingOfIntegers K))
      (y : NumberField.RingOfIntegers K),
      ((Algebra.leftMulMatrix b y).charpoly).map (Int.castRingHom ℚ) =
        (LinearMap.mulLeft ℚ (y : K)).charpoly := by
    intro K _ _ ιK _ _ b y
    let b0 := NumberField.RingOfIntegers.basis K
    let bQ := NumberField.integralBasis K
    have hcp_b : (Algebra.leftMulMatrix b y).charpoly = (Algebra.leftMulMatrix b0 y).charpoly := by
      rw [← Algebra.toMatrix_lmul_eq b y, LinearMap.charpoly_toMatrix,
        ← Algebra.toMatrix_lmul_eq b0 y, LinearMap.charpoly_toMatrix]
    rw [hcp_b, ← Matrix.charpoly_map]
    have hmat_eq : (Algebra.leftMulMatrix b0 y).map (Int.castRingHom ℚ) =
        Algebra.leftMulMatrix bQ (y : K) := by
      ext i j
      rw [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul]
      have hsum : y * b0 j = ∑ k, (b0.repr (y * b0 j) k) • b0 k :=
        (b0.sum_repr (y * b0 j)).symm
      have hsumQ : (y : K) * bQ j = ∑ k, ((b0.repr (y * b0 j) k : ℤ) : ℚ) • bQ k := by
        have h := congrArg (algebraMap (NumberField.RingOfIntegers K) K) hsum
        rw [map_mul, map_sum, ← NumberField.integralBasis_apply K j] at h
        refine h.trans (Finset.sum_congr rfl fun k _ => ?_)
        rw [zsmul_eq_mul, map_mul, map_intCast, ← NumberField.integralBasis_apply K k,
          Algebra.smul_def, map_intCast]
      rw [hsumQ, map_sum]
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
    rw [hmat_eq, ← Algebra.toMatrix_lmul_eq bQ (y : K), LinearMap.charpoly_toMatrix]
  have h_tower_charpoly : ∀ (F : Type) [Field F] [NumberField F]
      (E : IntermediateField ℚ F)
      (ι : Type) [Fintype ι] [DecidableEq ι]
      (bF : Module.Basis ι ℤ (NumberField.RingOfIntegers F))
      (x : NumberField.RingOfIntegers F),
      (x : F) ∈ E →
      ∃ q : Polynomial ℤ,
        (Algebra.leftMulMatrix bF x).charpoly = q ^ (Module.finrank E F) := by
    intro F _ _ E ι _ _ bF x hx
    let xE_val : E := ⟨(x : F), hx⟩
    have hxE_int : IsIntegral ℤ xE_val :=
      (isIntegral_algebraMap_iff (algebraMap E F).injective).mp x.2
    let xE : NumberField.RingOfIntegers E := ⟨xE_val, hxE_int⟩
    let bEZ := NumberField.RingOfIntegers.basis E
    refine ⟨(Algebra.leftMulMatrix bEZ xE).charpoly, ?_⟩
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_pow, h_base_change F ι bF x, h_base_change E _ bEZ xE]
    let m := Module.finrank E F
    let bEQ := NumberField.integralBasis E
    let c : Module.Basis (Fin m) E F := Module.finBasis E F
    let bTower := bEQ.smulTower c
    let ME := Algebra.leftMulMatrix bEQ xE_val
    have hmat_tower : Algebra.leftMulMatrix bTower (x : F) =
        Matrix.blockDiagonal (fun _ : Fin m => ME) := by
      ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
      rw [Algebra.leftMulMatrix_eq_repr_mul, Matrix.blockDiagonal_apply]
      dsimp only
      have hmul : (x : F) * bTower (i₂, k₂) = (xE_val * bEQ i₂) • c k₂ := by
        rw [Module.Basis.smulTower_apply]
        dsimp only
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
        rfl
      have hc_repr : c.repr ((xE_val * bEQ i₂) • c k₂) k₁ =
          if k₂ = k₁ then xE_val * bEQ i₂ else 0 := by
        rw [LinearEquiv.map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
          Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [hmul, Module.Basis.smulTower_repr_mk, hc_repr]
      split_ifs with h1 h2 h2
      · dsimp only [ME]
        rw [Algebra.leftMulMatrix_eq_repr_mul]
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · simp
    have hcm_eq : (Matrix.blockDiagonal (fun _ : Fin m => ME)).charmatrix =
        Matrix.blockDiagonal (fun _ : Fin m => ME.charmatrix) := by
      ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
      rw [Matrix.charmatrix_apply, Matrix.blockDiagonal_apply, Matrix.blockDiagonal_apply]
      dsimp only
      split_ifs with hk
      · subst hk
        rw [Matrix.charmatrix_apply]
        simp only [Matrix.diagonal_apply, Prod.mk.injEq, and_true]
      · have hne : (i₁, k₁) ≠ (i₂, k₂) := fun h => hk (congrArg Prod.snd h)
        simp [hne]
    rw [← LinearMap.charpoly_toMatrix _ bTower, Algebra.toMatrix_lmul_eq, hmat_tower,
      ← LinearMap.charpoly_toMatrix _ bEQ, Algebra.toMatrix_lmul_eq]
    change (Matrix.blockDiagonal (fun _ : Fin m => ME)).charmatrix.det =
      ME.charpoly ^ m
    rw [hcm_eq, Matrix.det_blockDiagonal]
    change (∏ _k : Fin m, ME.charpoly) = ME.charpoly ^ m
    simp
  have h_mod_p_red : ∀ (p : ℕ) [Fact p.Prime]
      (F : Type) [Field F] [NumberField F]
      (E : IntermediateField ℚ F)
      (B' : Type) [CommRing B'] [Algebra (ZMod p) B'] [Module.Finite (ZMod p) B']
      (_hB'_dim : Module.finrank (ZMod p) B' = Module.finrank ℚ F)
      (ι : Type) [Fintype ι] [DecidableEq ι]
      (bF : Module.Basis ι ℤ (NumberField.RingOfIntegers F))
      (Φ' : NumberField.RingOfIntegers F →+* B')
      (_hker' : ∀ z : NumberField.RingOfIntegers F,
        Φ' z = 0 ↔ ∃ y : NumberField.RingOfIntegers F, z = (p : NumberField.RingOfIntegers F) * y),
      ∃ S : Subalgebra (ZMod p) B',
        Module.finrank (ZMod p) S = Module.finrank ℚ E ∧
        (∀ b ∈ S, ∃ x : NumberField.RingOfIntegers F, (x : F) ∈ E ∧ Φ' x = b) ∧
        (∀ z : NumberField.RingOfIntegers F,
          (LinearMap.mulLeft (ZMod p) (Φ' z)).charpoly =
            ((Algebra.leftMulMatrix bF z).charpoly).map (Int.castRingHom (ZMod p))) := by
    intro p hp F _ _ E B' _ _ _ hB'_dim ι _ _ bF Φ' hker'
    have hΦ'_zsmul : ∀ (c : ℤ) (z : NumberField.RingOfIntegers F),
        Φ' (c • z) = (c : ZMod p) • Φ' z := by
      intro c z
      rw [zsmul_eq_mul, map_mul, map_intCast, Algebra.smul_def, map_intCast]
    let LF : (ι → ZMod p) →ₗ[ZMod p] B' :=
      { toFun := fun v => ∑ i : ι, v i • Φ' (bF i)
        map_add' := fun v w => by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun a v => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
    have hLF_inj : Function.Injective LF := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      let z : NumberField.RingOfIntegers F := ∑ i : ι, ((v i).val : ℤ) • bF i
      have hΦz : Φ' z = 0 := by
        dsimp only [z]
        rw [map_sum]
        have hterm : ∀ i : ι, Φ' (((v i).val : ℤ) • bF i) = v i • Φ' (bF i) := by
          intro i
          rw [hΦ'_zsmul, Int.cast_natCast, ZMod.natCast_zmod_val]
        simp_rw [hterm]
        exact hv
      rcases (hker' z).mp hΦz with ⟨y, hy⟩
      funext i
      have hrepr := congrArg (fun u => bF.repr u i) hy
      dsimp only [z] at hrepr
      rw [map_sum] at hrepr
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrepr
      have hpy : (p : NumberField.RingOfIntegers F) * y = (p : ℤ) • y := by
        rw [zsmul_eq_mul]; norm_cast
      rw [hpy, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hrepr
      have hdvd : (p : ℤ) ∣ ((v i).val : ℤ) := ⟨bF.repr y i, hrepr⟩
      have h0 : (((v i).val : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd ((v i).val : ℤ) p).mpr hdvd
      rw [Int.cast_natCast, ZMod.natCast_zmod_val] at h0
      exact h0
    have hLF_finrank : Module.finrank (ZMod p) (ι → ZMod p) = Module.finrank (ZMod p) B' := by
      rw [Module.finrank_fintype_fun_eq_card, ← Module.finrank_eq_card_basis bF,
        NumberField.RingOfIntegers.rank, hB'_dim]
    have hLF_bij : Function.Bijective LF :=
      ⟨hLF_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hLF_finrank).mp hLF_inj⟩
    let eF : (ι → ZMod p) ≃ₗ[ZMod p] B' := LinearEquiv.ofBijective LF hLF_bij
    let bB : Module.Basis ι (ZMod p) B' := (Pi.basisFun (ZMod p) ι).map eF
    have hbB_apply : ∀ i : ι, bB i = Φ' (bF i) := by
      intro i
      rw [Module.Basis.map_apply, Pi.basisFun_apply]
      change ∑ j : ι, (Pi.single i (1 : ZMod p) : ι → ZMod p) j • Φ' (bF j) = Φ' (bF i)
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hcharpoly_modp : ∀ z : NumberField.RingOfIntegers F,
        (LinearMap.mulLeft (ZMod p) (Φ' z)).charpoly =
          ((Algebra.leftMulMatrix bF z).charpoly).map (Int.castRingHom (ZMod p)) := by
      intro z
      rw [← LinearMap.charpoly_toMatrix _ bB, Algebra.toMatrix_lmul_eq, ← Matrix.charpoly_map]
      congr 1
      ext i j
      rw [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul]
      have hsum : z * bF j = ∑ k : ι, (bF.repr (z * bF j) k) • bF k :=
        (bF.sum_repr (z * bF j)).symm
      have hsumB : Φ' z * bB j = ∑ k : ι, ((bF.repr (z * bF j) k : ℤ) : ZMod p) • bB k := by
        conv_lhs => rw [hbB_apply j, ← map_mul, hsum, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hΦ'_zsmul, hbB_apply k]
      rw [hsumB, map_sum]
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
    let ιO : NumberField.RingOfIntegers E →+* NumberField.RingOfIntegers F :=
      NumberField.RingOfIntegers.mapRingHom E.val
    let Ψ : NumberField.RingOfIntegers E →+* B' := Φ'.comp ιO
    have hΨ_zsmul : ∀ (c : ℤ) (xE : NumberField.RingOfIntegers E),
        Ψ (c • xE) = (c : ZMod p) • Ψ xE := by
      intro c xE
      rw [zsmul_eq_mul, map_mul, map_intCast, Algebra.smul_def, map_intCast]
    let S : Subalgebra (ZMod p) B' :=
      { carrier := Set.range Ψ
        mul_mem' := by rintro _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩; exact ⟨x₁ * x₂, map_mul Ψ x₁ x₂⟩
        add_mem' := by rintro _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩; exact ⟨x₁ + x₂, map_add Ψ x₁ x₂⟩
        algebraMap_mem' := fun a => by
          refine ⟨(a.val : NumberField.RingOfIntegers E), ?_⟩
          rw [map_natCast, ← map_natCast (algebraMap (ZMod p) B') a.val, ZMod.natCast_zmod_val] }
    let bE := NumberField.RingOfIntegers.basis E
    let ιE := Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers E)
    let LE : (ιE → ZMod p) →ₗ[ZMod p] S :=
      { toFun := fun v =>
          ⟨∑ i : ιE, v i • Ψ (bE i),
           ⟨∑ i : ιE, ((v i).val : ℤ) • bE i, by
             rw [map_sum]
             refine Finset.sum_congr rfl fun i _ => ?_
             rw [hΨ_zsmul, Int.cast_natCast, ZMod.natCast_zmod_val]⟩⟩
        map_add' := fun v w => by
          apply Subtype.ext
          simp only [Subalgebra.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun a v => by
          apply Subtype.ext
          simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            Finset.smul_sum, smul_smul] }
    have hLE_inj : Function.Injective LE := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      let xE : NumberField.RingOfIntegers E := ∑ i : ιE, ((v i).val : ℤ) • bE i
      have hΦx : Φ' (ιO xE) = 0 := by
        have hval := congrArg Subtype.val hv
        change ∑ i : ιE, v i • Ψ (bE i) = 0 at hval
        change Ψ xE = 0
        dsimp only [xE]
        rw [map_sum]
        have hterm : ∀ i : ιE, Ψ (((v i).val : ℤ) • bE i) = v i • Ψ (bE i) := by
          intro i
          rw [hΨ_zsmul, Int.cast_natCast, ZMod.natCast_zmod_val]
        simp_rw [hterm]
        exact hval
      rcases (hker' (ιO xE)).mp hΦx with ⟨y, hy⟩
      have hp_ne_E : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      have hp_ne_F : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      have hy_F : algebraMap E F (xE : E) = (p : F) * (y : F) := by
        have := congrArg (fun u : NumberField.RingOfIntegers F => (u : F)) hy
        simpa [ιO] using this
      have hdiv_map : algebraMap E F ((xE : E) / (p : E)) = (y : F) := by
        rw [map_div₀, map_natCast, hy_F, mul_div_cancel_left₀ _ hp_ne_F]
      have hyE_int : IsIntegral ℤ ((xE : E) / (p : E)) := by
        rw [← isIntegral_algebraMap_iff (algebraMap E F).injective, hdiv_map]
        exact y.2
      let yE : NumberField.RingOfIntegers E := ⟨(xE : E) / (p : E), hyE_int⟩
      have hxE_eq : xE = (p : ℤ) • yE := by
        apply Subtype.ext
        rw [zsmul_eq_mul]
        push_cast
        exact (mul_div_cancel₀ (xE : E) hp_ne_E).symm
      funext i
      have hrepr := congrArg (fun u => bE.repr u i) hxE_eq
      dsimp only [xE] at hrepr
      rw [map_sum, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hrepr
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrepr
      have hdvd : (p : ℤ) ∣ ((v i).val : ℤ) := ⟨bE.repr yE i, hrepr⟩
      have h0 : (((v i).val : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd ((v i).val : ℤ) p).mpr hdvd
      rw [Int.cast_natCast, ZMod.natCast_zmod_val] at h0
      exact h0
    have hLE_surj : Function.Surjective LE := by
      rintro ⟨_, ⟨xE, rfl⟩⟩
      refine ⟨fun i => ((bE.repr xE i : ℤ) : ZMod p), ?_⟩
      apply Subtype.ext
      change ∑ i : ιE, ((bE.repr xE i : ℤ) : ZMod p) • Ψ (bE i) = Ψ xE
      conv_rhs => rw [← bE.sum_repr xE, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hΨ_zsmul]
    refine ⟨S, ?_, ?_, hcharpoly_modp⟩
    · let eE : (ιE → ZMod p) ≃ₗ[ZMod p] S := LinearEquiv.ofBijective LE ⟨hLE_inj, hLE_surj⟩
      rw [← LinearEquiv.finrank_eq eE, Module.finrank_fintype_fun_eq_card,
        ← Module.finrank_eq_card_basis bE, NumberField.RingOfIntegers.rank]
    · rintro _ ⟨xE, rfl⟩
      exact ⟨ιO xE, (xE : E).2, rfl⟩
  have h_no_subalg : ∀ (k K₃ K₆ : Type) [Field k] [Field K₃] [Field K₆]
      [Algebra k K₃] [Algebra k K₆]
      [FiniteDimensional k K₃] [FiniteDimensional k K₆]
      (_hdim₃ : Module.finrank k K₃ = 3) (_hdim₆ : Module.finrank k K₆ = 6)
      (S : Subalgebra k (k × K₃ × K₆))
      (_hS : (Module.finrank k S = 2 ∧
                ∀ b ∈ S, ∃ q : Polynomial k,
                  (LinearMap.mulLeft k (A := k × K₃ × K₆) b).charpoly = q ^ 5) ∨
             (Module.finrank k S = 5 ∧
                ∀ b ∈ S, ∃ q : Polynomial k,
                  (LinearMap.mulLeft k (A := k × K₃ × K₆) b).charpoly = q ^ 2)),
      False := by
    intro k K₃ K₆ _ _ _ _ _ _ _ hk3 hk6 S hS
    have hrootMult_pow : ∀ (q : Polynomial k) (c : k) (m : ℕ),
        q ≠ 0 → Polynomial.rootMultiplicity c (q ^ m) = m * Polynomial.rootMultiplicity c q := by
      intro q c m hq
      induction m with
      | zero =>
        rw [pow_zero, show (1 : Polynomial k) = Polynomial.C 1 from rfl,
          Polynomial.rootMultiplicity_C, zero_mul]
      | succ m ih =>
        rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero m hq) hq), ih]
        ring
    have hrootMult_field : ∀ (K : Type) [Field K] [Algebra k K]
        [FiniteDimensional k K] (y : K) (c : k),
        Polynomial.rootMultiplicity c (LinearMap.mulLeft k y).charpoly =
          if y = algebraMap k K c then Module.finrank k K else 0 := by
      intro K _ _ _ y c
      let bK := Module.finBasis k K
      let M := Algebra.leftMulMatrix bK y
      have hcp : (LinearMap.mulLeft k y).charpoly = M.charpoly := by
        rw [← LinearMap.charpoly_toMatrix _ bK, Algebra.toMatrix_lmul_eq]
      rw [hcp]
      split_ifs with hy
      · subst hy
        have hM : M = Matrix.diagonal (fun _ : Fin (Module.finrank k K) => c) := by
          dsimp only [M]
          rw [AlgHom.commutes (Algebra.leftMulMatrix bK) c]
          exact Matrix.scalar_apply c
        rw [hM, Matrix.charpoly_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Polynomial.rootMultiplicity_X_sub_C_pow]
      · have hu_ne : algebraMap k K c - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
        let N := Algebra.leftMulMatrix bK (algebraMap k K c - y)⁻¹
        have hmul1 : (Matrix.scalar (Fin (Module.finrank k K)) c - M) * N = 1 := by
          have hsub : Matrix.scalar (Fin (Module.finrank k K)) c - M =
              Algebra.leftMulMatrix bK (algebraMap k K c - y) := by
            dsimp only [M]
            rw [map_sub, AlgHom.commutes (Algebra.leftMulMatrix bK) c]
            rfl
          rw [hsub]
          dsimp only [N]
          rw [← map_mul, mul_inv_cancel₀ hu_ne, map_one]
        have hdet_ne : (Matrix.scalar (Fin (Module.finrank k K)) c - M).det ≠ 0 := by
          intro h0
          have h1 := congrArg Matrix.det hmul1
          rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
          exact zero_ne_one h1
        have heval_ne : Polynomial.eval c M.charpoly ≠ 0 := by
          rw [Matrix.eval_charpoly]
          exact hdet_ne
        rw [Polynomial.rootMultiplicity_eq_zero_iff]
        intro hroot
        exact absurd hroot heval_ne
    have hcharpoly_prod : ∀ b : k × K₃ × K₆,
        (LinearMap.mulLeft k b).charpoly =
          (Polynomial.X - Polynomial.C b.1) *
          (LinearMap.mulLeft k b.2.1).charpoly *
          (LinearMap.mulLeft k b.2.2).charpoly := by
      intro ⟨b₁, b₃, b₆⟩
      have hlm : LinearMap.mulLeft k (A := k × K₃ × K₆) (b₁, b₃, b₆) =
          (LinearMap.mulLeft k b₁).prodMap
            ((LinearMap.mulLeft k b₃).prodMap (LinearMap.mulLeft k b₆)) := by
        apply LinearMap.ext
        rintro ⟨x₁, x₃, x₆⟩
        rfl
      rw [hlm, LinearMap.charpoly_prodMap, LinearMap.charpoly_prodMap, ← mul_assoc]
      have hcp1 : (LinearMap.mulLeft k b₁).charpoly = Polynomial.X - Polynomial.C b₁ := by
        let b1 := Module.Basis.singleton Unit k
        rw [← LinearMap.charpoly_toMatrix _ b1, Algebra.toMatrix_lmul_eq]
        have hM1 : Algebra.leftMulMatrix b1 b₁ = Matrix.diagonal (fun _ : Unit => b₁) := by
          ext ⟨⟩ ⟨⟩
          rw [Algebra.leftMulMatrix_eq_repr_mul]
          simp [b1, Module.Basis.singleton_apply]
        rw [hM1, Matrix.charpoly_diagonal]
        simp
      rw [hcp1]
    have hmult_prod : ∀ b : k × K₃ × K₆,
        Polynomial.rootMultiplicity b.1 (LinearMap.mulLeft k b).charpoly =
          1 + (if b.2.1 = algebraMap k K₃ b.1 then 3 else 0) +
              (if b.2.2 = algebraMap k K₆ b.1 then 6 else 0) := by
      intro b
      rw [hcharpoly_prod b]
      have h1_ne : Polynomial.X - Polynomial.C b.1 ≠ 0 := (Polynomial.monic_X_sub_C b.1).ne_zero
      have h3_ne : (LinearMap.mulLeft k b.2.1).charpoly ≠ 0 :=
        (LinearMap.charpoly_monic _).ne_zero
      have h6_ne : (LinearMap.mulLeft k b.2.2).charpoly ≠ 0 :=
        (LinearMap.charpoly_monic _).ne_zero
      rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero h1_ne h3_ne) h6_ne),
        Polynomial.rootMultiplicity_mul (mul_ne_zero h1_ne h3_ne),
        Polynomial.rootMultiplicity_X_sub_C_self,
        hrootMult_field K₃ b.2.1 b.1,
        hrootMult_field K₆ b.2.2 b.1, hk3, hk6]
    rcases hS with ⟨hS_dim, hS_pow⟩ | ⟨hS_dim, hS_pow⟩
    · have hS_eq : ∀ b : S,
          b.1.2.1 = algebraMap k K₃ b.1.1 ∧ b.1.2.2 = algebraMap k K₆ b.1.1 := by
        intro b
        rcases hS_pow b.1 b.2 with ⟨q, hq⟩
        have hq_ne : q ≠ 0 := by
          intro h0
          have hmon := (LinearMap.charpoly_monic (LinearMap.mulLeft k b.1)).ne_zero
          rw [hq, h0, zero_pow (by norm_num)] at hmon
          exact hmon rfl
        have hmult := congrArg (Polynomial.rootMultiplicity b.1.1) hq
        rw [hmult_prod b.1, hrootMult_pow q b.1.1 5 hq_ne] at hmult
        split_ifs at hmult with h3 h6 h6
        · exact ⟨h3, h6⟩
        · omega
        · omega
        · omega
      let π₁ : S →ₗ[k] k :=
        { toFun := fun b => b.1.1
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hπ₁_inj : Function.Injective π₁ := by
        rw [injective_iff_map_eq_zero]
        intro b hb
        change b.1.1 = 0 at hb
        rcases hS_eq b with ⟨h3, h6⟩
        apply Subtype.ext
        apply Prod.ext
        · exact hb
        · apply Prod.ext
          · rw [h3, hb, map_zero]; rfl
          · rw [h6, hb, map_zero]; rfl
      have hle := LinearMap.finrank_le_finrank_of_injective hπ₁_inj
      rw [hS_dim, Module.finrank_self] at hle
      omega
    · have hS_eq3 : ∀ b : S, b.1.2.1 = algebraMap k K₃ b.1.1 := by
        intro b
        rcases hS_pow b.1 b.2 with ⟨q, hq⟩
        have hq_ne : q ≠ 0 := by
          intro h0
          have hmon := (LinearMap.charpoly_monic (LinearMap.mulLeft k b.1)).ne_zero
          rw [hq, h0, zero_pow (by norm_num)] at hmon
          exact hmon rfl
        have hmult := congrArg (Polynomial.rootMultiplicity b.1.1) hq
        rw [hmult_prod b.1, hrootMult_pow q b.1.1 2 hq_ne] at hmult
        split_ifs at hmult with h3 h6 h6
        · exact h3
        · exact h3
        · omega
        · omega
      let π₆ : S →ₐ[k] K₆ :=
        { toFun := fun b => b.1.2.2
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl
          commutes' := fun _ => rfl }
      let ιker : (LinearMap.ker π₆.toLinearMap) →ₗ[k] k :=
        { toFun := fun b => b.1.1.1
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hker_inj : Function.Injective ιker := by
        rw [injective_iff_map_eq_zero]
        intro ⟨b, hbker⟩ hb1
        change b.1.1 = 0 at hb1
        have hb6 : b.1.2.2 = 0 := hbker
        have hb3 : b.1.2.1 = 0 := by rw [hS_eq3 b, hb1, map_zero]
        apply Subtype.ext; apply Subtype.ext
        apply Prod.ext
        · exact hb1
        · apply Prod.ext
          · exact hb3
          · exact hb6
      have hker_le : Module.finrank k (LinearMap.ker π₆.toLinearMap) ≤ 1 := by
        have hle := LinearMap.finrank_le_finrank_of_injective hker_inj
        rwa [Module.finrank_self] at hle
      let R₆ : Subalgebra k K₆ := π₆.range
      have hrange_eq : LinearMap.range π₆.toLinearMap = R₆.toSubmodule := by
        ext x
        simp [R₆, AlgHom.mem_range]
      let F₆ : IntermediateField k K₆ := Algebra.IsAlgebraic.toIntermediateField R₆
      have hdiv6 : Module.finrank k R₆ * Module.finrank F₆ K₆ = 6 := by
        have h := Module.finrank_mul_finrank k F₆ K₆
        rw [hk6] at h
        exact h
      have hrn := LinearMap.finrank_range_add_finrank_ker π₆.toLinearMap
      rw [hrange_eq, hS_dim] at hrn
      change Module.finrank k R₆ + Module.finrank k (LinearMap.ker π₆.toLinearMap) = 5 at hrn
      have hR6_cases : Module.finrank k R₆ = 4 ∨ Module.finrank k R₆ = 5 := by omega
      rcases hR6_cases with h4 | h5
      · rw [h4] at hdiv6; omega
      · rw [h5] at hdiv6; omega
  intro E
  by_contra hE_ne
  push Not at hE_ne
  rcases hE_ne with ⟨hE_bot, hE_top⟩
  have hmul_deg : Module.finrank ℚ E * Module.finrank E F45 = 10 := by
    rw [Module.finrank_mul_finrank ℚ E F45, hdegF]
  have hd_ne1 : Module.finrank ℚ E ≠ 1 := by
    intro h1
    exact hE_bot ((IntermediateField.finrank_eq_one_iff).mp h1)
  have hd_ne10 : Module.finrank ℚ E ≠ 10 := by
    intro h10
    have hsub_eq : E.toSubalgebra.toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        change Module.finrank ℚ E = Module.finrank ℚ F45
        rw [h10, hdegF])
    apply hE_top
    ext x
    simp only [IntermediateField.mem_top, iff_true]
    change x ∈ E.toSubalgebra.toSubmodule
    rw [hsub_eq]
    trivial
  have hdm_cases : (Module.finrank ℚ E = 2 ∧ Module.finrank E F45 = 5) ∨
      (Module.finrank ℚ E = 5 ∧ Module.finrank E F45 = 2) := by
    have hm_pos : 0 < Module.finrank E F45 := by
      by_contra h0; push Not at h0
      have : Module.finrank E F45 = 0 := by omega
      rw [this, mul_zero] at hmul_deg; omega
    have hd_le : Module.finrank ℚ E ≤ 10 := by nlinarith
    interval_cases hd : Module.finrank ℚ E <;> omega
  let bF := NumberField.RingOfIntegers.basis F45
  rcases h_mod_p_red 19 F45 E B hB_dim _ bF Φ hker with ⟨S, hS_dim, hS_mem, hS_cp⟩
  have hS_pow : ∀ b ∈ S, ∃ q : Polynomial (ZMod 19),
      (LinearMap.mulLeft (ZMod 19) b).charpoly = q ^ (Module.finrank E F45) := by
    intro b hb
    rcases hS_mem b hb with ⟨x, hxE, rfl⟩
    rcases h_tower_charpoly F45 E _ bF x hxE with ⟨qZ, hqZ⟩
    refine ⟨qZ.map (Int.castRingHom (ZMod 19)), ?_⟩
    rw [hS_cp x, hqZ, Polynomial.map_pow]
  rcases hdm_cases with ⟨hd2, hm5⟩ | ⟨hd5, hm2⟩
  · exact h_no_subalg (ZMod 19) (AdjoinRoot h₃) (AdjoinRoot h₆) hdim₃ hdim₆ S
      (Or.inl ⟨hS_dim.trans hd2, fun b hb => by simpa [hm5] using hS_pow b hb⟩)
  · exact h_no_subalg (ZMod 19) (AdjoinRoot h₃) (AdjoinRoot h₆) hdim₃ hdim₆ S
      (Or.inr ⟨hS_dim.trans hd5, fun b hb => by simpa [hm2] using hS_pow b hb⟩)

end SingmastersConjecture

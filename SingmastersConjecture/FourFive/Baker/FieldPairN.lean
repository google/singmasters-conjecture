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
public import SingmastersConjecture.FourFive.Matveev
public import SingmastersConjecture.FourFive.Baker.FieldPairN.Defs
public import SingmastersConjecture.FourFive.Baker.FieldPairN.Gs45Irred
public import SingmastersConjecture.FourFive.Baker.FieldPairN.IntegralBasis
public import SingmastersConjecture.FourFive.Baker.FieldPairN.NoSubfields
public import SingmastersConjecture.FourFive.Baker.FieldPairN.RootsSignature
public import SingmastersConjecture.FourFive.Baker.FieldPairN.QuadExtension
public import SingmastersConjecture.FourFive.Baker.FieldPairN.CompositumLambda

@[expose] public section

namespace SingmastersConjecture

theorem field_pair_N_invariants_and_lambda (r : ℤ)
    (hr : r ∈ ({-2, -1, 0, 1, 2} : Finset ℤ)) :
    ∃ d : RelUnitSetup45,
      let := d.instFieldF
      let := d.instNFF
      let := d.instFieldN
      let := d.instNFN
      let := d.instAlgFN
      let := d.instTowerQFN
      let := d.instFieldL
      let := d.instNFL
      Module.finrank ℚ d.F = 10 ∧
      NumberField.InfinitePlace.nrRealPlaces d.F = 2 ∧
      NumberField.InfinitePlace.nrComplexPlaces d.F = 4 ∧
      NumberField.Units.torsionOrder d.F = 2 ∧
      |NumberField.discr d.F| = 29 ^ 6 * 1009 ^ 3 ∧
      (∀ E : IntermediateField ℚ d.F, E = ⊥ ∨ E = ⊤) ∧
      Module.finrank ℚ d.N = 20 ∧
      NumberField.InfinitePlace.nrRealPlaces d.N = 4 ∧
      NumberField.InfinitePlace.nrComplexPlaces d.N = 8 ∧
      NumberField.Units.torsionOrder d.N = 2 ∧
      (29 ^ 6 * 1009 ^ 3) ^ 2 ≤ |NumberField.discr d.N| ∧
      |NumberField.discr d.N| ≤ 2 ^ 20 * 5 ^ 4 * (29 ^ 6 * 1009 ^ 3) ^ 2 ∧
      (∀ x : d.N, d.ι (d.ι x) = x) ∧
      (∀ x : d.N, algebraMap d.F d.N (Algebra.norm d.F x) = x * d.ι x) ∧
      Function.Bijective (Sum.elim d.vPlus (fun i => (d.vPlus i).comap d.ι.toRingHom)) ∧
      (∀ i : Fin 6, ((d.vPlus i).comap (algebraMap d.F d.N)).mult = (d.vPlus i).mult) ∧
      Function.Bijective (fun i : Fin 6 => (d.vPlus i).comap (algebraMap d.F d.N)) ∧
      20 ≤ Module.finrank ℚ d.L ∧
      Module.finrank ℚ d.L ≤ 120 ∧
      0 < d.ιL d.c₀ ∧
      absLogHeight d.c₀ ≤ 6 ∧
      (∀ (u : ℤ), 10 ≤ u → ∀ (β : K45), β ∈ ZTheta45 →
        (u : K45) - theta45 = ((r : K45) - theta45) * β ^ 2 →
        ∃ lam : NumberField.RingOfIntegers d.N,
          lam ≠ 0 ∧
          |Algebra.norm ℚ (lam : d.N)| = 848569 ∧
          0 < d.ιL (d.φ₁ (lam : d.N)) ∧
          0 < d.ιL (d.φ₂ (lam : d.N)) ∧
          d.ιL (d.c₀ * (d.φ₂ ((lam : d.N) / d.ι (lam : d.N)) /
            d.φ₁ ((lam : d.N) / d.ι (lam : d.N)))) =
            (d.ιL (d.φ₂ (lam : d.N)) / d.ιL (d.φ₁ (lam : d.N))) ^ 2 ∧
          0 < 2 * Real.log (d.ιL (d.φ₂ (lam : d.N)) / d.ιL (d.φ₁ (lam : d.N))) ∧
          2 * Real.log (d.ιL (d.φ₂ (lam : d.N)) / d.ιL (d.φ₁ (lam : d.N))) < 6 / (u : ℝ) ∧
          (∀ σ : d.N →+* ℂ, |Real.log ‖σ (lam : d.N)‖| ≤ Real.log (u : ℝ) + 3)) :=
by
  rcases gs45_irreducible_and_mod19_factorization with
    ⟨hGs_irred, h₁, h₃, h₆, hm₁, hm₃, hm₆, hd₁, hd₃, hd₆, hi₁, hi₃, hi₆, hc₁₃, hc₁₆, hc₃₆, hfac⟩
  have : Fact (Irreducible (polyGs45 ℚ)) := ⟨hGs_irred⟩
  have hdegGs : (polyGs45 ℚ).natDegree = 10 := by
    simp only [polyGs45]; compute_degree!
  have hGs_ne : polyGs45 ℚ ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdegGs; omega
  have hdegF : Module.finrank ℚ F45 = 10 := by
    rw [(AdjoinRoot.powerBasis hGs_ne).finrank, AdjoinRoot.powerBasis_dim, hdegGs]
  rcases f45_integral_basis_and_discr with
    ⟨hs_int, hp_int, hdiscrF, h_25, hδ_norm, hquad_all⟩
  have : Fact (Irreducible (quadPoly45 r)) := ⟨hquad_all r hr⟩
  have hdegQ : (quadPoly45 r).natDegree = 2 := by
    simp only [quadPoly45]; compute_degree!
  have hQ_ne : quadPoly45 r ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdegQ; omega
  have : FiniteDimensional F45 (N45 r) := (AdjoinRoot.powerBasis hQ_ne).finite
  have : FiniteDimensional ℚ (N45 r) := Module.Finite.trans F45 (N45 r)
  have : CharZero (N45 r) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (N45 r)).injective
  have : NumberField (N45 r) := NumberField.mk
  have hminF : ∀ E : IntermediateField ℚ F45, E = ⊥ ∨ E = ⊤ :=
    f45_no_proper_subfields h₁ h₃ h₆ hm₁ hm₃ hm₆ hd₁ hd₃ hd₆ hi₁ hi₃ hi₆ hc₁₃ hc₁₆ hc₃₆
      hfac hs_int h_25
  rcases f45_roots_signature_and_enclosures with
    ⟨hr1F, hr2F, ⟨s₁, s₂, hs₁_root, hs₂_root, hs₁_lo, hs₁_hi, hs₂_lo, hs₂_hi, hs_all,
      hI₁_lo, hI₁_hi, hI₂_lo, hI₂_hi, hcubic⟩, h_emb, hα_norm_all⟩
  have hmapGs : (polyGs45 ℚ).map (algebraMap ℚ ℝ) = polyGs45 ℝ := by
    simp only [polyGs45, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
  have hev_s₁ : Polynomial.eval₂ (algebraMap ℚ ℝ) s₁ (polyGs45 ℚ) = 0 := by
    rw [← Polynomial.eval_map, hmapGs]
    exact hs₁_root
  let τ₁ : F45 →+* ℝ := AdjoinRoot.lift (algebraMap ℚ ℝ) s₁ hev_s₁
  have hwF : NumberField.Units.torsionOrder F45 = 2 := by
    classical
    rw [NumberField.Units.torsionOrder]
    let e1 : NumberField.Units.torsion F45 := ⟨1, one_mem _⟩
    let em1 : NumberField.Units.torsion F45 := ⟨-1, by
      rw [NumberField.Units.mem_torsion]
      intro w
      change w.1 (-1 : F45) = 1
      rw [w.1.map_neg, map_one]⟩
    have hne : e1 ≠ em1 := by
      intro h
      have h1 : (1 : F45) = (-1 : F45) := by
        have := congrArg (fun x : NumberField.Units.torsion F45 =>
          ((x.1 : NumberField.RingOfIntegers F45) : F45)) h
        simpa [e1, em1] using this
      have h2 : (2 : F45) = 0 := by linear_combination h1
      exact absurd h2 (by norm_num)
    let : Fintype (NumberField.Units.torsion F45) := Fintype.ofFinite _
    have huniv : (Finset.univ : Finset (NumberField.Units.torsion F45)) = {e1, em1} := by
      ext ⟨u, hu⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rw [NumberField.Units.mem_torsion] at hu
      let w : NumberField.InfinitePlace F45 :=
        NumberField.InfinitePlace.mk (Complex.ofRealHom.comp τ₁)
      have hw := hu w
      have hval : w ((u : NumberField.RingOfIntegers F45) : F45) =
          |τ₁ ((u : NumberField.RingOfIntegers F45) : F45)| := by
        rw [NumberField.InfinitePlace.apply, RingHom.comp_apply, Complex.ofRealHom_eq_coe,
          Complex.norm_real, Real.norm_eq_abs]
      rw [hval, abs_eq zero_le_one] at hw
      rcases hw with h1 | hm1
      · left
        apply Subtype.ext; apply Units.ext; apply Subtype.ext
        apply τ₁.injective
        change τ₁ ((u : NumberField.RingOfIntegers F45) : F45) = τ₁ (1 : F45)
        rw [h1, map_one]
      · right
        apply Subtype.ext; apply Units.ext; apply Subtype.ext
        apply τ₁.injective
        change τ₁ ((u : NumberField.RingOfIntegers F45) : F45) = τ₁ (-1 : F45)
        rw [hm1, map_neg, map_one]
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, huniv, Finset.card_pair hne]
  have hα_pos : ∀ τ : F45 →+* ℝ, 0 < τ (alpha45 r) := by
    intro τ
    have hτ_rat : τ.comp (algebraMap ℚ F45) = algebraMap ℚ ℝ := by
      ext q; simp
    have hroot : (polyGs45 ℝ).IsRoot (τ s45) := by
      rw [Polynomial.IsRoot.def, ← hmapGs, Polynomial.eval_map, ← hτ_rat,
        ← Polynomial.hom_eval₂]
      have h0 : Polynomial.eval₂ (algebraMap ℚ F45) s45 (polyGs45 ℚ) = 0 :=
        AdjoinRoot.eval₂_root (polyGs45 ℚ)
      rw [h0, map_zero]
    have hτ_p : τ p45 = Polynomial.aeval (τ s45) p45Poly := by
      simp only [p45, Polynomial.aeval_def, Polynomial.hom_eval₂]
      exact congrArg (fun f => Polynomial.eval₂ f (τ s45) p45Poly) (RingHom.ext_rat _ _)
    have hτ_α : τ (alpha45 r) =
        ((r : ℝ) - τ s45 / 2) ^ 2 + (Polynomial.aeval (τ s45) p45Poly - (τ s45) ^ 2 / 4) := by
      simp only [alpha45, map_add, map_sub, map_pow, map_mul, map_intCast, hτ_p]
      ring
    rw [hτ_α]
    rcases hs_all (τ s45) hroot with hs | hs <;> rw [hs] <;> nlinarith
  rcases n45_quadratic_extension_invariants r hdegF hs_int hp_int hdiscrF hr1F hr2F hα_pos
      (hα_norm_all r hr) with
    ⟨ι, vPlus, hι_root, hdegN, hr1N, hr2N, hwN, hdiscrN_lo, hdiscrN_hi,
      hι_inv, hι_norm, hv_bij, hv_mult, hv_Fbij⟩
  rcases compositum_L_and_lambda_bounds r ι hι_root hι_norm hdegF hs_int hp_int hδ_norm hdegN
      s₁ s₂ hs₁_root hs₂_root hs₁_lo hs₁_hi hs₂_lo hs₂_hi
      hI₁_lo hI₁_hi hI₂_lo hI₂_hi hcubic h_emb with
    ⟨L, instFieldL, instNFL, φ₁, φ₂, ιL, c₀, hD_lo, hD_hi, hc₀_pos, hc₀_h, hlam_all⟩
  let := instFieldL
  let := instNFL
  refine ⟨{ F := F45
            N := N45 r
            L := L
            ι := ι
            φ₁ := φ₁
            φ₂ := φ₂
            ιL := ιL
            vPlus := vPlus
            c₀ := c₀ }, ?_⟩
  exact ⟨hdegF, hr1F, hr2F, hwF, hdiscrF, hminF, hdegN, hr1N, hr2N, hwN,
    hdiscrN_lo, hdiscrN_hi, hι_inv, hι_norm, hv_bij, hv_mult, hv_Fbij,
    hD_lo, hD_hi, hc₀_pos, hc₀_h, hlam_all⟩

end SingmastersConjecture

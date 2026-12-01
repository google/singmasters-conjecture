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
-- Ported mod-19 subfield exclusion proof requires >200k heartbeats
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
  have _ := hi₁; have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have : Fact (Irreducible h₃) := ⟨hi₃⟩; have : Fact (Irreducible h₆) := ⟨hi₆⟩
  have h19_zero : (19 : ZMod 19) = 0 := ZMod.natCast_self 19
  have h16_25 : (16 : ZMod 19) * 25 = 1 := by linear_combination 21 * h19_zero
  have hgsZ_deg := polyGs45_natDegree ℤ; have hgsZ_monic := polyGs45_monic ℤ
  have hgsZ_ne1 : polyGs45 ℤ ≠ 1 := fun h => by
    have := congrArg Polynomial.natDegree h; simp [hgsZ_deg] at this
  have hdegF := finrank_F45
  have : FiniteDimensional ℚ F45 := (AdjoinRoot.powerBasis (polyGs45_monic ℚ).ne_zero).finite
  have : CharZero F45 := charZero_of_injective_algebraMap (algebraMap ℚ F45).injective
  have : NumberField F45 := NumberField.mk
  have : FiniteDimensional (ZMod 19) (AdjoinRoot h₃) := (AdjoinRoot.powerBasis hm₃.ne_zero).finite
  have : FiniteDimensional (ZMod 19) (AdjoinRoot h₆) := (AdjoinRoot.powerBasis hm₆.ne_zero).finite
  have hdim₃ : Module.finrank (ZMod 19) (AdjoinRoot h₃) = 3 := by
    rw [(AdjoinRoot.powerBasis hm₃.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hd₃]
  have hdim₆ : Module.finrank (ZMod 19) (AdjoinRoot h₆) = 6 := by
    rw [(AdjoinRoot.powerBasis hm₆.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hd₆]
  let B := ZMod 19 × AdjoinRoot h₃ × AdjoinRoot h₆
  have hB_dim : Module.finrank (ZMod 19) B = Module.finrank ℚ F45 := by
    change Module.finrank (ZMod 19) (ZMod 19 × (AdjoinRoot h₃ × AdjoinRoot h₆)) = _
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, hdim₃, hdim₆, hdegF]
  have hs_root_Z : Polynomial.aeval s45 (polyGs45 ℤ) = (0 : F45) := by
    rw [← Polynomial.aeval_map_algebraMap ℚ s45 (polyGs45 ℤ)]
    change Polynomial.aeval s45 ((polyGs45 ℤ).map (Int.castRingHom ℚ)) = 0
    rw [polyGs45_map, Polynomial.aeval_def]; exact AdjoinRoot.eval₂_root (polyGs45 ℚ)
  let r₁ : ZMod 19 := -h₁.coeff 0
  have hh₁_eq : h₁ = Polynomial.X - Polynomial.C r₁ := by
    have h1 := Polynomial.eq_X_add_C_of_natDegree_le_one hd₁.le
    rw [show h₁.coeff 1 = 1 by rw [← hd₁]; exact hm₁.leadingCoeff, map_one, one_mul] at h1
    rw [h1, show r₁ = -h₁.coeff 0 from rfl, map_neg, sub_neg_eq_add]
  let αB : B := (r₁, AdjoinRoot.root h₃, AdjoinRoot.root h₆)
  have haeval_αB_iff (g : Polynomial (ZMod 19)) :
      Polynomial.aeval αB g = (0 : B) ↔ polyGs45 (ZMod 19) ∣ g := by
    let p23 := AlgHom.snd (ZMod 19) (ZMod 19) (AdjoinRoot h₃ × AdjoinRoot h₆)
    have hc1 : (Polynomial.aeval αB g).1 = g.eval r₁ := by
      have h := (Polynomial.aeval_algHom_apply (AlgHom.fst (ZMod 19) _ _) αB g).symm
      change (Polynomial.aeval αB g).1 = Polynomial.aeval r₁ g at h
      rw [h, Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]
    have hc3 : (Polynomial.aeval αB g).2.1 = Polynomial.aeval (AdjoinRoot.root h₃) g :=
      (Polynomial.aeval_algHom_apply ((AlgHom.fst (ZMod 19) _ _).comp p23) αB g).symm
    have hc6 : (Polynomial.aeval αB g).2.2 = Polynomial.aeval (AdjoinRoot.root h₆) g :=
      (Polynomial.aeval_algHom_apply ((AlgHom.snd (ZMod 19) _ _).comp p23) αB g).symm
    rw [show Polynomial.aeval αB g = (0 : B) ↔ h₁ ∣ g ∧ h₃ ∣ g ∧ h₆ ∣ g by
      rw [show Polynomial.aeval αB g = (0 : B) ↔ g.eval r₁ = 0 ∧ Polynomial.aeval
          (AdjoinRoot.root h₃) g = 0 ∧ Polynomial.aeval (AdjoinRoot.root h₆) g = 0 by
        rw [Prod.ext_iff, Prod.ext_iff, hc1, hc3, hc6]; rfl,
        hh₁_eq, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def,
        AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero],
      hfac]
    exact ⟨fun ⟨d1, d3, d6⟩ => (hc₁₆.mul_left hc₃₆).mul_dvd (hc₁₃.mul_dvd d1 d3) d6, fun hd =>
      ⟨dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hd,
        dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hd, dvd_trans (dvd_mul_left _ _) hd⟩⟩
  let Pz (z : NumberField.RingOfIntegers F45) : Polynomial ℤ := Classical.choose (h_25 z)
  have hPz (z : NumberField.RingOfIntegers F45) :
      (25 : F45) * (z : F45) = Polynomial.aeval s45 (Pz z) := Classical.choose_spec (h_25 z)
  let Φfun (z : NumberField.RingOfIntegers F45) : B :=
    (16 : ZMod 19) • Polynomial.aeval αB ((Pz z).map (Int.castRingHom (ZMod 19)))
  have hΦ_eq (z : NumberField.RingOfIntegers F45) (P : Polynomial ℤ)
      (hP : (25 : F45) * (z : F45) = Polynomial.aeval s45 P) :
      Φfun z = (16 : ZMod 19) • Polynomial.aeval αB (P.map (Int.castRingHom (ZMod 19))) := by
    rcases polyGs45_Z_dvd_of_aeval_zero
        (show Polynomial.aeval s45 (Pz z - P) = 0 by rw [map_sub, ← hPz z, ← hP, sub_self])
      with ⟨Q, hQ⟩
    have haev := (haeval_αB_iff _).mpr ⟨Q.map (Int.castRingHom (ZMod 19)), by
      rw [← polyGs45_map (Int.castRingHom (ZMod 19)), ← Polynomial.map_mul, ← hQ]⟩
    rw [Polynomial.map_sub, map_sub, sub_eq_zero] at haev; simp [Φfun, haev]
  let Φ : NumberField.RingOfIntegers F45 →+* B :=
    { toFun := Φfun, map_zero' := by rw [hΦ_eq 0 0 (by simp)]; simp
      map_add' := fun z₁ z₂ => by
        rw [hΦ_eq (z₁ + z₂) (Pz z₁ + Pz z₂) (by simp [mul_add, hPz])]; simp [Φfun]
      map_one' := by
        rw [hΦ_eq 1 25 (by change (25 : F45) * 1 = _; rw [mul_one]; exact (map_ofNat _ 25).symm),
          Polynomial.map_ofNat, map_ofNat, Algebra.smul_def,
          ← map_ofNat (algebraMap (ZMod 19) B) 25, ← map_mul, h16_25, map_one]
      map_mul' := fun z₁ z₂ => by
        rcases polyGs45_Z_dvd_of_aeval_zero
            (show Polynomial.aeval s45 (25 * Pz (z₁ * z₂) - Pz z₁ * Pz z₂) = 0 by
              rw [map_sub, map_mul, map_mul, map_ofNat, ← hPz, ← hPz, ← hPz,
                show ((z₁ * z₂ : NumberField.RingOfIntegers F45) : F45) = (z₁ : F45) * (z₂ : F45)
                  from rfl]; ring) with ⟨Q, hQ⟩
        have haev := (haeval_αB_iff _).mpr ⟨Q.map _, by
          rw [← polyGs45_map (Int.castRingHom (ZMod 19)), ← Polynomial.map_mul, ← hQ]⟩
        simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat,
          map_sub, map_mul, map_ofNat, sub_eq_zero] at haev
        dsimp [Φfun]; rw [smul_mul_smul_comm, ← haev, ← map_ofNat (algebraMap (ZMod 19) B) 25,
          ← Algebra.smul_def, smul_smul, mul_assoc, h16_25, mul_one] }
  have hker (z : NumberField.RingOfIntegers F45) : Φ z = 0 ↔ ∃ y, z = 19 * y := ⟨fun hΦz => by
    have haev0 : Polynomial.aeval αB ((Pz z).map (Int.castRingHom (ZMod 19))) = 0 := by
      have h1 : (25 : ZMod 19) • Φ z = 0 := by rw [hΦz, smul_zero]
      change (25 : ZMod 19) • ((16 : ZMod 19) •
        Polynomial.aeval αB ((Pz z).map (Int.castRingHom (ZMod 19)))) = 0 at h1
      rwa [smul_smul, mul_comm (25 : ZMod 19) 16, h16_25, one_smul] at h1
    set R := Pz z %ₘ polyGs45 ℤ; set Q := Pz z /ₘ polyGs45 ℤ
    have hdiv : R + polyGs45 ℤ * Q = Pz z := Polynomial.modByMonic_add_div _ _
    have hdvdR19 : polyGs45 (ZMod 19) ∣ R.map (Int.castRingHom (ZMod 19)) := by
      have hmap := congrArg (Polynomial.map (Int.castRingHom (ZMod 19))) hdiv
      rw [Polynomial.map_add, Polynomial.map_mul, polyGs45_map] at hmap
      rw [eq_sub_of_add_eq hmap]; exact dvd_sub ((haeval_αB_iff _).mp haev0) (dvd_mul_right _ _)
    have hR19_zero : R.map (Int.castRingHom (ZMod 19)) = 0 := by_contra fun hne => by
      have hle := Polynomial.natDegree_le_of_dvd hdvdR19 hne
      have hlt := Polynomial.natDegree_modByMonic_lt (Pz z) hgsZ_monic hgsZ_ne1
      rw [polyGs45_natDegree (ZMod 19)] at hle; rw [hgsZ_deg] at hlt; change R.natDegree < 10 at hlt
      have := Polynomial.natDegree_map_le (f := Int.castRingHom (ZMod 19)) (p := R); omega
    have hcdvd (k : ℕ) : (19 : ℤ) ∣ R.coeff k := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 19).mp
      (by simpa [Polynomial.coeff_map] using congrArg (fun p => p.coeff k) hR19_zero)
    let R' : Polynomial ℤ := ∑ k ∈ R.support, Polynomial.C (R.coeff k / 19) * Polynomial.X ^ k
    have hR_eq : Polynomial.C (19 : ℤ) * R' = R := by
      dsimp [R']; rw [Finset.mul_sum]; conv_rhs => rw [Polynomial.as_sum_support_C_mul_X_pow R]
      exact Finset.sum_congr rfl fun k _ => by
        rw [← mul_assoc, ← map_mul, Int.mul_ediv_cancel' (hcdvd k)]
    let sO : NumberField.RingOfIntegers F45 := ⟨s45, hs_int⟩
    let w : NumberField.RingOfIntegers F45 := Polynomial.aeval sO R'
    have h25w : (25 : NumberField.RingOfIntegers F45) * z = 19 * w := Subtype.ext <| by
      have hw : (w : F45) = Polynomial.aeval s45 R' := (Polynomial.aeval_algHom_apply
        (IsScalarTower.toAlgHom ℤ (NumberField.RingOfIntegers F45) F45) sO R').symm
      change (25 : F45) * (z : F45) = (19 : F45) * (w : F45)
      rw [hPz z, ← hdiv, ← hR_eq, map_add, map_mul, map_mul, hs_root_Z, zero_mul, add_zero,
        Polynomial.aeval_C, eq_intCast, Int.cast_ofNat, hw]
    exact ⟨4 * z - 3 * w, by linear_combination -3 * h25w⟩,
    fun ⟨y, hy⟩ => by rw [hy, map_mul, map_ofNat, show (19 : B) = 0 by
      rw [← map_ofNat (algebraMap (ZMod 19) B) 19, h19_zero, map_zero], zero_mul]⟩
  have h_base_change (K : Type) [Field K] [NumberField K] (ιK : Type) [Fintype ιK] [DecidableEq ιK]
      (b : Module.Basis ιK ℤ (NumberField.RingOfIntegers K)) (y : NumberField.RingOfIntegers K) :
      ((Algebra.leftMulMatrix b y).charpoly).map (Int.castRingHom ℚ) =
        (LinearMap.mulLeft ℚ (y : K)).charpoly := by
    let b0 := NumberField.RingOfIntegers.basis K; let bQ := NumberField.integralBasis K
    rw [← Algebra.toMatrix_lmul_eq b y, LinearMap.charpoly_toMatrix,
      show (LinearMap.mulLeft ℤ y).charpoly = (Algebra.leftMulMatrix b0 y).charpoly by
        rw [← Algebra.toMatrix_lmul_eq b0 y, LinearMap.charpoly_toMatrix], ← Matrix.charpoly_map,
      show (Algebra.leftMulMatrix b0 y).map (Int.castRingHom ℚ) =
          Algebra.leftMulMatrix bQ (y : K) from by
        ext i j; rw [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
          Algebra.leftMulMatrix_eq_repr_mul, show (y : K) * bQ j =
            ∑ k, ((b0.repr (y * b0 j) k : ℤ) : ℚ) • bQ k from by
          have h :=
            congrArg (algebraMap (NumberField.RingOfIntegers K) K) (b0.sum_repr (y * b0 j)).symm
          rw [map_mul, map_sum, ← NumberField.integralBasis_apply K j] at h
          exact h.trans (Finset.sum_congr rfl fun k _ => by
            rw [zsmul_eq_mul, map_mul, map_intCast, ← NumberField.integralBasis_apply K k,
              Algebra.smul_def, map_intCast]), bQ.repr_sum_self]; rfl,
      ← Algebra.toMatrix_lmul_eq bQ (y : K), LinearMap.charpoly_toMatrix]
  have h_tower_charpoly (F : Type) [Field F] [NumberField F] (E : IntermediateField ℚ F)
      (ι : Type) [Fintype ι] [DecidableEq ι] (bF : Module.Basis ι ℤ (NumberField.RingOfIntegers F))
      (x : NumberField.RingOfIntegers F) (hx : (x : F) ∈ E) :
      ∃ q : Polynomial ℤ, (Algebra.leftMulMatrix bF x).charpoly = q ^ (Module.finrank E F) := by
    let xE_val : E := ⟨(x : F), hx⟩; let bEZ := NumberField.RingOfIntegers.basis E
    let xE : NumberField.RingOfIntegers E :=
      ⟨xE_val, (isIntegral_algebraMap_iff (algebraMap E F).injective).mp x.2⟩
    refine ⟨(Algebra.leftMulMatrix bEZ xE).charpoly,
      Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_⟩
    rw [Polynomial.map_pow, h_base_change F ι bF x, h_base_change E _ bEZ xE]
    let m := Module.finrank E F; let bEQ := NumberField.integralBasis E
    let bTower := bEQ.smulTower (Module.finBasis E F); let ME := Algebra.leftMulMatrix bEQ xE_val
    have hmat_tower : Algebra.leftMulMatrix bTower (x : F) =
        Matrix.blockDiagonal (fun _ : Fin m => ME) := by
      ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
      rw [Algebra.leftMulMatrix_eq_repr_mul, Matrix.blockDiagonal_apply,
        show (x : F) * bTower (i₂, k₂) = (xE_val * bEQ i₂) • Module.finBasis E F k₂ by
          rw [Module.Basis.smulTower_apply]; simp only [Algebra.smul_def, map_mul, mul_assoc]; rfl,
        Module.Basis.smulTower_repr_mk, LinearEquiv.map_smul, Finsupp.smul_apply,
        Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs with h1 h2 h2
      · simp [ME, Algebra.leftMulMatrix_eq_repr_mul]
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · simp
    rw [← LinearMap.charpoly_toMatrix _ bTower, Algebra.toMatrix_lmul_eq, hmat_tower,
      ← LinearMap.charpoly_toMatrix _ bEQ, Algebra.toMatrix_lmul_eq]
    change (Matrix.blockDiagonal (fun _ : Fin m => ME)).charmatrix.det = ME.charpoly ^ m
    rw [show (Matrix.blockDiagonal (fun _ : Fin m => ME)).charmatrix =
        Matrix.blockDiagonal (fun _ : Fin m => ME.charmatrix) from by
      ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩; rw [Matrix.charmatrix_apply, Matrix.blockDiagonal_apply,
        Matrix.blockDiagonal_apply]
      split_ifs with hk
      · subst hk; by_cases hi : i₁ = i₂ <;> simp [hi]
      · simp [show (i₁, k₁) ≠ (i₂, k₂) from fun h => hk (congrArg Prod.snd h)],
      Matrix.det_blockDiagonal]; simp [Matrix.charpoly]
  have h_mod_p_red (p : ℕ) [hp : Fact p.Prime] (F : Type) [Field F] [NumberField F]
      (E : IntermediateField ℚ F) (B' : Type) [CommRing B'] [Algebra (ZMod p) B']
      [Module.Finite (ZMod p) B'] (hB'_dim : Module.finrank (ZMod p) B' = Module.finrank ℚ F)
      (ι : Type) [Fintype ι] [DecidableEq ι] (bF : Module.Basis ι ℤ (NumberField.RingOfIntegers F))
      (Φ' : NumberField.RingOfIntegers F →+* B')
      (hker' : ∀ z, Φ' z = 0 ↔ ∃ y, z = (p : NumberField.RingOfIntegers F) * y) :
      ∃ S : Subalgebra (ZMod p) B', Module.finrank (ZMod p) S = Module.finrank ℚ E ∧
        (∀ b ∈ S, ∃ x : NumberField.RingOfIntegers F, (x : F) ∈ E ∧ Φ' x = b) ∧
        (∀ z : NumberField.RingOfIntegers F, (LinearMap.mulLeft (ZMod p) (Φ' z)).charpoly =
          ((Algebra.leftMulMatrix bF z).charpoly).map (Int.castRingHom (ZMod p))) := by
    have hzsmul {R : Type} [Ring R] (f : R →+* B') (c : ℤ) (z : R) :
        f (c • z) = (c : ZMod p) • f z := by
      rw [zsmul_eq_mul, map_mul, map_intCast, Algebra.smul_def, map_intCast]
    have hinj {R : Type} [AddCommGroup R] [Module ℤ R] {ιR : Type} [Fintype ιR] [DecidableEq ιR]
        (bR : Module.Basis ιR ℤ R) (f : R →+ B')
        (hfz : ∀ (c : ℤ) (z : R), f (c • z) = (c : ZMod p) • f z)
        (hfker : ∀ x, f x = 0 → ∃ y, x = (p : ℤ) • y)
        (v : ιR → ZMod p) (hv : ∑ i, v i • f (bR i) = 0) : v = 0 := by
      let z := ∑ i, ((v i).val : ℤ) • bR i
      rcases hfker z (by dsimp [z]; rw [map_sum, Finset.sum_congr rfl fun i _ => by
        rw [hfz, Int.cast_natCast, ZMod.natCast_zmod_val]]; exact hv) with ⟨y, hy⟩
      funext i; have hrepr := congrArg (fun u => bR.repr u i) hy; dsimp only [z] at hrepr
      simp only [map_sum, map_zsmul, bR.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrepr
      simpa [ZMod.natCast_zmod_val] using
        (ZMod.intCast_zmod_eq_zero_iff_dvd ((v i).val : ℤ) p).mpr ⟨bR.repr y i, hrepr⟩
    let LF : (ι → ZMod p) →ₗ[ZMod p] B' :=
      { toFun := fun v => ∑ i : ι, v i • Φ' (bF i)
        map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun _ _ => by simp [Finset.smul_sum, smul_smul] }
    have hLF_inj : Function.Injective LF := (injective_iff_map_eq_zero LF).mpr <|
      hinj bF Φ'.toAddMonoidHom (hzsmul Φ') fun z hz => by
        rcases (hker' z).mp hz with ⟨y, hy⟩; exact ⟨y, by rw [hy, zsmul_eq_mul]; norm_cast⟩
    have hLF_fin : Module.finrank (ZMod p) (ι → ZMod p) = Module.finrank (ZMod p) B' := by
      rw [Module.finrank_fintype_fun_eq_card, ← Module.finrank_eq_card_basis bF,
        NumberField.RingOfIntegers.rank, hB'_dim]
    let bB : Module.Basis ι (ZMod p) B' := (Pi.basisFun (ZMod p) ι).map (LinearEquiv.ofBijective LF
      ⟨hLF_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hLF_fin).mp hLF_inj⟩)
    have hbB (i : ι) : bB i = Φ' (bF i) := by
      rw [Module.Basis.map_apply, Pi.basisFun_apply]; change LF (Pi.single i 1) = _; dsimp [LF]
      rw [Finset.sum_eq_single i (fun _ _ h => by rw [Pi.single_eq_of_ne h, zero_smul])
        (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, one_smul]
    have hcp (z : NumberField.RingOfIntegers F) : (LinearMap.mulLeft (ZMod p) (Φ' z)).charpoly =
        ((Algebra.leftMulMatrix bF z).charpoly).map (Int.castRingHom (ZMod p)) := by
      rw [← LinearMap.charpoly_toMatrix _ bB, Algebra.toMatrix_lmul_eq, ← Matrix.charpoly_map]
      congr 1; ext i j
      rw [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul]
      have hsumB : Φ' z * bB j = ∑ k, ((bF.repr (z * bF j) k : ℤ) : ZMod p) • bB k := by
        conv_lhs => rw [hbB j, ← map_mul, ← bF.sum_repr (z * bF j), map_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [hzsmul Φ', hbB k]
      rw [hsumB, bB.repr_sum_self]; rfl
    let ιO := NumberField.RingOfIntegers.mapRingHom E.val.toRingHom
    let Ψ : NumberField.RingOfIntegers E →+* B' := Φ'.comp ιO
    let S : Subalgebra (ZMod p) B' :=
      { carrier := Set.range Ψ
        mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul Ψ a b⟩
        add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add Ψ a b⟩
        algebraMap_mem' := fun a => ⟨(a.val : NumberField.RingOfIntegers E), by
          rw [map_natCast, ← map_natCast (algebraMap (ZMod p) B') a.val, ZMod.natCast_zmod_val]⟩ }
    let bE := NumberField.RingOfIntegers.basis E
    let ιE := Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers E)
    let LE : (ιE → ZMod p) →ₗ[ZMod p] S :=
      { toFun := fun v => ⟨∑ i, v i • Ψ (bE i), ⟨∑ i, ((v i).val : ℤ) • bE i, by
          rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by
            rw [hzsmul Ψ, Int.cast_natCast, ZMod.natCast_zmod_val]⟩⟩
        map_add' := fun _ _ => Subtype.ext <| by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun _ _ => Subtype.ext <| by simp [Finset.smul_sum, smul_smul] }
    have hLE_inj : Function.Injective LE := (injective_iff_map_eq_zero LE).mpr fun v hv =>
      hinj bE Ψ.toAddMonoidHom (hzsmul Ψ) (fun xE hx => by
        rcases (hker' (ιO xE)).mp hx with ⟨y, hy⟩
        have hpE : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        have hpF : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        have hdiv : algebraMap E F ((xE : E) / (p : E)) = (y : F) := by
          have h := congrArg (fun u : NumberField.RingOfIntegers F => (u : F)) hy
          simp only [ιO, NumberField.RingOfIntegers.mapRingHom_apply] at h
          rw [map_div₀, map_natCast, show (algebraMap E F) (xE : E) = (E.val (xE : E) : F) from rfl,
            (by simpa using h : (E.val (xE : E) : F) = (p : F) * (y : F)),
            mul_div_cancel_left₀ _ hpF]
        let y_div : NumberField.RingOfIntegers E := ⟨(xE : E) / (p : E),
          (isIntegral_algebraMap_iff (algebraMap E F).injective).mp (by rw [hdiv]; exact y.2)⟩
        refine ⟨y_div, Subtype.ext <| by
          change (xE : E) = (algebraMap (NumberField.RingOfIntegers E) E) ((p : ℤ) • y_div)
          rw [zsmul_eq_mul, map_mul, map_intCast, Int.cast_natCast]
          exact (mul_div_cancel₀ _ hpE).symm⟩) v (congrArg Subtype.val hv)
    have hLE_surj : Function.Surjective LE := by
      rintro ⟨_, ⟨xE, rfl⟩⟩; refine ⟨fun i => ((bE.repr xE i : ℤ) : ZMod p), Subtype.ext ?_⟩
      change ∑ i, ((bE.repr xE i : ℤ) : ZMod p) • Ψ (bE i) = Ψ xE
      conv_rhs => rw [← bE.sum_repr xE, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hzsmul Ψ]
    refine ⟨S, ?_, ?_, hcp⟩
    · rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective LE ⟨hLE_inj, hLE_surj⟩),
        Module.finrank_fintype_fun_eq_card, ← Module.finrank_eq_card_basis bE,
        NumberField.RingOfIntegers.rank]
    · rintro _ ⟨xE, rfl⟩; exact ⟨ιO xE, (xE : E).2, rfl⟩
  have h_no_subalg (k K₃ K₆ : Type) [Field k] [Field K₃] [Field K₆] [Algebra k K₃] [Algebra k K₆]
      [FiniteDimensional k K₃] [FiniteDimensional k K₆] (hk3 : Module.finrank k K₃ = 3)
      (hk6 : Module.finrank k K₆ = 6) (S : Subalgebra k (k × K₃ × K₆))
      (hS : (Module.finrank k S = 2 ∧
              ∀ b ∈ S, ∃ q : Polynomial k,
                (LinearMap.mulLeft k (A := k × K₃ × K₆) b).charpoly = q ^ 5) ∨
            (Module.finrank k S = 5 ∧
              ∀ b ∈ S, ∃ q : Polynomial k,
                (LinearMap.mulLeft k (A := k × K₃ × K₆) b).charpoly = q ^ 2)) : False := by
    have hrm_pow (q : Polynomial k) (c : k) (m : ℕ) (hq : q ≠ 0) :
        Polynomial.rootMultiplicity c (q ^ m) = m * Polynomial.rootMultiplicity c q := by
      induction m with
      | zero => rw [pow_zero, ← Polynomial.C_1, Polynomial.rootMultiplicity_C, zero_mul]
      | succ m ih =>
        rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero m hq) hq), ih]; ring
    have hrm_field (K : Type) [Field K] [Algebra k K] [FiniteDimensional k K] (y : K) (c : k) :
        Polynomial.rootMultiplicity c (LinearMap.mulLeft k y).charpoly =
          if y = algebraMap k K c then Module.finrank k K else 0 := by
      let bK := Module.finBasis k K
      rw [← LinearMap.charpoly_toMatrix _ bK, Algebra.toMatrix_lmul_eq]; split_ifs with hy
      · subst hy
        rw [show Algebra.leftMulMatrix bK (algebraMap k K c) =
            Matrix.diagonal (fun _ : Fin (Module.finrank k K) => c) from by
            rw [AlgHom.commutes (Algebra.leftMulMatrix bK) c]; exact Matrix.scalar_apply c,
          Matrix.charpoly_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Polynomial.rootMultiplicity_X_sub_C_pow]
      · have hmul : (Matrix.scalar (Fin (Module.finrank k K)) c - Algebra.leftMulMatrix bK y) *
            Algebra.leftMulMatrix bK (algebraMap k K c - y)⁻¹ = 1 := by
          rw [show Matrix.scalar (Fin (Module.finrank k K)) c - Algebra.leftMulMatrix bK y =
              Algebra.leftMulMatrix bK (algebraMap k K c - y) from by
            rw [map_sub, AlgHom.commutes]; rfl,
            ← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr (Ne.symm hy)), map_one]
        have hdet : (Matrix.scalar (Fin (Module.finrank k K)) c -
            Algebra.leftMulMatrix bK y).det ≠ 0 := fun h0 =>
          zero_ne_one (by have h := congrArg Matrix.det hmul; rwa [Matrix.det_mul, Matrix.det_one,
            h0, zero_mul] at h)
        rw [Polynomial.rootMultiplicity_eq_zero_iff]
        exact fun hrt => absurd (by rwa [← Matrix.eval_charpoly]) hdet
    have hdiv_mult (m : ℕ) (hm : 0 < m)
        (hpow : ∀ b ∈ S, ∃ q : Polynomial k,
          (LinearMap.mulLeft k (A := k × K₃ × K₆) b).charpoly = q ^ m) (b : S) :
        m ∣ 1 + (if b.1.2.1 = algebraMap k K₃ b.1.1 then 3 else 0) +
          (if b.1.2.2 = algebraMap k K₆ b.1.1 then 6 else 0) := by
      rcases hpow b.1 b.2 with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := fun h0 =>
        (LinearMap.charpoly_monic _).ne_zero (by rw [hq, h0, zero_pow hm.ne'])
      have hlm : LinearMap.mulLeft k (A := k × K₃ × K₆) b.1 =
          (LinearMap.mulLeft k b.1.1).prodMap
            ((LinearMap.mulLeft k b.1.2.1).prodMap (LinearMap.mulLeft k b.1.2.2)) :=
        LinearMap.ext fun ⟨_, _, _⟩ => rfl
      have h := congrArg (Polynomial.rootMultiplicity b.1.1) hq
      rw [hlm, LinearMap.charpoly_prodMap, LinearMap.charpoly_prodMap,
        Polynomial.rootMultiplicity_mul (mul_ne_zero (LinearMap.charpoly_monic _).ne_zero
          (mul_ne_zero (LinearMap.charpoly_monic _).ne_zero (LinearMap.charpoly_monic _).ne_zero)),
        Polynomial.rootMultiplicity_mul
          (mul_ne_zero (LinearMap.charpoly_monic _).ne_zero (LinearMap.charpoly_monic _).ne_zero),
        hrm_field k b.1.1 b.1.1, hrm_field K₃ b.1.2.1 b.1.1, hrm_field K₆ b.1.2.2 b.1.1,
        show algebraMap k k b.1.1 = b.1.1 from rfl, if_pos rfl, Module.finrank_self, hk3, hk6,
        ← add_assoc, hrm_pow q b.1.1 m hq_ne] at h
      exact ⟨_, h⟩
    rcases hS with ⟨hS_dim, hS_pow⟩ | ⟨hS_dim, hS_pow⟩
    · have hS_eq (b : S) : b.1.2.1 = algebraMap k K₃ b.1.1 ∧ b.1.2.2 = algebraMap k K₆ b.1.1 := by
        have hd := hdiv_mult 5 (by norm_num) hS_pow b
        split_ifs at hd with h3 h6 h6 <;> first | exact ⟨h3, h6⟩ | omega
      let π₁ : S →ₗ[k] k :=
        { toFun := fun b => b.1.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hle := LinearMap.finrank_le_finrank_of_injective ((injective_iff_map_eq_zero π₁).mpr
        fun b (hb0 : b.1.1 = 0) => by
          rcases hS_eq b with ⟨h3, h6⟩; exact Subtype.ext (Prod.ext hb0 (Prod.ext
            (by rw [h3, hb0, map_zero]; rfl) (by rw [h6, hb0, map_zero]; rfl))))
      rw [hS_dim, Module.finrank_self] at hle; omega
    · have hS_eq3 (b : S) : b.1.2.1 = algebraMap k K₃ b.1.1 := by
        have hd := hdiv_mult 2 (by norm_num) hS_pow b
        split_ifs at hd with h3 h6 h6 <;> first | exact h3 | omega
      let π₆ : S →ₐ[k] K₆ :=
        { toFun := fun b => b.1.2.2, map_one' := rfl, map_mul' := fun _ _ => rfl,
          map_zero' := rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
      let πk : (LinearMap.ker π₆.toLinearMap) →ₗ[k] k :=
        { toFun := fun b => b.1.1.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hker_le := LinearMap.finrank_le_finrank_of_injective ((injective_iff_map_eq_zero πk).mpr
        fun x (hb0 : x.1.1.1 = 0) => Subtype.ext <| Subtype.ext <| Prod.ext hb0 <|
          Prod.ext (by rw [hS_eq3 x.1, hb0, map_zero]; rfl) x.2)
      rw [Module.finrank_self] at hker_le; let R₆ : Subalgebra k K₆ := π₆.range
      let F₆ : IntermediateField k K₆ := Algebra.IsAlgebraic.toIntermediateField R₆
      have hFR : Module.finrank k F₆ = Module.finrank k R₆ := LinearEquiv.finrank_eq
        { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl,
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hdiv6 := Module.finrank_mul_finrank k F₆ K₆; rw [hk6, hFR] at hdiv6
      have hrn := LinearMap.finrank_range_add_finrank_ker π₆.toLinearMap
      rw [show LinearMap.range π₆.toLinearMap = R₆.toSubmodule by
        ext x; simp only [LinearMap.mem_range, AlgHom.coe_toLinearMap, Subalgebra.mem_toSubmodule,
          AlgHom.mem_range, R₆], hS_dim] at hrn
      change Module.finrank k R₆ + Module.finrank k (LinearMap.ker π₆.toLinearMap) = 5 at hrn
      rcases (by omega : Module.finrank k R₆ = 4 ∨ Module.finrank k R₆ = 5) with h4 | h5 <;>
        (first | rw [h4] at hdiv6 | rw [h5] at hdiv6) <;> omega
  intro E; by_contra hE_ne; rcases not_or.mp hE_ne with ⟨hE_bot, hE_top⟩
  have hmul_deg : Module.finrank ℚ E * Module.finrank E F45 = 10 := by
    rw [Module.finrank_mul_finrank ℚ E F45, hdegF]
  have hd_ne1 : Module.finrank ℚ E ≠ 1 :=
    fun h => hE_bot (IntermediateField.finrank_eq_one_iff.mp h)
  have hd_ne10 : Module.finrank ℚ E ≠ 10 := fun h10 => hE_top <| by
    have hsub := Submodule.eq_top_of_finrank_eq
      (show Module.finrank ℚ E.toSubalgebra.toSubmodule = Module.finrank ℚ F45 by
        change Module.finrank ℚ E = Module.finrank ℚ F45; rw [h10, hdegF])
    ext x; simp only [IntermediateField.mem_top, iff_true]
    exact show x ∈ E.toSubalgebra.toSubmodule from hsub ▸ trivial
  have hdm : (Module.finrank ℚ E = 2 ∧ Module.finrank E F45 = 5) ∨
      (Module.finrank ℚ E = 5 ∧ Module.finrank E F45 = 2) := by
    have : 0 < Module.finrank E F45 := Nat.pos_of_ne_zero fun h => by simp [h] at hmul_deg
    have : Module.finrank ℚ E ≤ 10 := by nlinarith
    interval_cases Module.finrank ℚ E <;> omega
  let bF := NumberField.RingOfIntegers.basis F45
  rcases h_mod_p_red 19 F45 E B hB_dim _ bF Φ hker with ⟨S, hS_dim, hS_mem, hS_cp⟩
  have hS_pow (b : B) (hb : b ∈ S) : ∃ q : Polynomial (ZMod 19),
      (LinearMap.mulLeft (ZMod 19) b).charpoly = q ^ (Module.finrank E F45) := by
    rcases hS_mem b hb with ⟨x, hxE, rfl⟩
    rcases h_tower_charpoly F45 E _ bF x hxE with ⟨qZ, hqZ⟩
    exact ⟨qZ.map _, by rw [hS_cp x, hqZ, Polynomial.map_pow]⟩
  exact h_no_subalg (ZMod 19) (AdjoinRoot h₃) (AdjoinRoot h₆) hdim₃ hdim₆ S (hdm.elim
    (fun ⟨hd2, hm5⟩ => Or.inl ⟨hS_dim.trans hd2, fun b hb => by simpa [hm5] using hS_pow b hb⟩)
    (fun ⟨hd5, hm2⟩ => Or.inr ⟨hS_dim.trans hd5, fun b hb => by simpa [hm2] using hS_pow b hb⟩))

end SingmastersConjecture

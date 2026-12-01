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

@[expose] public section

namespace SingmastersConjecture

noncomputable def polyGs45 (R : Type*) [CommRing R] : Polynomial R :=
  Polynomial.X ^ 10 - 15 * Polynomial.X ^ 8 + 63 * Polynomial.X ^ 6 -
  55 * Polynomial.X ^ 5 - 85 * Polynomial.X ^ 4 + 100 * Polynomial.X ^ 3 +
  36 * Polynomial.X ^ 2 - 45 * Polynomial.X - 25

abbrev F45 : Type := AdjoinRoot (polyGs45 ℚ)

noncomputable def s45 : F45 := AdjoinRoot.root (polyGs45 ℚ)

noncomputable def p45Poly : Polynomial ℚ :=
  (-1 / 25 : ℚ) • Polynomial.X ^ 7 + (14 / 25 : ℚ) • Polynomial.X ^ 5 -
  (49 / 25 : ℚ) • Polynomial.X ^ 3 + (13 / 5 : ℚ) • Polynomial.X ^ 2 +
  (36 / 25 : ℚ) • Polynomial.X - Polynomial.C (17 / 5 : ℚ)

noncomputable def p45 : F45 := Polynomial.aeval s45 p45Poly

noncomputable def alpha45 (r : ℤ) : F45 :=
  (r : F45) ^ 2 - (r : F45) * s45 + p45

noncomputable def delta45 : F45 :=
  s45 ^ 2 - 4 * p45

noncomputable def quadPoly45 (r : ℤ) : Polynomial F45 :=
  Polynomial.X ^ 2 - Polynomial.C (alpha45 r)

abbrev N45 (r : ℤ) : Type := AdjoinRoot (quadPoly45 r)

noncomputable def sqrtAlpha45 (r : ℤ) : N45 r := AdjoinRoot.root (quadPoly45 r)

theorem polyGs45_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (polyGs45 R).map f = polyGs45 S := by
  simp only [polyGs45, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]

theorem polyGs45_monic (R : Type*) [CommRing R] : (polyGs45 R).Monic := by
  have heq : polyGs45 R = Polynomial.X ^ 10 +
      (-(15 : Polynomial R) * Polynomial.X ^ 8 + 63 * Polynomial.X ^ 6 - 55 * Polynomial.X ^ 5 -
        85 * Polynomial.X ^ 4 + 100 * Polynomial.X ^ 3 + 36 * Polynomial.X ^ 2 -
        45 * Polynomial.X - 25) := by simp only [polyGs45]; ring
  rw [heq]
  exact Polynomial.monic_X_pow_add (by compute_degree!)

theorem polyGs45_natDegree (R : Type*) [CommRing R] [Nontrivial R] :
    (polyGs45 R).natDegree = 10 := by
  simp only [polyGs45]; compute_degree!

theorem polyGs45_Z_dvd_of_aeval_zero [Fact (Irreducible (polyGs45 ℚ))]
    {D : Polynomial ℤ} (hD : Polynomial.aeval s45 D = (0 : F45)) :
    polyGs45 ℤ ∣ D := by
  set R := D %ₘ polyGs45 ℤ
  set Q := D /ₘ polyGs45 ℤ
  have hdiv : R + polyGs45 ℤ * Q = D := Polynomial.modByMonic_add_div D (polyGs45 ℤ)
  have hdegZ : (polyGs45 ℤ).natDegree = 10 := polyGs45_natDegree ℤ
  have hmonZ : (polyGs45 ℤ).Monic := polyGs45_monic ℤ
  have hs0 : Polynomial.aeval s45 (polyGs45 ℤ) = (0 : F45) := by
    rw [← Polynomial.aeval_map_algebraMap ℚ s45 (polyGs45 ℤ)]
    change Polynomial.aeval s45 ((polyGs45 ℤ).map (Int.castRingHom ℚ)) = 0
    rw [polyGs45_map, Polynomial.aeval_def]; exact AdjoinRoot.eval₂_root (polyGs45 ℚ)
  have hR0 : Polynomial.aeval s45 R = (0 : F45) := by
    have := congrArg (Polynomial.aeval s45) hdiv
    simpa [map_add, map_mul, hs0, hD] using this
  have hRQ_dvd : polyGs45 ℚ ∣ R.map (Int.castRingHom ℚ) := by
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
    have h := Polynomial.aeval_map_algebraMap ℚ s45 R
    change Polynomial.aeval s45 (R.map (Int.castRingHom ℚ)) = Polynomial.aeval s45 R at h
    change Polynomial.aeval s45 (R.map (Int.castRingHom ℚ)) = 0
    rwa [h]
  have hR_zero : R = 0 := by
    by_contra hne
    have hneQ : R.map (Int.castRingHom ℚ) ≠ 0 := fun h0 =>
      hne (Polynomial.map_injective _ Int.cast_injective (by simpa using h0))
    have hle := Polynomial.natDegree_le_of_dvd hRQ_dvd hneQ
    have hlt : R.natDegree < (polyGs45 ℤ).natDegree :=
      Polynomial.natDegree_modByMonic_lt D hmonZ
        (by intro h1; have := congrArg Polynomial.natDegree h1; simp [hdegZ] at this)
    rw [polyGs45_natDegree ℚ, Polynomial.natDegree_map_eq_of_injective Int.cast_injective] at hle
    omega
  rw [hR_zero, zero_add] at hdiv
  exact ⟨Q, hdiv.symm⟩

theorem finrank_F45 [Fact (Irreducible (polyGs45 ℚ))] : Module.finrank ℚ F45 = 10 := by
  have hne : polyGs45 ℚ ≠ 0 := (polyGs45_monic ℚ).ne_zero
  rw [(AdjoinRoot.powerBasis hne).finrank, AdjoinRoot.powerBasis_dim, polyGs45_natDegree ℚ]

end SingmastersConjecture

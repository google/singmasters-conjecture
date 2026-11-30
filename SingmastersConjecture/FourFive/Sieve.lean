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
public import SingmastersConjecture.FourFive.Sieve.Defs
public import SingmastersConjecture.FourFive.Sieve.GoodReduction
public import SingmastersConjecture.FourFive.Sieve.CantorSoundness
public import SingmastersConjecture.FourFive.Sieve.CombSoundness
public import SingmastersConjecture.FourFive.Sieve.Stage1
public import SingmastersConjecture.FourFive.Sieve.Stage2A
public import SingmastersConjecture.FourFive.Sieve.Stage2B
public import SingmastersConjecture.FourFive.Sieve.Lattice

/-!
# Refined Mordell–Weil sieve exclusion (Pillar 6)

Proves `refined_mw_sieve_exclusion` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
/-- Refined Mordell–Weil sieve exclusion (Pillar 6). -/
theorem refined_mw_sieve_exclusion :
    ∃ L : AddSubgroup (Fin 4 → ℤ),
      (∀ w ∈ L, w ≠ 0 →
        ((10 : ℤ) ^ 61 + 3) ^ 2 < (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 + (w 3) ^ 2) ∧
      (∀ (u Z W : ℤ), 3 ≤ u → 5 ≤ Z →
        5 * Z ^ 2 = u ^ 5 - 5 * u ^ 3 + 4 * u + 5 →
        W ^ 2 = 4 * Z + 5 →
        ∀ (hy : (5 * (Z : ℚ)) ^ 2 = (curvePoly45 ℚ).eval (u : ℚ))
          (hsmooth : 2 * (5 * (Z : ℚ)) ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval (u : ℚ) ≠ 0)
          (m : Fin 4 → ℤ),
          j45Point (u : ℚ) (5 * (Z : ℚ)) hy hsmooth = j45LinComb m →
          (fun i => (m i : ZMod 2)) ∈ allowedCosets45 →
          ∃ v ∈ knownVectors45, m - v ∈ L) :=
  by
  refine ⟨sieve45Lattice, sieve45_lattice_shortest_vector, ?_⟩
  intro u Z W _ _ hcurve hW hy hsmooth m hpt hmod2
  have hArith : Sieve45AllArithSound :=
    fun p hp _ _ h2 => sieve45_cantor_soundness_mod_p p hp h2
  have hComb : Sieve45CombSound := sieve45_comb_soundness
  have hgp : Sieve45ValidAtGoodPrimes m := by
    intro p hp _ _ h2
    rcases sieve45_good_reduction_mod_p p hp h2 u Z W hcurve hW hy hsmooth m hpt with
      ⟨hy_p, hs_p, hpt_p, hW_p⟩
    exact ⟨(u : ZMod p), 5 * (Z : ZMod p), (W : ZMod p), hy_p, hs_p, hpt_p, hW_p⟩
  have hs1 := sieve45_stage1_bootstrap hArith hComb m hmod2 hgp
  rcases sieve45_stage2a_scalar_cascade hArith hComb m hs1 hgp with ⟨v, hv, hdiv⟩
  let uvec : Fin 4 → ℤ := fun i => (m i - v i) / sieve45BBase
  have hmu : m - v = sieve45BBase • uvec := by
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, uvec]
    exact (Int.mul_ediv_cancel' (hdiv i)).symm
  have hcongs := sieve45_stage2b_deep_congruences hArith hComb m v uvec hv hmu hgp
  exact ⟨v, hv, uvec, hmu, hcongs⟩

end SingmastersConjecture

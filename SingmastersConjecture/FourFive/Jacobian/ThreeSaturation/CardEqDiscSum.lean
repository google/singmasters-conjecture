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
public import
  SingmastersConjecture.FourFive.Jacobian.ThreeSaturation.CardEqDiscSum.ModQMumfordDecomp
public import SingmastersConjecture.FourFive.Jacobian.ThreeSaturation.CardEqDiscSum.Deg2DiscZero
public import SingmastersConjecture.FourFive.Jacobian.ThreeSaturation.CardEqDiscSum.Deg2DiscSplit
public import SingmastersConjecture.FourFive.Jacobian.ThreeSaturation.CardEqDiscSum.QuadSumSq
public import
  SingmastersConjecture.FourFive.Jacobian.ThreeSaturation.CardEqDiscSum.Deg2DiscNonsquare

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 1000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_card_eq_disc_sum (q : ℕ) [Fact q.Prime] [Fact ((5 : ZMod q) ≠ 0)]
    (h2 : (2 : ZMod q) ≠ 0) (hsf : Squarefree (polyF45 (ZMod q)))
    (h_mum : J45MumfordRep (ZMod q)) (d : ZMod q) (hd : ¬ IsSquare d) :
    ∃ inst : Fintype (J45 (ZMod q)),
      @Fintype.card (J45 (ZMod q)) inst = discCardSum45 q d :=
by
  obtain ⟨inst, hcard⟩ := j45_mod_q_mumford_card_decomp q h2 h_mum
  refine ⟨inst, ?_⟩
  rw [hcard]
  have hpart :
      Fintype.card { t : ZMod q × ZMod q × ZMod q × ZMod q //
        t.2.2.1 ^ 2 * t.1 + 2 * t.2.2.1 * t.2.2.2 =
          5 * t.1 ^ 4 - 15 * t.1 ^ 2 * t.2.1 - 25 * t.1 ^ 2 + 5 * t.2.1 ^ 2 + 25 * t.2.1 + 20 ∧
        t.2.2.2 ^ 2 - t.2.2.1 ^ 2 * t.2.1 =
          -5 * t.1 ^ 3 * t.2.1 + 10 * t.1 * t.2.1 ^ 2 + 25 * t.1 * t.2.1 + 25 } =
      Fintype.card { t : ZMod q × ZMod q × ZMod q × ZMod q //
        t.1 ^ 2 - 4 * t.2.1 = 0 ∧
        t.2.2.1 ^ 2 * t.1 + 2 * t.2.2.1 * t.2.2.2 =
          5 * t.1 ^ 4 - 15 * t.1 ^ 2 * t.2.1 - 25 * t.1 ^ 2 + 5 * t.2.1 ^ 2 + 25 * t.2.1 + 20 ∧
        t.2.2.2 ^ 2 - t.2.2.1 ^ 2 * t.2.1 =
          -5 * t.1 ^ 3 * t.2.1 + 10 * t.1 * t.2.1 ^ 2 + 25 * t.1 * t.2.1 + 25 } +
      Fintype.card { t : ZMod q × ZMod q × ZMod q × ZMod q //
        t.1 ^ 2 - 4 * t.2.1 ≠ 0 ∧ IsSquare (t.1 ^ 2 - 4 * t.2.1) ∧
        t.2.2.1 ^ 2 * t.1 + 2 * t.2.2.1 * t.2.2.2 =
          5 * t.1 ^ 4 - 15 * t.1 ^ 2 * t.2.1 - 25 * t.1 ^ 2 + 5 * t.2.1 ^ 2 + 25 * t.2.1 + 20 ∧
        t.2.2.2 ^ 2 - t.2.2.1 ^ 2 * t.2.1 =
          -5 * t.1 ^ 3 * t.2.1 + 10 * t.1 * t.2.1 ^ 2 + 25 * t.1 * t.2.1 + 25 } +
      Fintype.card { t : ZMod q × ZMod q × ZMod q × ZMod q //
        t.1 ^ 2 - 4 * t.2.1 ≠ 0 ∧ ¬ IsSquare (t.1 ^ 2 - 4 * t.2.1) ∧
        t.2.2.1 ^ 2 * t.1 + 2 * t.2.2.1 * t.2.2.2 =
          5 * t.1 ^ 4 - 15 * t.1 ^ 2 * t.2.1 - 25 * t.1 ^ 2 + 5 * t.2.1 ^ 2 + 25 * t.2.1 + 20 ∧
        t.2.2.2 ^ 2 - t.2.2.1 ^ 2 * t.2.1 =
          -5 * t.1 ^ 3 * t.2.1 + 10 * t.1 * t.2.1 ^ 2 + 25 * t.1 * t.2.1 + 25 } := by
    simp only [Fintype.card_subtype, Finset.card_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h1 : t.2.2.1 ^ 2 * t.1 + 2 * t.2.2.1 * t.2.2.2 =
        5 * t.1 ^ 4 - 15 * t.1 ^ 2 * t.2.1 - 25 * t.1 ^ 2 + 5 * t.2.1 ^ 2 + 25 * t.2.1 + 20
    · by_cases h2' : t.2.2.2 ^ 2 - t.2.2.1 ^ 2 * t.2.1 =
          -5 * t.1 ^ 3 * t.2.1 + 10 * t.1 * t.2.1 ^ 2 + 25 * t.1 * t.2.1 + 25
      · by_cases h0 : t.1 ^ 2 - 4 * t.2.1 = 0
        · simp only [ne_eq, h1, h2', h0, and_true, not_true_eq_false, false_and,
            ↓reduceIte, add_zero]
        · by_cases hsq : IsSquare (t.1 ^ 2 - 4 * t.2.1)
          · simp only [ne_eq, h1, h2', h0, hsq, and_true, true_and, not_false_eq_true,
              not_true_eq_false, ↓reduceIte, add_zero, zero_add]
          · simp only [ne_eq, h1, h2', h0, hsq, and_true, true_and, not_false_eq_true,
              ↓reduceIte, add_zero, zero_add]
      · simp only [h2', and_false, ↓reduceIte, add_zero]
    · simp only [h1, and_false, false_and, ↓reduceIte, add_zero]
  rw [hpart, j45_deg2_disc_zero_card q h2 hsf, j45_deg2_disc_split_card q h2,
    j45_deg2_disc_nonsquare_card q h2 d hd]
  have hC :
      (∑ u : ZMod q, ∑ v ∈ Finset.Icc 1 (q / 2),
        Fintype.card { c : ZMod q × ZMod q //
          c.1 ^ 2 + d * c.2 ^ 2 = (evalF45QuadMod q d u (v : ZMod q)).1 ∧
          2 * c.1 * c.2 = (evalF45QuadMod q d u (v : ZMod q)).2 }) =
      ∑ u : ZMod q, ∑ v ∈ Finset.Icc 1 (q / 2), mumfordN2_45 q d u (v : ZMod q) :=
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      j45_quad_sum_sq_card q h2 d hd _ _
  rw [hC]
  simp only [discCardSum45, add_assoc]

end SingmastersConjecture

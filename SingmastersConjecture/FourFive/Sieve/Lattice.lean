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

/-!
# Mordell–Weil Sieve Lattice Shortest-Vector Bound (Pillar 6)

Proves `sieve45_lattice_shortest_vector`: every nonzero vector `w ∈ sieve45Lattice` satisfies
`(10^61 + 3)^2 < ‖w‖₂^2` via an explicit LLL/Gram–Schmidt certificate.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
/-- Explicit shortest-vector lower bound on `sieve45Lattice`. -/
theorem sieve45_lattice_shortest_vector : ∀ w ∈ sieve45Lattice, w ≠ 0 →
      ((10 : ℤ) ^ 61 + 3) ^ 2 < (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 + (w 3) ^ 2 :=
  by
  have sieve45_ldlt_bound (B D1 D2 D3 D4 T : ℤ)
      (MU Lmat : Fin 4 → Fin 4 → ℤ) (y u : Fin 4 → ℤ)
      (hD1 : 0 < D1) (hD2 : 0 < D2) (hD3 : 0 < D3) (hD4 : 0 < D4) (hB2 : 0 < B ^ 2)
      (hu : ∀ c : Fin 4, u c = ∑ i : Fin 4, y i * MU i c)
      (hy_ne : y 0 ≠ 0 ∨ y 1 ≠ 0 ∨ y 2 ≠ 0 ∨ y 3 ≠ 0)
      (hLdiag : Lmat 0 0 = D1 ∧ Lmat 1 1 = D2 ∧ Lmat 2 2 = D3 ∧ Lmat 3 3 = 1)
      (hLupper : Lmat 0 1 = 0 ∧ Lmat 0 2 = 0 ∧ Lmat 0 3 = 0 ∧
        Lmat 1 2 = 0 ∧ Lmat 1 3 = 0 ∧ Lmat 2 3 = 0)
      (hG : ∀ i j : Fin 4,
        (D1 * D2 * D3) * (MU i 0 * MU j 0 + MU i 1 * MU j 1 + MU i 2 * MU j 2 + MU i 3 * MU j 3) =
        (D2 * D3) * (Lmat i 0 * Lmat j 0) + D3 * (Lmat i 1 * Lmat j 1) +
        D1 * (Lmat i 2 * Lmat j 2) + (D1 * D2 * D4) * (Lmat i 3 * Lmat j 3))
      (hb0 : T < B ^ 2 * D1) (hb1 : D1 * T < B ^ 2 * D2)
      (hb2 : D2 * T < B ^ 2 * D3) (hb3 : D3 * T < B ^ 2 * D4) :
      T < B ^ 2 * ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2) := by
    let Wvec : Fin 4 → ℤ := ![D2 * D3, D3, D1, D1 * D2 * D4]
    have hGsum : ∀ i j : Fin 4,
        (D1 * D2 * D3) * (∑ c : Fin 4, MU i c * MU j c) =
        ∑ k : Fin 4, Wvec k * (Lmat i k * Lmat j k) := by
      intro i j
      rw [Fin.sum_univ_four, Fin.sum_univ_four]
      exact hG i j
    have hC_pos : 0 < D1 * D2 * D3 := mul_pos (mul_pos hD1 hD2) hD3
    have hldlt : D1 * D2 * D3 * ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2) =
        ∑ k : Fin 4, Wvec k * (∑ i : Fin 4, y i * Lmat i k) ^ 2 := by
      have h1 : (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 =
          ∑ c : Fin 4, (∑ i : Fin 4, y i * MU i c) ^ 2 := by
        rw [Fin.sum_univ_four]; simp only [hu]
      rw [h1, Finset.mul_sum]
      have hL : ∑ c : Fin 4, D1 * D2 * D3 * (∑ i : Fin 4, y i * MU i c) ^ 2 =
          ∑ i : Fin 4, ∑ j : Fin 4, (y i * y j) * ((D1 * D2 * D3) * (∑ c : Fin 4,
            MU i c * MU j c)) := by
        calc _ = ∑ c : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, (y i * y j) * ((D1 * D2 * D3) * (MU i c *
            MU j c)) := by
              apply Finset.sum_congr rfl; intro c _
              rw [sq, Finset.sum_mul, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.mul_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro j _; ring
          _ = ∑ i : Fin 4, ∑ j : Fin 4, ∑ c : Fin 4, (y i * y j) * ((D1 * D2 * D3) * (MU i c *
            MU j c)) := by
              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
              rw [Finset.mul_sum, Finset.mul_sum]
      have hR : ∑ k : Fin 4, Wvec k * (∑ i : Fin 4, y i * Lmat i k) ^ 2 =
          ∑ i : Fin 4, ∑ j : Fin 4, (y i * y j) * (∑ k : Fin 4, Wvec k * (Lmat i k * Lmat j k)) :=
            by
        calc _ = ∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, (y i * y j) * (Wvec k * (Lmat i k *
            Lmat j k)) := by
              apply Finset.sum_congr rfl; intro k _
              rw [sq, Finset.sum_mul, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.mul_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro j _; ring
          _ = ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, (y i * y j) * (Wvec k * (Lmat i k *
            Lmat j k)) := by
              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
              rw [Finset.mul_sum]
      rw [hL, hR]
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; rw [hGsum i j]
    suffices hsuff : D1 * D2 * D3 * T <
        B ^ 2 * (∑ k : Fin 4, Wvec k * (∑ i : Fin 4, y i * Lmat i k) ^ 2) by
      rw [← hldlt] at hsuff
      have hmul : D1 * D2 * D3 * T < D1 * D2 * D3 * (B ^ 2 * ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 +
          (u 3) ^ 2)) := by
        linarith
      exact lt_of_mul_lt_mul_left hmul (le_of_lt hC_pos)
    rw [Fin.sum_univ_four]
    have hw0 : 0 ≤ Wvec 0 * (∑ i : Fin 4, y i * Lmat i 0) ^ 2 :=
      mul_nonneg (mul_nonneg (le_of_lt hD2) (le_of_lt hD3)) (sq_nonneg _)
    have hw1 : 0 ≤ Wvec 1 * (∑ i : Fin 4, y i * Lmat i 1) ^ 2 :=
      mul_nonneg (le_of_lt hD3) (sq_nonneg _)
    have hw2 : 0 ≤ Wvec 2 * (∑ i : Fin 4, y i * Lmat i 2) ^ 2 :=
      mul_nonneg (le_of_lt hD1) (sq_nonneg _)
    have hw3 : 0 ≤ Wvec 3 * (∑ i : Fin 4, y i * Lmat i 3) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hD1) (le_of_lt hD2)) (le_of_lt hD4)) (sq_nonneg
        _)
    by_cases hy3 : y 3 ≠ 0
    · have hsq : 1 ≤ (y 3) ^ 2 := by have := sq_pos_of_ne_zero hy3; omega
      have hs3 : ∑ i : Fin 4, y i * Lmat i 3 = y 3 := by
        rw [Fin.sum_univ_four, hLupper.2.2.1, hLupper.2.2.2.2.1, hLupper.2.2.2.2.2,
            hLdiag.2.2.2]; ring
      have hterm : D1 * D2 * D4 ≤ Wvec 3 * (∑ i : Fin 4, y i * Lmat i 3) ^ 2 := by
        rw [hs3]; change D1 * D2 * D4 ≤ D1 * D2 * D4 * y 3 ^ 2
        exact le_mul_of_one_le_right (mul_nonneg (mul_nonneg (le_of_lt hD1) (le_of_lt hD2))
            (le_of_lt hD4)) hsq
      have hbd : D1 * D2 * D3 * T < B ^ 2 * (D1 * D2 * D4) := by
        have := mul_lt_mul_of_pos_left hb3 (mul_pos hD1 hD2); linarith
      have hsum : D1 * D2 * D4 ≤ Wvec 0 * (∑ i : Fin 4, y i * Lmat i 0) ^ 2 +
          Wvec 1 * (∑ i : Fin 4, y i * Lmat i 1) ^ 2 + Wvec 2 * (∑ i : Fin 4,
          y i * Lmat i 2) ^ 2 + Wvec 3 * (∑ i : Fin 4, y i * Lmat i 3) ^ 2 := by linarith
      exact lt_of_lt_of_le hbd (mul_le_mul_of_nonneg_left hsum (le_of_lt hB2))
    · push Not at hy3
      by_cases hy2 : y 2 ≠ 0
      · have hsq : 1 ≤ (y 2) ^ 2 := by have := sq_pos_of_ne_zero hy2; omega
        have hs2 : ∑ i : Fin 4, y i * Lmat i 2 = y 2 * D3 := by
          rw [Fin.sum_univ_four, hy3, hLupper.2.1, hLupper.2.2.2.1, hLdiag.2.2.1]; ring
        have hterm : D1 * D3 ^ 2 ≤ Wvec 2 * (∑ i : Fin 4, y i * Lmat i 2) ^ 2 := by
          rw [hs2]; change D1 * D3 ^ 2 ≤ D1 * (y 2 * D3) ^ 2
          rw [mul_pow, show D1 * (y 2 ^ 2 * D3 ^ 2) = D1 * D3 ^ 2 * y 2 ^ 2 by ring]
          exact le_mul_of_one_le_right (mul_nonneg (le_of_lt hD1) (sq_nonneg _)) hsq
        have hbd : D1 * D2 * D3 * T < B ^ 2 * (D1 * D3 ^ 2) := by
          have := mul_lt_mul_of_pos_left hb2 (mul_pos hD1 hD3); linarith
        have hsum : D1 * D3 ^ 2 ≤ Wvec 0 * (∑ i : Fin 4, y i * Lmat i 0) ^ 2 +
            Wvec 1 * (∑ i : Fin 4, y i * Lmat i 1) ^ 2 + Wvec 2 * (∑ i : Fin 4,
            y i * Lmat i 2) ^ 2 + Wvec 3 * (∑ i : Fin 4, y i * Lmat i 3) ^ 2 := by linarith
        exact lt_of_lt_of_le hbd (mul_le_mul_of_nonneg_left hsum (le_of_lt hB2))
      · push Not at hy2
        by_cases hy1 : y 1 ≠ 0
        · have hsq : 1 ≤ (y 1) ^ 2 := by have := sq_pos_of_ne_zero hy1; omega
          have hs1 : ∑ i : Fin 4, y i * Lmat i 1 = y 1 * D2 := by
            rw [Fin.sum_univ_four, hy3, hy2, hLupper.1, hLdiag.2.1]; ring
          have hterm : D3 * D2 ^ 2 ≤ Wvec 1 * (∑ i : Fin 4, y i * Lmat i 1) ^ 2 := by
            rw [hs1]; change D3 * D2 ^ 2 ≤ D3 * (y 1 * D2) ^ 2
            rw [mul_pow, show D3 * (y 1 ^ 2 * D2 ^ 2) = D3 * D2 ^ 2 * y 1 ^ 2 by ring]
            exact le_mul_of_one_le_right (mul_nonneg (le_of_lt hD3) (sq_nonneg _)) hsq
          have hbd : D1 * D2 * D3 * T < B ^ 2 * (D3 * D2 ^ 2) := by
            have := mul_lt_mul_of_pos_left hb1 (mul_pos hD2 hD3); linarith
          have hsum : D3 * D2 ^ 2 ≤ Wvec 0 * (∑ i : Fin 4, y i * Lmat i 0) ^ 2 +
              Wvec 1 * (∑ i : Fin 4, y i * Lmat i 1) ^ 2 + Wvec 2 * (∑ i : Fin 4,
              y i * Lmat i 2) ^ 2 + Wvec 3 * (∑ i : Fin 4, y i * Lmat i 3) ^ 2 := by linarith
          exact lt_of_lt_of_le hbd (mul_le_mul_of_nonneg_left hsum (le_of_lt hB2))
        · push Not at hy1
          have hy0 : y 0 ≠ 0 := by rcases hy_ne with h | h | h | h <;> tauto
          have hsq : 1 ≤ (y 0) ^ 2 := by have := sq_pos_of_ne_zero hy0; omega
          have hs0 : ∑ i : Fin 4, y i * Lmat i 0 = y 0 * D1 := by
            rw [Fin.sum_univ_four, hy3, hy2, hy1, hLdiag.1]; ring
          have hterm : D2 * D3 * D1 ^ 2 ≤ Wvec 0 * (∑ i : Fin 4, y i * Lmat i 0) ^ 2 := by
            rw [hs0]; change D2 * D3 * D1 ^ 2 ≤ D2 * D3 * (y 0 * D1) ^ 2
            rw [mul_pow, show D2 * D3 * (y 0 ^ 2 * D1 ^ 2) = D2 * D3 * D1 ^ 2 * y 0 ^ 2 by ring]
            exact le_mul_of_one_le_right (mul_nonneg (mul_nonneg (le_of_lt hD2) (le_of_lt hD3))
                (sq_nonneg _)) hsq
          have hbd : D1 * D2 * D3 * T < B ^ 2 * (D2 * D3 * D1 ^ 2) := by
            have := mul_lt_mul_of_pos_left hb0 hC_pos; linarith
          have hsum : D2 * D3 * D1 ^ 2 ≤ Wvec 0 * (∑ i : Fin 4, y i * Lmat i 0) ^ 2 +
              Wvec 1 * (∑ i : Fin 4, y i * Lmat i 1) ^ 2 + Wvec 2 * (∑ i : Fin 4,
              y i * Lmat i 2) ^ 2 + Wvec 3 * (∑ i : Fin 4, y i * Lmat i 3) ^ 2 := by linarith
          exact lt_of_lt_of_le hbd (mul_le_mul_of_nonneg_left hsum (le_of_lt hB2))
  rintro w ⟨u, rfl, hcongs⟩ hw_ne
  have hu_ne : u ≠ 0 := fun h0 => hw_ne (by simp [h0])
  let Q : ℤ := (((644134084282803657443014254764008111135964) * 10 ^ 50 +
      22103866598732538324745853802681983587044837687754) * 10 ^ 50 +
      49241942252638499326621173282648581931188486431953)
  have hQ_pos : (0 : ℤ) < Q := by norm_num [Q]
  let MU : Fin 4 → Fin 4 → ℤ := fun i j => match i, j with
    | 0, 0 => 871873494983315848259821388998787
    | 0, 1 => -10415370012213421141648640383141577
    | 0, 2 => -106856059027538338922124913515542766
    | 0, 3 => -123880944665710331794913494592732063
    | 1, 0 => -297663132035573545622746156975424755
    | 1, 1 => 16592147517155338635489571093299989
    | 1, 2 => -41637509289051290964566218052801179
    | 1, 3 => -20336943106804634809904305914506653
    | 2, 0 => 19865661788399154721309569093151070
    | 2, 1 => -327948327679877293761806466720003433
    | 2, 2 => 43385531264116634506024877161285117
    | 2, 3 => -70050957143411537574495871890374300
    | 3, 0 => -79706511552001972862274611739741015
    | 3, 1 => 144062782347486273811150961590689418
    | 3, 2 => 273422027950687533756996436309321810
    | 3, 3 => -247165756113093553921013529438491904
  let Adj : Fin 4 → Fin 4 → ℤ := fun i j => match i, j with
    | 0, 0 => (((588579) * 10 ^ 50 + 37494537387395034705098341642818842247138411311433) *
      10 ^ 50 + 30557816854671398545182645471103880795259903641684)
    | 0, 1 => -(((2153453) * 10 ^ 50 + 52493641735625998336847107962496280638756617844516) *
      10 ^ 50 + 32394492672624503376458869717758193561264012650516)
    | 0, 2 => -(((159535) * 10 ^ 50 + 126338973591758397038325214218822610703913913786) * 10 ^ 50 +
      18223983267607058948846084258184143124917510367030)
    | 0, 3 => -(((72597) * 10 ^ 50 + 14252090945181618355267335434153095558125204333562) *
      10 ^ 50 + 66208742819332946303201915376080783072785029542811)
    | 1, 0 => (((312703) * 10 ^ 50 + 75114257680436562740805189513888225642460589931088) *
      10 ^ 50 + 25058908198241653592542637513017122357007252198895)
    | 1, 1 => -(((221523) * 10 ^ 50 + 70298042902314388537386079180465770014388947115171) *
      10 ^ 50 + 37041892714493880493663789767460232888860011393561)
    | 1, 2 => -(((1819575) * 10 ^ 50 + 3551780063921657081495136568449098317494154008007) *
      10 ^ 50 + 85580804479250428729175062479421099588693067236257)
    | 1, 3 => (((377196) * 10 ^ 50 + 47393989542563331348310732185919134319866502313690) *
      10 ^ 50 + 16626573368352185288612536185945448269212444097062)
    | 2, 0 => -(((2648428) * 10 ^ 50 + 63017075813386572275312125473230215221269627376466) *
      10 ^ 50 + 83910062001440843305932397353979046608196929136285)
    | 2, 1 => -(((285384) * 10 ^ 50 + 9422160296302473560547670547153818039125588392285) *
      10 ^ 50 + 94935714472924462191040344187071789067801216950529)
    | 2, 2 => (((589682) * 10 ^ 50 + 86837417818379080807665928388884775152339348198663) *
      10 ^ 50 + 30510609226650806375386567907428387259260431786616)
    | 2, 3 => (((1183763) * 10 ^ 50 + 62459562899858489454240554983361308228744722831065) *
      10 ^ 50 + 53463534768441130230056159202269722095006111031348)
    | 3, 0 => -(((2937313) * 10 ^ 50 + 70667713722701084881652750730328952482174031358237) *
      10 ^ 50 + 70379401980605867521286867290208234811221106744250)
    | 3, 1 => (((249632) * 10 ^ 50 + 67743122376179136574604934537909625083115431250143) *
      10 ^ 50 + 35323532317658404759192818231529030954066430136013)
    | 3, 2 => -(((356783) * 10 ^ 50 + 96374041145307978115358733672575579402897303732832) *
      10 ^ 50 + 61392660209081252948230220264039673588048275619479)
    | 3, 3 => -(((1053303) * 10 ^ 50 + 65751014841485274866245443665413541455531886334472) *
      10 ^ 50 + 2536763682926906721775519213069416109853214135073)
  let z : Fin 4 → ℤ := fun r =>
    u 0 * Adj 0 r + u 1 * Adj 1 r + u 2 * Adj 2 r + u 3 * Adj 3 r
  have hadj_prop : ∀ t ∈ sieve45Congs, ∀ r : Fin 4,
      (t.1 : ℤ) ∣ (Adj 1 r - Adj 0 r * (t.2.1 : ℤ)) ∧
      (t.1 : ℤ) ∣ (Adj 2 r - Adj 0 r * (t.2.2.1 : ℤ)) ∧
      (t.1 : ℤ) ∣ (Adj 3 r - Adj 0 r * (t.2.2.2 : ℤ)) := by
    have hdec : sieve45Congs.all (fun t =>
        let q : ℤ := (t.1 : ℤ)
        let c1 : ℤ := (t.2.1 : ℤ)
        let c2 : ℤ := (t.2.2.1 : ℤ)
        let c3 : ℤ := (t.2.2.2 : ℤ)
        ((((((312703) * 10 ^ 50 + 75114257680436562740805189513888225642460589931088) * 10 ^ 50 +
          25058908198241653592542637513017122357007252198895)) - ((((588579) * 10 ^ 50 +
          37494537387395034705098341642818842247138411311433) * 10 ^ 50 +
          30557816854671398545182645471103880795259903641684)) * c1) % q == 0) && (((-(((2648428) *
          10 ^ 50 + 63017075813386572275312125473230215221269627376466) * 10 ^ 50 +
          83910062001440843305932397353979046608196929136285)) - ((((588579) * 10 ^ 50 +
          37494537387395034705098341642818842247138411311433) * 10 ^ 50 +
          30557816854671398545182645471103880795259903641684)) * c2) % q == 0) && (((-(((2937313) *
          10 ^ 50 + 70667713722701084881652750730328952482174031358237) * 10 ^ 50 +
          70379401980605867521286867290208234811221106744250)) - ((((588579) * 10 ^ 50 +
          37494537387395034705098341642818842247138411311433) * 10 ^ 50 +
          30557816854671398545182645471103880795259903641684)) * c3) % q == 0) &&
        (((-(((221523) * 10 ^ 50 + 70298042902314388537386079180465770014388947115171) * 10 ^ 50 +
          37041892714493880493663789767460232888860011393561)) - (-(((2153453) * 10 ^ 50 +
          52493641735625998336847107962496280638756617844516) * 10 ^ 50 +
          32394492672624503376458869717758193561264012650516)) * c1) % q == 0) && (((-(((285384) *
          10 ^ 50 + 9422160296302473560547670547153818039125588392285) * 10 ^ 50 +
          94935714472924462191040344187071789067801216950529)) - (-(((2153453) * 10 ^ 50 +
          52493641735625998336847107962496280638756617844516) * 10 ^ 50 +
          32394492672624503376458869717758193561264012650516)) * c2) % q == 0) && ((((((249632) *
          10 ^ 50 + 67743122376179136574604934537909625083115431250143) * 10 ^ 50 +
          35323532317658404759192818231529030954066430136013)) - (-(((2153453) * 10 ^ 50 +
          52493641735625998336847107962496280638756617844516) * 10 ^ 50 +
          32394492672624503376458869717758193561264012650516)) * c3) % q == 0) &&
        (((-(((1819575) * 10 ^ 50 + 3551780063921657081495136568449098317494154008007) * 10 ^ 50 +
          85580804479250428729175062479421099588693067236257)) - (-(((159535) * 10 ^ 50 +
          126338973591758397038325214218822610703913913786) * 10 ^ 50 +
          18223983267607058948846084258184143124917510367030)) * c1) % q == 0) && ((((((589682) *
          10 ^ 50 + 86837417818379080807665928388884775152339348198663) * 10 ^ 50 +
          30510609226650806375386567907428387259260431786616)) - (-(((159535) * 10 ^ 50 +
          126338973591758397038325214218822610703913913786) * 10 ^ 50 +
          18223983267607058948846084258184143124917510367030)) * c2) % q == 0) && (((-(((356783) *
          10 ^ 50 + 96374041145307978115358733672575579402897303732832) * 10 ^ 50 +
          61392660209081252948230220264039673588048275619479)) - (-(((159535) * 10 ^ 50 +
          126338973591758397038325214218822610703913913786) * 10 ^ 50 +
          18223983267607058948846084258184143124917510367030)) * c3) % q == 0) &&
        ((((((377196) * 10 ^ 50 + 47393989542563331348310732185919134319866502313690) * 10 ^ 50 +
          16626573368352185288612536185945448269212444097062)) - (-(((72597) * 10 ^ 50 +
          14252090945181618355267335434153095558125204333562) * 10 ^ 50 +
          66208742819332946303201915376080783072785029542811)) * c1) % q == 0) && ((((((1183763) *
          10 ^ 50 + 62459562899858489454240554983361308228744722831065) * 10 ^ 50 +
          53463534768441130230056159202269722095006111031348)) - (-(((72597) * 10 ^ 50 +
          14252090945181618355267335434153095558125204333562) * 10 ^ 50 +
          66208742819332946303201915376080783072785029542811)) * c2) % q == 0) && (((-(((1053303) *
          10 ^ 50 + 65751014841485274866245443665413541455531886334472) * 10 ^ 50 +
          2536763682926906721775519213069416109853214135073)) - (-(((72597) * 10 ^ 50 +
          14252090945181618355267335434153095558125204333562) * 10 ^ 50 +
          66208742819332946303201915376080783072785029542811)) * c3) % q == 0)) = true := by
      rfl
    intro t ht r
    have h1 := List.all_eq_true.mp hdec t ht
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    fin_cases r
    · exact ⟨Int.dvd_of_emod_eq_zero h1.1.1.1.1.1.1.1.1.1.1.1,
        Int.dvd_of_emod_eq_zero h1.1.1.1.1.1.1.1.1.1.1.2,
        Int.dvd_of_emod_eq_zero h1.1.1.1.1.1.1.1.1.1.2⟩
    · exact ⟨Int.dvd_of_emod_eq_zero h1.1.1.1.1.1.1.1.1.2,
        Int.dvd_of_emod_eq_zero h1.1.1.1.1.1.1.1.2, Int.dvd_of_emod_eq_zero h1.1.1.1.1.1.1.2⟩
    · exact ⟨Int.dvd_of_emod_eq_zero h1.1.1.1.1.1.2, Int.dvd_of_emod_eq_zero h1.1.1.1.1.2,
        Int.dvd_of_emod_eq_zero h1.1.1.1.2⟩
    · exact ⟨Int.dvd_of_emod_eq_zero h1.1.1.2, Int.dvd_of_emod_eq_zero h1.1.2,
        Int.dvd_of_emod_eq_zero h1.2⟩
  have hQ_eq_prod : Q = ((sieve45Congs.map Prod.fst).prod : ℤ) := by
    have hQn : ((((644134084282803657443014254764008111135964) * 10 ^ 50 +
        22103866598732538324745853802681983587044837687754) * 10 ^ 50 +
        49241942252638499326621173282648581931188486431953) : ℕ) =
        (sieve45Congs.map Prod.fst).prod := by rfl
    exact congrArg (Nat.cast : ℕ → ℤ) hQn
  have hqs_coprime : (sieve45Congs.map Prod.fst).Pairwise Nat.Coprime := by
    have hprimes : ∀ q ∈ sieve45Congs.map Prod.fst, Nat.Prime q := by
      intro q hq
      simp only [sieve45Congs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          | rfl | rfl | rfl <;> norm_num
    have hpw_bool : ((sieve45Congs.map Prod.fst).tails.all fun l =>
        match l with | [] => true | a :: tl => tl.all (fun b => a != b)) = true := by rfl
    have hpw_sound : ∀ l : List ℕ, (l.tails.all fun s =>
        match s with | [] => true | a :: tl => tl.all (fun b => a != b)) = true →
          l.Pairwise (· ≠ ·) := by
      intro l
      induction l with
      | nil => intro _; exact List.Pairwise.nil
      | cons a tl ih =>
        intro h
        simp only [List.tails, List.all_cons, Bool.and_eq_true] at h
        rw [List.pairwise_cons]
        exact ⟨fun b hb => bne_iff_ne.mp (List.all_eq_true.mp h.1 b hb), ih h.2⟩
    have hnodup := hpw_sound _ hpw_bool
    have hpw : ∀ l : List ℕ, (∀ q ∈ l, Nat.Prime q) → l.Pairwise (· ≠ ·) →
        l.Pairwise Nat.Coprime := by
      intro l hp hnd
      induction l with
      | nil => exact List.Pairwise.nil
      | cons a tl ih =>
        rw [List.pairwise_cons] at hnd ⊢
        refine ⟨fun b hb => ?_, ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) hnd.2⟩
        have ha : Nat.Prime a := hp a List.mem_cons_self
        have hb' : Nat.Prime b := hp b (List.mem_cons_of_mem _ hb)
        exact ha.coprime_iff_not_dvd.mpr fun hd => hnd.1 b hb ((hb'.dvd_iff_eq ha.ne_one).mp
            hd).symm
    exact hpw _ hprimes hnodup
  have hprod_dvd : ∀ (l : List ℕ) (x : ℤ), l.Pairwise Nat.Coprime →
      (∀ q ∈ l, (q : ℤ) ∣ x) → ((l.prod : ℕ) : ℤ) ∣ x := by
    intro l x hpw hdiv
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.prod_cons, Nat.cast_mul]
      rw [List.pairwise_cons] at hpw
      have ha : (a : ℤ) ∣ x := hdiv a List.mem_cons_self
      have ht : ((t.prod : ℕ) : ℤ) ∣ x := ih hpw.2 (fun q hq => hdiv q (List.mem_cons_of_mem _ hq))
      have hcop_list : ∀ l' : List ℕ, (∀ b ∈ l', Nat.Coprime a b) → Nat.Coprime a l'.prod := by
        intro l'; induction l' with
        | nil => intro _; simp
        | cons b tl ihl =>
          intro h; simp only [List.prod_cons]
          exact (h b List.mem_cons_self).mul_right (ihl (fun c hc => h c (List.mem_cons_of_mem _
              hc)))
      exact (Nat.isCoprime_iff_coprime.mpr (hcop_list t hpw.1)).mul_dvd ha ht
  have hz_dvd : ∀ r : Fin 4, Q ∣ z r := by
    intro r; rw [hQ_eq_prod]
    apply hprod_dvd (sieve45Congs.map Prod.fst) (z r) hqs_coprime
    intro q hq; rcases List.mem_map.mp hq with ⟨t, ht, rfl⟩
    rcases hadj_prop t ht r with ⟨h1, h2, h3⟩
    have hc := hcongs t ht
    have hcomb : (t.1 : ℤ) ∣
        (Adj 0 r * (u 0 + (t.2.1 : ℤ) * u 1 + (t.2.2.1 : ℤ) * u 2 + (t.2.2.2 : ℤ) * u 3) +
         u 1 * (Adj 1 r - Adj 0 r * (t.2.1 : ℤ)) +
         u 2 * (Adj 2 r - Adj 0 r * (t.2.2.1 : ℤ)) +
         u 3 * (Adj 3 r - Adj 0 r * (t.2.2.2 : ℤ))) :=
      dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right hc _) (dvd_mul_of_dvd_right h1 _))
        (dvd_mul_of_dvd_right h2 _)) (dvd_mul_of_dvd_right h3 _)
    convert hcomb using 1; dsimp only [z]; ring
  let y : Fin 4 → ℤ := fun r => z r / Q
  have hyQ : ∀ r : Fin 4, Q * y r = z r := fun r => Int.mul_ediv_cancel' (hz_dvd r)
  have hadj_M : ∀ i c : Fin 4,
      Adj i 0 * MU 0 c + Adj i 1 * MU 1 c + Adj i 2 * MU 2 c + Adj i 3 * MU 3 c =
      if i = c then Q else 0 := by
    intro i c; fin_cases i <;> fin_cases c <;> rfl
  have hu_eq : ∀ c : Fin 4, u c = ∑ i : Fin 4, y i * MU i c := by
    intro c; rw [Fin.sum_univ_four]
    apply mul_left_cancel₀ (ne_of_gt hQ_pos)
    calc Q * u c
        = u 0 * (if (0 : Fin 4) = c then Q else 0) +
          u 1 * (if (1 : Fin 4) = c then Q else 0) +
          u 2 * (if (2 : Fin 4) = c then Q else 0) +
          u 3 * (if (3 : Fin 4) = c then Q else 0) := by fin_cases c <;> simp <;> ring
      _ = u 0 * (Adj 0 0 * MU 0 c + Adj 0 1 * MU 1 c + Adj 0 2 * MU 2 c + Adj 0 3 * MU 3 c) +
          u 1 * (Adj 1 0 * MU 0 c + Adj 1 1 * MU 1 c + Adj 1 2 * MU 2 c + Adj 1 3 * MU 3 c) +
          u 2 * (Adj 2 0 * MU 0 c + Adj 2 1 * MU 1 c + Adj 2 2 * MU 2 c + Adj 2 3 * MU 3 c) +
          u 3 * (Adj 3 0 * MU 0 c + Adj 3 1 * MU 1 c + Adj 3 2 * MU 2 c + Adj 3 3 * MU 3 c) := by
          rw [hadj_M 0 c, hadj_M 1 c, hadj_M 2 c, hadj_M 3 c]
      _ = z 0 * MU 0 c + z 1 * MU 1 c + z 2 * MU 2 c + z 3 * MU 3 c := by dsimp only [z]; ring
      _ = Q * (y 0 * MU 0 c + y 1 * MU 1 c + y 2 * MU 2 c + y 3 * MU 3 c) := by
          rw [← hyQ 0, ← hyQ 1, ← hyQ 2, ← hyQ 3]; ring
  have hy_ne : y 0 ≠ 0 ∨ y 1 ≠ 0 ∨ y 2 ≠ 0 ∨ y 3 ≠ 0 := by
    by_contra h; push Not at h; rcases h with ⟨h0, h1, h2, h3⟩
    apply hu_ne; ext c; rw [hu_eq c, Fin.sum_univ_four, h0, h1, h2, h3]; simp
  let D1 : ℤ := ((268739458980481118703) * 10 ^ 50 +
      38930807834106322412476517664549295292940396685023)
  let D2 : ℤ := (((240350300192336340385441792125391949656398) * 10 ^ 50 +
      70255930692938664579392877486722626426895887357123) * 10 ^ 50 +
      63468155748171470978009466994263018963476919697483)
  let D3 : ℤ := (((((2658292438894) * 10 ^ 50 +
      92873953349575773758271325541096331451422899547617) * 10 ^ 50 +
      98799303123260572148001639485453248974252407090554) * 10 ^ 50 +
      40994509994985742488909614396015131489079556693585) * 10 ^ 50 +
      9934961932156336459251971859266194629039886225998)
  let D4 : ℤ := ((((((4149087185348460057577894470458597) * 10 ^ 50 +
      53567312987488964983910769813125384793822563659149) * 10 ^ 50 +
      960415492606135433266752342718503750938118035310) * 10 ^ 50 +
      45700477275095964149482606892780990177907085497840) * 10 ^ 50 +
      76999706837021535369222066858502340152063711642943) * 10 ^ 50 +
      45976145941429803917615908534280817516372899394209)
  let Lmat : Fin 4 → Fin 4 → ℤ := fun i j => match i, j with
    | 0, 0 => ((268739458980481118703) * 10 ^ 50 +
      38930807834106322412476517664549295292940396685023)
    | 0, 1 => 0
    | 0, 2 => 0
    | 0, 3 => 0
    | 1, 0 => ((65362419230903679718) * 10 ^ 50 +
      37667442668378426950629470651706799310687505321415)
    | 1, 1 => (((240350300192336340385441792125391949656398) * 10 ^ 50 +
      70255930692938664579392877486722626426895887357123) * 10 ^ 50 +
      63468155748171470978009466994263018963476919697483)
    | 1, 2 => 0
    | 1, 3 => 0
    | 2, 0 => ((74749953776095961213) * 10 ^ 50 +
      34711451243491575407430858545780293578669351153209)
    | 2, 1 => -(((36426404833535934942730347085935005767807) * 10 ^ 50 +
      26115473647635524878273310965300446058147218729507) * 10 ^ 50 +
      64293818134120212980342162474403194769675182828725)
    | 2, 2 => (((((2658292438894) * 10 ^ 50 + 92873953349575773758271325541096331451422899547617) *
      10 ^ 50 + 98799303123260572148001639485453248974252407090554) * 10 ^ 50 +
      40994509994985742488909614396015131489079556693585) * 10 ^ 50 +
      9934961932156336459251971859266194629039886225998)
    | 2, 3 => 0
    | 3, 0 => -((1676341797611164838) * 10 ^ 50 +
      49487174511724806590475033451969236890235303689499)
    | 3, 1 => (((53207070406188988084234078478527669064613) * 10 ^ 50 +
      8909262421477888266649726206597651056043926932654) * 10 ^ 50 +
      35271343162500121248644161391787976055954433805212)
    | 3, 2 => -(((((399091481334) * 10 ^ 50 + 72531880296093575825729661878173204922347074933797) *
      10 ^ 50 + 41962322296556347242231007939161310792143307281232) * 10 ^ 50 +
      19849673118844846147758904218450890314206178895275) * 10 ^ 50 +
      78989681337756639416235162972173561396953793069731)
    | 3, 3 => 1
  have hB_sq : (sieve45BBase • u) 0 ^ 2 + (sieve45BBase • u) 1 ^ 2 +
      (sieve45BBase • u) 2 ^ 2 + (sieve45BBase • u) 3 ^ 2 =
      sieve45BBase ^ 2 * ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2) := by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hB_sq]
  exact sieve45_ldlt_bound sieve45BBase D1 D2 D3 D4 (((10 : ℤ) ^ 61 + 3) ^ 2) MU Lmat y u
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hu_eq hy_ne (by decide) (by decide)
    (fun i j => by fin_cases i <;> fin_cases j <;> rfl)
    (by decide) (by decide) (by decide) (by decide)

end SingmastersConjecture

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

private theorem quad_sum_comm (y : Fin 4 → ℤ) (W : Fin 4 → ℤ) (A : Fin 4 → Fin 4 → ℤ) :
    ∑ c : Fin 4, W c * (∑ i : Fin 4, y i * A i c) ^ 2 =
    ∑ i : Fin 4, ∑ j : Fin 4, (y i * y j) * ∑ c : Fin 4, W c * (A i c * A j c) := by
  calc _ = ∑ c : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
          (y i * y j) * (W c * (A i c * A j c)) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i : Fin 4, ∑ j : Fin 4, ∑ c : Fin 4,
          (y i * y j) * (W c * (A i c * A j c)) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]

private theorem sieve45_ldlt_bound (B D1 D2 D3 D4 T : ℤ) (MU Lmat : Fin 4 → Fin 4 → ℤ)
    (y u : Fin 4 → ℤ) (hD1 : 0 < D1) (hD2 : 0 < D2) (hD3 : 0 < D3) (hD4 : 0 < D4)
    (hB2 : 0 < B ^ 2) (hu : ∀ c : Fin 4, u c = ∑ i : Fin 4, y i * MU i c)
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
  let diag : Fin 4 → ℤ := ![D1, D2, D3, 1]
  let lb : Fin 4 → ℤ := ![D2 * D3 * D1 ^ 2, D3 * D2 ^ 2, D1 * D3 ^ 2, D1 * D2 * D4]
  have hC_pos : 0 < D1 * D2 * D3 := mul_pos (mul_pos hD1 hD2) hD3
  have hldlt : D1 * D2 * D3 * ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2) =
      ∑ k : Fin 4, Wvec k * (∑ i : Fin 4, y i * Lmat i k) ^ 2 := by
    have h1 : (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 =
        ∑ c : Fin 4, (∑ i : Fin 4, y i * MU i c) ^ 2 := by
      rw [Fin.sum_univ_four]; simp only [hu]
    rw [h1, Finset.mul_sum]
    have hL := quad_sum_comm y (fun _ => D1 * D2 * D3) MU
    have hR := quad_sum_comm y Wvec Lmat
    rw [hL, hR]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1; rw [Fin.sum_univ_four, Fin.sum_univ_four]
    simpa only [mul_add, Wvec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      using hG i j
  suffices hsuff : D1 * D2 * D3 * T <
      B ^ 2 * (∑ k : Fin 4, Wvec k * (∑ i : Fin 4, y i * Lmat i k) ^ 2) by
    rw [← hldlt] at hsuff
    exact lt_of_mul_lt_mul_left (by linarith) (le_of_lt hC_pos)
  have hWnn : ∀ k : Fin 4, 0 ≤ Wvec k := by
    intro k; fin_cases k <;> (dsimp [Wvec]; positivity)
  have hstep : ∀ k : Fin 4, y k ≠ 0 → (∀ j : Fin 4, k < j → y j = 0) →
      D1 * D2 * D3 * T <
        B ^ 2 * ∑ m : Fin 4, Wvec m * (∑ i : Fin 4, y i * Lmat i m) ^ 2 := by
    intro k hynz hzero
    have hsq : 1 ≤ y k ^ 2 := by have := sq_pos_of_ne_zero hynz; omega
    have hsk : ∑ i : Fin 4, y i * Lmat i k = y k * diag k := by
      fin_cases k <;> dsimp
      · rw [Fin.sum_univ_four, hzero 1 (by decide), hzero 2 (by decide), hzero 3 (by decide),
          hLdiag.1]; simp [diag]
      · rw [Fin.sum_univ_four, hzero 2 (by decide), hzero 3 (by decide), hLupper.1,
          hLdiag.2.1]; simp [diag]
      · rw [Fin.sum_univ_four, hzero 3 (by decide), hLupper.2.1, hLupper.2.2.2.1,
          hLdiag.2.2.1]; simp [diag]
      · rw [Fin.sum_univ_four, hLupper.2.2.1, hLupper.2.2.2.2.1, hLupper.2.2.2.2.2,
          hLdiag.2.2.2]; simp [diag]
    have hlb : lb k = Wvec k * diag k ^ 2 := by fin_cases k <;> simp [lb, Wvec, diag]
    have hterm : lb k ≤ Wvec k * (∑ i : Fin 4, y i * Lmat i k) ^ 2 := by
      rw [hsk, mul_pow, ← mul_assoc, mul_right_comm (Wvec k), ← hlb]
      exact le_mul_of_one_le_right (by rw [hlb]; exact mul_nonneg (hWnn k) (sq_nonneg _)) hsq
    have hsum : lb k ≤ ∑ m : Fin 4, Wvec m * (∑ i : Fin 4, y i * Lmat i m) ^ 2 :=
      hterm.trans (Finset.single_le_sum (fun m _ => mul_nonneg (hWnn m) (sq_nonneg _))
        (Finset.mem_univ k))
    have hbd : D1 * D2 * D3 * T < B ^ 2 * lb k := by
      fin_cases k <;> dsimp [lb]
      · have := mul_lt_mul_of_pos_left hb0 hC_pos; linarith
      · have := mul_lt_mul_of_pos_left hb1 (mul_pos hD2 hD3); linarith
      · have := mul_lt_mul_of_pos_left hb2 (mul_pos hD1 hD3); linarith
      · have := mul_lt_mul_of_pos_left hb3 (mul_pos hD1 hD2); linarith
    exact lt_of_lt_of_le hbd (mul_le_mul_of_nonneg_left hsum (le_of_lt hB2))
  by_cases hy3 : y 3 ≠ 0
  · exact hstep 3 hy3 (fun j hj => by fin_cases j <;> simp at hj)
  · by_cases hy2 : y 2 ≠ 0
    · exact hstep 2 hy2 (fun j hj => by
        fin_cases j <;> simp_all)
    · by_cases hy1 : y 1 ≠ 0
      · exact hstep 1 hy1 (fun j hj => by
          fin_cases j <;> simp_all)
      · exact hstep 0 (by rcases hy_ne with h | h | h | h <;> tauto) (fun j hj => by
          fin_cases j <;> simp_all)

private theorem pairwise_coprime_of_bool {l : List ℕ}
    (h : (l.tails.all fun s =>
      match s with | [] => true | a :: tl => tl.all (fun b => Nat.gcd a b == 1)) = true) :
    l.Pairwise Nat.Coprime := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a tl ih =>
    simp only [List.tails, List.all_cons, Bool.and_eq_true] at h
    exact List.pairwise_cons.mpr
      ⟨fun b hb => beq_iff_eq.mp (List.all_eq_true.mp h.1 b hb), ih h.2⟩

private theorem prod_dvd_of_coprime {l : List ℕ} {x : ℤ}
    (hpw : l.Pairwise Nat.Coprime) (hdiv : ∀ q ∈ l, (q : ℤ) ∣ x) :
    ((l.prod : ℕ) : ℤ) ∣ x := by
  have hcop : ∀ (a : ℕ) (t : List ℕ), (∀ b ∈ t, Nat.Coprime a b) → Nat.Coprime a t.prod := by
    intro a t ht; induction t with
    | nil => simp
    | cons b tl iht =>
      exact (ht b List.mem_cons_self).mul_right (iht fun c hc => ht c (List.mem_cons_of_mem _ hc))
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.prod_cons, Nat.cast_mul]
    rw [List.pairwise_cons] at hpw
    exact (Nat.isCoprime_iff_coprime.mpr (hcop a t hpw.1)).mul_dvd
      (hdiv a List.mem_cons_self) (ih hpw.2 fun q hq => hdiv q (List.mem_cons_of_mem _ hq))

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
/-- Explicit shortest-vector lower bound on `sieve45Lattice`. -/
theorem sieve45_lattice_shortest_vector : ∀ w ∈ sieve45Lattice, w ≠ 0 →
      ((10 : ℤ) ^ 61 + 3) ^ 2 < (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 + (w 3) ^ 2 := by
  rintro w ⟨u, rfl, hcongs⟩ hw_ne
  have hu_ne : u ≠ 0 := fun h0 => hw_ne (by simp [h0])
  let P : ℤ := 10 ^ 50
  let Q : ℤ := (644134084282803657443014254764008111135964 * P +
      22103866598732538324745853802681983587044837687754) * P +
      49241942252638499326621173282648581931188486431953
  have hQ_pos : (0 : ℤ) < Q := by norm_num [Q, P]
  let MU : Fin 4 → Fin 4 → ℤ :=
    ![![871873494983315848259821388998787, -10415370012213421141648640383141577,
        -106856059027538338922124913515542766, -123880944665710331794913494592732063],
      ![-297663132035573545622746156975424755, 16592147517155338635489571093299989,
        -41637509289051290964566218052801179, -20336943106804634809904305914506653],
      ![19865661788399154721309569093151070, -327948327679877293761806466720003433,
        43385531264116634506024877161285117, -70050957143411537574495871890374300],
      ![-79706511552001972862274611739741015, 144062782347486273811150961590689418,
        273422027950687533756996436309321810, -247165756113093553921013529438491904]]
  let Adj : Fin 4 → Fin 4 → ℤ :=
    ![![(588579 * P + 37494537387395034705098341642818842247138411311433) * P +
          30557816854671398545182645471103880795259903641684,
        -((2153453 * P + 52493641735625998336847107962496280638756617844516) * P +
          32394492672624503376458869717758193561264012650516),
        -((159535 * P + 126338973591758397038325214218822610703913913786) * P +
          18223983267607058948846084258184143124917510367030),
        -((72597 * P + 14252090945181618355267335434153095558125204333562) * P +
          66208742819332946303201915376080783072785029542811)],
      ![(312703 * P + 75114257680436562740805189513888225642460589931088) * P +
          25058908198241653592542637513017122357007252198895,
        -((221523 * P + 70298042902314388537386079180465770014388947115171) * P +
          37041892714493880493663789767460232888860011393561),
        -((1819575 * P + 3551780063921657081495136568449098317494154008007) * P +
          85580804479250428729175062479421099588693067236257),
        (377196 * P + 47393989542563331348310732185919134319866502313690) * P +
          16626573368352185288612536185945448269212444097062],
      ![-((2648428 * P + 63017075813386572275312125473230215221269627376466) * P +
          83910062001440843305932397353979046608196929136285),
        -((285384 * P + 9422160296302473560547670547153818039125588392285) * P +
          94935714472924462191040344187071789067801216950529),
        (589682 * P + 86837417818379080807665928388884775152339348198663) * P +
          30510609226650806375386567907428387259260431786616,
        (1183763 * P + 62459562899858489454240554983361308228744722831065) * P +
          53463534768441130230056159202269722095006111031348],
      ![-((2937313 * P + 70667713722701084881652750730328952482174031358237) * P +
          70379401980605867521286867290208234811221106744250),
        (249632 * P + 67743122376179136574604934537909625083115431250143) * P +
          35323532317658404759192818231529030954066430136013,
        -((356783 * P + 96374041145307978115358733672575579402897303732832) * P +
          61392660209081252948230220264039673588048275619479),
        -((1053303 * P + 65751014841485274866245443665413541455531886334472) * P +
          2536763682926906721775519213069416109853214135073)]]
  let z : Fin 4 → ℤ := fun r => u 0 * Adj 0 r + u 1 * Adj 1 r + u 2 * Adj 2 r + u 3 * Adj 3 r
  have hadj_prop : ∀ t ∈ sieve45Congs, ∀ r : Fin 4,
      (t.1 : ℤ) ∣ (Adj 1 r - Adj 0 r * t.2.1) ∧ (t.1 : ℤ) ∣ (Adj 2 r - Adj 0 r * t.2.2.1) ∧
      (t.1 : ℤ) ∣ (Adj 3 r - Adj 0 r * t.2.2.2) := by
    have hdec : sieve45Congs.all (fun t => (List.finRange 4).all fun r =>
        (Adj 1 r - Adj 0 r * t.2.1) % t.1 == 0 &&
        (Adj 2 r - Adj 0 r * t.2.2.1) % t.1 == 0 &&
        (Adj 3 r - Adj 0 r * t.2.2.2) % t.1 == 0) = true := by rfl
    intro t ht r
    have hr := List.all_eq_true.mp (List.all_eq_true.mp hdec t ht) r (List.mem_finRange r)
    simp only [Bool.and_eq_true, beq_iff_eq] at hr
    exact ⟨Int.dvd_of_emod_eq_zero hr.1.1, Int.dvd_of_emod_eq_zero hr.1.2,
      Int.dvd_of_emod_eq_zero hr.2⟩
  have hQ_eq_prod : Q = ((sieve45Congs.map Prod.fst).prod : ℤ) := by
    exact congrArg (Nat.cast : ℕ → ℤ)
      (by rfl : (((644134084282803657443014254764008111135964 * 10 ^ 50 +
        22103866598732538324745853802681983587044837687754) * 10 ^ 50 +
        49241942252638499326621173282648581931188486431953 : ℕ) =
        (sieve45Congs.map Prod.fst).prod))
  have hqs_coprime : (sieve45Congs.map Prod.fst).Pairwise Nat.Coprime :=
    pairwise_coprime_of_bool (by rfl)
  have hz_dvd : ∀ r : Fin 4, Q ∣ z r := by
    intro r; rw [hQ_eq_prod]
    refine prod_dvd_of_coprime hqs_coprime fun q hq => ?_
    rcases List.mem_map.mp hq with ⟨t, ht, rfl⟩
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
        = u 0 * (if (0 : Fin 4) = c then Q else 0) + u 1 * (if (1 : Fin 4) = c then Q else 0) +
          u 2 * (if (2 : Fin 4) = c then Q else 0) + u 3 * (if (3 : Fin 4) = c then Q else 0) := by
          fin_cases c <;> simp <;> ring
      _ = z 0 * MU 0 c + z 1 * MU 1 c + z 2 * MU 2 c + z 3 * MU 3 c := by
          rw [← hadj_M 0 c, ← hadj_M 1 c, ← hadj_M 2 c, ← hadj_M 3 c]; dsimp only [z]; ring
      _ = _ := by rw [← hyQ 0, ← hyQ 1, ← hyQ 2, ← hyQ 3]; ring
  have hy_ne : y 0 ≠ 0 ∨ y 1 ≠ 0 ∨ y 2 ≠ 0 ∨ y 3 ≠ 0 := by
    by_contra h; push Not at h; apply hu_ne; ext c; simp [hu_eq c, Fin.sum_univ_four, h]
  let Lmat : Fin 4 → Fin 4 → ℤ :=
    ![![268739458980481118703 * P + 38930807834106322412476517664549295292940396685023,
        0, 0, 0],
      ![65362419230903679718 * P + 37667442668378426950629470651706799310687505321415,
        (240350300192336340385441792125391949656398 * P +
          70255930692938664579392877486722626426895887357123) * P +
          63468155748171470978009466994263018963476919697483, 0, 0],
      ![74749953776095961213 * P + 34711451243491575407430858545780293578669351153209,
        -((36426404833535934942730347085935005767807 * P +
          26115473647635524878273310965300446058147218729507) * P +
          64293818134120212980342162474403194769675182828725),
        (((2658292438894 * P + 92873953349575773758271325541096331451422899547617) * P +
          98799303123260572148001639485453248974252407090554) * P +
          40994509994985742488909614396015131489079556693585) * P +
          9934961932156336459251971859266194629039886225998, 0],
      ![-(1676341797611164838 * P + 49487174511724806590475033451969236890235303689499),
        (53207070406188988084234078478527669064613 * P +
          8909262421477888266649726206597651056043926932654) * P +
          35271343162500121248644161391787976055954433805212,
        -((((399091481334 * P + 72531880296093575825729661878173204922347074933797) * P +
          41962322296556347242231007939161310792143307281232) * P +
          19849673118844846147758904218450890314206178895275) * P +
          78989681337756639416235162972173561396953793069731), 1]]
  let D4 : ℤ := (((((4149087185348460057577894470458597 * P +
      53567312987488964983910769813125384793822563659149) * P +
      960415492606135433266752342718503750938118035310) * P +
      45700477275095964149482606892780990177907085497840) * P +
      76999706837021535369222066858502340152063711642943) * P +
      45976145941429803917615908534280817516372899394209)
  have hB_sq : (sieve45BBase • u) 0 ^ 2 + (sieve45BBase • u) 1 ^ 2 +
      (sieve45BBase • u) 2 ^ 2 + (sieve45BBase • u) 3 ^ 2 =
      sieve45BBase ^ 2 * ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2) := by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hB_sq]
  exact sieve45_ldlt_bound sieve45BBase (Lmat 0 0) (Lmat 1 1) (Lmat 2 2) D4
    (((10 : ℤ) ^ 61 + 3) ^ 2) MU Lmat y u (by decide) (by decide) (by decide) (by decide)
    (by decide) hu_eq hy_ne ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    (fun i j => by fin_cases i <;> fin_cases j <;> rfl)
    (by decide) (by decide) (by decide) (by decide)

end SingmastersConjecture

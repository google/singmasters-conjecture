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

public import SingmastersConjecture.FourFive.Defs
public import SingmastersConjecture.FourFive.Sieve.Defs
import SingmastersConjecture.FourFive.Sieve.Stage2B.Certs
import SingmastersConjecture.FourFive.Sieve.Stage2B.BatchSmall
import SingmastersConjecture.FourFive.Sieve.Stage2B.Prime2
import SingmastersConjecture.FourFive.Sieve.Stage2B.Prime3
import SingmastersConjecture.FourFive.Sieve.Stage2B.Prime4
import SingmastersConjecture.FourFive.Sieve.Stage2B.Prime5
import SingmastersConjecture.FourFive.Sieve.Stage2B.Prime6
import SingmastersConjecture.FourFive.Sieve.Stage2B.Prime7
import SingmastersConjecture.FourFive.Sieve.Stage2B.Prime8
import SingmastersConjecture.FourFive.Sieve.Stage2B.Prime9
import SingmastersConjecture.FourFive.Sieve.Stage2B.Prime10
import SingmastersConjecture.FourFive.Sieve.Stage2B.Prime11
import SingmastersConjecture.FourFive.Sieve.Stage2B.Prime12
import SingmastersConjecture.FourFive.Sieve.Stage2B.Prime27
import SingmastersConjecture.FourFive.Sieve.Stage2B.Setup0
import SingmastersConjecture.FourFive.Sieve.Stage2B.Setup1
import SingmastersConjecture.FourFive.Sieve.Stage2B.Setup2
import SingmastersConjecture.FourFive.Sieve.Stage2B.Setup3
import SingmastersConjecture.FourFive.Sieve.Stage2B.Setup4
import SingmastersConjecture.FourFive.Sieve.Stage2B.Setup5
import SingmastersConjecture.FourFive.Sieve.Stage2B.Setup6
import SingmastersConjecture.FourFive.Sieve.Stage2B.Setup7
import SingmastersConjecture.FourFive.Sieve.Stage2B.Setup8
import SingmastersConjecture.FourFive.Sieve.Stage2B.Setup9
import SingmastersConjecture.FourFive.Sieve.Stage2B.Setup10
import SingmastersConjecture.FourFive.Sieve.Stage2B.P13S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P13S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P13S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P14S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P14S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P14S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P15S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P15S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P15S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P16S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P16S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P16S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P18S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P18S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P18S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P19S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P19S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P19S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P20S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P20S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P20S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P21S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P21S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P21S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P22S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P22S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P22S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P23S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P23S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P23S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P24S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P24S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P24S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P25S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P25S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P25S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P26S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P26S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P26S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P28S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P28S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P28S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P29S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P29S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P29S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P30S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P30S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P30S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P31S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P31S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P31S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P32S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P32S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P32S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P33S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P33S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P33S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P33S3
import SingmastersConjecture.FourFive.Sieve.Stage2B.P34S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P34S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P34S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P34S3
import SingmastersConjecture.FourFive.Sieve.Stage2B.P35S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P35S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P35S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P35S3
import SingmastersConjecture.FourFive.Sieve.Stage2B.P36S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P36S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P36S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P36S3
import SingmastersConjecture.FourFive.Sieve.Stage2B.P37S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P37S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P37S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P37S3
import SingmastersConjecture.FourFive.Sieve.Stage2B.P38S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P38S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P38S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P38S3
import SingmastersConjecture.FourFive.Sieve.Stage2B.P39S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P39S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P39S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P39S3
import SingmastersConjecture.FourFive.Sieve.Stage2B.P40S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P40S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P40S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P40S3
import SingmastersConjecture.FourFive.Sieve.Stage2B.P41S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P41S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P41S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P41S3
import SingmastersConjecture.FourFive.Sieve.Stage2B.P42S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P42S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P42S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P43S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P43S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P43S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P43S3
import SingmastersConjecture.FourFive.Sieve.Stage2B.P44S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P44S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P44S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P44S3
import SingmastersConjecture.FourFive.Sieve.Stage2B.P44S4
import SingmastersConjecture.FourFive.Sieve.Stage2B.P44S5
import SingmastersConjecture.FourFive.Sieve.Stage2B.P45S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P45S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P45S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P45S3
import SingmastersConjecture.FourFive.Sieve.Stage2B.P45S4
import SingmastersConjecture.FourFive.Sieve.Stage2B.P45S5
import SingmastersConjecture.FourFive.Sieve.Stage2B.P46S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P46S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P46S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P46S3
import SingmastersConjecture.FourFive.Sieve.Stage2B.P46S4
import SingmastersConjecture.FourFive.Sieve.Stage2B.P46S5
import SingmastersConjecture.FourFive.Sieve.Stage2B.P47S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P47S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P47S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P47S3
import SingmastersConjecture.FourFive.Sieve.Stage2B.P47S4
import SingmastersConjecture.FourFive.Sieve.Stage2B.P47S5
import SingmastersConjecture.FourFive.Sieve.Stage2B.P48S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P48S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P48S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P48S3
import SingmastersConjecture.FourFive.Sieve.Stage2B.P48S4
import SingmastersConjecture.FourFive.Sieve.Stage2B.P48S5
import SingmastersConjecture.FourFive.Sieve.Stage2B.P49S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P49S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P49S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P49S3
import SingmastersConjecture.FourFive.Sieve.Stage2B.P49S4
import SingmastersConjecture.FourFive.Sieve.Stage2B.P49S5
import SingmastersConjecture.FourFive.Sieve.Stage2B.P50S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P50S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P50S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P50S3
import SingmastersConjecture.FourFive.Sieve.Stage2B.P50S4
import SingmastersConjecture.FourFive.Sieve.Stage2B.P50S5
import SingmastersConjecture.FourFive.Sieve.Stage2B.P51S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P51S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P51S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P51S3
import SingmastersConjecture.FourFive.Sieve.Stage2B.P51S4
import SingmastersConjecture.FourFive.Sieve.Stage2B.P51S5
import SingmastersConjecture.FourFive.Sieve.Stage2B.P52S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P52S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P52S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P52S3
import SingmastersConjecture.FourFive.Sieve.Stage2B.P52S4
import SingmastersConjecture.FourFive.Sieve.Stage2B.P52S5
import SingmastersConjecture.FourFive.Sieve.Stage2B.P53S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P53S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P53S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P53S3
import SingmastersConjecture.FourFive.Sieve.Stage2B.P53S4
import SingmastersConjecture.FourFive.Sieve.Stage2B.P53S5
import SingmastersConjecture.FourFive.Sieve.Stage2B.P54S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P54S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P54S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P54S3
import SingmastersConjecture.FourFive.Sieve.Stage2B.P54S4
import SingmastersConjecture.FourFive.Sieve.Stage2B.P54S5
import SingmastersConjecture.FourFive.Sieve.Stage2B.P55S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P55S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P55S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P55S3
import SingmastersConjecture.FourFive.Sieve.Stage2B.P55S4
import SingmastersConjecture.FourFive.Sieve.Stage2B.P55S5
import SingmastersConjecture.FourFive.Sieve.Stage2B.P56S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P56S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P56S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P56S3
import SingmastersConjecture.FourFive.Sieve.Stage2B.P56S4
import SingmastersConjecture.FourFive.Sieve.Stage2B.P56S5
import SingmastersConjecture.FourFive.Sieve.Stage2B.P57S0
import SingmastersConjecture.FourFive.Sieve.Stage2B.P57S1
import SingmastersConjecture.FourFive.Sieve.Stage2B.P57S2
import SingmastersConjecture.FourFive.Sieve.Stage2B.P57S3
import SingmastersConjecture.FourFive.Sieve.Stage2B.P57S4
import SingmastersConjecture.FourFive.Sieve.Stage2B.P57S5

/-!
# Mordell–Weil Sieve Stage 2B: Deep Prime Congruences (58 Primes)

Dispatches each congruence tuple in `sieve45Congs` to its kernel-verified Stage 2B certificate.
-/

public section

namespace SingmastersConjecture

/-- Stage 2B deep congruences across all 58 primes in `sieve45Congs`. -/
theorem sieve45_stage2b_deep_congruences (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hv : v ∈ knownVectors45) (hmu : m - v = sieve45BBase • u)
    (hgp : Sieve45ValidAtGoodPrimes m) :
    ∀ t ∈ sieve45Congs,
      (t.1 : ℤ) ∣ (u 0 + (t.2.1 : ℤ) * u 1 + (t.2.2.1 : ℤ) * u 2 + (t.2.2.2 : ℤ) * u 3) := by
  intro t ht
  simp only [sieve45Congs, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine sieve45_stage2b_batch_sound hArith hComb [Stage2B.cert0, Stage2B.cert1, Stage2B.cert17]
      Stage2B.small_batch_ok m v u hv hmu hgp _ ?_
    exact List.mem_map.mpr ⟨Stage2B.cert0, by simp, rfl⟩
  · refine sieve45_stage2b_batch_sound hArith hComb [Stage2B.cert0, Stage2B.cert1, Stage2B.cert17]
      Stage2B.small_batch_ok m v u hv hmu hgp _ ?_
    exact List.mem_map.mpr ⟨Stage2B.cert1, by simp, rfl⟩
  · refine sieve45_stage2b_batch_sound hArith hComb [Stage2B.cert2]
      (by simp [sieve45VerifyStage2BBatch, Stage2B.cert2_ok]) m v u hv hmu hgp _ ?_
    simp [Stage2B.cert2, Sieve45Stage2BCert.toTuple]
  · refine sieve45_stage2b_batch_sound hArith hComb [Stage2B.cert3]
      (by simp [sieve45VerifyStage2BBatch, Stage2B.cert3_ok]) m v u hv hmu hgp _ ?_
    simp [Stage2B.cert3, Sieve45Stage2BCert.toTuple]
  · refine sieve45_stage2b_batch_sound hArith hComb [Stage2B.cert4]
      (by simp [sieve45VerifyStage2BBatch, Stage2B.cert4_ok]) m v u hv hmu hgp _ ?_
    simp [Stage2B.cert4, Sieve45Stage2BCert.toTuple]
  · refine sieve45_stage2b_batch_sound hArith hComb [Stage2B.cert5]
      (by simp [sieve45VerifyStage2BBatch, Stage2B.cert5_ok]) m v u hv hmu hgp _ ?_
    simp [Stage2B.cert5, Sieve45Stage2BCert.toTuple]
  · refine sieve45_stage2b_batch_sound hArith hComb [Stage2B.cert6]
      (by simp [sieve45VerifyStage2BBatch, Stage2B.cert6_ok]) m v u hv hmu hgp _ ?_
    simp [Stage2B.cert6, Sieve45Stage2BCert.toTuple]
  · refine sieve45_stage2b_batch_sound hArith hComb [Stage2B.cert7]
      (by simp [sieve45VerifyStage2BBatch, Stage2B.cert7_ok]) m v u hv hmu hgp _ ?_
    simp [Stage2B.cert7, Sieve45Stage2BCert.toTuple]
  · refine sieve45_stage2b_batch_sound hArith hComb [Stage2B.cert8]
      (by simp [sieve45VerifyStage2BBatch, Stage2B.cert8_ok]) m v u hv hmu hgp _ ?_
    simp [Stage2B.cert8, Sieve45Stage2BCert.toTuple]
  · refine sieve45_stage2b_batch_sound hArith hComb [Stage2B.cert9]
      (by simp [sieve45VerifyStage2BBatch, Stage2B.cert9_ok]) m v u hv hmu hgp _ ?_
    simp [Stage2B.cert9, Sieve45Stage2BCert.toTuple]
  · refine sieve45_stage2b_batch_sound hArith hComb [Stage2B.cert10]
      (by simp [sieve45VerifyStage2BBatch, Stage2B.cert10_ok]) m v u hv hmu hgp _ ?_
    simp [Stage2B.cert10, Sieve45Stage2BCert.toTuple]
  · refine sieve45_stage2b_batch_sound hArith hComb [Stage2B.cert11]
      (by simp [sieve45VerifyStage2BBatch, Stage2B.cert11_ok]) m v u hv hmu hgp _ ?_
    simp [Stage2B.cert11, Sieve45Stage2BCert.toTuple]
  · refine sieve45_stage2b_batch_sound hArith hComb [Stage2B.cert12]
      (by simp [sieve45VerifyStage2BBatch, Stage2B.cert12_ok]) m v u hv hmu hgp _ ?_
    simp [Stage2B.cert12, Sieve45Stage2BCert.toTuple]
  · exact sieve45_cert_split3_sound hArith hComb Stage2B.cert13 Stage2B.setup13_ok Stage2B.p13_s0_ok
      Stage2B.p13_s1_ok Stage2B.p13_s2_ok m v u hv hmu hgp
  · exact sieve45_cert_split3_sound hArith hComb Stage2B.cert14 Stage2B.setup14_ok Stage2B.p14_s0_ok
      Stage2B.p14_s1_ok Stage2B.p14_s2_ok m v u hv hmu hgp
  · exact sieve45_cert_split3_sound hArith hComb Stage2B.cert15 Stage2B.setup15_ok Stage2B.p15_s0_ok
      Stage2B.p15_s1_ok Stage2B.p15_s2_ok m v u hv hmu hgp
  · exact sieve45_cert_split3_sound hArith hComb Stage2B.cert16 Stage2B.setup16_ok Stage2B.p16_s0_ok
      Stage2B.p16_s1_ok Stage2B.p16_s2_ok m v u hv hmu hgp
  · refine sieve45_stage2b_batch_sound hArith hComb [Stage2B.cert0, Stage2B.cert1, Stage2B.cert17]
      Stage2B.small_batch_ok m v u hv hmu hgp _ ?_
    exact List.mem_map.mpr ⟨Stage2B.cert17, by simp, rfl⟩
  · exact sieve45_cert_split3_sound hArith hComb Stage2B.cert18 Stage2B.setup18_ok Stage2B.p18_s0_ok
      Stage2B.p18_s1_ok Stage2B.p18_s2_ok m v u hv hmu hgp
  · exact sieve45_cert_split3_sound hArith hComb Stage2B.cert19 Stage2B.setup19_ok Stage2B.p19_s0_ok
      Stage2B.p19_s1_ok Stage2B.p19_s2_ok m v u hv hmu hgp
  · exact sieve45_cert_split3_sound hArith hComb Stage2B.cert20 Stage2B.setup20_ok Stage2B.p20_s0_ok
      Stage2B.p20_s1_ok Stage2B.p20_s2_ok m v u hv hmu hgp
  · exact sieve45_cert_split3_sound hArith hComb Stage2B.cert21 Stage2B.setup21_ok Stage2B.p21_s0_ok
      Stage2B.p21_s1_ok Stage2B.p21_s2_ok m v u hv hmu hgp
  · exact sieve45_cert_split3_sound hArith hComb Stage2B.cert22 Stage2B.setup22_ok Stage2B.p22_s0_ok
      Stage2B.p22_s1_ok Stage2B.p22_s2_ok m v u hv hmu hgp
  · exact sieve45_cert_split3_sound hArith hComb Stage2B.cert23 Stage2B.setup23_ok Stage2B.p23_s0_ok
      Stage2B.p23_s1_ok Stage2B.p23_s2_ok m v u hv hmu hgp
  · exact sieve45_cert_split3_sound hArith hComb Stage2B.cert24 Stage2B.setup24_ok Stage2B.p24_s0_ok
      Stage2B.p24_s1_ok Stage2B.p24_s2_ok m v u hv hmu hgp
  · exact sieve45_cert_split3_sound hArith hComb Stage2B.cert25 Stage2B.setup25_ok Stage2B.p25_s0_ok
      Stage2B.p25_s1_ok Stage2B.p25_s2_ok m v u hv hmu hgp
  · exact sieve45_cert_split3_sound hArith hComb Stage2B.cert26 Stage2B.setup26_ok Stage2B.p26_s0_ok
      Stage2B.p26_s1_ok Stage2B.p26_s2_ok m v u hv hmu hgp
  · refine sieve45_stage2b_batch_sound hArith hComb [Stage2B.cert27]
      (by simp [sieve45VerifyStage2BBatch, Stage2B.cert27_ok]) m v u hv hmu hgp _ ?_
    simp [Stage2B.cert27, Sieve45Stage2BCert.toTuple]
  · exact sieve45_cert_split3_sound hArith hComb Stage2B.cert28 Stage2B.setup28_ok Stage2B.p28_s0_ok
      Stage2B.p28_s1_ok Stage2B.p28_s2_ok m v u hv hmu hgp
  · exact sieve45_cert_split3_sound hArith hComb Stage2B.cert29 Stage2B.setup29_ok Stage2B.p29_s0_ok
      Stage2B.p29_s1_ok Stage2B.p29_s2_ok m v u hv hmu hgp
  · exact sieve45_cert_split3_sound hArith hComb Stage2B.cert30 Stage2B.setup30_ok Stage2B.p30_s0_ok
      Stage2B.p30_s1_ok Stage2B.p30_s2_ok m v u hv hmu hgp
  · exact sieve45_cert_split3_sound hArith hComb Stage2B.cert31 Stage2B.setup31_ok Stage2B.p31_s0_ok
      Stage2B.p31_s1_ok Stage2B.p31_s2_ok m v u hv hmu hgp
  · exact sieve45_cert_split3_sound hArith hComb Stage2B.cert32 Stage2B.setup32_ok Stage2B.p32_s0_ok
      Stage2B.p32_s1_ok Stage2B.p32_s2_ok m v u hv hmu hgp
  · exact sieve45_cert_split4_sound hArith hComb Stage2B.cert33 Stage2B.setup33_ok Stage2B.p33_s0_ok
      Stage2B.p33_s1_ok Stage2B.p33_s2_ok Stage2B.p33_s3_ok m v u hv hmu hgp
  · exact sieve45_cert_split4_sound hArith hComb Stage2B.cert34 Stage2B.setup34_ok Stage2B.p34_s0_ok
      Stage2B.p34_s1_ok Stage2B.p34_s2_ok Stage2B.p34_s3_ok m v u hv hmu hgp
  · exact sieve45_cert_split4_sound hArith hComb Stage2B.cert35 Stage2B.setup35_ok Stage2B.p35_s0_ok
      Stage2B.p35_s1_ok Stage2B.p35_s2_ok Stage2B.p35_s3_ok m v u hv hmu hgp
  · exact sieve45_cert_split4_sound hArith hComb Stage2B.cert36 Stage2B.setup36_ok Stage2B.p36_s0_ok
      Stage2B.p36_s1_ok Stage2B.p36_s2_ok Stage2B.p36_s3_ok m v u hv hmu hgp
  · exact sieve45_cert_split4_sound hArith hComb Stage2B.cert37 Stage2B.setup37_ok Stage2B.p37_s0_ok
      Stage2B.p37_s1_ok Stage2B.p37_s2_ok Stage2B.p37_s3_ok m v u hv hmu hgp
  · exact sieve45_cert_split4_sound hArith hComb Stage2B.cert38 Stage2B.setup38_ok Stage2B.p38_s0_ok
      Stage2B.p38_s1_ok Stage2B.p38_s2_ok Stage2B.p38_s3_ok m v u hv hmu hgp
  · exact sieve45_cert_split4_sound hArith hComb Stage2B.cert39 Stage2B.setup39_ok Stage2B.p39_s0_ok
      Stage2B.p39_s1_ok Stage2B.p39_s2_ok Stage2B.p39_s3_ok m v u hv hmu hgp
  · exact sieve45_cert_split4_sound hArith hComb Stage2B.cert40 Stage2B.setup40_ok Stage2B.p40_s0_ok
      Stage2B.p40_s1_ok Stage2B.p40_s2_ok Stage2B.p40_s3_ok m v u hv hmu hgp
  · exact sieve45_cert_split4_sound hArith hComb Stage2B.cert41 Stage2B.setup41_ok Stage2B.p41_s0_ok
      Stage2B.p41_s1_ok Stage2B.p41_s2_ok Stage2B.p41_s3_ok m v u hv hmu hgp
  · exact sieve45_cert_split3_sound hArith hComb Stage2B.cert42 Stage2B.setup42_ok Stage2B.p42_s0_ok
      Stage2B.p42_s1_ok Stage2B.p42_s2_ok m v u hv hmu hgp
  · exact sieve45_cert_split4_sound hArith hComb Stage2B.cert43 Stage2B.setup43_ok Stage2B.p43_s0_ok
      Stage2B.p43_s1_ok Stage2B.p43_s2_ok Stage2B.p43_s3_ok m v u hv hmu hgp
  · exact sieve45_cert_split6_sound hArith hComb Stage2B.cert44 Stage2B.setup44_ok Stage2B.p44_s0_ok
      Stage2B.p44_s1_ok Stage2B.p44_s2_ok Stage2B.p44_s3_ok Stage2B.p44_s4_ok Stage2B.p44_s5_ok
      m v u hv hmu hgp
  · exact sieve45_cert_split6_sound hArith hComb Stage2B.cert45 Stage2B.setup45_ok Stage2B.p45_s0_ok
      Stage2B.p45_s1_ok Stage2B.p45_s2_ok Stage2B.p45_s3_ok Stage2B.p45_s4_ok Stage2B.p45_s5_ok
      m v u hv hmu hgp
  · exact sieve45_cert_split6_sound hArith hComb Stage2B.cert46 Stage2B.setup46_ok Stage2B.p46_s0_ok
      Stage2B.p46_s1_ok Stage2B.p46_s2_ok Stage2B.p46_s3_ok Stage2B.p46_s4_ok Stage2B.p46_s5_ok
      m v u hv hmu hgp
  · exact sieve45_cert_split6_sound hArith hComb Stage2B.cert47 Stage2B.setup47_ok Stage2B.p47_s0_ok
      Stage2B.p47_s1_ok Stage2B.p47_s2_ok Stage2B.p47_s3_ok Stage2B.p47_s4_ok Stage2B.p47_s5_ok
      m v u hv hmu hgp
  · exact sieve45_cert_split6_sound hArith hComb Stage2B.cert48 Stage2B.setup48_ok Stage2B.p48_s0_ok
      Stage2B.p48_s1_ok Stage2B.p48_s2_ok Stage2B.p48_s3_ok Stage2B.p48_s4_ok Stage2B.p48_s5_ok
      m v u hv hmu hgp
  · exact sieve45_cert_split6_sound hArith hComb Stage2B.cert49 Stage2B.setup49_ok Stage2B.p49_s0_ok
      Stage2B.p49_s1_ok Stage2B.p49_s2_ok Stage2B.p49_s3_ok Stage2B.p49_s4_ok Stage2B.p49_s5_ok
      m v u hv hmu hgp
  · exact sieve45_cert_split6_sound hArith hComb Stage2B.cert50 Stage2B.setup50_ok Stage2B.p50_s0_ok
      Stage2B.p50_s1_ok Stage2B.p50_s2_ok Stage2B.p50_s3_ok Stage2B.p50_s4_ok Stage2B.p50_s5_ok
      m v u hv hmu hgp
  · exact sieve45_cert_split6_sound hArith hComb Stage2B.cert51 Stage2B.setup51_ok Stage2B.p51_s0_ok
      Stage2B.p51_s1_ok Stage2B.p51_s2_ok Stage2B.p51_s3_ok Stage2B.p51_s4_ok Stage2B.p51_s5_ok
      m v u hv hmu hgp
  · exact sieve45_cert_split6_sound hArith hComb Stage2B.cert52 Stage2B.setup52_ok Stage2B.p52_s0_ok
      Stage2B.p52_s1_ok Stage2B.p52_s2_ok Stage2B.p52_s3_ok Stage2B.p52_s4_ok Stage2B.p52_s5_ok
      m v u hv hmu hgp
  · exact sieve45_cert_split6_sound hArith hComb Stage2B.cert53 Stage2B.setup53_ok Stage2B.p53_s0_ok
      Stage2B.p53_s1_ok Stage2B.p53_s2_ok Stage2B.p53_s3_ok Stage2B.p53_s4_ok Stage2B.p53_s5_ok
      m v u hv hmu hgp
  · exact sieve45_cert_split6_sound hArith hComb Stage2B.cert54 Stage2B.setup54_ok Stage2B.p54_s0_ok
      Stage2B.p54_s1_ok Stage2B.p54_s2_ok Stage2B.p54_s3_ok Stage2B.p54_s4_ok Stage2B.p54_s5_ok
      m v u hv hmu hgp
  · exact sieve45_cert_split6_sound hArith hComb Stage2B.cert55 Stage2B.setup55_ok Stage2B.p55_s0_ok
      Stage2B.p55_s1_ok Stage2B.p55_s2_ok Stage2B.p55_s3_ok Stage2B.p55_s4_ok Stage2B.p55_s5_ok
      m v u hv hmu hgp
  · exact sieve45_cert_split6_sound hArith hComb Stage2B.cert56 Stage2B.setup56_ok Stage2B.p56_s0_ok
      Stage2B.p56_s1_ok Stage2B.p56_s2_ok Stage2B.p56_s3_ok Stage2B.p56_s4_ok Stage2B.p56_s5_ok
      m v u hv hmu hgp
  · exact sieve45_cert_split6_sound hArith hComb Stage2B.cert57 Stage2B.setup57_ok Stage2B.p57_s0_ok
      Stage2B.p57_s1_ok Stage2B.p57_s2_ok Stage2B.p57_s3_ok Stage2B.p57_s4_ok Stage2B.p57_s5_ok
      m v u hv hmu hgp

end SingmastersConjecture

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
# Mordell–Weil Sieve Stage 2A S7B0 (Pillar 6)

Proves `sieve45_stage2a_s7_b0` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S7B0`). -/
theorem sieve45_stage2a_s7_b0 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (354150997200 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)),
      [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((0 : ℤ) * u 0 + (0 : ℤ) * u 1 +
      (1 : ℤ) * u 2 + (0 : ℤ) * u 3) % (2 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((0 : ℤ) * u 0 + (1 : ℤ) * u 1 + (1 : ℤ) * u 2 +
      (0 : ℤ) * u 3) % (2 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)),
      [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((0 : ℤ) * u 0 + (0 : ℤ) * u 1 +
      (1 : ℤ) * u 2 + (0 : ℤ) * u 3) % (2 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 3907 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 3907) ≠ 0 := by decide
      have h2 : (2 : ZMod 3907) ≠ 0 := by decide
      have : Fact (Nat.Prime 3907) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 3907) ≠ 0) := ⟨h5⟩
      rcases hArith 3907 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 3907 hp h2
      rcases hComb.2.2.2.2.2.1 3907 354150997200 746 600 660 1 526 2 ((3276, 118, 1385, 102))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((600 : ℕ) : ℤ) * u 0 + ((660 : ℕ) : ℤ) * u 1 + ((1 : ℕ) : ℤ) * u 2 +
          ((526 : ℕ) : ℤ) * u 3) % (2 : ℤ)) =
          (((0 : ℤ) * u 0 + (0 : ℤ) * u 1 + (1 : ℤ) * u 2 + (0 : ℤ) * u 3) % (2 : ℤ)) := by
        rw [show (((600 : ℕ) : ℤ) * u 0 + ((660 : ℕ) : ℤ) * u 1 + ((1 : ℕ) : ℤ) * u 2 +
            ((526 : ℕ) : ℤ) * u 3) =
          ((0 : ℤ) * u 0 + (0 : ℤ) * u 1 + (1 : ℤ) * u 2 + (0 : ℤ) * u 3) +
            (2 : ℤ) * ((300 : ℤ) * u 0 + (330 : ℤ) * u 1 + (0 : ℤ) * u 2 + (263 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((354150997200 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 3907 1563 354150997200 2 746 600 660 1 526 ((3276, 118, 1385,
            102)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3905 5)
          ([Sum.inr (false, s45Deg2 1930 3590 120 2245),
            Sum.inl ([(0, 0x76e060604470008019b0f34009b097506ed04af07810bd0014903b607ac092b), (0,
              0x62508050de1059102830f1d04160d4a095a0f070cca0b3f044a0de20861068b), (0,
              0x69207d803aa06d609e709a00329084d020c0c0200440d29063509c504220943), (0,
              0xefd02fa07780c9105c205f4030408000e2f0e5100a90958079309f2057806c0), (0,
              0x30505b1017f02ef0278044404f9069e07c0097609e801c20a7f01d50981004e), (0,
              0x2f02570e4d043e0cfe040a05f40ef70df60d340d6502760dd00d1b06220e9c), (0,
              0x6ad05ca0c15006d0deb0ac904a10622065902c003aa0e9f09030550059d0ecf), (0,
              0xd3306b604440cc306c709e000d209d101c9064701fb06c505e00926013309de), (0,
              0xb200090ef508390b5c0e5c0b2508560b7c01250ba3095f016b093a084d0d23), (0,
              0xac809c00e4e0cb604a502de006e075c0acd05c7013c0a8d04a10581035b0621), (0,
              0xeeb0ee503710c0708c20dfc0b490cb00b0f033f038202ed06d1077e038c0799), (0,
              0x4b203430a2e05ed0ccc02ce0a330e67036104810972072a020e072f0a520a84), (0,
              0x1dd0da101db02ee06b702fd0d1b063d01f40b26012c0215013106330c4509f5), (0,
              0xc86091e0f2008a407d9089e0259085e0a060f41069f06be0dd4073704110185), (0,
              0x13d04760cdf0e3b013c00b40665062f036b061d04be09f504c90af900bc0adf), (0,
              0x9ac02b1055f076a0d93010f08dd051101fa0e2c01fa03c108f20aad07810620)], (2276, 1097,
              391, 205)),
            Sum.inl ([(0, 0x318006106b1075108df00ec05c707f40c860aa904dc0a380503075509070aa6), (1,
              0xeb40d2800ac05da07ed0d7a0c1401f9), (2, 0x79a047c0185002b)], (707, 3386, 3384, 2993)),
            Sum.inr (false, s45Deg1 1633 1289),
            Sum.inr (false, s45Deg2 3412 1643 2065 2329),
            Sum.inl ([(0, 0xc910d8f07b30309042804b102a8098b0367005b012a062002d0065f0bfa0dc1), (0,
              0xb15035702500708022c04f60cac0d230a9607390d020055025602820a5b0b41), (0,
              0xdd60d3e01f0010407ed0e7801ec088c0a440327069e090500b104740bb708cb), (0,
              0x7ab0c7b076d04440e8e074a0ae5081704980b040dbf090a027b06fe088f0e31), (0,
              0x1650af20ec80a84066307db06520d1905e70c050c77053f0d4401ed0aaf028c), (0,
              0x6cf019f0a9202a00d0e019b09500b180c9c0c3d04a308db0d8300a3076906ae), (0,
              0x2b301c3018a0c4b0dd10a32023402930d690b9f08b20ebb0d5f02080c6a0e53), (0,
              0x17b01f30a9b02dc05d308c200a000c101340a2c07320b9d02580d8701fe0685), (0,
              0x7c500b00710075e03910a7f015d016c09f20d540b860482031b024703340739), (0,
              0xb7c06a303780f1a0b6d05f90a9900300aad0bc909700e3f06e9094108c00282), (0,
              0xdbd0846050503ac0ac4050404960ac3087005ec0c9d0dec07490e0104540036), (0,
              0x38f0edf03f305070a2c0c4707b2088508130b000a0e02b102b306e007740210), (0,
              0xa3205e709450cdb09e30bab0430010f04ef024c05280edf04640bc306030a03), (0,
              0x538050708ae011b06f0045e06410d5901460a0a059c086c0bc409fe075f0110), (4, 1355)],
              (1754, 3633, 1431, 1034)),
            Sum.inr (false, s45Deg2 989 2388 2613 2498),
            Sum.inr (false, s45Deg2 3212 1983 339 2767),
            Sum.inl ([(0, 0x23a0d9800fc0e3a04ce0be3046f05820d190e1c0ace0c5b08de0639016c0e00), (0,
              0x8620d5803cf05f708be038e06c5095f03be024a0b2f08b308bc05f60aa80dae), (0,
              0x5eb07bb0c0506be05c4046e0de0061a036007a9019d07b00a4a07d00f400835), (0,
              0x3bb0caa07f008ac0d520ed709480b5208f905de00060351084b0b460afa0e71), (0,
              0xaba03f60d410df2026e0b6f00420ded01120bd0076306270b98021f0bf30919), (0,
              0x5360922095d038e05ce06e20e8b03b0059006750c970ca10918034b07080333), (0,
              0x2ee00eb0df509e70f35021f0220098a0f220e330dd9019700c40421051101d3), (0,
              0x790e500a5507a608d90a6c0aac0cfd02690d0d0c7209490aeb086e064f06e8), (0,
              0x1990f310b6f048b00a90ce609f20e900306093c0ba70e04007a0a600ae501b9), (0,
              0x89708c10d480aea014c05040d700d270d290c4400170ed90dec00fe014b0b65), (0,
              0x37d01b809ca0d160e3b0231068300a80c8b0442025c01a0073902a505aa0470), (0,
              0x6c0dee0023043f00770f35075d00db020505aa09bd01b5004c00f006460269), (0,
              0x4a907200ba800ee052906f409d201e30d540577004b01ec02f50c6c00fc087a), (0,
              0xbd80eb90772076d0b870d870591083b0a3604a40c3603cd0db604ce056506b2), (2,
              0x36f0da30ead060e), (3, 0x5fe078c), (4, 3328)], (2702, 1204, 1795, 2117))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 3907 1563 354150997200 2 746 600 660 1 526 ((3276, 118, 1385,
            102)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3905 3902)
          ([Sum.inr (false, s45Deg2 2702 1204 2112 1790),
            Sum.inl ([(0, 0x9150697019204970905019401600e7209a1059d01ab027603670c8c09040273), (0,
              0x15a0e6508230cfd00320725022305730006090703120edd000e01c006fe0e34), (0,
              0x49305a50319012a0ce60c44091d07980bc00bb60aad0387035e0657093c03fb), (0,
              0xc8c066308a806040a80074d0b0a0adb0083066e0233081b04060d2c0c7b0a3e), (0,
              0x68e0e2202060def076e079e020e06420b3003fd09880b1f0ed209bd08a70c20), (0,
              0xbc5074e036209190da6096708d204270b0502270e590d0b0da00540036f0bf4), (0,
              0xe530736094f04b00bbe0e9e0eb8087a0b56067008620aae076d045605d303c4), (0,
              0x5420db70f1e0814034d00e6067a0e7b0a410eb908f30f110dad0ed301850d68), (0,
              0xcd0ecf05550abd0dd8002c0dca0003032c0c3701fc06d60446081005820eab), (0,
              0xa21035f025608b0099a0b5d073a067e0d370a4a0561081f048705470e240b64), (0,
              0xa430405005d0bf606cd04a109eb08e903f809f80e5d0947010a038d046a0e4a), (0,
              0x50b061a0946064405f303ae055d07360be401ff01aa02e60a890ab104d20d24), (0,
              0xa76086b0c9b0b31092e0d3804060884006c071a0837055a049a02cc032600ef), (0,
              0x958091c0e9c01a70dc707c1048e0cdf08dc0711083a0ace018d0f3705590ca5), (1,
              0xea604dd0d6b046c0e5e06290d850824)], (989, 2388, 1294, 1409)),
            Sum.inr (false, s45Deg2 1754 3633 2476 2873),
            Sum.inr (false, s45Deg2 1458 827 2021 3413),
            Sum.inl ([(0, 0x46a0907002203c104e10bc20d7f06040cc10df3057e0b2507df0f41041e04da), (0,
              0xbb4047c08060bee041a00f607f40aed0263016f063a078803120de401440de0), (0,
              0xd2b06f905ec050c0ba7015e0cab06e4025a0d6b07ed0df501bd05e900f208b8), (0,
              0x6da01f10b3d0b4404670f280001077805890b0f0cce05540022035701e50980), (0,
              0x3320d490be80d4a0e66073d03f30cd70a1002e4057308ce04ec04690b9c082e), (0,
              0x7d8082f05570ca308150ea90537030e0efb0350025205b3092e000d0ac50667), (0,
              0xd950d58059601be0c4d0b1400d008f707260f140c2402e80727042805bb09ed), (0,
              0x7fc05e90c5e00ef03b60a3301080181032d032c08d1065a0c1504a405c80963), (0,
              0x100690d4500ac062903690c4d05900a040ea408e00a600cbe067c0a7b0da1), (0,
              0x5f60de20a960670094204cc0f1b02df00ab05640d370bb20c0e050a0b9209a4), (0,
              0xadc01d40323005805e40e8503630ce808ce0e590b5d013c06280d0f06e70de1), (0,
              0x42e04ab019c067b0356020d05de05ed06b90b4b07fb07d3049d0cf104de0e60), (0,
              0xc060637040609190577001e00d90ee10de6098c09be04da048c023c0e1103b1), (0,
              0x8c501fa08a30a840d850d8509b60dd600d70c4b0f0a07e6031902610deb0e89)], (3412, 1643,
              1842, 1578)),
            Sum.inr (true, s45Deg1 1633 2618),
            Sum.inr (false, s45Deg2 707 3386 523 914),
            Sum.inl ([(0, 0x92f0cdc0c4406780efc0e140e680ebb0e670a8f000c07230235029a03800977), (0,
              0x57a03ea09930400062e0d8a066106ca02fe01eb008306670ba700830ded0949), (0,
              0x729013208a20c3a07ec08470f3f0ae105bf081508bf08510694008b0b420041), (0,
              0x2660e0809de0420058e018807870256032d0db20dd70b5509020e9404f30b02), (0,
              0xe1308990f14069e0d370d880d760b7d0437046006d90baa08d10cf40a6901bf), (0,
              0x79a0955056b0d7809ba07fd0ae208f705fc0e6f0d0901310de402980ec701e9), (0,
              0xdb201ab0736083809f408f2024305530d4b019b049b0e0e0cdf04710d99026a), (0,
              0x8510dd600c5036a0f35054b0b860a1d089c062e069f07a50deb0c2201230cc5), (0,
              0x45c05080ea20c00042f0497043a001f0cbe05c705fb036e0904073307780060), (0,
              0x77f0bb80215086d075508e2070808500ac4003701f0096803b20e9202b30415), (0,
              0x460062028402a90781068a00e20bba01e60c1c05fa09bc0c59015a0c680606), (0,
              0x162022c01340696008c084308c4002d0b9801880d07089900db09d203d80562), (0,
              0x80e0af103cf0aa5097204700f3d065a0e1f05ca05ac02950a2d067a05ed055b), (0,
              0xece0ebe07d40a0804920ae809f10cac022d0bdd010b08da011e01610f2c08eb), (0,
              0x4370e3907110cea022a059d09ca0373089b0de8046d0d930ba30c240ae908fa), (0,
              0x850027606ca04dc0245002609ea097b09cc0e630285001e091e0b5d0ad30517)], (3304, 3569,
              2060, 827)),
            Sum.inl ([(0, 0x9f301490be509a800a407a70e91069c04db049404570aeb0137094d0f220d59), (1,
              0x9a20d760ac80bd10c9803460ba30953), (2, 0x110a5504a10e12)], (1930, 3590, 3787,
              1662))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 3907 1563 354150997200 2 746 600 660 1 526 ((3276, 118, 1385,
            102)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3906 5)
          ([Sum.inr (false, s45Deg2 3760 1861 2801 1266),
            Sum.inl ([(0, 0x2f0061c048306310bbe0c6d0831067c0b6f02b501f905e701d40eb400660efb), (0,
              0x88400a00e6c042d0962054908d4000f0bdd01890ba209c603580e740d3e0cce), (0,
              0x7d30094087700690f42004b0beb0a7b03c801ec0a3909420a0d0cc20c8f0b32), (0,
              0x3bf02db00c00e7f062b07340b1f07d2078f046a063407980314075c0f2801ce), (0,
              0x6a20422036d048909c506de015105a302ad0b670d1c0de60e130e0901fb08ea), (0,
              0xa19002b019c0381026f0d9b065a05c1086b060f03820abe00c70cb90b8b0e8d), (0,
              0xa8a0978005a06d1069a09790c1f0d920b830260074d068d02600c3300980aa2), (0,
              0x943086e0b7e028904f105dc0d9c010006f00ec109d9015506b2036203d707b8), (0,
              0x1b005910df2074a02df006506b808ea02220e730e1604e404c30c150c460d88), (0,
              0xac402900e8402c70e6f0e140311012c089108010d2f02ae0dfe02a102df019e), (0,
              0x60208560ec208470cd7004802ba05e80db903ec09290dfa0f230f250c880624), (0,
              0xe4a046205c708cc0cb000240c0b0e9a0d960e1f023a00cd02b307020cf50951), (0,
              0x5c8077005b508b303780a1604d70050038400e3045b08c901670c940e480d08), (0,
              0x9600a340e520a8f06830ada08660d1e04f408d005860ba503970b5002a10609), (0,
              0xc220df70b4201430d7f03da061407550a5209f806e509c80721001105f10c23), (0,
              0x1a80a2301c30c95018b0da605530ced017e0b8c0a6305e20a1a07f605c10e07)], (3490, 314,
              2950, 1893)),
            Sum.inl ([(0, 0x477084d0511012103790cfb008f0886065a061a035107780df5070409350a9f), (0,
              0x15909ff06d0099d08d20be602b406f50d4b03170afa0e660ddd0b9408390630), (0,
              0x49306f50d12057b00fa02560ef603e90f300ac004c506980e6e0aaa09720ba6), (0,
              0xb390a3308050e02028c0513049e0f3502f7049305f403720f2a03850c7f0d16), (0,
              0xd0601d9090f0a1703a6035a0ae70394016f074000d60e7205fc0efc09fe06ed), (0,
              0x41f0c86061001b401680452080d0d760f37063d02fd0bcf035c039203090093), (0,
              0xca1081d039e09420c44051301f80b21082a056b0ab30de60b0003bf0be50174), (0,
              0x7b60d4609c000f80c3a096e0982036a0beb03a50ad5034605e903a80e070938), (0,
              0xd270c5902950c830e150012072c00600b4b0ee80f120ae20bc9021b00520524), (0,
              0x840090006cb0ce5012507f80c0d015e070f0ade0bfb0a9a0a010f270e5e0652), (0,
              0x52e0acd0af6078b094501c30264032d00ec08bd0a6f07cc091203810020080f), (0,
              0xb220baf01d109f10a980acd0c0308e80d65038e0dc807a301ac05e10d7304d4), (0,
              0x9360ac705390975057d0e1009b1084a056f007d01d0052d02b7048b01910461), (0,
              0xba3012c045d0dc00d1008260a5906650482024c0b9c09fa089b05690a9a089d), (0,
              0xdad0a710bed0d95067705e809000c5f094702a109f70ae90b3307420c230695), (0,
              0x6ca03f40e1b0b6d09c90da7090b03dd01d808af0806040f025e0bb30bbb0bc0)], (2692, 2197,
              1176, 431)),
            Sum.inl ([(0, 0xf2106e202e00ba503740105051b01500f410f1a057c099205f80b9d01190099), (0,
              0xbc60adb010b068d0d460551099e04380d880509048702130bb709b80b750b0d), (0,
              0xedb02ee0b2303f50ba307420bdd07030c6e0f2d080108cf0a710f0b083305be), (0,
              0x6490357054709f80427068304b60e86073f013709140ced0a7d0f020d6304e9), (0,
              0x143054c098403e50dda0750066809270d0e05f80bcb0e490de70efa0d2c096b), (0,
              0x6d807bc08460e21073901ee00ac0a1000db0a0d01d207ac02fb0e8e00cc072e), (0,
              0x4ac019009bf0ed8085501b8024a019d09a6044a01c40842034109cc0e3503ae), (0,
              0x5800daa07d305c1074f056705eb05da0361016a06e504fb0cb40f26017f0614), (0,
              0x4800aa6033f0e3e0d0b04160eea0d510da10e9d08bd0d980e870cc6022c04c9), (0,
              0xca101a60c3e02bc0433067405af0c910ea60cbc0a280b230d3f0d760b34005a), (0,
              0x82604330e380f22027203260a670e3c0d8307b50d6007d500f30d96025e0f2a), (0,
              0xbee082d0bd409ca06020a6d0b30033102330dd502a00e6c0c060793087e0b4e), (0,
              0x1ad0b9d04e505230638044106ff0940038504a802ca0d510cdb002000dd0177), (0,
              0x589083206610af3096c05cc0d9304bf0c2c036c08da0da103f2025a0ee80ef9), (1,
              0x4c03eb05ff09490b2a0cab028a0dc9)], (529, 1958, 1440, 2749))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 3907 1563 354150997200 2 746 600 660 1 526 ((3276, 118, 1385,
            102)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3906 3902)
          ([Sum.inr (false, s45Deg2 529 1958 2467 1158),
            Sum.inl ([(0, 0x1530bd50e77004f0ca50ca9093a01dc03f40d3f07af079101a6036108c10858), (0,
              0x3790db30b000c8e0a44001607b207f8037d01fd08b9026d043f030906f6028c), (0,
              0x771051c0a500c5e0ac209fd01a003c607a1075c00fc03f90a5f06380f050117), (0,
              0xc1d04c906bd057f00fa07aa065a002405250e5b02f000b803920274016a0edf), (0,
              0x1ec0cf303c20cfe0ba803de028f07ff0c2f04390b630c2006be0eb3075f08b9), (0,
              0xc606d3079606840a250eb609fd0e7109090519037a085208ac0b8e041f0c5a), (0,
              0x81a0450030e0e8c056703650106049b04230e2a0054088102ae0a240bd90258), (0,
              0x1e5083b0ec209bf005005ff0c66094e07110dde01a5085d06a60da502c60516), (0,
              0x1c208e3099d045607b4034f022a0595054b069a06ff06b90d2f068e062d0504), (0,
              0x38e05520f1b061b048a066005ba0073082805f106420d05052a03c00a4e0ef1), (0,
              0x50c015c07080d6b08ed0a630b620bc3079f01ea021e07df08c30aa40818039e), (0,
              0x10f04710ded0d1a0f1102c5063d04790cda07af07ef0b9f0a0d0b4d0a790ed3), (0,
              0x642022507b70236081f0c190df80703064204d30e610bf303b00d6105af0720), (0,
              0x270f3f022600c40e750ee70b8707c20da109480b810ae7052e074200860e45), (0,
              0x4fb0e060c47030d0809055a0ad70c860a6c09560925093307e7045a02320c16), (0,
              0x4450b5f023a011e07010a84089d0b01049f0e0a091004b20c650c05027404f9)], (1623, 2119,
              969, 2715)),
            Sum.inl ([(0, 0x3bf09ca09010f250c220a47003407190e4f0142077d07ea02af0c1c0d4e04eb), (0,
              0x61d0437045907730c8a061d028704a506a30b2a050a07890769093201ff0ae9), (0,
              0xa4f084d02010ac40dbb088f007d0ab705c500bf05b507f602fa0eb506d60e1d), (0,
              0x76f098a0c2f04aa07ac04290e77064b0a4507af00060c9408b802c902f40a26), (0,
              0x5fd06b70c720df4068103860ba60c26094b066604e908fa02f907830ed3051c), (0,
              0x4530f3707220be703d208fa0e2d04860f1102c907350de7086b0e6604ba0b10), (0,
              0x7df05c8080606cb0ef80e2a025a01ee00a5023f007702450700003f0c0e0b6f), (0,
              0x93604ee05ee0c250aba041705700b550ae402c306df056d04c8067905080b22), (0,
              0xd370ede06be0af308c10b21038a0a190d44005d0c250a14042d0192077d0b6a), (0,
              0x8ef02550c5e012a03d0007b0eab04a702af0a0c02910ad4049b02ce01600777), (0,
              0x9bc0164013d0744097c091c05430b4005f509ed05d006b60e7406480c640661), (0,
              0x20902910bd10ef60d050b40071101fd03130d3d0eea0ca409070b3b00c7069c), (0,
              0x4c905eb01890a6b0232023c05120deb0c4e0916034c0817031403d10e4401ba), (0,
              0x998042a06d806390d9c0c5709160d8605bd074b085b07d103960736027900db), (0,
              0x3c80699033a0b170d8701ab055f0725084107ae081f023b022e01e10ddd0506), (0,
              0xd680f25077a0cf407930897067904af02990704039603be05320ab10b810507)], (2904, 3832, 93,
              1760)),
            Sum.inl ([(0, 0x1bd0dcc0b1908b4022e0301045304b608e70c0b0c70009603d40687024700ec), (0,
              0x2740a8a08960ea809b00a6c07d60e5c0b160bc20086076f0d86050f00e209a7), (0,
              0x30003de0aa20cc70e430f03066309d400b90f0a0b4a09860d69064405860291), (0,
              0x820c520320078f012f04ee08ac03ed093f0907007a0ea90a85058b09ce0bf8), (0,
              0x560bd503530e53065c07630b410253085b06840ea60330080609d209170759), (0,
              0xb1206550b84010603710a0604680a15084a049d01b107180d460d7e04ad08d2), (0,
              0xcc204c2008c0e710c8404b00ab50b180222077b02c80e370235019303de0286), (0,
              0x332034d081f032e09f50ad801330bac0bcb036007d406e302d004c702d40670), (0,
              0x7f806690e95032905d5057c0176009c026206c800db08150af300d205f30c64), (0,
              0x92a098506740b0509a307e7095503050b950ec70b5a0596053f0c1300e007ed), (0,
              0x194005200c201b40a3006f40c650b4c0ba4080603000baf09920c7106da0510), (0,
              0x1550220074406a00d7d0280059a043b0c0708e70a44003604fa0c79070e0ea5), (0,
              0x5090467056a0b8f045c084708bb087501c00f2d0c4e0dc4039504590323052b), (0,
              0x3a10a4b0b960a6306ec07f6070b093b048f00100a6e0683014105dc0d830690), (1,
              0x207066600490308064b07eb074b0dd1)], (3760, 1861, 1106, 2641))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 3907 1563 354150997200 2 746 600 660 1 526 ((3276, 118, 1385,
            102)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 5)
          ([Sum.inr (false, s45Deg2 1812 3588 282 489),
            Sum.inl ([(0, 0xa1f08a408d5004801cf05e4002d0c9008b108960aab04bb02cf01230da302d0), (0,
              0xc620b000bc6034c0da605610db109c202b30d4c0c9209050e4e067a056f02b9), (0,
              0x1b00284094207d10198084504e20bd203da049d0b21097d0c74075c09a10d38), (0,
              0xb5b0b6708c1011e02a60bff07a50bda037d023b09840a440dbb0ec203e20021), (0,
              0x6fc0d44091e014c0521074e07710498023f0b36027f02f40d0b0d4f07ae0e20), (0,
              0x66209ac09cf09df0f35069201cb0d840df80198018108710165095f0afa0bfd), (0,
              0xc8304170a45067c011f0d2e0e4b043306120495018409940137028b0e820762), (0,
              0xd0507cb03a6087a01f608dc07ab0ce401e20d1f033d0a0c059b00af023a02c2), (0,
              0x6820c8908fc0a4103df0d4c04ae06b302770d110da9009d0628061a001f07c0), (0,
              0x36107070f1905e309160d5e06dd0ed00af90aad0877009b0ac105c10ea50dec), (0,
              0x7ff034f07780479076107fe03610bae080e09d10cde04f202a8025c061f0338), (0,
              0x8e50ed80c00035604010dad0b5a04140e9a0af60ace046806ce0e9905970b54), (0,
              0xd9501160ca30311054504690ebb0d4e05d4091604e30cab0a520109027c0666), (0,
              0x3fe0aa20ce7040502690c180392083a05b50c4e007c0da001e404500d35077f), (0,
              0x7410ad602a504800955079c0ad705060f1605c50465061008ff05bb06330976), (0,
              0xcce000807db0c160908006c0a0d030202fe0ab200af016b0cf7035308cd0120)], (2341, 1916,
              3043, 3442)),
            Sum.inl ([(0, 0x6310142023104fd02a7085e08d0015101b70dfc048e09710c0d0d4e026f0ba7), (0,
              0x2840b7808030738062306ec0ef30ad90edd0ab603270c65074a03ba079c0925), (0,
              0x9750add07df05140a880164065a030203700a52042a098802a90d970750049a), (0,
              0x4ac05fc018005c204b40e670842007200060948086e025807f804fe03c901d8), (0,
              0x14b0410051308100d0c01070a2d0651023f0e130ef90e200ee0048d0c03049a), (0,
              0xa0c0305063a07920f1e094e0cc3083703cb01d50f1f021b089a084a061a04bb), (0,
              0x4020465025c0dff015304bf0d71088401770d480ef100f402f603c40d20075a), (0,
              0x7d203dd0b6106920e680a4c080402fa07de0a2f0b6a0d8f06180c8c0ccc034f), (0,
              0x33600ac093c08de0b7c0c920d580a900ad2015a06ce0e8d02d00e440b5b015f), (0,
              0x9d100bf06c108770a8a07ec0ac800ae04a507aa0e890b190a6d0bcb07140547), (0,
              0xb8804760e780d5a0bd109f2034609e80d31055e00a2096f015d03380daf0175), (0,
              0x18f06fb03500de202390e870ac206af02f70ef90aba08a601030a100b0c0c40), (0,
              0x52b0dc304cc08e500430151023508530e8b05ce04500e7506ea06ef0cf90b7c), (0,
              0xac10be1068006b8084a0dab08d107c700ed07c20cac05a500ba040606fd0d5c), (0,
              0xbbe0dbe042106ea03c1052d05100ec3083709c40b9c05f40df40da505b4072e), (0,
              0xee802690a5d0b7804220c22087a02e805520e75024904370427002304920e68)], (3163, 2765,
              3171, 983)),
            Sum.inl ([(0, 0x8fd0a3a00bc08b0095c0b2303650d400a46098b0a8d07b302b30a950d2d0821), (0,
              0xe5a02c701550f310b8f005509650b660d5b061f08d10b2404b40f2f09e306cb), (0,
              0xd1b072407eb05d505d80cb80dbc07110bb2015a0c8f000e0b180d2e0d270402), (0,
              0x43a022209e20ba806d00926010608b609730cc30e560ad50e5300cf0aee0549), (0,
              0x3090b260d190bb10b7006d90c51038d08d109590403084403ae065b02ac0595), (0,
              0x37b0f39078d08b80676037e001c013f0dba081c067806d209d503580c850874), (0,
              0x637026a079c021606c90f3504200b540a72049004280e6403460e7901d20dbc), (0,
              0x8420f0a08810306088c068c088c0055084d020407fd0f210a8107fa09a30702), (0,
              0x51006b9028201de01a90cf20df9009809ec08ed021708f30b660b4f033e0949), (0,
              0xa9501760a42065f0c9c022c01a408440ec80861085f05a903c5058e0e3702d2), (0,
              0x42302d208680dab0598077201f106770b7e049a0abf021701b6046e07ce04a7), (0,
              0x5d500cd055108e209d40e0306d000260cec0240090608aa0d6e05d2041a038e), (0,
              0x991052209bd088e0b9102cf04bb072700380e130f2e02d20eed009c03a60740), (0,
              0x4de042b04ae022804ed0c7705cb03bb0c200aa808bb02120b06062d0e790049), (1,
              0x5050317069b04c504d708c402870ea8)], (3298, 1861, 3524, 325))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 3907 1563 354150997200 2 746 600 660 1 526 ((3276, 118, 1385,
            102)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 3902)
          ([Sum.inr (false, s45Deg2 3298 1861 383 3582),
            Sum.inl ([(0, 0x7340ed001da05fb030f070508c705ce08690e9e00e508b305ad0553013b0d71), (0,
              0xd0f0ebe02dd055b05690a05007a0e910e3e03d50cc101e6080309f100330561), (0,
              0x1cc0602063000ca02090c7802fc011d00290d020d0a0526030005140b1c0531), (0,
              0x7870d49012e04d907840d0a0937032f092401ca08380acd0b70068201840368), (0,
              0x4a70d970c7303b000d20e9e003c0c0c06b705390d1f039a0d6a0312085a0bb2), (0,
              0x62e00490a7f0257038400ac02ba0d9202f70c5403e80bd208bc07920bb80f09), (0,
              0xa36015b0eec02b30c4801c80dec0e030ed3089406a803ce0e700706007b09d9), (0,
              0x6390dbb0cff07510d7501a001760e4b05a307220b030373070f034b0eb90b22), (0,
              0x14a09f50d4203df08050c08017101700b5f039309830b910cbf03be0d44051c), (0,
              0x2b807710c250c2402bc03950c8e0b480965029f0ab2013406af033f00610bea), (0,
              0x16d0519050900890267008e0775040308b80366081d08f80b0b0d91030205ef), (0,
              0x43c0b2703470ea6044704550aa00cb60b0a045c0b8905930e3408930700025d), (0,
              0x51200760cbc0aed0ed70005023e099105890e570e4b03d2070301dd02470302), (0,
              0x6650507080403d5097a09070e3b0c44021508b804560ce90cc30ca604ef0b57), (0,
              0x6600a1906c907690ef50b4804df0c17027100f30abc055201d409bc06760500), (0,
              0x2f108c8002b0af202b2003f022b04e7068701c407d4065502ff033105b10654)], (1949, 3202,
              2096, 916)),
            Sum.inl ([(0, 0x7f506680d5301450ca20e4c0316031a0391060b0e030d960bfc0a9c097709a8), (0,
              0x3f801c8082e0a5d00bf06b90c220a57012a0968086d0b8a0de00bd0050a060e), (0,
              0xc9f08580f000a070dbb084f005f0927083b03710bdd0ed107ff0e1b026805ec), (0,
              0x480ef3001504c0099f06eb0a240cab0c5405f504ff03a8002a0ea60eb30a4b), (0,
              0xd31078a0c110623056707dc068f043c06a906b60b4908360d7404e200e70d95), (0,
              0xc2b0c0d0f2f0be902ff0636007209650ad3009f0a0901a0003c05cd098e0592), (0,
              0x2b00c8016708bf0dcc02e50705067f0dc6010c019104f20c630b4503240246), (0,
              0x61a0b8600280aec0283048d017e0cc702f507c7032f0e3a0b010d9b0b8808ba), (0,
              0x72b0de400ba0e4d0a75029e0a9a06f70b6c0367034c06500b08041b0c7300d2), (0,
              0x1d001330b370cb10831032407f903dc0e700e8802b10d8e06ae01c407f50952), (0,
              0x8590c38064f00ef006708b70a9b0a8d0bd900d8014c03790743066d0d1a00f4), (0,
              0xd2208cb0d0c04290bdf098a070f07820d0b008b01e707370af10e35064f0b61), (0,
              0x9190b3005850a14083901e10b0a0a2301770ee0064609de0765011b066c0bce), (0,
              0xd01014e02b50a070dc9001003450ae503370e1e05bb069300ba05500dcf00e8), (0,
              0xd3906d107070df30d140c2d0a60087c04e50bbd007a01d207600cdd088f00c4), (0,
              0x8710351062309a1037c08d601570d5908a60a56072605af09080c9f0ce107ef)], (1937, 1350,
              426, 1098)),
            Sum.inl ([(0, 0xbd90dfe01d801da0cbb0591002301440552093a0a6006330a290e850e480294), (0,
              0x8e90ab202b2088f06080bb60b960322082005a303290b0d0e920c7703520695), (0,
              0x1180eae0ca20a8806f906e306250d440b86090e075a005d075606770e2d03a8), (0,
              0xc17046707b30d950ee70c550ad008d4001b077f00180afc06eb0e0603b308f7), (0,
              0xeba0ef602120d8907ef0dab0d5505b100fb03790a250749079404e308520e1f), (0,
              0x7f0b75002606e3061d08d607780c7b0844067905d205d4053105950a7107f5), (0,
              0xe390a5c00290f1105660d1e0514013d012a06d003d60ca4076106ca02b40b10), (0,
              0xcc0dda052900b30b8606360a16036a09e90b2d0b6600120ed50f220e500c71), (0,
              0x4840e2c04ea024b06880d700e040b240a7c01b803dc0bcf01e800e1093603d7), (0,
              0x4660b610917008d0d44090f0bf9049b0b5b02bd0878077b045600ab085304ca), (0,
              0x14d06b108e60a6c09cd07f4024e0e4f05a2008f0c8b07820ec20ef706ca0606), (0,
              0x90a023e08a80baf042b0d2a09ff0539098403d8090d037b028d05d60895002e), (0,
              0xda704ca0105029f012c06d9090a005901000de7053c0e27032c071203100470), (0,
              0xa6f05ac08a20cb30dcd0844036b07ec04f50db209d90c890b3009fe04eb054a), (1,
              0x74e01c70155034c010204a10c240764)], (1812, 3588, 3625, 3418))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 3907 1563 354150997200 2 746 600 660 1 526 ((3276, 118, 1385,
            102)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
          ([Sum.inr (false, s45Deg2 2705 1499 1556 3117),
            Sum.inl ([(0, 0xe8087403a307ff0b620d4e0bfa010906ef06f30c3a0b3406be06e10a780b63), (0,
              0x2a70d440c6e09ec07150e610bea08010a3e05fa05d80e730f20046a085604d0), (0,
              0xdef0211012e0e6f0b0c07910576012d021b0aa5009a0797014205d0059a083b), (0,
              0xcb8069b0796098c06fa05e70ac207d603e402bb096e04bb04cb05f90e0e07bf), (0,
              0xdb6032504f7085e0da80793046c0e3a03f00af507000a55043e0a7f0ee60629), (0,
              0xe5a09a90f0009ca0ac5012e027f068c074906ed0ccc0eb900340dcd0bac06c4), (0,
              0xc46038006f0079109530a1a01170ab80dd205420d1608ae0b84079802aa04f5), (0,
              0xa810313090405c902380e590838083e06700e2a0eb20db2036103c00c0507a2), (0,
              0xa45001606de03d5063b0d43048c03430c9e0c95042609960a530b270ea00a57), (0,
              0xeb309250350059d0cb00d28023a099102d601500e5e099a0f0c05790ba10847), (0,
              0x3e06390ee9055e07a001d105d20aac0c400705010504580911021b0ed80b23), (0,
              0x18c08760bff01b405e9048e079005ec0eed01bc0e7a0e5602c903460b6d0d3a), (0,
              0x4480c1c0e3f0bf40ce80c34011f02c80d1006e40eee0b5e08cf076c00f70bee), (0,
              0x4e502e10501034b0873045b0cd60db1033f0bfe028901ef0cc50f26028100dd), (0,
              0x4be08410ca108f807670e4d0a0401780e470c1e07bb015e09b00407079809f4), (0,
              0x42e0131093b00ed001401860a3a0e670e92002a031a0ca5005309cc00cf0568)], (2375, 1634,
              2454, 644)),
            Sum.inl ([(0, 0xc63038a08890b210c94066f042d0b0f0c7c0bd8041003f70c5604cd08540824), (0,
              0xe85079e00ff0d740ec405f605d30dd00b310ed60ee401bb0eb301ab032a0800), (0,
              0x7db02a403b70dba0d920cd9052d0c6e015808af09cd0b4809e407d0081e0849), (0,
              0xa4800d50b070aea05c3087609fe08970b78045b04460976003106be025f02d2), (0,
              0xdc00724013d0556072b040305a50caa0ce7070c0e110c4b00f1093a0a9f059c), (0,
              0x46c03fb0dd6098001d4042001a60c4903400e870475097d0c490c0e09350b7f), (0,
              0x45808440c1704fc053a0af60879066e06fb05aa0f2302e509b90a770a7403a9), (0,
              0x7c70834072d043306de0506088c068601c205a50776090104f708c80a3d074c), (0,
              0x24c022308b20c050eb70e7606c9005d0b930cd206b007e3051d06b100c606fe), (0,
              0xb000c180a9507cc076205b201bf05a5092a07020b2907d2036c07cd04860319), (0,
              0xc74097a00a401850baa02350deb0ace074a01710eb409f300bb0dd90a520c58), (0,
              0x97505130f0c04610b970711008a03e80a8f038c01ce07910e430b2307ee0d2d), (0,
              0x53f00ed064c0949082e047a047c0b8c01ec08ad0cd704ee05b7050f02860377), (0,
              0x320df2035f091f095f026309cb0a2c018a0cc8065304810ce4090700400d02), (0,
              0x40502740d9c00ca019005c40aff094606ad0673024903be03a50e340e5a0a73), (0,
              0xa1504ee0b5e002303b50c0b0cb60f3a05fc0985065404ff0d5b05720b590047)], (2940, 3813,
              1331, 1678)),
            Sum.inl ([(0, 0x30f0d83077302b201ed078f08190c5e0c1b04420e4d07c5035301aa045809ca), (0,
              0xc6303f600fb052c02b6023201f608110e4e0849067a06c209a204cc0591090c), (0,
              0xb3e07a70e0402fa0dd90f0b084409d009e10d8701cb040d0d9105cc0389022a), (0,
              0xc8a00d505a6049c0bfc02a20421028402b601920c5a0ced047a02ed08660272), (0,
              0x50a0e6e00ff0e3f0d45059406e20c8c00ae052005d208670ad80b2d06620bba), (0,
              0x307075b0a9109df0bf308b7052403f4060b0a78032a09260a310b11061f09ff), (0,
              0xbbf09df02e00e7509e50c8b09b30c180733005302050eaf042d06d609e70311), (0,
              0x2650ca401250cdf06e00ccd07d603d50e31078c0928013f0a5200540c0c0d5c), (0,
              0xd1c0b9900a6007002560c9d04600d770e320a980e980b810313067a0baa0959), (0,
              0x2206f10e4f06bb047c072b00480c320c8502f30a3303e60b4a09c1037a00b1), (0,
              0xf290a930cf5062e0ee503960abb061303c208250676082b052306680b440b22), (0,
              0x1570a0d06a30dba0b2d045a0cd1089206490ec304ad04400394098e0ea904f9), (0,
              0xe5b07cd016d07ba03ba041704040923038d090709eb03200ceb01a40bf109a1), (0,
              0xef8000509240d860748091b0d830df303b4067f0aab08b90ca50304040e05de), (1,
              0xdc409730c4504e5061b06b105730df0)], (2835, 750, 3189, 458))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((0 : ℤ) * u 0 + (1 : ℤ) * u 1 + (1 : ℤ) * u 2 +
      (0 : ℤ) * u 3) % (2 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 1873 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 1873) ≠ 0 := by decide
      have h2 : (2 : ZMod 1873) ≠ 0 := by decide
      have : Fact (Nat.Prime 1873) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 1873) ≠ 0) := ⟨h5⟩
      rcases hArith 1873 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 1873 hp h2
      rcases hComb.2.2.2.2.2.1 1873 354150997200 724 216 1 379 2 1 ((878, 538, 759, 164))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((216 : ℕ) : ℤ) * u 0 + ((1 : ℕ) : ℤ) * u 1 + ((379 : ℕ) : ℤ) * u 2 +
          ((2 : ℕ) : ℤ) * u 3) % (2 : ℤ)) =
          (((0 : ℤ) * u 0 + (1 : ℤ) * u 1 + (1 : ℤ) * u 2 + (0 : ℤ) * u 3) % (2 : ℤ)) := by
        rw [show (((216 : ℕ) : ℤ) * u 0 + ((1 : ℕ) : ℤ) * u 1 + ((379 : ℕ) : ℤ) * u 2 +
            ((2 : ℕ) : ℤ) * u 3) =
          ((0 : ℤ) * u 0 + (1 : ℤ) * u 1 + (1 : ℤ) * u 2 + (0 : ℤ) * u 3) +
            (2 : ℤ) * ((108 : ℤ) * u 0 + (0 : ℤ) * u 1 + (189 : ℤ) * u 2 + (1 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((354150997200 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 1873 1124 354150997200 2 724 216 1 379 2 ((878, 538, 759,
            164)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1871 5)
          ([Sum.inr (false, s45Deg2 1234 172 302 292),
            Sum.inl ([(0, 0x5af00f2063d002006da007f06db047106c5040f04ec06b9046f032002f0074c), (0,
              0x9907190114069a036e00e4010f00c1007c00d204a3032a01d10210036800c9), (0,
              0x3f3008306b5052802b400b8072804860689053401fe0390062f034806c703e2), (0,
              0x57406940181043b0029070c0717049c06b801c404fe0083036004fe03860570), (0,
              0x47306e10123016202f2016d00180230014f06de010b003e04a505de05b4006c), (0,
              0x39f031a00cc0385064306a40255065a03c2055b03af062001370733003d063d), (0,
              0x6b20684002703cc066803c9029606c405a2042b03a5054b0418047c046506f8), (0,
              0x132017e06150283024504f505770698033803e40370055905b7032d057200dd), (0,
              0x5460075047700ed00460150040e0041063105c300be0429006800360147011d), (0,
              0x2d901320448014700330083072703f001e4032e025503d305e10307045f00c8), (0,
              0x2502cb057b01fd0258020d0380051b03ae005c04bf0434058c06de04ee00d9), (0,
              0x5b306bf002a073c0571027801190615036b03f7047f03c607110407018a04fe), (0,
              0x17b03e5018e06a00095071706fa0168057b05cb0646029f03da01a80267053b), (0,
              0x25504fa028e047b021e065b00b7074904bc0109057305c7029f058a037302a9), (0,
              0x1640683023f03b90129071e047b04d804f306c10088010b028d06e2025903c4), (0,
              0x55a0020061d05ec02620319028602c9037805e501530287040f06d400c60058)], (478, 1406, 109,
              1249)),
            Sum.inl ([(0, 0x657037102f004c9043c00e90327047501e7007e03d50456021e00c006c5004f), (0,
              0xea00b5025c025c011c0609047202df03e6012703cb01ef043501d5065c0396), (0,
              0x475040800af004b0114058a01d40737042402930628001e017f055600d00552), (0,
              0x30c036206b904e5069903cb030803ba043d051e054f048b03b90531062201c6), (0,
              0x73304e901fa0511036100e80039066805c703d900ca0092064a03e202f100b2), (0,
              0x200006a040f040601e7022303dd04b10163040805300627028d042904610242), (0,
              0x484044600dc01dd05210588073f05ff03540606039200cb06990145037e00b5), (0,
              0x3f100aa06e703c6068b05b800340261057901da0674028f04190598035b0383), (0,
              0x14501520039012b03f000e004b2048301f603640164022d01a0022203c90310), (0,
              0x1b902b505e80494010b032001c701c2056f061606fa01ec0639014504eb004f), (0,
              0x21d01fa031504b9074f057f02ee028a056c04a20404018b04b5058701cc029e), (0,
              0x43b035e041a05e40123073806e200f6028c016804dd02950206030603aa0315), (0,
              0x141030c0649003d00fa017405cb016f052400d50366008e051b06a206450190), (0,
              0x6a2052903f6046c011a0532000804dc0070020c065b0050072e056d062e00d2), (0,
              0x5240073026306b407390226001104140089005d00c00663049d05d6054b00c8), (0,
              0x6304860137019506b4017f046e02fe06f4005e065006f90257063c029306fe)], (1360, 701, 1229,
              394)),
            Sum.inl ([(0, 0xb306c2047c0280015d00ef011e01aa00ff031c022701a2023e007a02980264), (0,
              0xb304b001330031068c05a90657073601bb027804470376040e0343032703cf), (0,
              0x33c044d039d03c604c0056b05fa048f05570507017403b2005b06a5034104a3), (0,
              0x54402a40706067301e106e102c80280015206460324037805d70369018c03e9), (0,
              0xd603af022502fc04060108010902cf060d02d30064003d038b065405790219), (0,
              0x1c3028e03e1008e047d01fe057501fe05d9007d043f03410132065c0240004f), (0,
              0xc000aa064102b10297038104c006b605b705b103cb01ce04c501f705e7072f), (0,
              0xdd038302ef049f0015013a05fa035e0445021b00db031f006c02fa008a038c), (0,
              0x10604800393055c00a10190027c00670209040802bb063e05b306d5055d03b7), (0,
              0x25703960128017c0668041c047800b5047602d70470052b02760091032603e2), (0,
              0x42c003806f9037d043e012201af00c70273008300660376009a06da05160357), (0,
              0x51b063f052b0487013a033b004c014d070f02a906cc056106e504f802430375), (0,
              0x59e01880745061d02e5006d009f062901c605dc064c06af01f1042601450617), (3, 0x1df0196)],
              (1154, 273, 1473, 985))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 1873 1124 354150997200 2 724 216 1 379 2 ((878, 538, 759,
            164)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1871 1868)
          ([Sum.inr (false, s45Deg2 1154 273 400 888),
            Sum.inl ([(0, 0x34306e9031e017604d3042c012e002d00930583037c01ff057f067003a00283), (0,
              0x29705ca017d0746071b026c05e3035b025206a7037d01060483020906450580), (0,
              0x512064205e40094002600ac0597028801ff038d01ae067e00c406f1049e06ad), (0,
              0x2c0045b0100037704a400cc0434064a00df045102ce0597038601cc019d0481), (0,
              0x37d0397022f02880126062f001906fe01a0053e0081015b02fc0001000902ee), (0,
              0x610073002ae020b000404f0054d00e3069e027d01aa00f900b0060b03940537), (0,
              0x6a70308074e0734074406e5056c024e0215061404cd071006e5024802480664), (0,
              0x1fd03ef04aa0393058c069706cd04cc01d2072c00c906f4006400cf037104d1), (0,
              0x66305e4019900850194049e0420070301fb050103e2057506450167023b021e), (0,
              0x5f004ff0292062b028300e103ed026e021105ad01a801de05630349028a0492), (0,
              0xf3033305ab0227015f05c3063d063b00d300bf06960438037403920156001c), (0,
              0x14a03e8050c01bb00ad0722012d023105d6046d01640699035e015e04f705a3), (0,
              0x25500760026015302310334050d02b605ce00e501f3007a001803ee06000105), (0,
              0x21707490242017d003d031d0733074a06820049030c06de02ff04e104d70492), (0,
              0x31704480690059d0290037f04230197027401720027035c03f7045b02460106), (0,
              0x720030101530224070606a5015904e1017904660316034202ef0708045102f8)], (614, 1257, 529,
              663)),
            Sum.inl ([(0, 0x3b6043d05c7012c057c05b90265068e025e06d9015c074e03de072800b503f4), (0,
              0x204058803fb03af047d06b20175040e02d80087007f06ee0059024b00340058), (0,
              0x59401e400840531026d059106f802300402047f063804dd0445029800e30384), (0,
              0x24a03b7019904920052021d0633008a00f3029d022b037b04f6071d046f04e6), (0,
              0x1b303a903d4066d001e054c052803b4002b0681022502a30189002b05b400a3), (0,
              0x6d003f6040905bc024904fb02ea06f90296040d0447022801f7059206910345), (0,
              0x2ad055d00e202a7027203c101cc04200207007d03860221003e04e7029304a5), (0,
              0x34502a0063302f60079025102f9051e061303e2062601c60294063c07320144), (0,
              0x66806e4007902a701b800d5032f0648013c03b3025b04a7050604fb06a5030c), (0,
              0x2ba03e9016e064c0264059b0005038a0434040105090389024302c3044104bb), (0,
              0x30e047301fa052f0310020e020b02e4072404290433001000380094025a05bb), (0,
              0x91073a04ca00a6069101c5047504e4074c04930266052d004503af004e01cf), (0,
              0x6fc06ef01b703e906e901a1045703fb0709009203a2040603e80229018d0588), (0,
              0x6060188013b06eb057c005f0339038b033d0090012e049f06e502a80259005f), (0,
              0x45000bd022606610135027e028806e1053c037c072002c702e403d301a5070a), (0,
              0x25501750083048902d101bc04ff051d05be07300490073003eb0182029e0450)], (254, 673, 855,
              1023)),
            Sum.inl ([(0, 0x4b704d0034103f2064e00b2022700570215017a038e02b1021e05b9054506f0), (0,
              0x671020f06630624043d02840186048b02590326061b053b05a4053104960217), (0,
              0x589049201e201c5065303a7072104dd06c005f8028b021001e00117042e0737), (0,
              0x3e6064c03a505ea06f2018906bc00620385019d009600fa04b20704031704c2), (0,
              0x436027902e8014d02c6034a01ea032b047001f6012800530274059a038500a6), (0,
              0x648074d05c90161048c02bc0090065b01c904bc027b053402bd019e016d04e9), (0,
              0x2a70573044e024000ae0070030c0207051f00210242033f060c048a0453016c), (0,
              0x67b06df01510262019d06f206a703f40061058a0580050100fe050f063603f8), (0,
              0x41f01ff0575056b01340141022503a303a60245073303bd001c004106580328), (0,
              0x2d80366033e04360661031c0344016d054f034502a005f4038c04fb001302f2), (0,
              0x4ec03cd009b060a02e002910669067f016f00be0596000e011e069405bb033d), (0,
              0x329027d02c6070f040e04b306a3012704f606df073400a60051034e0703032c), (0,
              0x3af02b701c200d4039f0604022e054a02ea05bc018f0284050902d2026b0730), (3, 0x4140449)],
              (1234, 172, 1571, 1581))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 1873 1124 354150997200 2 724 216 1 379 2 ((878, 538, 759,
            164)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1872 5)
          ([Sum.inr (false, s45Deg2 875 971 390 694),
            Sum.inl ([(0, 0x743029501a5019b0162020800d10166003803f802d306ac066702d1010f039c), (0,
              0xd9002e03ac0090066702db041d03cd028704d603640100054e05430178001f), (0,
              0x62003d4035f058504f30552071903e5007303a3071407500488052401160429), (0,
              0xe2048406290654058c057805ff0350044002ca03e3037c063c068501c100ff), (0,
              0x5a902f20476048b012e0437011c056504a603a803400096025904e9052502af), (0,
              0x21604ca069b04f9030601860648048c0084005b02c6013e0250034806ed06b6), (0,
              0x4fc034e0322070a05d6029e0691059f006000eb05b7061f0473005d07140596), (0,
              0x100e206f2073d04b8025703fd0734063501e204b00177029703e800d80659), (0,
              0x576023900dc025401ea0675036b0237009f0512028d0648074d043906d100b4), (0,
              0x6006d026c005f021304dc036b03c30714013e0189006205920104038702e4), (0,
              0x74a01ea069601f9004300f305dc0145008e00e1017706ad053c065203510704), (0,
              0x32804b10418048302ae047c0382034302e0022d0662040900e104c804fc0081), (0,
              0x3be059903df05e3058404de07410134030204630604064a02e3070b041806ca), (0,
              0x28e05100084005803c7031e03db05fa031001e70419042e023006e2052b0589), (0,
              0x3a03f7011806c701f604d5065c030f01f4021a06b4009606bb05f906c0045a), (0,
              0x651021c033b044603ec00de0626070501bf073a05fe058e072f010800f701ce)], (1578, 6, 620,
              846)),
            Sum.inl ([(0, 0x2f30297010c00e000cc06a300bb04bf04da03cd030102d6018203a902da0070), (0,
              0x65a03bb03f200a1008501bb047f04a0048d040e043d040704b9028101e901de), (0,
              0x26603c300ae0208006c06ec0358048704e001d8019402ec01cc009802a000cf), (0,
              0x3f5011b0013046b06ba057d007a01cb022100e8026c06d2050f000c067f06ae), (0,
              0x49706770642060d015a022b007001c50494019e02de004600ae03c402480153), (0,
              0x53701b106a4051606e900ba0338026005fd0707021402c604a20119039201a5), (0,
              0x66c052403e5060d032e0697061006ab04d7011203b9046905a30044067f00d3), (0,
              0x24f010f01d900900641044003a404ed07130150059605b2015201ff04f30362), (0,
              0x5fa02f60485049704e80013058f01c903d20401002100340134038403f00606), (0,
              0x4bd02160215030601090393071502db062e04e00245063a05fd0482006205dd), (0,
              0x2be0508049904b90294012406cc02a80194052f015f05d1010f04e2074c03dd), (0,
              0x1a0057d00c8048c033a04ab045f069301940058021601bf039206e303ba0160), (0,
              0x636022d00fc01cb00720476007804750484044005870522036d03df06070578), (0,
              0x536061e019102d6028707440703058501ed0340066404ca05eb043d00830705), (0,
              0xfc05e80234039b003000fd010c00fd029803300410056605b00154011f065e), (0,
              0x16d0061059b00b104ce05e90233060501db004b013105c5015202ea02b8005e)], (1730, 1561, 3,
              809)),
            Sum.inl ([(0, 0x23e047c059a060800b904800128035d04d70683066b04ba03bd06af046b0691), (0,
              0x4520526025500d702af06c905fc01f7074d019801000326033603ea02f30557), (0,
              0x5fa02a3055a059f065b01fe02800435049d003c049106a90218054c009a0588), (0,
              0x5b30111034501e0019700c902a8003a02e506e7063b021a00c6026600e10700), (0,
              0x58e03fa074b016604c106a2052304910319056e073d01dd055f050201960030), (0,
              0x3000168022f01c7027604c303f203220266002502da00f1063604cc026401fe), (0,
              0x1ae0023001c036105a4064200b300dd02e606e8008103ad0652062704b20412), (0,
              0x7703d5024500b00734050104d600c70650052503a101b2036b05900711028e), (0,
              0x71104cd066d004b017202ae04fc072f05f7009104310573053d023e05f601e4), (0,
              0x4e1006706e6053c01ef0701008b016c036f03c3065a06c403c2027302f00675), (0,
              0x494022503520223060a020d024f03510044023d0327000501d4065b02bf004f), (0,
              0x66901aa039b0130062706b5054e05e103b603cd06ae061200fd052706da06c3), (0,
              0x6730405067e05a400dc0482010800b8004a0097042b06ea01be002b06cb000b), (3, 0x38f015b)],
              (329, 166, 682, 163))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 1873 1124 354150997200 2 724 216 1 379 2 ((878, 538, 759,
            164)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1872 1868)
          ([Sum.inr (false, s45Deg2 329 166 1191 1710),
            Sum.inl ([(0, 0x1080646040501d301a7030c04ca06bc0389008d074100f7040203a6001200ca), (0,
              0x1d1042604b70381010f04120352047c02d9034c06fc0237008b010d05a20160), (0,
              0x3d807110227051f072b00fb053300a205d305ff05a9066406da0677044103d7), (0,
              0x49e0174072804e2005e05c10271000c04c1028c02c60304070a05a200ba053c), (0,
              0x31c05b7042203e503a204d9007d02dc0737073e01ce007003e600c904090223), (0,
              0x480016306410448061d02940734054803b7067406e406b100aa033d0258070e), (0,
              0x54401d904a3072103d4039d00b70293032905f601fb060005740531009a055c), (0,
              0x4b8069406560740065d01da0287052f01920517063f06f805ec02a901b40626), (0,
              0x4080674069702dc034d001d01d603ab052f03fb020b036304500492046a069d), (0,
              0x50e0316056f05a4017101720639069805270440065c04cf012101f0043f06b2), (0,
              0x26d06f8004202ae0123016702a7007a05d3006e018e002c03840745043001a1), (0,
              0x131045b016803d5032702d103d5070103de0207067804db0159016a063d04ce), (0,
              0x2f9024d00770212063305aa05a005ad005802710213007305d2064d053703af), (0,
              0x5ee03a201900636004d021204cf03e001930115045901de011d052905e601ba), (0,
              0x43106f1036000a40537012b03ed072a03e702fb02e7038e06910692050c04f8), (0,
              0x42002a4030a045f00f703ac004d017e01f901e0064500be071c041601640406)], (66, 399, 1080,
              1047)),
            Sum.inl ([(0, 0x4f9045701e4024704bf071b008901a9046503eb011a04c0007a003f05220416), (0,
              0x10e06ec03fd02ae010202f6007c04b2072f0557004f0691035e01ad06c10695), (0,
              0x6830360045500b6025a016e033406a800aa03e800dc018105ef00040443006b), (0,
              0x63069206e006950241070b05da06c905820268047a042502d704a000f10626), (0,
              0x15e027d00a900ea06eb00cc03e8009d03b501c6042b00db029e069b0046028a), (0,
              0x1f5073f06af002e0291042b0245022f025d050b041804d20126022a031d04b1), (0,
              0x673047501a402b202340005071a012f01f302e8043d0666059f022501ac060f), (0,
              0x2ef074c069506a1014b0340008104c7069a04a102720579065c06f000960643), (0,
              0x5cb06e3003a02d0010d01bf060f01f5004d02f8068006af067e071003d104b9), (0,
              0x71d0063015c004204eb05fc047206f404440357053506e9026f02b400f00731), (0,
              0x4960318067b06d6011f02930362046506dd04e803410285049206bd03f8063d), (0,
              0x64704b2062b06d8056e03d701dc0398059603d30529065a059c03140685070f), (0,
              0x4ad03b8053601f4035a04a003c20052046f013e06cd057d0155059806de060e), (0,
              0x57a07320195054e02470060073c05290446044201b206aa01bb0248001003bd), (0,
              0xe1002000d5070e053101550207016702a6061f04db02ff074a003a05b00580), (0,
              0x650012301bf0538074604e601370466059d06d601f1021102570505008c06a8)], (946, 1800,
              1700, 1012)),
            Sum.inl ([(0, 0x686050f0240037904e404f0063c01d10652000501fd073700b502be01be0212), (0,
              0x32701f702ea05d7063d008903c2043b045304f2021f058502ad06e8047e019a), (0,
              0x271031706ac04d500bf073900fc04760580041c04f104d906e2042e032302f1), (0,
              0x1490212009d03fc0370033601410608026905ea00d702ac03c1061a022f0172), (0,
              0x19a01b9063b023606560330046c029203fb00870578045006bd04ad02c90377), (0,
              0x5f06c900a5042d030a00a905f405b7067e00a40521014a0610063505e1062b), (0,
              0x1c400280286039c013a055c00cb02fc06f206ec03cf01ec0265067d05d60240), (0,
              0x42105ef006602920552013a04ab030d062903ca0419015f039d04c4042f0165), (0,
              0x2740476019f05030441063304f8050700d203dd0534006f052905c007190382), (0,
              0x6d905b10124024e073301da050c034a0039064c02ea04d9039c029601c3017e), (0,
              0x5be0136009104f5070603390507041102a3030b035500580699024100e406b6), (0,
              0x5d305e90351040306e504e403a30024063a03f700430018067b046f027200a8), (0,
              0x5b004de01e0048b03d001aa01a60683067d0213015c063e01cd015e02840221), (3, 0x12903aa)],
              (875, 971, 1483, 1179))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 1873 1124 354150997200 2 724 216 1 379 2 ((878, 538, 759,
            164)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 5)
          ([Sum.inr (false, s45Deg2 1830 277 1703 1156),
            Sum.inl ([(0, 0x102040001c402e801fc0557030102cc015f04230266057e01270120023d05d5), (0,
              0x28006c401de074b06c3065a015104ee06da045003030319013506bf01f70573), (0,
              0x38e05420355057e0149044906f101110568027f0415071b040d02d206340484), (0,
              0x38104eb06ab053a01ef06cc038905020607018e00120288068503c7052d035d), (0,
              0x3b1030b04a800cc051f0214074f031f01b702dd06e20259022d0531022904e1), (0,
              0x304043602f3016b067c0600004c0284009c06d4010a03db059302b404750128), (0,
              0x7280427072f00ab017704070298017b01580297005f072104f006aa039800d0), (0,
              0x38d063a01ea02bc01b90556035a004604c1066706d8012403e006f106f2073e), (0,
              0xc506c0016206970284014600a302e404ef03a9036801ab028300fa007c055c), (0,
              0x4a00002035a0623020505fd06bb05fd00c5069a017104d7033c0211044b003d), (0,
              0x21f0075023106bd0701051b054201c2001e06ae0058074c0092063502b70571), (0,
              0x6db0556047102a103dc02e5064b048c0690019e037903bc0580051003220293), (0,
              0x3b7060c04a003df06f6039305c4006703950200059400b400ea032602dc03ee), (0,
              0x3cd00980204000f065305da000400a4039d037d062802c705ab032e040c01ae), (0,
              0x32203c1007e05290179034f006d001903fb057b06030123015701a8035b0700), (0,
              0x20a03b804cb0496017d018105cc02c90698032f06aa00990058074e04c4009a)], (965, 81, 1236,
              108)),
            Sum.inl ([(0, 0x73d05cd015f01ec01170043003b0411010b021e02a2015006200402035604ab), (0,
              0x6f2059b013a01050447036f007204c101f90639051904b200b5030401630403), (0,
              0x64e021603b7025905a30615043704ba03d20705053e05ce062b047b026f0186), (0,
              0x4560531042a00630424062e01260076073606000637062a0737058905440058), (0,
              0x1f904db064000ef06e506ef0575053b0748059b03bf0028059102a6014104be), (0,
              0x700068b00f8048e063e0401038f059803e60745072a06910270010b0221069e), (0,
              0x16c06b603cb010a01b5050c0233020b036b072f06f50597053f0393043b04c8), (0,
              0x90003d010206a60552002907420645021200350303073001c105a204ad00fe), (0,
              0x5de01f405a504fd024b02e103a4055904960369006a064605fc063600f5051e), (0,
              0x22074a039c01f804d8045004e1044f0225007406ce065602b70187012306d9), (0,
              0x3b5059200ac01ba062a00d8069b039e016e005b01f5039e06b4061f01910271), (0,
              0x1d8005703a805b6010b04ef05e101aa03b90747002b02070192066b032b026a), (0,
              0x34c0247018305ef001c033c061a025a055f00cc06df01a003ba031e03430669), (0,
              0x48a05a0019801c707430392031003bb059a050100c905ba0365024803eb00dc), (0,
              0x730038c00d906cf070b044a000304cd043406c402ef030104470367016203fa), (0,
              0x34603490722074a0528006e0676012c01e7045104ba068c0430038c06ea074c)], (1522, 1764,
              328, 1644)),
            Sum.inl ([(0, 0x1c9068106a50402010506e8006004ff067c0554031004be052b01e00400057b), (0,
              0x32100b906f306f0054003330178004f04b80044064303b500ad0397000a0328), (0,
              0x4d502cd03b404da039204ad0435063800e203c8043505ec039c03f903270306), (0,
              0xd1005805bb050a0224028a03f104ad044c06d0009700a6027502ea026e056b), (0,
              0x60104ff01fc005a0417021c06c500e005120518040502b0034905c9055d04e7), (0,
              0x71404d70179028f013b009906ea044405400494053301310242013902140617), (0,
              0x2680344057d054700a602ed055b034101910098000401e9035801a001ae0042), (0,
              0x70904f2058305030387007d056c050c052c0486028e021f02dd03ed01290232), (0,
              0x3ad047b00d2026b03d30246053c05a1026b03cb0588059a0674016103f90398), (0,
              0x631072b042d0180073202cf023902d405f7057c0586011405f602870468012c), (0,
              0x654053105f205300038056f04e104c2048404790268029a03c901fd0493031d), (0,
              0x1f902c605c603db03d700b001a1019b044d000903a206c20684049f0183039b), (0,
              0x624049d03460532021504420040010a0238030c05f801bc03a001e80565028d), (3, 0x30a016d)],
              (476, 1508, 1517, 413))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 1873 1124 354150997200 2 724 216 1 379 2 ((878, 538, 759,
            164)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 1868)
          ([Sum.inr (false, s45Deg2 476 1508 356 1460),
            Sum.inl ([(0, 0x5205aa015307370198074b00eb01e4071a05300308057b01680201016f00a4), (0,
              0x318029c05140145054204ac0702033700d5028701e104ae07100735031f02ce), (0,
              0x37405550292060c0026066e0094010b025c02c9051e029d00350571001a0315), (0,
              0xb702bb00d70094032403b400c7022e00c50176033305ac021206a107470158), (0,
              0x10d073d039f00940654018900850696037803cc01f1031d02a30526010a0530), (0,
              0x50042a02e8005b048d02c4054b024e0221072606240169008507440536060f), (0,
              0x4fe069c0530072a05c901f6052902a506cf073305e2018f02f9065a0379074d), (0,
              0x9e070a073803b3007304c00548031802cb01f6016a00d4000a027a06a600b5), (0,
              0x619070f02b9036805e4060b012c04f3050806bd03d203410257050304430509), (0,
              0x2d30573030c019b01ad06280007043f022600b4038106b802d1053301b00232), (0,
              0x4bf035f0643029005b503e7019e05680040058a045f037d01d50442053904a5), (0,
              0x2fe055401df0397054c00610658049705580068047100a605ab05c800bf03d7), (0,
              0x1cb02d700af074d04d9012c043d01d402d002ba04e1045600a902b40050038f), (0,
              0x4e9070403b6045706aa0738054106c104b202840008043e038c053a002a04c4), (0,
              0x1fb04b9048302da0409067d003e035b03ff055b01a901ea03b202a802e20320), (0,
              0x7901d8046901830554013703560125051d04d00733066101750118061204d7)], (1628, 1311, 154,
              1204)),
            Sum.inl ([(0, 0x20b05cd013a02d2014f03320646009605ec05f102dc060d05b900d003520705), (0,
              0x36e00080171025804d9065202d701b804f2033703dd0258038d065c021d01ef), (0,
              0x15306a1009d045800a2057706d303ca06d3070602320667022b0127072a070c), (0,
              0x3ca0345057e040f05d4001400f90098058a020c0645037c0600051e063e0199), (0,
              0x3e201f405f2058d04b905500091036c03a304fd02c9050006b1053e05b80391), (0,
              0x2f3028a052b0391039d064505260193051e01f5049101df06d4050703570193), (0,
              0x2e103bc01b5051f03c701cd0628021f0227048703a5022105df046a035c057f), (0,
              0x2b061d02fc004704e201c3007301ef0347028e01ec003a01250585028b0020), (0,
              0x4d102ad03f8060501c606a7063505aa03d605b203ca00d803d70563069200b4), (0,
              0x4f605c201aa0140010b00ac06ad05fa05b6016b00c805b4063a03eb03cc06e2), (0,
              0x6d006810424065c0262060600570327011400f9016d041405780197045d06ef), (0,
              0x5a806db04a001b6044906df04710054074d00ba025e04430489037805650377), (0,
              0x7180048015901640484051104ef0139001c009905d002160396066405aa0472), (0,
              0x2410735031d0727041a057d0346008902fe06fa041905740664029a00f50516), (0,
              0x51f03ee0604013601c6053001aa036c053601ca066f004e03a40615063006f8), (0,
              0x1c40564015304f9057e04b9013902400656028900f505d705fd059d051c034f)], (1702, 1301,
              351, 953)),
            Sum.inl ([(0, 0x4aa01470604072204dc0556046a044e06400004036f05ec01cf05880177066f), (0,
              0x4d8068c019c0298057000fb061100aa022a039b0389072f042e004f06550285), (0,
              0x3fc06a80394049e0220042902c90007068c047302f60577034c06c9034a04bf), (0,
              0x590045a05a803d2007701ed045106c301df0357044d031e06f6004f04470467), (0,
              0x303063001b1066e055c050f05ab02de043800e202610449050504be000f0258), (0,
              0x2a000dd02b504a8057b007c0660055006d302f900ce05ef064402c5073f0476), (0,
              0x4e6021d027d034d072f01920524018106de04f504f60664029e069d049504b3), (0,
              0x5b301c20044020f0475043906ba070304b003ea01d505b10253040e06550134), (0,
              0x11706e2062e050103d2009a05fb0275053a046801dd00c60568028902210174), (0,
              0x4b20077074b02750302002d029303bc047a0733026a061f00780622053b02e6), (0,
              0x22c021804a40142037c003b02be05a4072e002e06ba0544006301f6001e0685), (0,
              0x15807450438017102980678006a057a0652005b05ce059a059606b005400615), (0,
              0x1ff073604db03c90549067c065100fe0376032e04ca001f07460502073805d7), (3, 0x3780008)],
              (1830, 277, 170, 717))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 1873 1124 354150997200 2 724 216 1 379 2 ((878, 538, 759,
            164)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
          ([Sum.inr (false, s45Deg2 520 878 344 1802),
            Sum.inl ([(0, 0x1b8043c016b023d0451004a011300f203d30027052d00bb0750066105b503c6), (0,
              0x4eb064606ba04f0074202a904410247011304d0010304a1046905b305fd0546), (0,
              0x227032a000e069b04f0017e0686036d062403de070a0059022b00a3047b01ef), (0,
              0x24a0276013d009d04e50513057600180196003f04d301e8040d0343073f01c2), (0,
              0x2a206d104690507011d06bb0233036a01dc01c9041103b200eb022601c6000b), (0,
              0x6c4069b013a01db04da0024050304280258067902dd03a503cb044e00490741), (0,
              0x3af06110275072502e102a10431052e029b05b1069004ae00e500de01730497), (0,
              0xe4027f051b011b03c206bc039d0508001603a703c103d4053200a904ec0316), (0,
              0x72029b01e0024f05f904b701d200060477032803500446043501bf03b30091), (0,
              0x4d002c2023b064205f905e3033b026f005f0410062b0087050501f6059004be), (0,
              0x30800c500070285071302a8032b034603a3057106f3012806ce04870511069b), (0,
              0xc053e006904d0021701da02ec01cf058c00cd02e3028905db00df02e600d5), (0,
              0x5f8011906a006fb07420714007702c4040b01f100a402000123052206c2031d), (0,
              0x6e03cd00c80676010e00ef057e050602c80365059901250734058402350641), (0,
              0x491024d050a06eb06e203db010803d906f0069a06b80511030405e40532045d), (0,
              0x6c10053062c051302260312066b026001f8019e00f20497011f0222007800b5)], (234, 730, 1173,
              1282)),
            Sum.inl ([(0, 0x72b02ce05f703d606cb07080662036804b003b006a1066c00ba0295045d032d), (0,
              0x5620724020c05dc01520731016b017d0444031800e005810241057001bf060d), (0,
              0x255064205f403f205de03ab00df043f01bf026e06b701f900260020021f0142), (0,
              0x1e607260398052602ff055203fd00ca055d0322052a05fe07450608057e0070), (0,
              0x4e00631005f06e906920739033d05e2023f06e903cc06c6014b0297060a02b3), (0,
              0x4002f3043d05fd021301e406ff033a05c005bd01c903f30514057806ef01ef), (0,
              0x71804c8067a00f701d1047d008c004803ca053301c804800588026907120692), (0,
              0x43b03a505620391019400820248029b032a05fa040c013405a40236044306bd), (0,
              0x9d047b009a028400730110074a051201d506bc068d009305b206ce03d2051c), (0,
              0xc1016802530107010806a106d70035040b06b004be02b10613037002c70553), (0,
              0x4bc02cd073f0433015800bc029f03f301ff0362042e028d06ae015b0016074c), (0,
              0x51004d3008b023f000b06a101d40432037505b20399003701b503c904b804f1), (0,
              0x56d03530555030c01d905fd05ed0699046d04c306910471016e00a4035500e6), (0,
              0x5b404de029e063f06530009013a018e03e20001015e0695024602d803cb000f), (0,
              0x3d002a0581013303e404a4042b0427023d06a9016101a100bf03ab06c804e2), (0,
              0x3af004802ec033b02ab0624058303e8045006cc02bc002c067906a403c804ab)], (1023, 1257,
              1215, 583)),
            Sum.inl ([(0, 0x1890477054c071e03f503a200bc071200dc0199013206250163032502e204b3), (0,
              0x29a046e0360049c0679064f01d6042000f304ab032e019e01fe04ae0495068a), (0,
              0x5905220619071b031203ef02b8047501f004e2064d022f053f01810654011c), (0,
              0x60703b300e2036402a401050141027101530264014a033b008501db07070403), (0,
              0x61a03f706340036015a05a106a504c006b304bf018c006d044c000e070f007d), (0,
              0x71003b90674064f057a06b701a8041605c4010604d0014506520652030203d6), (0,
              0x608055a03a8039f06590649016b0104038702ee045701e70143054f04940243), (0,
              0x39403a9024e045e065403aa0142061b01d800ea03af074e0066070f03fe02ce), (0,
              0x65805b704570263022101c300ff03a9022603e806e5020b02f1012e039b048f), (0,
              0x10603e1045005eb035c0395028e0649050f020d03e006820479049b00cd00b9), (0,
              0x347062e000b022d06330513046a0534049304a20636057600ec0748058e0417), (0,
              0x3b3026f02e903c400d0048f02b401d6049f0007008c06db030d0009012e035b), (0,
              0x247051200d001a0029306a100b1020106ef040d02730346016a01d30609008b), (3, 0xfb00cc)],
              (1373, 719, 836, 650))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 1873 1124 354150997200 2 724 216 1 379 2 ((878, 538, 759,
            164)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 1868)
          ([Sum.inr (false, s45Deg2 1373 719 1037 1223),
            Sum.inl ([(0, 0x2c70530043f05c204be011c037500be015b04ce045503000171035200d40462), (0,
              0x1f501d6014a0077030d03b600720343020805500462029801be067c035f0622), (0,
              0x5110661055c00a7074005f1016304b400bc0619063900c500b4019304ff0221), (0,
              0x95043d015a023a04540026022f006804e0008d0262038e00a5014e02a7004f), (0,
              0x17f06260216032503fa054d041d024405bd0052025100b1059302e9028806e9), (0,
              0x9505230510033b04a50483060a015a05b004480306006d05070345046f022a), (0,
              0xb5053c002a05d60473009b0579018903340195016b05af05e600c3037d0522), (0,
              0x2570727049301d5073f019706cb02ff0617008304b100ca033b010503970323), (0,
              0x6ed017e03f301a200d40549061a04960514069704e6058a055a03cc009c00b8), (0,
              0x21b06bb0456061605bb0429067204660266074d048a04a20253007701ec05fb), (0,
              0x53105480111048106ea01dc05d603bf01ae06e1021e01d103c5001c073a0114), (0,
              0x29101eb0332038e040a001302d605f30558007200510200038405f704b400ee), (0,
              0x43304ec0454000a00f8035706c1058e028302f0004102c6070d054d02230121), (0,
              0x707051c064f00960368031c05cf057206e9055a059202d500a7004706d9071a), (0,
              0x690039c03660287072002d805ad022001d601530399071605b70599043e051a), (0,
              0x216057e00530238057a040706a303fe01f5033d067b00f00652054f057b044d)], (972, 677, 355,
              1302)),
            Sum.inl ([(0, 0x604027704680405037e047806bd068c02d7021e059601a4020d009305a0050a), (0,
              0x50c06fa037801da052703ee026a0034034f046a01190402003d031e02fb018c), (0,
              0x74e03fa052f067e01f2041106cd06900231017206a702d801e6039205600228), (0,
              0x3c03e702e806710332071d010103c2028d02a103e2043f02650182021f0698), (0,
              0xd802410342008306f102bd070d074a001e06b5067f05f906ee04e9036601ea), (0,
              0x51a0543035e036a05fb044005eb00d500ae00de064102800366056006bf070d), (0,
              0x5330028000d02b5001a00db0400044e047d000302d1057400b8022b07470158), (0,
              0x4fe03cc04f6031d0535047101e301dc05430202041800d001b6006c01b4046e), (0,
              0x40c01a803f6058903cc01b8050a02860108054d05c604bd036c02fb03e705ce), (0,
              0x426010a065701a706fe063f03cb024c06ee004f05c60027029b00c000bd010f), (0,
              0x314066606720672065f059201e5068d03f90702045e06650558002500c60364), (0,
              0x5c405d1053400020454002001ec072a06cb010701b1056a04a705a0045f0613), (0,
              0x5c02f50747010002c2059b02b0046e0056066802e105c4006f0431031404a9), (0,
              0x15802d0048e04d403d70454033703f7061d070501960120060b06a101a300b9), (0,
              0x37f066c034f0231017b011d023f045405ad03760446008d0577026a03d903b4), (0,
              0x406004a0491023301f60601021001f30538061502fb0073022206cf0015066f)], (58, 577, 412,
              1479)),
            Sum.inl ([(0, 0x37203f50329011a050200f701f306d4011803c20093022d016f02d601780187), (0,
              0x3a4022d01d00079069e03300085055d06f7024f02d8006b005d024101a90008), (0,
              0x3bf039e02da030f06eb001603f0022906dc061e0245054305450523056004ab), (0,
              0x69306fd0492033b0005041b00f301a103f400df05c901b8005e072a05050337), (0,
              0x49304c5003a03c0004105d800aa064200b403b50451051802a9020c04960750), (0,
              0x59e01c40518068803e2012d061304f401920724020404430013036606fb01a2), (0,
              0x32e070c050206d9068b009c0028028a04de06c0046c001a06d504e6056a037f), (0,
              0x34d03f90270019d04ea01590062032903b502060635020905ff01a802b702bf), (0,
              0x18903a502d1007900f1042a063701400431013b03af02960552010800c9047b), (0,
              0x173066b044f052a00030714000d039302de02a2024c02e6028905ab070f03bc), (0,
              0x1a8055c009d06bb0233034f067f03c9060d013b04d001d60664030203c805a4), (0,
              0x114030905c905ba02d2021b02df001c000c0251027e03e805890193027e066d), (0,
              0x2c303dc05a900dd02fc019203d30649016102ae003104ef06be034d0503059d), (3, 0x15304f1)],
              (520, 878, 1529, 71))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1⟩

end SingmastersConjecture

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
# Mordell–Weil Sieve Stage 2A S5B8 (Pillar 6)

Proves `sieve45_stage2a_s5_b8` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S5B8`). -/
theorem sieve45_stage2a_s5_b8 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (183783600 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0, 3])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (7 : ℤ) * u 1 + (4 : ℤ) * u 2 +
      (11 : ℤ) * u 3) % (47 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0, 4]),
      (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (1 : ℤ) * u 1 + (42 : ℤ) * u 2 +
      (17 : ℤ) * u 3) % (47 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (-1 : ℤ), (0 : ℤ),
      (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0,
      3])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (7 : ℤ) * u 1 +
      (4 : ℤ) * u 2 + (11 : ℤ) * u 3) % (47 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 4621 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 4621) ≠ 0 := by decide
      have h2 : (2 : ZMod 4621) ≠ 0 := by decide
      have : Fact (Nat.Prime 4621) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 4621) ≠ 0) := ⟨h5⟩
      rcases hArith 4621 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 4621 hp h2
      rcases hComb.2.2.2.2.2.1 4621 183783600 1927 1 1840 4 1656 0 ((4176, 549, 1006, 1419))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((1840 : ℕ) : ℤ) * u 1 + ((4 : ℕ) : ℤ) * u 2 +
          ((1656 : ℕ) : ℤ) * u 3) % (47 : ℤ)) =
          (((1 : ℤ) * u 0 + (7 : ℤ) * u 1 + (4 : ℤ) * u 2 + (11 : ℤ) * u 3) % (47 : ℤ)) := by
        rw [show (((1 : ℕ) : ℤ) * u 0 + ((1840 : ℕ) : ℤ) * u 1 + ((4 : ℕ) : ℤ) * u 2 +
            ((1656 : ℕ) : ℤ) * u 3) =
          ((1 : ℤ) * u 0 + (7 : ℤ) * u 1 + (4 : ℤ) * u 2 + (11 : ℤ) * u 3) +
            (47 : ℤ) * ((0 : ℤ) * u 0 + (39 : ℤ) * u 1 + (0 : ℤ) * u 2 + (35 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((183783600 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 4621 3697 183783600 47 1927 1 1840 4 1656 ((4176, 549, 1006,
            1419)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 4620 4616)
          ([Sum.inr (false, s45Deg2 2733 864 1091 794),
            Sum.inl ([(0, 0x51e02190734070b0d990054029f064900f709ee0efc0c1e0ed30c72085601e3), (0,
              0x4bf07400075022904aa0388077c105003b506080bf00d3d1136091a09050d6a), (0,
              0x798023d07c203d703770188019401ce100d0e590915018e09990d0001e30f5c), (0,
              0x9e20980055e075908da04be0dda0dc904ef087a08dc0b4f0d1609710e48114b), (0,
              0x3cb0bf90b350afc05b5093104a209e90bfe010b0794014600a601550e5d00fe), (0,
              0xdca0608104f0e6605600f5708ae03bc0ecc0d500b420f17079a1042050d02ae), (0,
              0x7d10b4e02b80d7911d4063b02eb10bd03d71109096b076b069901c705760e25), (0,
              0x106b0f170a2906540c660778045407700c600e0c059e03790a7d0e6f10d80003), (0,
              0x51a0a1e003011e607700a94015600dc03c10837066f0c69017d05bd0a73117d), (0,
              0xaa5022707970633000a060605320f580f4a01aa00700ba110d20c7e0b250763), (0,
              0x3970f5402dc0d30090710900e0311f5101411340abd0d5f110e05b006620640), (0,
              0x78c106b10d60d35103602f804df11b310750c55014804cd021c07a8104507f1), (0,
              0xca3015e065d06d0083d061c0c201130043a02930b51055206860379072e09e9), (0,
              0x117700320a7909de041911710d98066202b00db40f6c0b9e046c112803a60e56), (0,
              0xb6b06b40b7308750544046e10d50b94009a0c7301d910a3031a0ec307980308), (0,
              0xcdf06b10295073804f2002600fd10500f72024a103d08f90e560d14113e0c9d)], (1176, 4491,
              1953, 3241)),
            Sum.inl ([(0, 0xd8c0f52104b111d0ae30c4c00581118090106cb045709030d29011511d405c8), (0,
              0x1f00c03006a023e0bae112507c309090f07110f0cc0058f01ce095305ba03ee), (0,
              0x8e910af072a07e10ba7074702780b0202da0f67058a0b11048a101e002c0213), (0,
              0xc87045c05ed09ba0b6802160ab903ce04530e8f0fba0acd04ce059806fd09d6), (0,
              0xdd607490f530ee90cc10dd80615021611b704630b1b0335113f09480132106d), (0,
              0x4580d58043e0083103301740a6d0183076600100d2c0863120a0ff20f28014d), (0,
              0xc65032704f202eb0b390ec21014004305961119037104810dbc00d503980353), (0,
              0xb00e2207f809ff06550da90a02030210c3101b01890cd50b6f0be10f390261), (0,
              0x111a016a1093009705f609da065c11ad0d3905cf000803a505f60d240ba811f2), (0,
              0x65f07e20a3b0dbb0730098303eb001b046b0fa010aa013509ed092e10bf01ec), (0,
              0x47b0fe60954081b0a490688001303eb03ef050c0b6e0d8a03fc009210180661), (0,
              0xf1606ea02d006f20fb700590e340f040d7c0fd90e870a9e105107b50512041f), (0,
              0xc160fb500170cc1014e06d40b6a08920fe20b4b026a016708c6046802c1077d), (0,
              0x11300beb011200ce10980aa302fb0d950b45103100f9069905be01700a47002a), (0,
              0xf2b08420802062d08ca0b4f016404370f8007a70c1102e908c70fa4035200d3), (0,
              0x54c09ab0d3204f0085a0ef30901067f042c10b6088c06230cc904f30fab03c0)], (386, 4369, 394,
              345)),
            Sum.inl ([(0, 0xc030477093f036b06b6081803fe0c1f06900bb004f405ca037d02f0056804ad), (0,
              0xfc506f709d5036203e903690cb90f740ba800ca082c0340023c0f650d00085a), (0,
              0xad40bfd0acc057e07d308b90ec007140a2b0bf200180de30e880dfd054d0ac9), (0,
              0xca9060907580cd507480d5909070ec71166053707220bba0a2f0825024d0e55), (0,
              0xe1f021209c10327112607d5032303710ce70d7902e40a59029a0b2f11550ad6), (0,
              0x1450cb805f80da80f5d048e086e02a205350d7a01a80c5e0d820a9e005f0ee3), (0,
              0x32803e70c410488008503c20c9403c404ee0261003306250d3e000b0889111a), (0,
              0xe7d0e7400cf0531073f0cf706780ae806421147040b0ab90172114e10640808), (0,
              0x9a80f1a00a80c2e05c10f1b06431101020511c40a7b0cca0efc11bd0e960ff1), (0,
              0xc980386086b050f020e0cab06650238097a00c30c0d0e590a700eb204f7024d), (0,
              0x5810f7110a5027c0a3a046f0f5d06c410230d3710f8094c0932058f11650d13), (0,
              0x10ba0bc000b200ed1095098e0ec6102511e80e6411a60bf80b6c090c0024004d), (0,
              0xfda11ca06e70c0203f804360a7805bc0d6407d10ed111680ea50365070c0673), (0,
              0xd33031d0af00ad60aaa0c620c4e06a8098d0f0f0f3f05130cfa09ca0eef0a22), (0,
              0x8c71201113105a1065608e70b30074900c610070e3601e80eb1034301680071), (0,
              0x9af0e5e02090dcf0f5f10e00c1c109a0d3e05d30ed608c405c60cbb0c970114)], (2100, 486, 234,
              2611)),
            Sum.inl ([(0, 0x13903fc027b11e1120b07e0073e04de0f8004f1011a0f8807d9070b08d310d0), (0,
              0xeb30d8004800afe02d70b7509f010ea08b00c1a11cd0a000247120c083905d1), (0,
              0xca304d703dd0c73095c069901db047d0658042e0a0105a4029610350fc9027f), (0,
              0xd8510910ae5023d023a05150f9406d405ab0927014d0288110d00880a8d04f1), (0,
              0x11af0d72010b045c0f550bac0ffe0909022a03840c3509bf01c40f880c790b63), (0,
              0x11180b7810df0157082b11c20c4111a007ae00470a3805aa048b00950ff6008e), (0,
              0x5690889041a0a530ad5006b002b10d707c611cb030510690b8b10700f6a0c20), (0,
              0x10f4100105f607030241087807580cb70c82072c018903ea042f025a01eb0ebe), (0,
              0xf4f0dea0e6709100f05047a070001e3084607e606bf026605910431037b0814), (0,
              0xb94042f0550025305501045118201df0a810c730cc4036701ad004d105901b2), (0,
              0xa5e02660d7e033d02500eed09360a760d4f02750fdc00a803d00eb80f100241), (0,
              0x831096b0b8e0ae80ad70cfb01f90a0d0be70b9606e8093607e30c550bd601a2), (0,
              0xc020d5901e70f4809c30fa007de02710dfc02bc08ec0eaa0c6b10a40beb03c2), (0,
              0x2ac0dac0968105001280ac70fa109f30d210da107a203db03cd004808070a5e), (0,
              0x1c50ec404d50ce30e820c8d0b2f048a0e7f089211a40ca8113d0619087b038c), (0,
              0xb59041504dd090103930183046005ab092f048708410f460dcc0350023f0783)], (3149, 1852,
              2561, 1119)),
            Sum.inl ([(0, 0xd8811ad01a80d7d026002c20dde032c0147093011ca01dd02f8020c0de40bb8), (0,
              0x6c0077909c30a2704fb0bf50e5604f90aad06e407280c5d10da10b608900cf9), (0,
              0xe6c040409810a0f081001690b5a03dd04660e3702d80d00030806c30def01b5), (0,
              0x7801a4032a06c00c9e03ef0f630474064e00bc046409040eba10570ca30013), (0,
              0xc9711620df2006809f009a803e0006a05af036e003c0aeb07e706c6061b05ab), (0,
              0x9ad07b60b550d6c103911b90f150dfa0c350cf40629084a0c0407120c640b0f), (0,
              0xd9f0ab8051609050f4f05550def0748034d0dfd11050cac068a0f9204860694), (0,
              0xaed0d4107b6010b06370eb002d407f00535071601f1057711b10e0d0e3c0e29), (0,
              0x155081e0b7308d40105113e042a00af11460f9a079310b9104e05ab10bf1085), (0,
              0x4ee010d0b38108c075800260edd0c3d0fb002fe0ec5012c08600d7d03f509b7), (0,
              0xf470d190b310e7e0dca086f0ecd0d570d480736035004e505280cdd0f3102e1), (0,
              0x11de00ac11cb0f14114a09f20c2907c509f0076c0c2508f707970bfa04280954), (0,
              0xa210d46092a06b70372026f0e4611860e0610ad014a055407710d8807c4099a), (0,
              0xd0f006903ca0c17087a0146076906861169056c016403bd027c064c09c6086b), (0,
              0x5c0049801a710ef00ff09de0b4f11e6085910f8083d0e3f10f403fd05580a1a), (0,
              0x39092508210fd60cfe11200c7206fd0c54023c09b30860075f008b0f8d0eb3)], (821, 983, 1814,
              3178)),
            Sum.inl ([(0, 0xbf50a2a103e0aea11ac08bd00390437051b0e2411290c3b0dc80e7f064c0c7c), (0,
              0xeb411610aae0044118d00ad0cf900660b2d08fe0fc810be0cdf06b203ee0031), (0,
              0x100a0b50107e0aa503be0a3f0b110afc0e020900052b0dbf08be011b0aee04a5), (0,
              0x21026600310c7f020f073e04a605c8089600df057a10de026c111e0e66023f), (0,
              0x10d60bf70527017e0b0b0c330cd0084e0d6e036203ea01010e8801d30473034a), (0,
              0x46211e80eed0bdc106507f607dc0bf7058f0c6701bb0f131181039e0e520d6a), (0,
              0xe4b021b04ff1089113c0c0e026a0eda09fd072d03260f2d1127115911961174), (0,
              0x27303c20b3f08160c310b0d0e560c200ec40c5603870f1a0c320688118e0f2a), (0,
              0x1ef04f40cb80fa10c9904f4054b043d01fd042b0a5a0cdc04a20bee11160471), (0,
              0xfcf07fe112604a70aa510ad0ab304bb030407de0ee20e77026f0301074f05c1), (0,
              0xb5606710e4111bf08df08af10ff04a0002404880baf0c4d0ce510c60a9d0cd5), (0,
              0xf460731086202e10cba09ab04e3056e09bd05bd000e12000b1202720cff0857), (0,
              0x9aa021c018d0d390505104006b0092a0add112009f80da50a66073509250c0e), (0,
              0xa7003f90bbb11f800560a6b0684072d070506e70bdc09b10fb205f90d6b00c0), (0,
              0x119f08551177044b0bbf114304070fd110be0dba0bca026507ad087d0efa07c0), (0,
              0x11c10c30b090ec306c90d1000680cf00771022608cc05cb0d880e860fed0bc4)], (819, 1902,
              3338, 3592)),
            Sum.inl ([(0, 0x36f07c50b6004770f4a0ea2105e05ee00ac01c604b101cc06f5037603790bf1), (0,
              0x10e70bd90457086c0b6903190caa098801ae0ac211ad006904fd08480d510e66), (0,
              0xb350c18083409b008f5041606620dca0235112a0f6b06ff08be104f0b540dd6), (0,
              0x9c80b4d1033086303d5022605f60e120be10e7b104f09550d0b0ccf04ca0e93), (0,
              0x40702300dfa03860d9d09e50cb402b9058910540a2510e90ded084d0a330936), (0,
              0x11b404e10ba00fba07a7049d05450cf1085c0e5a07c00b7f09a004ce09b61153), (0,
              0x2c006f008a10bb20cea077c046d10ed0ae60a2a0d03047c0f7301e60d1611a0), (0,
              0x8a30dfd05f1018e02260589089507ae11ba0c490860016f048203dd005b1042), (0,
              0x88810dc0b6e0f2a0fb6097709d90c7803ee0a3107cd083c10da00f6092e08a7), (0,
              0xb2e04720a5403dc08f30e58108605f7046f01c8068906ae0d320ccf0c9b043c), (0,
              0xb5a05e406200e8705e00c73102902010da509a805ac00bc0127033c12090f08), (0,
              0x2990b2e0f600a1b00f702f0115604da0844050200690ac0087e00bb08a11147), (0,
              0x11c800a810f2066b033c032805b3119409920d3e0a9a11941036093910c303be), (0,
              0x119a04ee113d04800fdd0ac50fb9094004f90dfd105508b0019f0ca811750b0e), (0,
              0x7c10f3d10e80fba05f9079a0b39040f11190f340a6b0d1a0c7508160213098d), (0,
              0x1ea0127028603170922082100100c950c000b5a0419111f09ab04750afb09e5)], (4509, 2012,
              1182, 3520)),
            Sum.inl ([(0, 0xcf6036d00aa0c1101f403ec057f0b53119c063601270ba60f6a0c9c0cb40219), (0,
              0xe0f051a03af0d0f0da5037b11aa0c7c0200084211ff11e50df20c1706ca0e1a), (0,
              0x11c60471004309470a5403f8058d00a601b311c411450d26083e108d03a90bce), (0,
              0x1058082204f4062407880854110a0bbb02b50ae0016103940b6b03900f640084), (0,
              0xc760898027e06b21022030c05d50bfe00a901d401ab052a00be021c04f60266), (0,
              0xa960f2d0c230d7211450eeb05e00751074003030932008707e30a39099203c3), (0,
              0x9ce0f8408a903e90ec901d906800b86055e0fb506f80e0f022b07ed11cc112c), (0,
              0x11450656042d04b20485107a0078119e10740bd511c40e370f0e0632072504ad), (2,
              0xf600fac02b3081d), (4, 2633)], (140, 3941, 3359, 994))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 4621 3697 183783600 47 1927 1 1840 4 1656 ((4176, 549, 1006,
            1419)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 3] (s45Deg1 0 5)
          ([Sum.inr (false, s45Deg2 1233 1236 2559 170),
            Sum.inl ([(0, 0xb8e0d1a0cf703d0041f0d9b03530c740bb1016f0bc606c7081a01730cf5110f), (0,
              0xb6f0590055a0e8e0ffc018204c508db06c10ca305550b520251032009ae0294), (0,
              0x3d705db0a6a0bed0e63118f0c47051809d90cd8006507030026096600a80785), (0,
              0xafa0bff0e03019f08ef02ee11d5091911ca05b501870a9f0d2709000b7f039e), (0,
              0x8f10adc0d6602f90de3096d1080057e111603d5083e02b60d4e03a710c60586), (0,
              0x6bc0faf0db409be01790bbb06ea0c0e02780c890f020e760d41072b02cd106e), (0,
              0xa40d600b5702e30fd61164027711f102511158036608650ed81054105c0cd9), (0,
              0x40b037204610f72033d0e120edd0f1b07400fc50b34060c0f9d09ff08d80f8f), (0,
              0x4320b2507050f0c06781111003306c900c90ca1025606ca01a402e8090e00f2), (0,
              0x9c202af0c91005a0d610c80035407b90d7e06870ac001da0c82056c00da0442), (0,
              0x4c5108503670a5f0b0708ad064a087c0c010c6c086d0af30b580da101300d56), (0,
              0x71b0113029d088608480bb708120546090f0f9f02830d2f0f140a6a108e0bdf), (0,
              0x7f708fe02930380097b10b301c7020800ca01de062808980bcf03e404c60241), (0,
              0x2a01ec09300ab307a402110a3403ce0bce087c08a1029206d909c50f92019f), (0,
              0x24b00a9069909b9043901b80a7310390b4c01a00e2005a105ff119c0f6b0c3e), (0,
              0x1a0089b02990f4e11e70e94009606ce006600940db00b3c037c09060ce8074b)], (1954, 2266,
              3980, 3010)),
            Sum.inl ([(0, 0x10b900840a18038603e90bea037408160fcf01dc0455075e07070cd106c70e6f), (0,
              0x81b011d081f0a1d115611c809760ee80dd804a70fea0f6a08c20b310d100c20), (0,
              0xada08fd1135116d036b0ebd03ff019a0d2b0dc705da117a114700b110fe038c), (0,
              0x4ea034d099b02cf072502f50b540c5f0b570d88034e115d0593077603ef1186), (0,
              0x7c005e40d5c0a31053f0fdb10710a440c7c0bae00c30fea09a5034702960391), (0,
              0x15f097c10780104117501b6001007df0de00c1b09b1085710ee011d09e1119f), (0,
              0x117d0f7b0b6b0cf205f60e6d01c305e70176113710600ffb0e7e051d076e0136), (0,
              0x9e00f190b8d021911fb04a103f4077700e506d1119e0ae30d0907cc00cd09f9), (0,
              0xfea0a2b109f097b07e70b0e0f280e30059c099301681161041b029200020e09), (0,
              0xea000270a15007d0632086c0aae0a1a0fbd008f03bc0e820010091e04bc0774), (0,
              0xa9f0a5501bb11f00b330fa60de90e820e3909961169081803050f860a8b101d), (0,
              0x3f30e2902c80f0007970b5001170b7b117e11c70a6d0e9e0f57114c10ff03f2), (0,
              0x1d600fc07000c340d7b10f604de0487106106740b4800560bc202340bdf00c2), (0,
              0x574075f071303f7003409320d1a013b02f40b570dda0f2204c1037f11820bf4), (0,
              0x8b4088f091a11d70f1b0c3f0ee40d7505170e3b08ca0bbb0bab0e6e0ff709fd), (0,
              0x9720ad30f490b8b0de6009e070104990f7b02740d300d8a094e117707520558)], (436, 3988,
              1258, 3421)),
            Sum.inl ([(2, 0x518063e055701ad), (3, 0x10320df9)], (3107, 3067, 4614, 1125)),
            Sum.inr (true, s45Deg1 478 546),
            Sum.inr (false, s45Deg2 4054 3492 340 2928),
            Sum.inl ([(0, 0x11740a3807db0bc30350118407b0095b1167027910031179063d0dcf050211f9), (0,
              0x72c0e090d7d11400c8e0d770e550dc10521001005610d09087f07c60a180e9f), (0,
              0x5a70d340c920fc604f702c207c10ad808fa003f083c052103a203f9073b0a4c), (0,
              0x69e035010b00a380c860ed40f9b06090ee505b80be007e6036c0ae004de0013), (0,
              0x2d80f80031e03850d09027c103f0b6f00f90f830cf60ac6071409e00f1f09a8), (0,
              0x1ea008f02770ec005dd11b80981093e0534049c081e0bf611850e6d0d8604a6), (0,
              0x101e028d044e09b30d0807b8117101f1041d06b60cdc0c01085e091d11af0e41), (0,
              0x9fc006701e805610d160d950acd0caf0d0603ba116110b303a101090ff009b3), (0,
              0x11320a5c0698045c04c40e3402550be6046700430827049b08a10bc4007f0d39), (0,
              0x115d0b7911730a8d095e0a07000410eb080e0fbc10f905e7085f0e440b920bde), (0,
              0x2f30c2704290ab10fc203b50e5206360ec106e10e66032311160dad091c070f), (2,
              0x3aa027e0cd50b9c), (3, 0x6900664), (4, 2653)], (2378, 2096, 2046, 3948)),
            Sum.inr (false, s45Deg2 588 3732 666 2447),
            Sum.inr (false, s45Deg2 1959 3270 3126 907),
            Sum.inl ([(0, 0xaef104e0d7b0c4804ed0afa09f30b4700b0105a063f0a790ab10ec70537006f), (0,
              0xde10e7705b61065018b0f8e0c0a0dbb087e0e790b4f1123076f0a850948041f), (0,
              0x107d00380bbc064c02b40eb8027d0c02090f0be807720b750fdb06e409e408d8), (0,
              0xcf7032c07530ca7046307220c0506340c9d0e3f013311d80b6e0d02073d1112), (0,
              0xaad106e053800d40a98015a115f10ea0f1506340f68106901020f68085f0709), (0,
              0xd8701d70f490a6301e40599016c0bcc01700afc08d103e907200d1f015b0692), (0,
              0xee102d40cfe09ef052c0a90104502bc01fc09e6004b051b02450d890be70151), (0,
              0x2e20b9403550a1103840d3511ed0ddd0246039f0d7408320a3611da06c60737), (0,
              0x113107fe0da805c10b5904b80aef06490eff05df011f066a069801050cc60798), (0,
              0xe3118311660b9702ed04ea06120a530f1f0b780b440e7809a60829015f0e2d), (0,
              0x80bd4081d051f02bc07230f8a06dd00ee00480d3007b10e0811320fcc07c0), (0,
              0xfc40b960d220345022e0ee1101b0182035c0be80ea7031e08bb0fa8000b03e7), (0,
              0x84109d40a980dca029f09d30d4411ad10a904ff02e511bf117009a60f391082), (0,
              0x4b009320e370558064900b50d940e640f760e6e08de10050e1b104202330e72), (0,
              0xc980e451109078b002f085e020f1118007b05030a6f0b3e0eee0b4d05080d04), (0,
              0x10100f9204c202790fe305830b3208fe04cd06170472033506b20f660827061d)], (1341, 2433,
              4096, 87)),
            Sum.inl ([(0, 0x6fe0c6a04b7090805a20df40b4a034e092a01a80d44059b00e30b4700450ae2), (0,
              0x6c6116300f608570e270d4009f102e710b50d4106b00be9019707e30f26047b), (0,
              0xd7b11bd11ad05d1119908c5003f0f3103c306eb0cd6017008a809e904db0120), (0,
              0x80e05da0cad033d0dc107d20ec310c107ea0fd509cf089806a70232082b05ca), (0,
              0xfd511fb08550af90c220cef08950b2100fb0ef70c3c0546008f114805530dd8), (0,
              0x113a11f1009f0f6e06d302a00126091a0b5108db07d703f00ac902bd068b04f9), (0,
              0xeb70d110a4d0b97044f0c9a0b20095805b4061703da00e601810a3b06270761), (0,
              0xf0608e30d940f020ae00c411067011a03860d2e0bd0021c0eba01490ba306c9), (0,
              0x51e0d3410f900f210da10560ff2027c10a60079090c105705080792075a0757), (0,
              0x661024b0d8c03cd0d0b0bd80af607ab04010a5207af00f208be0f2206150dea), (0,
              0xbc40d5e00060d780f2e02660eb5001804be113a097e08d7105c0935096608f0), (0,
              0xe4610c604d306a30f610fde052903bf04d7067b08130174075b03e6053d0770), (0,
              0xd1307ea0592100802330a2a0dbd033603660c2e10a011410acc021c027d09a9), (0,
              0x2ac093700960718001b033701730f6c081808dc0d1a0e8908ba0d8a0d1c0329), (0,
              0x48b0cc400df07f808100c880dda0da209c70502100407f111a4055d04b10878), (0,
              0xa500b680b6a0dba0ead0d9a07dc01d408330fa10e3b09190f080baa08c302c4)], (2275, 3105,
              2360, 4209)),
            Sum.inl ([(0, 0xdcc04e1068f0eca033f083d08bc02550f7305660b9e05390922027502c001ec), (0,
              0x9440a92016d015e03fe0dd106a1009d100008ff0150067405ab0e9e0e980138), (0,
              0x11711a601c10efb0da906a1102c09cc002a063302130cb70cd60f6d0f000aae), (0,
              0x1025082907e809320a09059d0ff10d0b020b1034032d0ff50c53086c0df90886), (0,
              0x4690c8f0d7f09d205b80b2608c7080b060e021208d601c4062d0e930deb028f), (0,
              0x9470fa30d830bd006150f35053b0f310ba500590981048a02d60eda076807f8), (0,
              0x117a0338022e0fef042704b21194062f112105900e980a16088502950ed21035), (0,
              0xee7101211fa02450c940424052e08b00911098208be0fdb079a108304010853), (0,
              0xdb611d81045110800d20af00b4309fd08040cef01430a9b07b907a208290ce6), (0,
              0x9a810e20e9b0b4102a4058f0b55022a065e063211350a91033d061b04b80084), (0,
              0x155012911290f2801890e930e210f7405dc017106220bec10460a380cc10c39), (0,
              0x6640619063c0dc50ec908e8110909b60cc5067b04e40dc602310edd056504a7), (0,
              0x3ba093d07b40d060de70f9e0d4e075800e60685048510c503690c9c11b10c64), (0,
              0x514088010000e950aaa03910d80006d01ef0c460c970ff00d990f4a07ed081c), (0,
              0xbd00bb4048a0d61112b0dd2010e11f70c3101a305a110b50cbb09ee0a5d0b41), (0,
              0x99f024f08fa1147005605010b120b1207d60bf6026407a505350800078c0eb8)], (3280, 4240,
              369, 2791)),
            Sum.inl ([(0, 0x42c095e086503f40cc109020fc901ab0246092511d60ec2055103ff058b0dac), (0,
              0xea102e20fb2017106f200aa0024093b12030c890bdd018a0e0a102a052c0c17), (0,
              0xade03270b9a03730074102b033511b21053005d03810de801a0082d085c002d), (0,
              0x120606610d360d2705090d960261019f0a920c7204ee0bf004db041209db11b4), (0,
              0x9b2026a082a11380ebb0f3a0dd70ec70f2a09760d680d911139116104e90170), (0,
              0x470c6204331122107400b60eb7006410bb0b3609a60b8e03581170003002c5), (0,
              0x9b2078f075a01d90adc0788089c10c707150ac202db041e068301ba068c0868), (0,
              0xbe011220c36003b0b7f0c070e7c0f2110d204e106f405f603f709430d3b03de), (0,
              0x150abd002f055a108d049b04660e1c0bff01f4072f08ee00c4108b0dd70592), (0,
              0x2f000d302b0006404630956027e0c8e0ed701270cd00be2119305bc0caa09e3), (0,
              0x56f0c6f02920c1108dc10f106b20bb80fd10d28032a07ed0e93099d060d0294), (0,
              0xe58006b0c1003f1010a05630a490b7b072b0ccd0e5509cd11190fb802940a4b), (0,
              0xc5c0ae708f607050c940f6c00480afb017b05ab02ff0777085e07f211ef0766), (0,
              0xa8c0dde07130de410250973031a0e740e0e084808590fee07c90e480e060db8), (0,
              0x8c043a03800263018006a0067e0eb80f011173052c0cc408b1103607750235), (0,
              0xd2700f111750a000f50064e0fa30c4a0a1d0e39084210f5047c054a034a0e30)], (330, 674, 3617,
              1511)),
            Sum.inl ([(0, 0x3d60f3f050b0db705840b2a11f1115e0f5a036a0c00109c0c7f045300990f97), (0,
              0x5990815008d026d0fea02b6033c0e4e0e1300690e5700e70d8b001508810c12), (0,
              0xa20e8207620f330eea120b07b5084c095409ea10dd029c086e0f2910550510), (0,
              0x61003fc039507911095103c0e0f070b0e5e0c6e0f73025c04da0aa40f060249), (0,
              0x77501bb04e509330ea5003d0a920fd40aca11ee0df80e9704d80bbf02d20448), (0,
              0x109709040ef410e3037303f70496055b0a8605a60e6a063710ba036409750055), (0,
              0x55f0e060b65009e04fa062e0252009a061d0142080c0e1c060810a30f650819), (0,
              0x94c0db5066101380c280d4605a40ac40e5910f810dd0d640cab079b0e470156), (0,
              0x81d0675107905180a8205ee0c5800a4078b0a7605600b6e0a8a037b0b5a0e3c), (0,
              0xd7504fb0c4310670443101703d00478075d119906860c360ab8066702500389), (0,
              0x2670cfc103709ff071c04600825008e0f821027012a043104500010082c0e55), (0,
              0x113003a8015a10ea02c106f904c411da01b7021d0263094e0c260c3f02890248), (2,
              0x913074509620a72)], (3315, 561, 3722, 3748))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)),
      [0, 4]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (1 : ℤ) * u 1 + (42 : ℤ) * u 2 +
      (17 : ℤ) * u 3) % (47 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 67 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 67) ≠ 0 := by decide
      have h2 : (2 : ZMod 67) ≠ 0 := by decide
      have : Fact (Nat.Prime 67) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 67) ≠ 0) := ⟨h5⟩
      rcases hArith 67 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 67 hp h2
      rcases hComb.2.2.2.2.2.1 67 183783600 47 1 1 42 17 0 ((48, 15, 39, 17))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((1 : ℕ) : ℤ) * u 1 + ((42 : ℕ) : ℤ) * u 2 +
          ((17 : ℕ) : ℤ) * u 3) % (47 : ℤ)) =
          (((1 : ℤ) * u 0 + (1 : ℤ) * u 1 + (42 : ℤ) * u 2 + (17 : ℤ) * u 3) % (47 : ℤ)) := by
        push_cast; rfl
      have hmu' : m - v = ((183783600 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 67 27 183783600 47 47 1 1 42 17 ((48, 15, 39, 17)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 4] (s45Deg1 3 25)
          ([Sum.inr (false, s45Deg2 58 56 59 23),
            Sum.inl ([(3, 0x130006)], (47, 25, 57, 38)),
            Sum.inr (true, s45Deg1 66 62),
            Sum.inr (false, s45Deg2 34 54 48 23),
            Sum.inl ([(0, 0x8001f001f003b0032000c0032003f002d0019003d002600170019002d003b), (0,
              0x35003e0020003c0040000a001b0018000400290039003b0018000800330018), (4, 40)], (61, 59,
              24, 59)),
            Sum.inr (false, s45Deg1 5 37),
            Sum.inr (false, s45Deg2 48 51 28 61),
            Sum.inl ([(2, 0x40000600060032), (3, 0x36002e)], (58, 8, 3, 2))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 67 27 183783600 47 47 1 1 42 17 ((48, 15, 39, 17)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 7)
          ([Sum.inr (false, s45Deg2 65 5 55 42),
            Sum.inl ([(2, 0x1a003b003c0029), (4, 52)], (37, 7, 34, 30)),
            Sum.inr (false, s45Deg2 47 53 24 51),
            Sum.inr (false, s45Deg2 36 31 11 27),
            Sum.inl ([(0, 0x3c000a0029002c003f001d00350041001e000b00250004001f0035001f0007), (0,
              0x36004000060031001c001a0027000c0027000c0009003e003c001b0021003b), (2,
              0x2b00260016001b)], (51, 35, 41, 25)),
            Sum.inr (false, s45Deg2 41 16 51 44),
            Sum.inr (false, s45Deg2 61 51 18 31)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1⟩

end SingmastersConjecture

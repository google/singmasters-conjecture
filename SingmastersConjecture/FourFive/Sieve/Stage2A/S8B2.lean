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
# Mordell–Weil Sieve Stage 2A S8B2 (Pillar 6)

Proves `sieve45_stage2a_s8_b2` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S8B2`). -/
theorem sieve45_stage2a_s8_b2 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (a : List ℕ)
    (hva : ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ),
      (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)))
    (hmu : ∀ i : Fin 4, m i - v i = (708301994400 : ℤ) * u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    a.any (Nat.beq (((0 : ℤ) * u 0 + (0 : ℤ) * u 1 + (1 : ℤ) * u 2 +
      (0 : ℤ) * u 3) % (2 : ℤ)).toNat) = true :=
  by
  as_aux_lemma =>
    have hp : Sieve45GoodPrime 22721 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
    have h5 : (5 : ZMod 22721) ≠ 0 := by decide
    have h2 : (2 : ZMod 22721) ≠ 0 := by decide
    have : Fact (Nat.Prime 22721) := ⟨hp.1⟩
    have : Fact ((5 : ZMod 22721) ≠ 0) := ⟨h5⟩
    rcases hArith 22721 hp h2 with ⟨valid, toJ, hM⟩
    have hpt_ex := hgp 22721 hp h2
    rcases hComb.2.2.2.2.2.1 22721 708301994400 614 396 208 1 248 2 ((4461, 10047, 19293, 13694))
      h2 valid toJ hM
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
      ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
    have hmod_eq : ((((396 : ℕ) : ℤ) * u 0 + ((208 : ℕ) : ℤ) * u 1 + ((1 : ℕ) : ℤ) * u 2 +
        ((248 : ℕ) : ℤ) * u 3) % (2 : ℤ)) =
        (((0 : ℤ) * u 0 + (0 : ℤ) * u 1 + (1 : ℤ) * u 2 + (0 : ℤ) * u 3) % (2 : ℤ)) := by
      rw [show (((396 : ℕ) : ℤ) * u 0 + ((208 : ℕ) : ℤ) * u 1 + ((1 : ℕ) : ℤ) * u 2 +
          ((248 : ℕ) : ℤ) * u 3) =
        ((0 : ℤ) * u 0 + (0 : ℤ) * u 1 + (1 : ℤ) * u 2 + (0 : ℤ) * u 3) +
          (2 : ℤ) * ((198 : ℤ) * u 0 + (104 : ℤ) * u 1 + (0 : ℤ) * u 2 + (124 : ℤ) * u 3) from by
          push_cast; ring, Int.add_mul_emod_self_left]
    have hmu' : m - v = ((708301994400 : ℕ) : ℤ) • u := by
      ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
    rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
    · rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 22721 18177 708301994400 2 614 396 208 1 248 ((4461, 10047, 19293,
          13694)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 5)
        ([Sum.inr (false, s45Deg2 9187 22428 7715 3359),
          Sum.inl ([(0, 0x1a4600744b8156b9424319d816064442561246440cd02f1a38a31c2812b4410e), (0,
            0x46de104c55ef47cc56d84e75296c52884830503b2a50338e035857d508182a3b), (0,
            0x1c6048ce34d028ad4d020f7e48ff00384b093e483e6e1b7902d33a0432c722fa), (0,
            0xd0431352c3804d12fbe24cc29791d8a0e30159c22ad2b5b24663da54d0b1ab4), (0,
            0x443003b520fb09b957cc37cf2de0249a16f021b01f4756a40ca81f0b55c053b3), (0,
            0x1cbf30a926900d5830c552ca292f068a46801da73c915027287112d3170e356d), (0,
            0x484220422d8711e124ea06373c8e4e685534442427cb4753011404b13acb5497), (0,
            0x431e348d472d1716445a220a2d2c267e54e0005f4e3e1c16529c1dca07891856), (0,
            0x3ac032794433475243732ef634b94e945228587d3c04532d102847764ea5279e), (0,
            0x14873012045008444c5a3aef3a2b0e500c9b40cd2d8621dc10960a822a6e3a4f), (0,
            0x547b4ad1194d1bbe41f839f23a654ea43231457208a7043b540d3e5e0461489c), (0,
            0x2a022cad2662574e4ddf4364224c27c2455019cd1ea040a20edf1e141e6b2ada), (0,
            0x1c3c00410815049d31a224cd0cda1f3328f42b8553a529fb425107fc2f1d1a5e), (0,
            0x27ec30d90615063c527506f4226a1bc4443e1375209b536a44a30bb84919113a), (0,
            0x380f4d9f08ca4688358b23651f80402a495f0364424020c242d155ea52d92a6b), (0,
            0xed039b205194d4c46e20027066641804bdb2da630260ea7041a322733694a32)], (22221, 18556,
            7116, 21886)),
          Sum.inl ([(0, 0x354b402a417f0b40359c43d53bb74c95124132700a671ca807ff0d2a468828bb), (0,
            0x57e4144201b10bc2a6614bb3afd3a59549f17eb0f2b0366500803100a233172), (0,
            0x1b1236a0007f28f436f853be1d85396c0efa09f81ff02d5357e640601bc648de), (0,
            0x1fea1c9c09d149bd51b94ef2490d2d062d0d04563e33473c58983517493d26c3), (0,
            0x23fe486d09cc25ff294237db4f663a693ee91bdc18c04d9b362b00cf43445061), (0,
            0x40b0804504d54a64f940d6200c011af2ce4004c4d3a583829752e4c0177510f), (0,
            0x503039613b76092443e347c03e3234b9427f36673bee3639216d07b33df43ae4), (0,
            0x3b184b9f2210512b44b0412f202e24ec22300d30573a4361069a38aa034a0d82), (0,
            0x2e7244e527db5323544e51594d471f70063d088c4f73345903d623fe3f8239af), (0,
            0x8a1212d56434ea640772c291ffe49a654e0103d5362262817c80bdd3f83552b), (0,
            0x4fd727b849f330c946441e2f3c220b68092719c052c6181702fe03500aef1021), (0,
            0x4b630ceb376c059722c13e2721e12cb033f23ff008803e222ba32f8d3f00585e), (0,
            0x490131c813172de10b1f48714e9d04441286068c3d2a015047542d191bf1139c), (0,
            0x46ce20253942254b519a157a3f2b22d32def367652c220e84c140da120fd39bc), (0,
            0x6ce363d4bc03c38427032402cde289f540816e833b223a531a305485043369b), (0,
            0x535d2e04456b145203c5564b22fb3af823c61f7918680b7d03fe3f341715432e)], (6509, 20696,
            17752, 2518)),
          Sum.inl ([(0, 0x2f9c4c4828b531363ac732734d6e38801e2f3eb3108d141818ee091a53862bf4), (0,
            0x117b07e10fa3485402ef2870060a53541147454036af36b02eff3d2749ad4e67), (0,
            0x1de0315603f436c91dde21493b800d5b4688421250123c6e3a941c9007a0375a), (0,
            0x1d5626964260379c2a5029d1379c4c331fc2215c4744449f162653964b7506dc), (0,
            0x112e51291fa21a5720694433513e0589228d0538014625e303ca27b030060bc2), (0,
            0x189f4bed28420ff829621b8f16c255a13e6510e6033317970f2012962b2d5061), (2,
            0x95f057c309902f1)], (465, 13635, 19367, 11103))]) (by rfl)
            (by rw [hv0, hv1, hv2, hv3]; rfl)
    · rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 22721 18177 708301994400 2 614 396 208 1 248 ((4461, 10047, 19293,
          13694)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
        ([Sum.inr (false, s45Deg2 11673 22615 12030 19153),
          Sum.inl ([(0, 0x48b8533855984bc7520c0da90a663ea31930394913db1d2101b13c9a0dd6530c), (0,
            0x57ac05ef1b322056327f321405f92a91292e27da1d140bad554b1eae0cb23524), (0,
            0x9980c3828c734192e1936771663298a09584c6f0c950dd745c03bf1176e47d1), (0,
            0x13e856a7484b41c136184b913b60017027f63a0921cb231116bb20c00a6f0b57), (0,
            0xd2111d43231324f1c621f451bef456f4be64e1029cd4035457707b920933c30), (0,
            0x2f0619480a3e41d81f6e18533fa44adf135a072502b3034702a3537930145890), (0,
            0x4573153d02ba45cd0d41064a05ad1ae337e7229e45510325511b37311267329a), (0,
            0x77753d20e511cb1007d0f094bd3400137074b861cac33f61aeb528a16161db0), (0,
            0x30b71e313a9946ae2c293afe393823463c343df64d4c19504643380c3ad9542c), (0,
            0x2a67375216ba066b245535bf467c4eb93bd52feb1e100011273828244418002b), (0,
            0x323b0bc9535d27294a6843e00e3a53f0135a50083a044ec127cd1fdf51cd4c63), (0,
            0x2d1224f504ab3b47274f305a42620f2a2745244456bd1cd9344b107640370744), (0,
            0x452b172f0aec371031af09b74aec1ea0562c0a3c404607a42f9c42ab42c10c57), (0,
            0x24c4d8741c01a3c334852964f781ccd52ae4ff30dc7415c044e1d814e7b285e), (0,
            0x7a8476c5577121054d343e728f92ff400ea3f7639da5206011e350c0cdd0660), (0,
            0x179337fe2ef03b20154d4bf726a81289219d1ad42314396926122ab204671276)], (10557, 9399,
            17893, 21476)),
          Sum.inl ([(0, 0xe2e1a1452db556d061f239f073618ad2046302034b71c3c18d03c2c3efd1cab), (0,
            0x31e34431aaa292d24ab3ada433e25064cb25241164513fd02a92bb025a42b4c), (0,
            0x488115ca318800ed502e40231bb758b933e81be7297b474902e40f3320764376), (0,
            0x3b3c528848fd2534473109f81ea91e543d89251453cb120347b12aa4559b15a5), (0,
            0x2ddf000a458a25c03c78215b3a6734092e3330d615322450172e1b1340762e03), (0,
            0x43ca3da24340320102e558ad53671ec8503c194819de426e35741a9232610c5f), (0,
            0x4ed11f930ae18b42d4217593f841d4457a6030456b70a342a56186351ca0152), (0,
            0xa1e08be011114623eeb575e024a3e25113b43ae14f8034631521d960a123d12), (0,
            0x51ab1362574b1541352945824ade206e58a24a5e0bd31f2e437c4db61ba036dd), (0,
            0x7d8041d3d814a8a2ab935640475567e14fa15cd3d3e282a07f80e083d6f12be), (0,
            0x4d582f6225ca0b3f406239d706183ea827eb1ffe4c2912a70f810ffb45fd4ca4), (0,
            0x2add3d58569e4ba3501007b82f304100024f13d641ff2a4b48a91d7f47ae4548), (0,
            0x39c91bda11fa1b45111512b33260549f423c4a7747df45ea53f74766176b5877), (0,
            0x49322412143835553ec80bc931f1261e16cf0ef0172e12932685454b329f2815), (0,
            0x283201d1f6c3df82f5f07954c3d0059313e58213c35305655ae58431c8713a1), (0,
            0x3efc491808bd4e5657be39533dd657280b2b54b2252438e810ef522a3f71037c)], (9156, 3537,
            6364, 6483)),
          Sum.inl ([(0, 0x1869420e4d6a31094257469523810fb54ba31f4a34b12bda156b24e3315e1af5), (0,
            0x2f43eee27eb1ccc3fef0ded125003cc4bae29741dee41ca00074b62022d2e50), (0,
            0xcd15286379e010c23532e24136e178811314deb584012c32bcd1d11534c1eae), (0,
            0xdf952fc065a289308a1385e4fcf57a029c72ff715f81b221c21586c53c81544), (0,
            0x2ea932fc4fe1537e265b22310e74361b3e874a84268016ee45c51d7917c7440e), (0,
            0x4a4345d00763226620e3480d03f438c02bac52de308f1173317f53c43d08259d), (2,
            0x4a956442c6e28d7)], (8949, 9100, 11256, 18716))]) (by rfl)
            (by rw [hv0, hv1, hv2, hv3]; rfl)

end SingmastersConjecture

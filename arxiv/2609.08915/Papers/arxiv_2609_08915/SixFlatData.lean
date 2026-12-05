module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Enkai Zhang, "Sharp order-preserving integer models for short additive equalities",
arXiv:2609.08915, https://arxiv.org/abs/2609.08915. Original paper copyright (c) 2026 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2609_08915.SixFlats

import Mathlib.Tactic.FinCases

/-!
# Six Letters at Order Two: Feasibility and Minimum-Model Certificate Data

Verified certificate tables, binary-search lookup trees, and kernel-checked `a₅ ≤ 23`
enumeration data for the `342` feasible and `145` infeasible rank-at-most-two flats at `q = 2`,
`m = 6` (`M-prop:six-classification` (2)–(3), `S-supp:flats`, `S-supp:models`) from Enkai Zhang,
*Sharp order-preserving integer models for short additive equalities* (`arXiv:2609.08915`).

## Main declarations

- `Model5`, `feasibleCerts0`..`feasibleCerts3`, `feasibleCerts`, `feasibleFlats`,
  `feasibleRank2Flats`, `infeasibleCerts0`, `infeasibleCerts1`, `infeasibleCerts`,
  `infeasibleFlats`, `recordedModelTuple`, `recordedDiam`, `recordedModel`.
- `feasibleFlats_length`, `infeasibleFlats_length`, `feasible_disjoint_infeasible`,
  `infeasibleFlats_subset_rank2Flats`, `rank1Flats_subset_feasibleFlats`, `feasibleFlats_zero_mem`,
  `feasibleFlats_rank_split`, `mem_allFlats_iff_feasible_or_infeasible`.
- `feasibleCerts_valid`, `infeasibleCerts_valid`, `recordedDiam_le_of_natFiveTuple`.

## Source correspondence

- `M-prop:six-classification` (2)–(3), `S-supp:flats`, `S-supp:models`: raw certificate tables,
  BST lookup bridges, dual witness checks, and kernel `decide` minimum-diameter bounds.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_08915

section CertificateTables

/-- Compact `5`-tuple encoding `(a₁, a₂, a₃, a₄, a₅)` of a normalized integer alphabet
`![0, a₁, a₂, a₃, a₄, a₅]`. -/
abbrev Model5 := ℕ × ℕ × ℕ × ℕ × ℕ

/-- Slice 0 (`86` entries) of `feasibleCerts`. -/
@[expose] def feasibleCerts0 : List (ℕ × Model5) := [
  (0,1,4,10,12,17), (1,1,2,6,13,16), (2,3,5,6,13,17), (4,7,8,10,14,19), (8,11,12,15,20,22),
  (16,1,3,6,13,17), (17,1,2,4,9,15), (32,1,7,11,14,16), (33,2,4,7,8,17), (34,4,5,8,10,17),
  (64,2,8,11,15,16), (65,4,8,13,14,16), (66,5,9,10,12,18), (68,8,10,11,16,20), (128,1,5,7,14,17),
  (129,1,2,6,12,15), (130,3,5,6,12,16), (144,1,3,6,12,16), (256,1,5,8,14,16), (257,1,2,7,10,14),
  (258,4,5,8,14,16), (260,6,7,10,12,20), (272,1,4,8,14,16), (288,1,5,8,10,16), (512,1,4,9,11,22),
  (513,1,2,6,9,18), (514,3,4,6,11,22), (516,6,7,10,12,24), (528,1,3,6,10,20), (544,1,5,7,10,20),
  (640,1,4,6,12,24), (1024,2,7,12,13,16), (1026,2,3,4,10,15), (1028,5,6,7,10,18),
  (1032,9,10,11,15,18), (1152,3,5,7,14,15), (1280,1,4,7,12,14), (1536,1,4,7,9,18),
  (2048,1,7,11,13,16), (2050,7,12,14,17,18), (2052,6,9,10,12,17), (2056,11,14,15,17,22),
  (2304,1,6,9,11,18), (2560,2,6,7,10,20), (4096,3,10,11,15,17), (4098,7,13,14,17,19),
  (4100,10,16,17,20,22), (4104,12,18,19,22,24), (8192,1,5,7,13,16), (8193,2,4,7,12,13),
  (8196,8,11,12,16,18), (8200,10,11,13,16,20), (8208,1,3,6,11,15), (8224,2,6,7,12,15),
  (8256,4,9,10,16,18), (8704,1,4,6,11,22), (9216,1,4,7,13,15), (16384,2,5,9,15,16),
  (16385,1,2,8,11,15), (16388,7,8,12,14,17), (16392,10,11,15,17,20), (16400,1,4,8,10,15),
  (16416,1,6,8,12,15), (16448,2,8,9,13,16), (17408,4,7,10,15,16), (18432,1,6,8,11,15),
  (32768,3,4,9,11,19), (32769,1,2,6,9,17), (32770,3,4,6,11,19), (32776,12,13,16,18,24),
  (32784,3,4,8,10,17), (32800,3,5,9,10,17), (32832,6,10,11,13,20), (32896,2,5,6,12,22),
  (33024,2,7,10,11,20), (33792,1,4,7,9,17), (34816,2,6,7,10,18), (40960,5,7,8,11,17),
  (65536,1,3,7,11,16), (65537,1,2,6,10,13), (65538,5,6,10,14,17), (65540,5,6,8,10,17),
  (65544,9,10,13,16,18), (65568,1,6,9,12,16), (65600,1,7,9,11,14), (66048,3,7,8,9,18)]

/-- Slice 1 (`86` entries) of `feasibleCerts`. -/
@[expose] def feasibleCerts1 : List (ℕ × Model5) := [
  (67584,1,7,10,13,15), (69632,1,8,10,12,15), (98304,8,11,12,13,18), (131072,1,7,12,15,17),
  (131073,4,8,11,13,14), (131074,6,7,12,15,17), (131076,7,9,13,14,17), (131080,10,12,16,17,20),
  (131104,2,7,11,14,15), (131136,2,8,12,13,16), (133120,2,7,11,12,15), (135168,4,10,13,15,16),
  (262144,2,9,12,13,17), (262145,1,2,6,9,16), (262146,3,4,6,11,18), (262148,8,13,15,16,19),
  (262152,11,12,15,17,22), (262160,1,3,6,10,17), (262208,2,8,11,12,16), (262272,2,5,6,12,19),
  (262400,1,4,9,11,18), (263168,3,7,11,12,17), (266240,4,10,11,13,16), (270336,1,4,6,11,18),
  (278528,1,7,9,12,17), (327680,5,11,12,13,15), (524288,1,9,12,14,16), (524289,1,2,7,11,15),
  (524290,3,4,6,11,16), (524292,8,11,15,16,17), (524296,9,12,16,17,18), (524304,1,3,6,10,14),
  (524320,3,7,13,14,15), (524352,1,7,10,12,14), (524544,1,3,8,12,16), (525312,3,7,11,12,13),
  (526336,1,6,9,11,13), (528384,1,8,11,13,15), (540672,1,3,9,13,17), (655360,5,11,13,14,15),
  (1048576,1,4,5,11,13), (1048704,1,4,5,10,12), (1048832,2,5,7,13,14), (1049088,1,5,6,8,16),
  (1049601,1,2,3,8,12), (1050624,2,7,9,12,13), (1052672,1,7,8,11,13), (1081344,1,5,6,8,15),
  (1310720,2,7,9,10,13), (1572864,1,7,8,10,12), (2097152,3,9,11,12,16), (2097408,3,7,8,10,16),
  (2097664,3,7,8,10,20), (2098176,4,5,6,9,16), (2099201,5,10,12,15,16), (2101248,4,10,11,14,16),
  (2105344,4,6,7,10,15), (2113536,3,7,9,10,15), (2162688,2,8,9,10,13), (2228224,4,9,12,13,15),
  (2621440,3,9,10,12,14), (4194304,6,13,14,17,19), (4195328,8,9,10,14,17),
  (4196352,6,11,13,16,17), (4198401,6,12,13,16,18), (4202496,7,10,11,15,17),
  (4210688,7,10,12,16,17), (4227072,10,12,15,16,22), (4259840,5,11,12,13,16),
  (4325376,6,10,13,15,16), (4456448,6,11,13,14,17), (4718592,6,9,13,14,15), (8388608,1,3,9,10,14),
  (8388624,1,5,10,11,13), (8388672,1,7,9,10,14), (8389120,1,3,7,8,16), (8389664,1,5,9,10,12),
  (8390656,1,6,10,11,13), (8392704,1,8,10,11,15), (8396802,4,5,8,12,14), (8404992,2,3,8,10,14),
  (8519680,1,3,8,9,13), (8650752,1,8,10,11,14), (9502720,1,7,8,9,12), (16777216,3,7,12,13,15),
  (16777232,4,6,12,13,16)]

/-- Slice 2 (`85` entries) of `feasibleCerts`. -/
@[expose] def feasibleCerts2 : List (ℕ × Model5) := [
  (16777248,3,7,12,14,15), (16778304,3,7,11,12,14), (16779264,3,8,12,13,15),
  (16781312,4,10,12,15,16), (16785408,6,9,10,14,16), (16793602,5,6,10,13,15),
  (16809984,7,9,12,13,19), (16842752,3,9,11,13,14), (17039360,4,9,11,12,15),
  (17301504,2,5,11,12,13), (17956864,3,7,10,12,13), (33554432,1,3,9,13,14),
  (33554448,1,5,10,12,13), (33554464,1,6,10,12,13), (33554560,1,4,6,12,13),
  (33555456,1,3,5,11,12), (33556544,1,6,8,11,12), (33558528,1,7,9,12,13), (33562880,1,4,6,11,12),
  (33570816,1,3,7,12,13), (33587204,6,7,10,12,18), (33619968,1,3,7,11,12), (33685504,1,3,8,12,13),
  (35913728,3,8,10,11,14), (42467328,1,4,9,10,11), (67108864,1,3,7,10,15), (67108865,1,2,8,10,13),
  (67108866,3,4,6,10,15), (67109376,1,3,7,10,20), (67109888,3,5,7,12,13), (67125248,1,3,8,11,15),
  (67141632,2,3,7,10,18), (67174416,1,3,6,9,13), (67239936,1,4,10,14,16), (68165632,1,4,5,9,11),
  (100663296,1,3,8,11,12), (134217728,1,6,9,13,15), (134217729,2,4,9,10,13),
  (134217730,4,7,8,13,15), (134217732,6,8,11,12,19), (134218752,2,5,8,12,13),
  (134219776,1,6,9,11,15), (134225920,3,7,8,13,15), (134250496,7,8,11,13,19),
  (134283264,1,5,8,11,13), (134348816,1,5,10,12,15), (134479872,2,7,8,11,15),
  (134742016,1,4,9,11,13), (135282688,2,5,7,11,12), (268435456,1,3,7,12,15),
  (268435457,1,2,5,11,13), (268435458,3,4,6,11,15), (268435460,6,7,10,12,19),
  (268435584,1,4,6,12,16), (268436480,1,3,5,11,14), (268437504,2,6,7,10,16),
  (268443648,1,4,6,11,15), (268451840,1,3,8,12,15), (268501248,1,3,7,11,14),
  (268566528,1,4,10,12,16), (268697632,1,5,7,10,15), (270565376,4,6,9,10,16),
  (276824064,1,3,8,9,12), (336068608,2,3,7,10,13), (536870912,1,3,7,12,19),
  (536870913,1,2,6,9,15), (536870914,3,4,6,11,17), (536870916,6,7,10,12,22),
  (536870928,1,3,6,10,16), (536870944,1,5,7,10,17), (536871936,1,3,5,11,16),
  (536872960,2,6,7,10,17), (536879104,1,4,6,11,17), (536936448,3,7,8,9,17),
  (537395328,1,4,6,12,18), (537919488,1,3,4,9,13), (538968064,3,7,8,10,18),
  (545292288,1,3,7,8,15), (604241920,1,4,6,10,16), (1073741824,1,3,8,10,14),
  (1073741828,7,10,11,14,16), (1073741832,8,9,13,14,16), (1073741840,1,4,8,11,13),
  (1073741888,3,7,8,12,14), (1073742080,1,3,7,9,14)]

/-- Slice 3 (`85` entries) of `feasibleCerts`. -/
@[expose] def feasibleCerts3 : List (ℕ × Model5) := [
  (1073742336,2,3,7,8,16), (1073774592,2,5,6,9,16), (1073808384,1,4,7,10,12),
  (1073872896,2,3,8,9,13), (1074790432,2,5,7,10,11), (1075838978,4,7,8,11,13),
  (1077936128,6,9,10,13,15), (1082130433,1,2,7,8,11), (1090519040,3,4,9,10,12),
  (1241513984,1,3,7,9,10), (1342177280,1,3,7,9,12), (1610612736,1,4,6,9,15),
  (2147483648,1,6,10,13,15), (2147483652,8,11,15,16,18), (2147483656,10,13,17,18,20),
  (2147483664,2,6,12,13,16), (2147483680,1,6,10,12,15), (2147549184,1,6,8,10,13),
  (2147615744,4,7,10,12,13), (2147745792,2,7,10,11,15), (2148007936,3,5,11,12,13),
  (2148532288,1,6,7,10,12), (2149580800,3,8,10,11,15), (2151677954,6,10,12,15,16),
  (2155872256,1,4,9,10,12), (2164260865,3,6,10,11,13), (2181038080,1,4,9,11,12),
  (4294967296,1,3,8,12,14), (4294967298,3,4,6,13,14), (4294967304,8,9,11,15,16),
  (4294967312,1,4,8,10,13), (4294967328,1,5,8,10,14), (4294967424,1,4,6,12,15),
  (4294967552,1,3,7,12,14), (4294975488,2,3,7,12,13), (4295049216,2,3,7,11,12),
  (4295098368,2,3,8,12,13), (4295231488,2,6,9,10,14), (4296015872,1,3,4,9,11),
  (4297064512,3,7,8,10,14), (4299161604,7,8,10,14,15), (4311744512,3,4,9,11,12),
  (4328521729,1,2,7,10,11), (4362076160,1,3,7,10,12), (4437573632,1,3,7,8,10),
  (5369233408,3,4,9,10,11), (8589934592,4,5,7,13,16), (8589934593,1,2,6,9,14),
  (8589934600,10,11,13,17,20), (8589934608,1,3,6,10,15), (8589934624,4,6,7,12,15),
  (8589934656,6,8,9,13,16), (8589934720,2,5,6,12,16), (8589935616,3,4,5,11,13),
  (8589936640,2,6,7,10,15), (8590000128,2,3,7,11,16), (8590467072,1,4,6,11,16),
  (8594128896,8,10,11,15,18), (8598323456,1,3,7,8,14), (8606711812,6,7,10,12,16),
  (8623489026,3,4,6,11,14), (8657043456,1,4,6,10,15), (8726249472,3,7,8,10,15),
  (8859418624,1,3,4,9,12), (9663938560,2,3,7,8,13), (17179869184,2,8,9,12,13),
  (17179869185,2,4,5,11,12), (17179869186,3,4,6,11,13), (17179869188,6,7,10,12,15),
  (17179869192,8,10,11,15,16), (17179869248,1,7,9,12,14), (17179869312,2,5,6,12,13),
  (17179873280,2,7,8,11,12), (17179877376,1,4,6,11,13), (17180459008,4,9,10,11,12),
  (17184063488,4,9,10,12,13), (17188257792,2,7,8,10,11), (17198743552,3,7,9,10,12),
  (17214472192,1,3,4,9,10), (17246978304,1,4,6,10,12), (17314086944,1,5,7,10,12),
  (17448304656,1,3,6,10,13), (18253627392,1,4,6,9,11), (19327354880,2,6,7,10,11),
  (21474837504,1,4,7,9,12)]

/-- Sorted list of all `342` feasible flat masks paired with their minimum models. -/
@[expose] def feasibleCerts : List (ℕ × Model5) :=
  feasibleCerts0 ++ feasibleCerts1 ++ feasibleCerts2 ++ feasibleCerts3

/-- Sorted list of all `342` feasible flat masks. -/
@[expose] def feasibleFlats : List ℕ := feasibleCerts.map Prod.fst

/-- Sorted list of all `306` feasible rank-two flat masks. -/
@[expose] def feasibleRank2Flats : List ℕ :=
  feasibleFlats.filter fun m ↦ m != 0 && !rank1Flats.elem m

/-- Slice 0 (`73` entries) of `infeasibleCerts`. -/
@[expose] def infeasibleCerts0 : List (ℕ × (ℤ × ℤ)) := [
  (3,-1,1), (5,-1,1), (6,-1,1), (9,-1,1), (10,-1,1), (12,-1,1), (20,1,-1), (24,1,-1), (40,1,-1),
  (48,-1,1), (80,-1,1), (96,-1,1), (136,1,-1), (192,1,-1), (384,-1,1), (1040,-1,1), (2064,-1,1),
  (2080,-1,1), (2176,-1,1), (3072,-1,1), (4112,-1,1), (4128,-1,1), (4160,-1,1), (4224,-1,1),
  (4352,-1,1), (4608,-1,1), (5120,-1,1), (6144,-1,1), (8320,-1,1), (12288,1,-1), (16512,-1,1),
  (16640,-1,1), (16896,-1,1), (24576,-1,1), (33280,-1,1), (65664,-1,1), (73728,-1,1),
  (131200,-1,1), (131328,-1,1), (131584,-1,1), (139264,-1,1), (147456,-1,1), (163840,-1,1),
  (196608,-1,1), (262656,-1,1), (294912,-1,1), (524800,-1,1), (557056,-1,1), (786432,-1,1),
  (1048580,1,-1), (1048584,1,-1), (1048594,1,-1), (2097160,1,-1), (2097168,-1,1), (2097188,1,-1),
  (2097280,-1,1), (3145728,-1,1), (4194320,-1,1), (4194336,-1,1), (4194376,1,-1), (4194432,-1,1),
  (4194560,-1,1), (4194816,-1,1), (5242880,-1,1), (6291456,-1,1), (8388616,1,-1), (8388740,1,-1),
  (10485760,1,-1), (12582912,1,-1), (16777344,-1,1), (16777480,1,-1), (16777728,-1,1),
  (20971520,1,-1)]

/-- Slice 1 (`72` entries) of `infeasibleCerts`. -/
@[expose] def infeasibleCerts1 : List (ℕ × (ℤ × ℤ)) := [
  (25165824,-1,1), (33554952,1,-1), (37748736,1,-1), (50331648,1,-1), (67108868,1,-1),
  (67108872,1,-1), (67108928,1,-1), (67109024,1,-1), (67110912,1,-1), (67112960,1,-1),
  (69206016,1,-1), (71303168,1,-1), (75497472,1,-1), (83886080,1,-1), (134217736,1,-1),
  (134217856,-1,1), (134218048,1,-1), (134218240,-1,1), (134221824,1,-1), (138412032,1,-1),
  (150994944,1,-1), (201326592,-1,1), (268435464,1,-1), (268436032,1,-1), (268439552,1,-1),
  (272629760,1,-1), (285212672,1,-1), (301989888,1,-1), (402653184,1,-1), (536870920,1,-1),
  (536870976,1,-1), (536871680,1,-1), (536875008,1,-1), (536887296,1,-1), (537001984,1,-1),
  (541065216,1,-1), (553648128,1,-1), (570425344,1,-1), (671088640,1,-1), (805306368,1,-1),
  (1073741952,-1,1), (1073745920,1,-1), (1073752064,1,-1), (1140850688,-1,1), (2147483776,-1,1),
  (2147483904,-1,1), (2147484160,-1,1), (2147491840,-1,1), (2147504128,1,-1), (2147516416,-1,1),
  (2214592512,-1,1), (2281701376,-1,1), (2415919104,-1,1), (2684354560,-1,1), (3221225472,-1,1),
  (4294967808,-1,1), (4295004160,1,-1), (4563402752,-1,1), (4831838208,-1,1), (6442450944,1,-1),
  (8589935104,-1,1), (8589938688,1,-1), (8589983744,1,-1), (8590065664,1,-1), (9126805504,-1,1),
  (10737418240,1,-1), (12884901888,1,-1), (17179869696,-1,1), (17179901952,-1,1),
  (17180262400,1,-1), (17716740096,-1,1), (25769803776,-1,1)]

/-- Sorted list of all `145` infeasible flat masks paired with dual certificates. -/
@[expose] def infeasibleCerts : List (ℕ × (ℤ × ℤ)) :=
  infeasibleCerts0 ++ infeasibleCerts1

/-- Sorted list of all `145` infeasible flat masks. -/
@[expose] def infeasibleFlats : List ℕ := infeasibleCerts.map Prod.fst

end CertificateTables

section LookupTrees

private inductive NatKVTree (α : Type*)
  | leaf : NatKVTree α
  | node : ℕ → α → NatKVTree α → NatKVTree α → NatKVTree α

private def NatKVTree.lookup {α : Type*} (x : ℕ) : NatKVTree α → Option α
  | .leaf => none
  | .node k v l r =>
    if x == k then some v else if x < k then l.lookup x else r.lookup x

private def NatKVTree.lookupNat (x : ℕ) : NatKVTree ℕ → ℕ
  | .leaf => 0
  | .node k v l r =>
    match Nat.beq x k with
    | true => v
    | false =>
      match Nat.ble (x + 1) k with
      | true => l.lookupNat x
      | false => r.lookupNat x

private def NatKVTree.ofSortedDepth {α : Type*} :
    ℕ → ℕ → List (ℕ × α) → NatKVTree α × List (ℕ × α)
  | 0, _, l => (.leaf, l)
  | d + 1, n, l =>
    if n == 0 then (.leaf, l)
    else
      let m := (n - 1) / 2
      let p1 := ofSortedDepth d m l
      match p1.2 with
      | [] => (p1.1, [])
      | kv :: rest2 =>
        let p2 := ofSortedDepth d (n - 1 - m) rest2
        (.node kv.1 kv.2 p1.1 p2.1, p2.2)

private lemma NatKVTree.ofSortedDepth_spec {α : Type*} (d : ℕ) :
    ∀ n l (t : NatKVTree α) rest, NatKVTree.ofSortedDepth d n l = (t, rest) →
      (∀ z ∈ rest, z ∈ l) ∧ (∀ x v, t.lookup x = some v → (x, v) ∈ l) := by
  induction d with
  | zero =>
    intro n l t rest heq
    simp only [NatKVTree.ofSortedDepth, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
    exact ⟨fun _ h ↦ h, fun x v hx ↦ by simp [NatKVTree.lookup] at hx⟩
  | succ d ih =>
    intro n l t rest heq; dsimp only [NatKVTree.ofSortedDepth] at heq
    by_cases hn0 : n = 0
    · have hb : (n == 0) = true := beq_iff_eq.mpr hn0
      rw [hb] at heq; rcases heq with ⟨rfl, rfl⟩
      exact ⟨fun _ h ↦ h, fun x v hx ↦ by simp [NatKVTree.lookup] at hx⟩
    · have hb : (n == 0) = false := beq_false_of_ne hn0
      rw [hb] at heq
      rcases hL : NatKVTree.ofSortedDepth d ((n - 1) / 2) l with ⟨lT, r1⟩
      have ihL := ih ((n - 1) / 2) l lT r1 hL; rw [hL] at heq
      cases r1 with
      | nil =>
        dsimp only at heq; rcases heq with ⟨rfl, rfl⟩
        exact And.intro (fun _ h ↦ nomatch h) ihL.2
      | cons kv r2 =>
        dsimp only at heq
        rcases hR : NatKVTree.ofSortedDepth d (n - 1 - (n - 1) / 2) r2 with ⟨rT, r3⟩
        have ihR := ih (n - 1 - (n - 1) / 2) r2 rT r3 hR
        rw [hR] at heq; rcases heq with ⟨rfl, rfl⟩
        have hkv_l : kv ∈ l := ihL.1 kv List.mem_cons_self
        have hr2_l : ∀ z ∈ r2, z ∈ l := fun z hz ↦ ihL.1 z (List.mem_cons_of_mem _ hz)
        refine ⟨fun z hz ↦ hr2_l z (ihR.1 z hz), fun x v hx ↦ ?_⟩
        simp only [NatKVTree.lookup] at hx; split_ifs at hx with h1 h2
        · cases hx; rw [beq_iff_eq.mp h1]; exact hkv_l
        · exact ihL.2 x v hx
        · exact hr2_l (x, v) (ihR.2 x v hx)

private def feasibleBST : NatKVTree Model5 :=
  (NatKVTree.ofSortedDepth 9 342 feasibleCerts).1

private def diamBST : NatKVTree ℕ :=
  (NatKVTree.ofSortedDepth 9 342 (feasibleCerts.map fun p ↦ (p.1, p.2.2.2.2.2))).1

private def infeasibleBST : NatKVTree (ℤ × ℤ) :=
  (NatKVTree.ofSortedDepth 8 145 infeasibleCerts).1

private def rank2BST : NatKVTree Unit :=
  (NatKVTree.ofSortedDepth 9 451 (rank2Flats.map (·, ()))).1

/-- The recorded optimal `5`-tuple `(a₁, a₂, a₃, a₄, a₅)` for a flat mask `m`
(or `(0, 0, 0, 0, 0)` when `m` is not a feasible low-rank flat). -/
def recordedModelTuple (m : ℕ) : Model5 :=
  (feasibleBST.lookup m).getD (0, 0, 0, 0, 0)

/-- The recorded minimum diameter for a flat mask `m`. -/
@[expose] def recordedDiam (m : ℕ) : ℕ :=
  (recordedModelTuple m).2.2.2.2

/-- Definitional unfolding of `recordedDiam`. -/
theorem recordedDiam_def (m : ℕ) : recordedDiam m = (recordedModelTuple m).2.2.2.2 := rfl

/-- The canonical normalized integer alphabet `![0, a₁, a₂, a₃, a₄, a₅]` recorded for `m`. -/
@[expose] def recordedModel (m : ℕ) : Fin 6 → ℤ :=
  let t := recordedModelTuple m
  ![0, (t.1 : ℤ), (t.2.1 : ℤ), (t.2.2.1 : ℤ), (t.2.2.2.1 : ℤ), (t.2.2.2.2 : ℤ)]

/-- Definitional unfolding of `recordedModel`. -/
theorem recordedModel_def (m : ℕ) : recordedModel m =
    let t := recordedModelTuple m
    ![0, (t.1 : ℤ), (t.2.1 : ℤ), (t.2.2.1 : ℤ), (t.2.2.2.1 : ℤ), (t.2.2.2.2 : ℤ)] := rfl

/-- Coordinate `0` of `recordedModel m` is always `0`. -/
@[simp, grind =] theorem recordedModel_zero (m : ℕ) : recordedModel m 0 = 0 := rfl

end LookupTrees

section PartitionBridge

private lemma feasibleCerts_all_of_slices {p : ℕ × Model5 → Bool}
    (h0 : feasibleCerts0.all p = true) (h1 : feasibleCerts1.all p = true)
    (h2 : feasibleCerts2.all p = true) (h3 : feasibleCerts3.all p = true) :
    ∀ x ∈ feasibleCerts, p x = true := by
  intro x hx
  simp only [feasibleCerts, List.mem_append] at hx
  rcases hx with ((hx | hx) | hx) | hx
  · exact List.all_eq_true.mp h0 x hx
  · exact List.all_eq_true.mp h1 x hx
  · exact List.all_eq_true.mp h2 x hx
  · exact List.all_eq_true.mp h3 x hx

private lemma infeasibleCerts_all_of_slices {p : ℕ × (ℤ × ℤ) → Bool}
    (h0 : infeasibleCerts0.all p = true) (h1 : infeasibleCerts1.all p = true) :
    ∀ x ∈ infeasibleCerts, p x = true := by
  intro x hx
  simp only [infeasibleCerts, List.mem_append] at hx
  rcases hx with hx | hx
  · exact List.all_eq_true.mp h0 x hx
  · exact List.all_eq_true.mp h1 x hx

/-- `feasibleFlats` has exact length `342`. -/
theorem feasibleFlats_length : feasibleFlats.length = 342 := by
  have h0 : feasibleCerts0.length = 86 := by decide
  have h1 : feasibleCerts1.length = 86 := by decide
  have h2 : feasibleCerts2.length = 85 := by decide
  have h3 : feasibleCerts3.length = 85 := by decide
  simp [feasibleFlats, feasibleCerts, h0, h1, h2, h3]

/-- `infeasibleFlats` has exact length `145`. -/
theorem infeasibleFlats_length : infeasibleFlats.length = 145 := by
  have h0 : infeasibleCerts0.length = 73 := by decide
  have h1 : infeasibleCerts1.length = 72 := by decide
  simp [infeasibleFlats, infeasibleCerts, h0, h1]

private lemma feasibleBST_lookup_of_mem {m : ℕ} {t : Model5}
    (hm : (m, t) ∈ feasibleCerts) : feasibleBST.lookup m = some t :=
  beq_iff_eq.mp (feasibleCerts_all_of_slices (p := fun p ↦ feasibleBST.lookup p.1 == some p.2)
    (by decide) (by decide) (by decide) (by decide) (m, t) hm)

private lemma diamBST_lookupNat_of_mem {m : ℕ} {t : Model5}
    (hm : (m, t) ∈ feasibleCerts) : diamBST.lookupNat m = t.2.2.2.2 :=
  beq_iff_eq.mp (feasibleCerts_all_of_slices
    (p := fun p ↦ diamBST.lookupNat p.1 == p.2.2.2.2.2)
    (by decide) (by decide) (by decide) (by decide) (m, t) hm)

/-- On every entry `(m, t) ∈ feasibleCerts`, `recordedModelTuple m = t`. -/
theorem recordedModelTuple_eq_of_mem {m : ℕ} {t : Model5}
    (hm : (m, t) ∈ feasibleCerts) : recordedModelTuple m = t := by
  simp [recordedModelTuple, feasibleBST_lookup_of_mem hm]

/-- On every entry `(m, t) ∈ feasibleCerts`, `recordedDiam m = t.2.2.2.2`. -/
theorem recordedDiam_eq_of_mem {m : ℕ} {t : Model5}
    (hm : (m, t) ∈ feasibleCerts) : recordedDiam m = t.2.2.2.2 := by
  rw [recordedDiam_def, recordedModelTuple_eq_of_mem hm]

/-- `feasibleFlats` and `infeasibleFlats` are disjoint. -/
theorem feasible_disjoint_infeasible : List.Disjoint feasibleFlats infeasibleFlats := by
  have hall := infeasibleCerts_all_of_slices (p := fun p ↦ (feasibleBST.lookup p.1).isNone)
    (by decide) (by decide)
  intro m hmf hmi
  obtain ⟨⟨m', t⟩, hm, rfl⟩ := List.mem_map.mp hmf
  obtain ⟨⟨m'', c⟩, hmi', hm_eq⟩ := List.mem_map.mp hmi
  have hnone := hall (m'', c) hmi'
  rw [hm_eq, feasibleBST_lookup_of_mem hm] at hnone
  simp at hnone

/-- Every infeasible flat mask lies in `rank2Flats`. -/
theorem infeasibleFlats_subset_rank2Flats : ∀ m ∈ infeasibleFlats, m ∈ rank2Flats := by
  have hall := infeasibleCerts_all_of_slices (p := fun p ↦ (rank2BST.lookup p.1).isSome)
    (by decide) (by decide)
  intro m hm
  obtain ⟨⟨m', c⟩, hm', rfl⟩ := List.mem_map.mp hm
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hall (m', c) hm')
  simpa using (NatKVTree.ofSortedDepth_spec 9 451 (rank2Flats.map (·, ())) _ _ rfl).2 m' u hu

/-- Every rank-one flat mask lies in `feasibleFlats`. -/
theorem rank1Flats_subset_feasibleFlats : ∀ m ∈ rank1Flats, m ∈ feasibleFlats := by
  have h1 : rank1Flats.all (fun m ↦ (feasibleBST.lookup m).isSome) = true := by decide
  intro m hm
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp h1 m hm)
  exact List.mem_map.mpr
    ⟨(m, t), (NatKVTree.ofSortedDepth_spec 9 342 feasibleCerts _ _ rfl).2 m t ht, rfl⟩

/-- `0` lies in `feasibleFlats`. -/
theorem feasibleFlats_zero_mem : (0 : ℕ) ∈ feasibleFlats := by
  have h0 : (0, 1, 4, 10, 12, 17) ∈ feasibleCerts0 := by decide
  exact List.mem_map.mpr ⟨(0, 1, 4, 10, 12, 17), by simp [feasibleCerts, h0], rfl⟩

/-- Every mask in `feasibleFlats` is `0`, in `rank1Flats`, or in `rank2Flats`. -/
theorem feasibleFlats_rank_split :
    ∀ m ∈ feasibleFlats, m = 0 ∨ m ∈ rank1Flats ∨ m ∈ rank2Flats := by
  have hall := feasibleCerts_all_of_slices
    (p := fun p ↦ p.1 == 0 || rank1Flats.elem p.1 || (rank2BST.lookup p.1).isSome)
    (by decide) (by decide) (by decide) (by decide)
  intro m hm
  obtain ⟨⟨m', t⟩, ht, rfl⟩ := List.mem_map.mp hm
  have hok := hall (m', t) ht
  simp only [Bool.or_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hok
  rcases hok with (rfl | h1) | h2
  · exact Or.inl rfl
  · exact Or.inr (Or.inl h1)
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h2
    exact Or.inr (Or.inr (by simpa using
      (NatKVTree.ofSortedDepth_spec 9 451 (rank2Flats.map (·, ())) _ _ rfl).2 m' u hu))

/-- `allFlats` is the exact disjoint union of `feasibleFlats` and `infeasibleFlats`. -/
theorem mem_allFlats_iff_feasible_or_infeasible (m : ℕ) :
    m ∈ allFlats ↔ m ∈ feasibleFlats ∨ m ∈ infeasibleFlats := by
  have h_all : allFlats = 0 :: rank1Flats ++ rank2Flats := rfl
  have h_r2 : rank2Flats =
      rank2Flats0 ++ rank2Flats1 ++ rank2Flats2 ++ rank2Flats3 ++ rank2Flats4 := rfl
  constructor
  · intro hm
    rw [h_all, List.mem_append, List.mem_cons] at hm
    rcases hm with (rfl | hm1) | hm2
    · exact Or.inl feasibleFlats_zero_mem
    · exact Or.inl (rank1Flats_subset_feasibleFlats m hm1)
    · let ok := fun x ↦ (feasibleBST.lookup x).isSome || (infeasibleBST.lookup x).isSome
      have hr0 : rank2Flats0.all ok = true := by decide
      have hr1 : rank2Flats1.all ok = true := by decide
      have hr2 : rank2Flats2.all ok = true := by decide
      have hr3 : rank2Flats3.all ok = true := by decide
      have hr4 : rank2Flats4.all ok = true := by decide
      have hok : ok m = true := by
        simp only [h_r2, List.mem_append] at hm2
        rcases hm2 with (((hm | hm) | hm) | hm) | hm
        · exact List.all_eq_true.mp hr0 m hm
        · exact List.all_eq_true.mp hr1 m hm
        · exact List.all_eq_true.mp hr2 m hm
        · exact List.all_eq_true.mp hr3 m hm
        · exact List.all_eq_true.mp hr4 m hm
      simp only [ok, Bool.or_eq_true] at hok
      rcases hok with hf | hi
      · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hf
        exact Or.inl (List.mem_map.mpr
          ⟨(m, t), (NatKVTree.ofSortedDepth_spec 9 342 feasibleCerts _ _ rfl).2 m t ht, rfl⟩)
      · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hi
        exact Or.inr (List.mem_map.mpr
          ⟨(m, c), (NatKVTree.ofSortedDepth_spec 8 145 infeasibleCerts _ _ rfl).2 m c hc, rfl⟩)
  · rintro (hmf | hmi)
    · rw [h_all, List.mem_append, List.mem_cons]
      rcases feasibleFlats_rank_split m hmf with rfl | h1 | h2
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
    · rw [h_all, List.mem_append]; exact Or.inr (infeasibleFlats_subset_rank2Flats m hmi)

end PartitionBridge

section NatMaskAndEnumeration

private def natHypBool (t1 t2 t3 t4 t5 : ℕ) : ℕ → Bool
  | 0 => t2 == t1 + t1 | 1 => t3 == t1 + t1 | 2 => t4 == t1 + t1 | 3 => t5 == t1 + t1
  | 4 => t3 == t2 + t2 | 5 => t4 == t2 + t2 | 6 => t5 == t2 + t2 | 7 => t4 == t3 + t3
  | 8 => t5 == t3 + t3 | 9 => t5 == t4 + t4
  | 10 => t1 + t3 == t2 + t2 | 11 => t1 + t4 == t2 + t2 | 12 => t1 + t5 == t2 + t2
  | 13 => t1 + t4 == t3 + t3 | 14 => t1 + t5 == t3 + t3 | 15 => t1 + t5 == t4 + t4
  | 16 => t2 + t4 == t3 + t3 | 17 => t2 + t5 == t3 + t3 | 18 => t2 + t5 == t4 + t4
  | 19 => t3 + t5 == t4 + t4
  | 20 => t3 == t1 + t2 | 21 => t4 == t1 + t2 | 22 => t5 == t1 + t2
  | 23 => t4 == t1 + t3 | 24 => t5 == t1 + t3 | 25 => t5 == t1 + t4
  | 26 => t4 == t2 + t3 | 27 => t5 == t2 + t3 | 28 => t5 == t2 + t4
  | 29 => t5 == t3 + t4 | 30 => t1 + t4 == t2 + t3 | 31 => t1 + t5 == t2 + t3
  | 32 => t1 + t5 == t2 + t4 | 33 => t1 + t5 == t3 + t4 | 34 => t2 + t5 == t3 + t4
  | _ => false

private def addBit (b : Bool) (w acc : ℕ) : ℕ :=
  match b with | true => acc + w | false => acc

private lemma addBit_eq (b : Bool) (w acc : ℕ) :
    addBit b w acc = acc + if b then w else 0 := by cases b <;> rfl

private def baseMaskA3 (t2 t3 t5 d1 d2 d3 s12 s13 s23 s15 s25 : ℕ) : ℕ :=
  let m := addBit (Nat.beq t2 d1) 1 0
  let m := addBit (Nat.beq t3 d1) 2 m
  let m := addBit (Nat.beq t5 d1) 8 m
  let m := addBit (Nat.beq t3 d2) 16 m
  let m := addBit (Nat.beq t5 d2) 64 m
  let m := addBit (Nat.beq t5 d3) 256 m
  let m := addBit (Nat.beq s13 d2) 1024 m
  let m := addBit (Nat.beq s15 d2) 4096 m
  let m := addBit (Nat.beq s15 d3) 16384 m
  let m := addBit (Nat.beq s25 d3) 131072 m
  let m := addBit (Nat.beq t3 s12) 1048576 m
  let m := addBit (Nat.beq t5 s12) 4194304 m
  let m := addBit (Nat.beq t5 s13) 16777216 m
  let m := addBit (Nat.beq t5 s23) 134217728 m
  addBit (Nat.beq s15 s23) 2147483648 m

private def addMaskA4 (base t1 t2 t3 t4 t5 d1 d2 d3 s12 s13 s23 s15 s25 t35 : ℕ) : ℕ :=
  let d4 := t4 + t4; let s14 := t1 + t4; let s24 := t2 + t4; let s34 := t3 + t4
  let m := addBit (Nat.beq t4 d1) 4 base
  let m := addBit (Nat.beq t4 d2) 32 m
  let m := addBit (Nat.beq t4 d3) 128 m
  let m := addBit (Nat.beq t5 d4) 512 m
  let m := addBit (Nat.beq s14 d2) 2048 m
  let m := addBit (Nat.beq s14 d3) 8192 m
  let m := addBit (Nat.beq s15 d4) 32768 m
  let m := addBit (Nat.beq s24 d3) 65536 m
  let m := addBit (Nat.beq s25 d4) 262144 m
  let m := addBit (Nat.beq t35 d4) 524288 m
  let m := addBit (Nat.beq t4 s12) 2097152 m
  let m := addBit (Nat.beq t4 s13) 8388608 m
  let m := addBit (Nat.beq t5 s14) 33554432 m
  let m := addBit (Nat.beq t4 s23) 67108864 m
  let m := addBit (Nat.beq t5 s24) 268435456 m
  let m := addBit (Nat.beq t5 s34) 536870912 m
  let m := addBit (Nat.beq s14 s23) 1073741824 m
  let m := addBit (Nat.beq s15 s24) 4294967296 m
  let m := addBit (Nat.beq s15 s34) 8589934592 m
  addBit (Nat.beq s25 s34) 17179869184 m

private def natZeroMask2 (t1 t2 t3 t4 t5 : ℕ) : ℕ :=
  let d1 := t1 + t1; let d2 := t2 + t2; let d3 := t3 + t3
  let s12 := t1 + t2; let s13 := t1 + t3; let s23 := t2 + t3
  let s15 := t1 + t5; let s25 := t2 + t5
  let base := baseMaskA3 t2 t3 t5 d1 d2 d3 s12 s13 s23 s15 s25
  addMaskA4 base t1 t2 t3 t4 t5 d1 d2 d3 s12 s13 s23 s15 s25 (t3 + t5)

private def coeff5 : ℕ → ℤ × ℤ × ℤ × ℤ × ℤ
  | 0 => (-2,1,0,0,0) | 1 => (-2,0,1,0,0) | 2 => (-2,0,0,1,0) | 3 => (-2,0,0,0,1)
  | 4 => (0,-2,1,0,0) | 5 => (0,-2,0,1,0) | 6 => (0,-2,0,0,1) | 7 => (0,0,-2,1,0)
  | 8 => (0,0,-2,0,1) | 9 => (0,0,0,-2,1) | 10 => (1,-2,1,0,0) | 11 => (1,-2,0,1,0)
  | 12 => (1,-2,0,0,1) | 13 => (1,0,-2,1,0) | 14 => (1,0,-2,0,1) | 15 => (1,0,0,-2,1)
  | 16 => (0,1,-2,1,0) | 17 => (0,1,-2,0,1) | 18 => (0,1,0,-2,1) | 19 => (0,0,1,-2,1)
  | 20 => (-1,-1,1,0,0) | 21 => (-1,-1,0,1,0) | 22 => (-1,-1,0,0,1) | 23 => (-1,0,-1,1,0)
  | 24 => (-1,0,-1,0,1) | 25 => (-1,0,0,-1,1) | 26 => (0,-1,-1,1,0) | 27 => (0,-1,-1,0,1)
  | 28 => (0,-1,0,-1,1) | 29 => (0,0,-1,-1,1) | 30 => (1,-1,-1,1,0) | 31 => (1,-1,-1,0,1)
  | 32 => (1,-1,0,-1,1) | 33 => (1,0,-1,-1,1) | _ => (0,1,-1,-1,1)

private def dot5 (t1 t2 t3 t4 t5 : ℕ) (c : ℤ × ℤ × ℤ × ℤ × ℤ) : ℤ :=
  c.1 * t1 + c.2.1 * t2 + c.2.2.1 * t3 + c.2.2.2.1 * t4 + c.2.2.2.2 * t5

private lemma sixHypTable_tail_eq :
    (List.finRange 35).all (fun k ↦
      (sixHypTable[k.val]'(lt_of_lt_of_eq k.isLt rfl)).2 == coeff5 k.val) = true := by decide

private lemma tupleDotInt_zero_fst (t1 t2 t3 t4 t5 : ℕ) (r : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :
    tupleDotInt ![0, (t1 : ℤ), (t2 : ℤ), (t3 : ℤ), (t4 : ℤ), (t5 : ℤ)] r =
      dot5 t1 t2 t3 t4 t5 r.2 := by
  change r.1 * 0 + r.2.1 * t1 + r.2.2.1 * t2 + r.2.2.2.1 * t3 +
    r.2.2.2.2.1 * t4 + r.2.2.2.2.2 * t5 = _
  dsimp only [dot5]; ring

private lemma natHypBool_eq (t1 t2 t3 t4 t5 : ℕ) (k : Fin 35) :
    natHypBool t1 t2 t3 t4 t5 k.val =
      (tupleDotInt ![0, (t1 : ℤ), (t2 : ℤ), (t3 : ℤ), (t4 : ℤ), (t5 : ℤ)]
        (sixHypTable[k.val]'(lt_of_lt_of_eq k.isLt rfl)) == 0) := by
  have ht := beq_iff_eq.mp (List.all_eq_true.mp sixHypTable_tail_eq k (List.mem_finRange k))
  rw [tupleDotInt_zero_fst, ht]
  fin_cases k <;>
    (dsimp only [natHypBool, coeff5, dot5]; rw [Bool.eq_iff_iff];
      simp only [beq_iff_eq]; omega)

private def sumUpTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumUpTo f n + f n

private lemma sum_fin_eq_sumUpTo (n : ℕ) (f : ℕ → ℕ) :
    (∑ i : Fin n, f i.val) = sumUpTo f n := by
  induction n with
  | zero => simp [sumUpTo]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, sumUpTo]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]

private lemma nat_beq_eq (a b : ℕ) : Nat.beq a b = (a == b) := rfl

private lemma natZeroMask2_eq_sum (t1 t2 t3 t4 t5 : ℕ) :
    natZeroMask2 t1 t2 t3 t4 t5 =
      ∑ i : Fin 35, if natHypBool t1 t2 t3 t4 t5 i.val then 2 ^ i.val else 0 := by
  rw [sum_fin_eq_sumUpTo 35 (fun k ↦ if natHypBool t1 t2 t3 t4 t5 k then 2 ^ k else 0)]
  dsimp only [natZeroMask2, baseMaskA3, addMaskA4, sumUpTo, natHypBool]
  simp only [addBit_eq, nat_beq_eq]; norm_num only; ac_rfl

private lemma natZeroMask2_eq_intZeroMask2 (t1 t2 t3 t4 t5 : ℕ) :
    natZeroMask2 t1 t2 t3 t4 t5 =
      intZeroMask2 ![0, (t1 : ℤ), (t2 : ℤ), (t3 : ℤ), (t4 : ℤ), (t5 : ℤ)] := by
  let S : Fin 6 → ℤ := ![0, (t1 : ℤ), (t2 : ℤ), (t3 : ℤ), (t4 : ℤ), (t5 : ℤ)]
  have h_izm : intZeroMask2 S = maskFrom (fun k ↦ if h : k < 35 then
      tupleDotInt S (sixHypTable[k]'(lt_of_lt_of_eq h rfl)) == 0 else false) 35 0 := rfl
  rw [natZeroMask2_eq_sum, ← maskFrom_eq_sum, h_izm, maskFrom_eq_iff]
  intro j hj; simp only [hj, ↓reduceDIte]; exact natHypBool_eq t1 t2 t3 t4 t5 ⟨j, hj⟩

private def localMaskFrom (p : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, i => (if p i then 1 else 0) + 2 * localMaskFrom p n (i + 1)

private lemma localMaskFrom_testBit (p : ℕ → Bool) (n i j : ℕ) (hj : j < n) :
    (localMaskFrom p n i).testBit j = p (i + j) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      rw [localMaskFrom, Nat.testBit_zero]
      cases p i <;> simp [Nat.add_mul_mod_self_left]
    | succ j' =>
      rw [localMaskFrom, Nat.testBit_succ]
      have hdiv : ((if p i then 1 else 0) + 2 * localMaskFrom p n (i + 1)) / 2 =
          localMaskFrom p n (i + 1) := by split_ifs <;> omega
      rw [hdiv, ih (i + 1) j' (by omega), Nat.add_right_comm, Nat.add_assoc]

private lemma localMaskFrom_eq_sum (p : ℕ → Bool) (n : ℕ) :
    localMaskFrom p n 0 = ∑ i : Fin n, if p i.val then 2 ^ i.val else 0 := by
  have haux : ∀ n i : ℕ, localMaskFrom p n i =
      ∑ k : Fin n, if p (i + k.val) then 2 ^ k.val else 0 := by
    intro n; induction n with
    | zero => intro i; simp [localMaskFrom]
    | succ n ih =>
      intro i; rw [localMaskFrom, ih (i + 1), Fin.sum_univ_succ]
      simp only [Fin.val_zero, add_zero, pow_zero, Fin.val_succ, pow_succ', Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Nat.add_right_comm, Nat.add_assoc]; split_ifs <;> simp
  simpa using haux n 0

private lemma natZeroMask2_testBit (t1 t2 t3 t4 t5 k : ℕ) (hk : k < 35) :
    (natZeroMask2 t1 t2 t3 t4 t5).testBit k = natHypBool t1 t2 t3 t4 t5 k := by
  rw [natZeroMask2_eq_sum, ← localMaskFrom_eq_sum]
  simpa using localMaskFrom_testBit (natHypBool t1 t2 t3 t4 t5) 35 0 k hk

private def validFeasibleCert (p : ℕ × Model5) : Bool :=
  let m := p.1; let (a1, a2, a3, a4, a5) := p.2
  (0 < a1 && a1 < a2 && a2 < a3 && a3 < a4 && a4 < a5 && a5 ≤ 24) &&
  (Nat.gcd a1 (Nat.gcd a2 (Nat.gcd a3 (Nat.gcd a4 a5))) == 1) &&
  (natZeroMask2 a1 a2 a3 a4 a5 == m) && (!(m == 0) || (a5 == 17)) &&
  (!rank1Flats.elem m || (a5 ≤ 22)) &&
  (!(20 < a5) || (m.testBit 3 || m.testBit 9 || m.testBit 2 || m.testBit 15)) &&
  (!(22 < a5) || (m.testBit 3 || m.testBit 9))

/-- Verified data invariants on every entry `(m, t) ∈ feasibleCerts`. -/
theorem feasibleCerts_valid {m : ℕ} {t : Model5} (hm : (m, t) ∈ feasibleCerts) :
    0 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2.1 ∧
      t.2.2.2.1 < t.2.2.2.2 ∧ t.2.2.2.2 ≤ 24 ∧
      Nat.gcd t.1 (Nat.gcd t.2.1 (Nat.gcd t.2.2.1 (Nat.gcd t.2.2.2.1 t.2.2.2.2))) = 1 ∧
      intZeroMask2 ![0, (t.1 : ℤ), (t.2.1 : ℤ), (t.2.2.1 : ℤ),
        (t.2.2.2.1 : ℤ), (t.2.2.2.2 : ℤ)] = m ∧
      (m = 0 → t.2.2.2.2 = 17) ∧ (m ∈ rank1Flats → t.2.2.2.2 ≤ 22) := by
  have hv := feasibleCerts_all_of_slices (p := validFeasibleCert)
    (by decide) (by decide) (by decide) (by decide) (m, t) hm
  simp only [validFeasibleCert, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq, decide_eq_true_eq, List.elem_eq_mem, decide_eq_false_iff_not,
    beq_eq_false_iff_ne, ne_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, _⟩, _⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, (natZeroMask2_eq_intZeroMask2 _ _ _ _ _).symm.trans h8,
    fun hm0 ↦ h9.resolve_left (not_not.mpr hm0), fun hm1 ↦ h10.resolve_left (not_not.mpr hm1)⟩

private def validInfeasibleWitness (p : ℕ × (Fin 35 × Fin 35)) : Bool :=
  match infeasibleBST.lookup p.1 with
  | none => true
  | some (c1, c2) =>
    let i := p.2.1; let j := p.2.2
    decide (i < j) && (flatMask2 i j == p.1) && p.1.testBit i.val && p.1.testBit j.val &&
      (List.finRange 5).all (fun k ↦ decide (0 ≤ c1 * sixGapRows i k + c2 * sixGapRows j k)) &&
      (List.finRange 5).any (fun k ↦ decide (0 < c1 * sixGapRows i k + c2 * sixGapRows j k))

private lemma infeasibleWitness_of_slice {m : ℕ} {c : ℤ × ℤ}
    {fl : List ℕ} {wt : List (Fin 35 × Fin 35)} (hlen : fl.length = wt.length)
    (hwall : (fl.zip wt).all validInfeasibleWitness = true)
    (hlu : infeasibleBST.lookup m = some c) (hmfl : m ∈ fl) :
    ∃ i j : Fin 35, ∃ c1 c2 : ℤ, i < j ∧ flatMask2 i j = m ∧
      m.testBit i.val = true ∧ m.testBit j.val = true ∧
      (∀ k : Fin 5, 0 ≤ (c1 • sixGapRows i + c2 • sixGapRows j) k) ∧
      (∃ k : Fin 5, 0 < (c1 • sixGapRows i + c2 • sixGapRows j) k) := by
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmfl
  have hzip := List.all_eq_true.mp hwall _ (List.getElem_mem
    (by rw [List.length_zip, ← hlen, min_self]; exact hidx))
  simp only [List.getElem_zip, validInfeasibleWitness, hlu, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, List.all_eq_true, List.mem_finRange, true_implies, List.any_eq_true, true_and]
    at hzip
  rcases hzip with ⟨⟨⟨⟨⟨hij, hfm⟩, hbi⟩, hbj⟩, hnonneg⟩, ⟨k0, hpos⟩⟩
  exact ⟨_, _, c.1, c.2, hij, hfm, hbi, hbj, hnonneg, ⟨k0, hpos⟩⟩

/-- Verified dual-certificate invariants on every `m ∈ infeasibleFlats`. -/
theorem infeasibleCerts_valid {m : ℕ} (hm : m ∈ infeasibleFlats) :
    ∃ i j : Fin 35, ∃ c1 c2 : ℤ, i < j ∧ flatMask2 i j = m ∧
      m.testBit i.val = true ∧ m.testBit j.val = true ∧
      (∀ k : Fin 5, 0 ≤ (c1 • sixGapRows i + c2 • sixGapRows j) k) ∧
      (∃ k : Fin 5, 0 < (c1 • sixGapRows i + c2 • sixGapRows j) k) := by
  have hi := infeasibleCerts_all_of_slices (p := fun p ↦ infeasibleBST.lookup p.1 == some p.2)
    (by decide) (by decide)
  have hw0 : (rank2Flats0.zip rank2Wits0).all validInfeasibleWitness = true := by decide
  have hw1 : (rank2Flats1.zip rank2Wits1).all validInfeasibleWitness = true := by decide
  have hw2 : (rank2Flats2.zip rank2Wits2).all validInfeasibleWitness = true := by decide
  have hw3 : (rank2Flats3.zip rank2Wits3).all validInfeasibleWitness = true := by decide
  have hw4 : (rank2Flats4.zip rank2Wits4).all validInfeasibleWitness = true := by decide
  obtain ⟨⟨m', c⟩, hc, rfl⟩ := List.mem_map.mp hm
  have hlu := beq_iff_eq.mp (hi (m', c) hc)
  have hr2 : m' ∈ rank2Flats := infeasibleFlats_subset_rank2Flats m'
    (List.mem_map.mpr ⟨(m', c), hc, rfl⟩)
  have h_r2 : rank2Flats =
      rank2Flats0 ++ rank2Flats1 ++ rank2Flats2 ++ rank2Flats3 ++ rank2Flats4 := rfl
  simp only [h_r2, List.mem_append] at hr2
  rcases hr2 with (((hm | hm) | hm) | hm) | hm
  · exact infeasibleWitness_of_slice (by decide) hw0 hlu hm
  · exact infeasibleWitness_of_slice (by decide) hw1 hlu hm
  · exact infeasibleWitness_of_slice (by decide) hw2 hlu hm
  · exact infeasibleWitness_of_slice (by decide) hw3 hlu hm
  · exact infeasibleWitness_of_slice (by decide) hw4 hlu hm

private def allUpTo (lo : ℕ) : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | len + 1, p => match p lo with | true => allUpTo (lo + 1) len p | false => false

private lemma allUpTo_eq_true_iff (lo len : ℕ) (p : ℕ → Bool) :
    allUpTo lo len p = true ↔ ∀ x, lo ≤ x → x < lo + len → p x = true := by
  induction len generalizing lo with
  | zero => simp [allUpTo]; omega
  | succ len ih =>
    simp only [allUpTo]
    cases hp : p lo
    · simp only [Bool.false_eq_true, false_iff, not_forall]
      exact ⟨lo, le_refl lo, by omega, by simp [hp]⟩
    · simp only [ih]
      refine ⟨fun hrest x hlo hhi ↦ ?_, fun h x hx1 hx2 ↦ h x (by omega) (by omega)⟩
      rcases eq_or_lt_of_le hlo with rfl | hlt
      · exact hp
      · exact hrest x hlt (by omega)

private def checkA1Range (a5 lo1 len1 : ℕ) : Bool :=
  allUpTo lo1 len1 fun a1 ↦
    let d1 := a1 + a1; let s15 := a1 + a5
    allUpTo (a1 + 1) (a5 - 3 - a1) fun a2 ↦
      let d2 := a2 + a2; let s12 := a1 + a2; let s25 := a2 + a5
      allUpTo (a2 + 1) (a5 - 2 - a2) fun a3 ↦
        let d3 := a3 + a3; let s13 := a1 + a3; let s23 := a2 + a3; let t35 := a3 + a5
        let base := baseMaskA3 a2 a3 a5 d1 d2 d3 s12 s13 s23 s15 s25
        allUpTo (a3 + 1) (a5 - 1 - a3) fun a4 ↦
          let guard := match Nat.ble 22 a5 with
            | true => Nat.beq a5 d1 || Nat.beq a5 (a4 + a4)
            | false => match Nat.ble 20 a5 with
              | true => Nat.beq a5 d1 || Nat.beq a5 (a4 + a4) ||
                  Nat.beq a4 d1 || Nat.beq s15 (a4 + a4)
              | false => true
          match guard with
          | false => true
          | true => Nat.ble (diamBST.lookupNat
              (addMaskA4 base a1 a2 a3 a4 a5 d1 d2 d3 s12 s13 s23 s15 s25 t35)) a5

private def checkA5Range (lo5 len5 : ℕ) : Bool :=
  allUpTo lo5 len5 fun a5 ↦ checkA1Range a5 1 (a5 - 4)

private lemma enum_batch0 : checkA5Range 5 11 = true := by decide
private lemma enum_batch1 : checkA5Range 16 2 = true := by decide
private lemma enum_batch2 : checkA5Range 18 2 = true := by decide
private lemma enum_batch3 : checkA5Range 20 4 = true := by decide

/-- For every strictly increasing normalized integer alphabet `![0, a₁, a₂, a₃, a₄, a₅]` with
`a₅ ≤ 23` realizing a feasible flat `m ∈ feasibleFlats`, `recordedDiam m ≤ a₅`. -/
theorem recordedDiam_le_of_natFiveTuple {a1 a2 a3 a4 a5 : ℕ}
    (h1 : 0 < a1) (h2 : a1 < a2) (h3 : a2 < a3) (h4 : a3 < a4) (h5 : a4 < a5)
    (hle : a5 ≤ 23) {m : ℕ} (hm : m ∈ feasibleFlats)
    (hmask : intZeroMask2 ![0, (a1 : ℤ), (a2 : ℤ), (a3 : ℤ), (a4 : ℤ), (a5 : ℤ)] = m) :
    recordedDiam m ≤ a5 := by
  have hm_nat : natZeroMask2 a1 a2 a3 a4 a5 = m :=
    (natZeroMask2_eq_intZeroMask2 a1 a2 a3 a4 a5).trans hmask
  obtain ⟨⟨m', t⟩, ht, hm_eq⟩ := List.mem_map.mp hm
  dsimp at hm_eq; subst hm_eq
  rw [recordedDiam_eq_of_mem ht]
  have hchk : checkA5Range a5 1 = true := by
    rcases (by omega : (5 ≤ a5 ∧ a5 < 16) ∨ (16 ≤ a5 ∧ a5 < 18) ∨
        (18 ≤ a5 ∧ a5 < 20) ∨ (20 ≤ a5 ∧ a5 < 24)) with
      ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp [checkA5Range, allUpTo, (allUpTo_eq_true_iff 5 11 _).mp enum_batch0 a5 ha hb]
    · simp [checkA5Range, allUpTo, (allUpTo_eq_true_iff 16 2 _).mp enum_batch1 a5 ha hb]
    · simp [checkA5Range, allUpTo, (allUpTo_eq_true_iff 18 2 _).mp enum_batch2 a5 ha hb]
    · simp [checkA5Range, allUpTo, (allUpTo_eq_true_iff 20 4 _).mp enum_batch3 a5 ha hb]
  have hc1 := (allUpTo_eq_true_iff a5 1 _).mp hchk a5 (le_refl a5) (by omega)
  have ha1 := (allUpTo_eq_true_iff 1 (a5 - 4) _).mp hc1 a1 h1 (by omega)
  have ha2 := (allUpTo_eq_true_iff (a1 + 1) (a5 - 3 - a1) _).mp ha1 a2 h2 (by omega)
  have ha3 := (allUpTo_eq_true_iff (a2 + 1) (a5 - 2 - a2) _).mp ha2 a3 h3 (by omega)
  have ha4 := (allUpTo_eq_true_iff (a3 + 1) (a5 - 1 - a3) _).mp ha3 a4 h4 (by omega)
  dsimp only at ha4
  change (match (match Nat.ble 22 a5 with
      | true => Nat.beq a5 (a1 + a1) || Nat.beq a5 (a4 + a4)
      | false => match Nat.ble 20 a5 with
        | true => Nat.beq a5 (a1 + a1) || Nat.beq a5 (a4 + a4) ||
            Nat.beq a4 (a1 + a1) || Nat.beq (a1 + a5) (a4 + a4)
        | false => true) with
    | false => true
    | true => Nat.ble (diamBST.lookupNat (natZeroMask2 a1 a2 a3 a4 a5)) a5) = true at ha4
  rw [hm_nat] at ha4
  have hv := feasibleCerts_all_of_slices (p := validFeasibleCert)
    (by decide) (by decide) (by decide) (by decide) (m', t) ht
  have hd_eq : diamBST.lookupNat m' = t.2.2.2.2 := diamBST_lookupNat_of_mem ht
  rw [← hd_eq]
  cases h22 : Nat.ble 22 a5
  · cases h20 : Nat.ble 20 a5
    · simp only [h22, h20] at ha4; exact Nat.ble_eq.mp ha4
    · have ha5_ge : 20 ≤ a5 := Nat.ble_eq.mp h20
      by_contra hlt; have ht_gt : 20 < t.2.2.2.2 := by rw [hd_eq] at hlt; omega
      simp only [validFeasibleCert, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not] at hv
      have hbits := hv.1.2.resolve_left (not_not.mpr ht_gt)
      rw [← hm_nat, natZeroMask2_testBit _ _ _ _ _ 3 (by decide),
        natZeroMask2_testBit _ _ _ _ _ 9 (by decide),
        natZeroMask2_testBit _ _ _ _ _ 2 (by decide),
        natZeroMask2_testBit _ _ _ _ _ 15 (by decide)] at hbits
      simp only [natHypBool, beq_iff_eq] at hbits
      have hg : (Nat.beq a5 (a1 + a1) || Nat.beq a5 (a4 + a4) ||
          Nat.beq a4 (a1 + a1) || Nat.beq (a1 + a5) (a4 + a4)) = true := by
        simp only [Bool.or_eq_true, nat_beq_eq, beq_iff_eq]
        rcases hbits with ((h | h) | h) | h <;> omega
      simp only [h22, h20, hg] at ha4; exact absurd (Nat.ble_eq.mp ha4) hlt
  · have ha5_ge : 22 ≤ a5 := Nat.ble_eq.mp h22
    by_contra hlt; have ht_gt : 22 < t.2.2.2.2 := by rw [hd_eq] at hlt; omega
    simp only [validFeasibleCert, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not] at hv
    have hbits := hv.2.resolve_left (not_not.mpr ht_gt)
    rw [← hm_nat, natZeroMask2_testBit _ _ _ _ _ 3 (by decide),
      natZeroMask2_testBit _ _ _ _ _ 9 (by decide)] at hbits
    simp only [natHypBool, beq_iff_eq] at hbits
    have hg : (Nat.beq a5 (a1 + a1) || Nat.beq a5 (a4 + a4)) = true := by
      simp only [Bool.or_eq_true, nat_beq_eq, beq_iff_eq]; rcases hbits with h | h <;> omega
    simp only [h22, hg] at ha4; exact absurd (Nat.ble_eq.mp ha4) hlt

end NatMaskAndEnumeration

end Papers.arxiv_2609_08915

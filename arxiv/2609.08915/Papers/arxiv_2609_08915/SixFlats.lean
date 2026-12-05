module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Enkai Zhang, "Sharp order-preserving integer models for short additive equalities",
arXiv:2609.08915, https://arxiv.org/abs/2609.08915. Original paper copyright (c) 2026 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2609_08915.SixHyperplanes

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Six Letters at Order Two: Zero Masks and the 487 Candidate Flats

35-bit zero masks `zeroMask2` / `intZeroMask2`, fast mod-`101` pair closure `flatMask2`, and
exact enumeration of all `487` rank-at-most-two flats (`1 + 35 + 451`) covering every strictly
increasing six-letter alphabet of `shortRelRank 2 T ≤ 2` (`M-prop:six-classification` (1),
`S-supp:flats`) from Enkai Zhang,
*Sharp order-preserving integer models for short additive equalities* (`arXiv:2609.08915`).

## Main declarations

- `maskFrom`, `zeroMask2`, `tupleDotInt`, `intZeroMask2`, `zeroMask2_intCast`,
  `flatZeroProfile`, `zeroProfile_eq_flatZeroProfile`, `zeroProfile_eq_of_zeroMask2_eq`,
  `isOrderModel_two_iff_intZeroMask2`.
- `cofactors2`, `inSpan101With`, `inSpan101Bool`, `flatMask2`.
- `rank1Flats`, `rank2Flats`, `rank2Witnesses`, `allFlats`, `rank2Flats_length`,
  `rank2Flats_nodup`, `rank2Flats_disjoint_low`, `flatMask2_mem_rank2Flats`, `mem_rank2Flats_iff`,
  `allFlats_length`, `allFlats_nodup`, `six_zeroMask2_mem_rank_split`, `six_zeroProfile_mem_flats`.

## Source correspondence

- `M-prop:six-classification` (1), `S-supp:flats`: `zeroMask2`, `intZeroMask2`, `flatMask2`,
  `rank1Flats`, `rank2Flats`, `rank2Witnesses`, `allFlats`, `six_zeroMask2_mem_rank_split`,
  `six_zeroProfile_mem_flats`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_08915

section MasksAndClosures

/-- Fast bitmask packer placing `p (i + k)` at bit `k` for `0 ≤ k < n`. -/
def maskFrom (p : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, i => (if p i then 1 else 0) + 2 * maskFrom p n (i + 1)

private lemma maskFrom_testBit (p : ℕ → Bool) (n i j : ℕ) (hj : j < n) :
    (maskFrom p n i).testBit j = p (i + j) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      rw [maskFrom, Nat.testBit_zero]
      cases p i <;> simp [Nat.add_mul_mod_self_left]
    | succ j' =>
      rw [maskFrom, Nat.testBit_succ]
      have hdiv : ((if p i then 1 else 0) + 2 * maskFrom p n (i + 1)) / 2 =
          maskFrom p n (i + 1) := by split_ifs <;> omega
      rw [hdiv, ih (i + 1) j' (by omega), Nat.add_right_comm, Nat.add_assoc]

/-- `maskFrom p n 0` equals the sum of `2 ^ i.val` over `i : Fin n` with `p i.val = true`. -/
theorem maskFrom_eq_sum (p : ℕ → Bool) (n : ℕ) :
    maskFrom p n 0 = ∑ i : Fin n, if p i.val then 2 ^ i.val else 0 := by
  have haux : ∀ n i : ℕ, maskFrom p n i = ∑ k : Fin n, if p (i + k.val) then 2 ^ k.val else 0 := by
    intro n; induction n with
    | zero => intro i; simp [maskFrom]
    | succ n ih =>
      intro i; rw [maskFrom, ih (i + 1), Fin.sum_univ_succ]
      simp only [Fin.val_zero, add_zero, pow_zero, Fin.val_succ, pow_succ', Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Nat.add_right_comm, Nat.add_assoc]; split_ifs <;> simp
  simpa using haux n 0

/-- Two `maskFrom p n 0` masks agree iff `p` and `q` agree on `[0, n)`. -/
theorem maskFrom_eq_iff (p q : ℕ → Bool) (n : ℕ) :
    maskFrom p n 0 = maskFrom q n 0 ↔ ∀ j < n, p j = q j := by
  constructor
  · intro h j hj
    simpa [maskFrom_testBit p n 0 j hj, maskFrom_testBit q n 0 j hj] using
      congrArg (fun m ↦ Nat.testBit m j) h
  · intro h
    rw [maskFrom_eq_sum, maskFrom_eq_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [h j.val j.isLt]

/-- The 35-bit zero mask of a real alphabet `T : Fin 6 → ℝ` at order `q = 2`. -/
noncomputable def zeroMask2 (T : Fin 6 → ℝ) : ℕ :=
  maskFrom (fun k ↦ if h : k < 35 then
    @decide (sixHypRows ⟨k, h⟩ ∈ zeroProfile 2 T) (Classical.propDecidable _) else false) 35 0

/-- Definitional unfolding of `zeroMask2`. -/
theorem zeroMask2_def (T : Fin 6 → ℝ) : zeroMask2 T =
    maskFrom (fun k ↦ if h : k < 35 then
      @decide (sixHypRows ⟨k, h⟩ ∈ zeroProfile 2 T) (Classical.propDecidable _) else false) 35 0 :=
  rfl

/-- Fast computable `6`-tuple pairing for `intZeroMask2`. -/
def tupleDotInt (S : Fin 6 → ℤ) (t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) : ℤ :=
  t.1 * S 0 + t.2.1 * S 1 + t.2.2.1 * S 2 + t.2.2.2.1 * S 3 + t.2.2.2.2.1 * S 4 + t.2.2.2.2.2 * S 5

/-- Computable 35-bit zero mask of an integer alphabet `S : Fin 6 → ℤ` at order `q = 2`. -/
def intZeroMask2 (S : Fin 6 → ℤ) : ℕ :=
  maskFrom (fun k ↦ if h : k < 35 then
    tupleDotInt S (sixHypTable[k]'(lt_of_lt_of_eq h rfl)) == 0 else false) 35 0

private lemma tupleDotInt_sixHypTable (S : Fin 6 → ℤ) (r : Fin 35) :
    tupleDotInt S (sixHypTable[r.val]'(lt_of_lt_of_eq r.isLt rfl)) = dotInt S (sixHypRows r) := by
  rw [dotInt_def, sixHypRows_def]
  simp only [Fin.sum_univ_six, tupleDotInt, tupleToFin6_zero, tupleToFin6_one, tupleToFin6_two,
    tupleToFin6_three, tupleToFin6_four, tupleToFin6_five]

/-- `zeroMask2` of a real-cast integer alphabet equals `intZeroMask2`. -/
theorem zeroMask2_intCast (S : Fin 6 → ℤ) :
    zeroMask2 (fun i ↦ (S i : ℝ)) = intZeroMask2 S := by
  rw [zeroMask2_def, intZeroMask2, maskFrom_eq_iff]
  intro k hk; simp only [hk, ↓reduceDIte]
  have hmem : sixHypRows ⟨k, hk⟩ ∈ zeroProfile 2 (fun i ↦ (S i : ℝ)) ↔
      dotInt S (sixHypRows ⟨k, hk⟩) = 0 := by
    rw [sixHypRows_mem_zeroProfile_iff, dotReal_intCast_eq, Int.cast_eq_zero]
  rw [← tupleDotInt_sixHypTable S ⟨k, hk⟩] at hmem
  by_cases hz : tupleDotInt S (sixHypTable[k]'(lt_of_lt_of_eq hk rfl)) = 0
  · simp [hmem.mpr hz, hz]
  · simp [show ¬ sixHypRows ⟨k, hk⟩ ∈ zeroProfile 2 (fun i ↦ (S i : ℝ)) from
      fun h ↦ hz (hmem.mp h), hz]

/-- The `zeroProfile 2` set determined by a `35`-bit mask `m`. -/
def flatZeroProfile (m : ℕ) : Set (Fin 6 → ℤ) :=
  {δ | δ = 0 ∨ ∃ r : Fin 35, m.testBit r.val = true ∧ (δ = sixHypRows r ∨ δ = -sixHypRows r)}

/-- A strictly increasing real alphabet's `zeroProfile 2` equals `flatZeroProfile (zeroMask2 T)`. -/
theorem zeroProfile_eq_flatZeroProfile {T : Fin 6 → ℝ} (hT : StrictMono T) :
    zeroProfile 2 T = flatZeroProfile (zeroMask2 T) := by
  ext δ
  have hbit : ∀ r : Fin 35, (zeroMask2 T).testBit r.val = true ↔
      sixHypRows r ∈ zeroProfile 2 T := fun r ↦ by
    rw [zeroMask2_def, maskFrom_testBit _ 35 0 r.val r.isLt, zero_add]
    simp only [r.isLt, ↓reduceDIte]
    by_cases hr : sixHypRows r ∈ zeroProfile 2 T <;> simp [hr]
  constructor
  · intro hδ
    by_cases h0 : δ = 0
    · exact Or.inl h0
    · obtain ⟨r, hr | hr⟩ := exists_sixHypRows_of_mem_zeroProfile hT hδ h0
      · exact Or.inr ⟨r, (hbit r).mpr (hr ▸ hδ), Or.inl hr⟩
      · have hmem : sixHypRows r ∈ zeroProfile 2 T :=
          (neg_sixHypRows_mem_zeroProfile_iff T r).mp (hr ▸ hδ)
        exact Or.inr ⟨r, (hbit r).mpr hmem, Or.inr hr⟩
  · rintro (rfl | ⟨r, hr, rfl | rfl⟩)
    · simp [mem_zeroProfile_iff]
    · exact (hbit r).mp hr
    · exact (neg_sixHypRows_mem_zeroProfile_iff T r).mpr ((hbit r).mp hr)

/-- Two strictly increasing alphabets with equal `zeroMask2` have identical `zeroProfile 2`. -/
theorem zeroProfile_eq_of_zeroMask2_eq {T₁ T₂ : Fin 6 → ℝ} (h₁ : StrictMono T₁)
    (h₂ : StrictMono T₂) (hm : zeroMask2 T₁ = zeroMask2 T₂) :
    zeroProfile 2 T₁ = zeroProfile 2 T₂ := by
  rw [zeroProfile_eq_flatZeroProfile h₁, zeroProfile_eq_flatZeroProfile h₂, hm]

/-- `S` is a `2`-model of `T` iff both are strictly increasing and
`zeroMask2 T = intZeroMask2 S`. -/
theorem isOrderModel_two_iff_intZeroMask2 {T : Fin 6 → ℝ} {S : Fin 6 → ℤ} :
    IsOrderModel 2 T S ↔ StrictMono T ∧ StrictMono S ∧ zeroMask2 T = intZeroMask2 S := by
  have hsm : StrictMono (fun i ↦ (S i : ℝ)) ↔ StrictMono S :=
    ⟨fun h _ _ hij ↦ Int.cast_lt.mp (h hij), fun h _ _ hij ↦ Int.cast_lt.mpr (h hij)⟩
  rw [isOrderModel_def, isOrderEquiv_iff_zeroProfile_eq, hsm]
  refine ⟨fun ⟨hT, hS, hp⟩ ↦ ⟨hT, hS, ?_⟩,
    fun ⟨hT, hS, hm⟩ ↦ ⟨hT, hS, zeroProfile_eq_of_zeroMask2_eq hT
      (fun _ _ h ↦ Int.cast_lt.mpr (hS h)) (hm.trans (zeroMask2_intCast S).symm)⟩⟩
  rw [← zeroMask2_intCast S]
  simp only [zeroMask2_def]
  rw [maskFrom_eq_iff]
  intro j hj
  simp only [hj, ↓reduceDIte]
  by_cases hc : sixHypRows ⟨j, hj⟩ ∈ zeroProfile 2 T
  · have hc' : sixHypRows ⟨j, hj⟩ ∈ zeroProfile 2 (fun i ↦ (S i : ℝ)) := hp ▸ hc
    simp [hc, hc']
  · have hc' : sixHypRows ⟨j, hj⟩ ∉ zeroProfile 2 (fun i ↦ (S i : ℝ)) :=
      fun h ↦ hc (hp.symm ▸ h)
    simp [hc, hc']

/-- Precomputed `2 × 2` minors of rows `i` and `j` in deleted coordinates. -/
def cofactors2 (i j : Fin 35) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  let (i0, i1, i2, i3, i4) := (sixHypTable[i.val]'(lt_of_lt_of_eq i.isLt rfl)).2
  let (j0, j1, j2, j3, j4) := (sixHypTable[j.val]'(lt_of_lt_of_eq j.isLt rfl)).2
  (i0 * j1 - i1 * j0, i0 * j2 - i2 * j0, i0 * j3 - i3 * j0, i0 * j4 - i4 * j0,
   i1 * j2 - i2 * j1, i1 * j3 - i3 * j1, i1 * j4 - i4 * j1,
   i2 * j3 - i3 * j2, i2 * j4 - i4 * j2, i3 * j4 - i4 * j3)

/-- Test whether row `k` has all `10` `3 × 3` minors with `(i, j)` zero mod `101`. -/
def inSpan101With (c : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) (k : Fin 35) : Bool :=
  let (m01, m02, m03, m04, m12, m13, m14, m23, m24, m34) := c
  let (k0, k1, k2, k3, k4) := (sixHypTable[k.val]'(lt_of_lt_of_eq k.isLt rfl)).2
  ((k0 * m12 - k1 * m02 + k2 * m01) % 101 == 0) &&
  ((k0 * m13 - k1 * m03 + k3 * m01) % 101 == 0) &&
  ((k0 * m14 - k1 * m04 + k4 * m01) % 101 == 0) &&
  ((k0 * m23 - k2 * m03 + k3 * m02) % 101 == 0) &&
  ((k0 * m24 - k2 * m04 + k4 * m02) % 101 == 0) &&
  ((k0 * m34 - k3 * m04 + k4 * m03) % 101 == 0) &&
  ((k1 * m23 - k2 * m13 + k3 * m12) % 101 == 0) &&
  ((k1 * m24 - k2 * m14 + k4 * m12) % 101 == 0) &&
  ((k1 * m34 - k3 * m14 + k4 * m13) % 101 == 0) &&
  ((k2 * m34 - k3 * m24 + k4 * m23) % 101 == 0)

/-- Fast boolean test for whether `sixDel k` lies in the mod-`101` span of `sixDel i, sixDel j`. -/
def inSpan101Bool (i j k : Fin 35) : Bool := inSpan101With (cofactors2 i j) k

/-- The `35`-bit closure mask of rows `{i, j}` modulo `101`. -/
def flatMask2 (i j : Fin 35) : ℕ :=
  let c := cofactors2 i j
  maskFrom (fun k ↦ if h : k < 35 then inSpan101With c ⟨k, h⟩ else false) 35 0

private lemma emod_101_eq_zero_iff (d : ℤ) : (d % 101 == 0) = true ↔ (d : ZMod 101) = 0 := by
  rw [beq_iff_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨Int.dvd_of_emod_eq_zero, Int.emod_eq_zero_of_dvd⟩

private lemma minor3Int_eq_cofactor (i j k : Fin 35) (a b c : Fin 5) :
    minor3Int i j k a b c =
      sixDel k a * (sixDel i b * sixDel j c - sixDel i c * sixDel j b) -
      sixDel k b * (sixDel i a * sixDel j c - sixDel i c * sixDel j a) +
      sixDel k c * (sixDel i a * sixDel j b - sixDel i b * sixDel j a) := by
  rw [minor3Int_def, Matrix.det_fin_three]; simp; ring

private lemma forall_fin5_lt3 (P : Fin 5 → Fin 5 → Fin 5 → Prop) :
    (∀ a b c : Fin 5, a < b → b < c → P a b c) ↔
      P 0 1 2 ∧ P 0 1 3 ∧ P 0 1 4 ∧ P 0 2 3 ∧ P 0 2 4 ∧
      P 0 3 4 ∧ P 1 2 3 ∧ P 1 2 4 ∧ P 1 3 4 ∧ P 2 3 4 := by
  refine ⟨fun h ↦ ⟨h 0 1 2 (by decide) (by decide), h 0 1 3 (by decide) (by decide),
    h 0 1 4 (by decide) (by decide), h 0 2 3 (by decide) (by decide),
    h 0 2 4 (by decide) (by decide), h 0 3 4 (by decide) (by decide),
    h 1 2 3 (by decide) (by decide), h 1 2 4 (by decide) (by decide),
    h 1 3 4 (by decide) (by decide), h 2 3 4 (by decide) (by decide)⟩, fun h a b c hab hbc ↦ ?_⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private lemma fin5_succ2 : (2 : Fin 5).succ = (3 : Fin 6) := rfl
private lemma fin5_succ3 : (3 : Fin 5).succ = (4 : Fin 6) := rfl
private lemma fin5_succ4 : (4 : Fin 5).succ = (5 : Fin 6) := rfl

private lemma inSpan101Bool_eq_true_iff (i j k : Fin 35) :
    inSpan101Bool i j k = true ↔
      ∀ a b c : Fin 5, a < b → b < c → (minor3Int i j k a b c : ZMod 101) = 0 := by
  rw [forall_fin5_lt3]
  simp only [inSpan101Bool, inSpan101With, cofactors2, Bool.and_eq_true, emod_101_eq_zero_iff]
  simp only [minor3Int_eq_cofactor, sixDel_apply, sixHypRows_def,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, fin5_succ2, fin5_succ3, fin5_succ4,
    tupleToFin6_one, tupleToFin6_two, tupleToFin6_three, tupleToFin6_four, tupleToFin6_five]
  simp only [and_assoc]

end MasksAndClosures

section Flats487

/-- The `35` rank-one flat masks `2 ^ r.val`. -/
def rank1Flats : List ℕ := (List.finRange 35).map fun r ↦ 2 ^ r.val

/-- Slice 0 (`95` masks) of `rank2Flats`. -/
def rank2Flats0 : List ℕ := [
  3, 5, 6, 9, 10, 12, 17, 20, 24, 33, 34, 40, 48, 65, 66, 68, 80, 96, 129, 130, 136, 144, 192,
  257, 258, 260, 272, 288, 384, 513, 514, 516, 528, 544, 640, 1026, 1028, 1032, 1040, 1152, 1280,
  1536, 2050, 2052, 2056, 2064, 2080, 2176, 2304, 2560, 3072, 4098, 4100, 4104, 4112, 4128, 4160,
  4224, 4352, 4608, 5120, 6144, 8193, 8196, 8200, 8208, 8224, 8256, 8320, 8704, 9216, 12288,
  16385, 16388, 16392, 16400, 16416, 16448, 16512, 16640, 16896, 17408, 18432, 24576, 32769,
  32770, 32776, 32784, 32800, 32832, 32896, 33024, 33280, 33792, 34816]

/-- Slice 1 (`95` masks) of `rank2Flats`. -/
def rank2Flats1 : List ℕ := [
  40960, 65537, 65538, 65540, 65544, 65568, 65600, 65664, 66048, 67584, 69632, 73728, 98304,
  131073, 131074, 131076, 131080, 131104, 131136, 131200, 131328, 131584, 133120, 135168, 139264,
  147456, 163840, 196608, 262145, 262146, 262148, 262152, 262160, 262208, 262272, 262400, 262656,
  263168, 266240, 270336, 278528, 294912, 327680, 524289, 524290, 524292, 524296, 524304, 524320,
  524352, 524544, 524800, 525312, 526336, 528384, 540672, 557056, 655360, 786432, 1048580,
  1048584, 1048594, 1048704, 1048832, 1049088, 1049601, 1050624, 1052672, 1081344, 1310720,
  1572864, 2097160, 2097168, 2097188, 2097280, 2097408, 2097664, 2098176, 2099201, 2101248,
  2105344, 2113536, 2162688, 2228224, 2621440, 3145728, 4194320, 4194336, 4194376, 4194432,
  4194560, 4194816, 4195328, 4196352, 4198401]

/-- Slice 2 (`95` masks) of `rank2Flats`. -/
def rank2Flats2 : List ℕ := [
  4202496, 4210688, 4227072, 4259840, 4325376, 4456448, 4718592, 5242880, 6291456, 8388616,
  8388624, 8388672, 8388740, 8389120, 8389664, 8390656, 8392704, 8396802, 8404992, 8519680,
  8650752, 9502720, 10485760, 12582912, 16777232, 16777248, 16777344, 16777480, 16777728,
  16778304, 16779264, 16781312, 16785408, 16793602, 16809984, 16842752, 17039360, 17301504,
  17956864, 20971520, 25165824, 33554448, 33554464, 33554560, 33554952, 33555456, 33556544,
  33558528, 33562880, 33570816, 33587204, 33619968, 33685504, 35913728, 37748736, 42467328,
  50331648, 67108865, 67108866, 67108868, 67108872, 67108928, 67109024, 67109376, 67109888,
  67110912, 67112960, 67125248, 67141632, 67174416, 67239936, 68165632, 69206016, 71303168,
  75497472, 83886080, 100663296, 134217729, 134217730, 134217732, 134217736, 134217856,
  134218048, 134218240, 134218752, 134219776, 134221824, 134225920, 134250496, 134283264,
  134348816, 134479872, 134742016, 135282688, 138412032]

/-- Slice 3 (`95` masks) of `rank2Flats`. -/
def rank2Flats3 : List ℕ := [
  150994944, 201326592, 268435457, 268435458, 268435460, 268435464, 268435584, 268436032,
  268436480, 268437504, 268439552, 268443648, 268451840, 268501248, 268566528, 268697632,
  270565376, 272629760, 276824064, 285212672, 301989888, 336068608, 402653184, 536870913,
  536870914, 536870916, 536870920, 536870928, 536870944, 536870976, 536871680, 536871936,
  536872960, 536875008, 536879104, 536887296, 536936448, 537001984, 537395328, 537919488,
  538968064, 541065216, 545292288, 553648128, 570425344, 604241920, 671088640, 805306368,
  1073741828, 1073741832, 1073741840, 1073741888, 1073741952, 1073742080, 1073742336,
  1073745920, 1073752064, 1073774592, 1073808384, 1073872896, 1074790432, 1075838978,
  1077936128, 1082130433, 1090519040, 1140850688, 1241513984, 1342177280, 1610612736,
  2147483652, 2147483656, 2147483664, 2147483680, 2147483776, 2147483904, 2147484160,
  2147491840, 2147504128, 2147516416, 2147549184, 2147615744, 2147745792, 2148007936,
  2148532288, 2149580800, 2151677954, 2155872256, 2164260865, 2181038080, 2214592512,
  2281701376, 2415919104, 2684354560, 3221225472, 4294967298]

/-- Slice 4 (`71` masks) of `rank2Flats`. -/
def rank2Flats4 : List ℕ := [
  4294967304, 4294967312, 4294967328, 4294967424, 4294967552, 4294967808, 4294975488,
  4295004160, 4295049216, 4295098368, 4295231488, 4296015872, 4297064512, 4299161604,
  4311744512, 4328521729, 4362076160, 4437573632, 4563402752, 4831838208, 5369233408,
  6442450944, 8589934593, 8589934600, 8589934608, 8589934624, 8589934656, 8589934720,
  8589935104, 8589935616, 8589936640, 8589938688, 8589983744, 8590000128, 8590065664,
  8590467072, 8594128896, 8598323456, 8606711812, 8623489026, 8657043456, 8726249472,
  8859418624, 9126805504, 9663938560, 10737418240, 12884901888, 17179869185, 17179869186,
  17179869188, 17179869192, 17179869248, 17179869312, 17179869696, 17179873280, 17179877376,
  17179901952, 17180262400, 17180459008, 17184063488, 17188257792, 17198743552, 17214472192,
  17246978304, 17314086944, 17448304656, 17716740096, 18253627392, 19327354880, 21474837504,
  25769803776]

/-- The `451` sorted distinct rank-two flat masks (`M-prop:six-classification` (1)). -/
def rank2Flats : List ℕ :=
  rank2Flats0 ++ rank2Flats1 ++ rank2Flats2 ++ rank2Flats3 ++ rank2Flats4

/-- Slice 0 (`95` pairs) of `rank2Witnesses`. -/
def rank2Wits0 : List (Fin 35 × Fin 35) := [
  (0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (0, 4), (2, 4), (3, 4), (0, 5), (1, 5),
  (3, 5), (4, 5), (0, 6), (1, 6), (2, 6), (4, 6), (5, 6), (0, 7), (1, 7), (3, 7), (4, 7),
  (6, 7), (0, 8), (1, 8), (2, 8), (4, 8), (5, 8), (7, 8), (0, 9), (1, 9), (2, 9), (4, 9),
  (5, 9), (7, 9), (1, 10), (2, 10), (3, 10), (4, 10), (7, 10), (8, 10), (9, 10), (1, 11),
  (2, 11), (3, 11), (4, 11), (5, 11), (7, 11), (8, 11), (9, 11), (10, 11), (1, 12), (2, 12),
  (3, 12), (4, 12), (5, 12), (6, 12), (7, 12), (8, 12), (9, 12), (10, 12), (11, 12), (0, 13),
  (2, 13), (3, 13), (4, 13), (5, 13), (6, 13), (7, 13), (9, 13), (10, 13), (12, 13), (0, 14),
  (2, 14), (3, 14), (4, 14), (5, 14), (6, 14), (7, 14), (8, 14), (9, 14), (10, 14), (11, 14),
  (13, 14), (0, 15), (1, 15), (3, 15), (4, 15), (5, 15), (6, 15), (7, 15), (8, 15), (9, 15),
  (10, 15), (11, 15)]

/-- Slice 1 (`95` pairs) of `rank2Witnesses`. -/
def rank2Wits1 : List (Fin 35 × Fin 35) := [
  (13, 15), (0, 16), (1, 16), (2, 16), (3, 16), (5, 16), (6, 16), (7, 16), (9, 16), (11, 16),
  (12, 16), (13, 16), (15, 16), (0, 17), (1, 17), (2, 17), (3, 17), (5, 17), (6, 17), (7, 17),
  (8, 17), (9, 17), (11, 17), (12, 17), (13, 17), (14, 17), (15, 17), (16, 17), (0, 18), (1, 18),
  (2, 18), (3, 18), (4, 18), (6, 18), (7, 18), (8, 18), (9, 18), (10, 18), (12, 18), (13, 18),
  (14, 18), (15, 18), (16, 18), (0, 19), (1, 19), (2, 19), (3, 19), (4, 19), (5, 19), (6, 19),
  (8, 19), (9, 19), (10, 19), (11, 19), (12, 19), (14, 19), (15, 19), (17, 19), (18, 19),
  (2, 20), (3, 20), (1, 4), (7, 20), (8, 20), (9, 20), (0, 10), (11, 20), (12, 20), (15, 20),
  (18, 20), (19, 20), (3, 21), (4, 21), (2, 5), (7, 21), (8, 21), (9, 21), (10, 21), (0, 11),
  (12, 21), (13, 21), (14, 21), (16, 21), (17, 21), (19, 21), (20, 21), (4, 22), (5, 22),
  (3, 6), (7, 22), (8, 22), (9, 22), (10, 22), (11, 22), (0, 12)]

/-- Slice 2 (`95` pairs) of `rank2Witnesses`. -/
def rank2Wits2 : List (Fin 35 × Fin 35) := [
  (13, 22), (14, 22), (15, 22), (16, 22), (17, 22), (18, 22), (19, 22), (20, 22), (21, 22),
  (3, 23), (4, 23), (6, 23), (2, 7), (9, 23), (5, 10), (11, 23), (12, 23), (1, 13), (14, 23),
  (17, 23), (18, 23), (16, 20), (21, 23), (22, 23), (4, 24), (5, 24), (7, 24), (3, 8), (9, 24),
  (6, 10), (11, 24), (12, 24), (13, 24), (1, 14), (15, 24), (16, 24), (18, 24), (19, 24),
  (17, 20), (22, 24), (23, 24), (4, 25), (5, 25), (7, 25), (3, 9), (10, 25), (6, 11), (12, 25),
  (8, 13), (14, 25), (2, 15), (16, 25), (17, 25), (18, 21), (22, 25), (19, 23), (24, 25),
  (0, 26), (1, 26), (2, 26), (3, 26), (6, 26), (5, 7), (9, 26), (10, 26), (11, 26), (12, 26),
  (14, 26), (15, 26), (4, 16), (17, 26), (13, 20), (21, 26), (22, 26), (23, 26), (24, 26),
  (25, 26), (0, 27), (1, 27), (2, 27), (3, 27), (7, 27), (6, 8), (9, 27), (10, 27), (11, 27),
  (12, 27), (13, 27), (15, 27), (16, 27), (4, 17), (18, 27), (19, 27), (14, 20), (22, 27)]

/-- Slice 3 (`95` pairs) of `rank2Witnesses`. -/
def rank2Wits3 : List (Fin 35 × Fin 35) := [
  (24, 27), (26, 27), (0, 28), (1, 28), (2, 28), (3, 28), (7, 28), (6, 9), (10, 28), (11, 28),
  (12, 28), (13, 28), (14, 28), (8, 16), (17, 28), (5, 18), (15, 21), (22, 28), (23, 28),
  (24, 28), (25, 28), (19, 26), (27, 28), (0, 29), (1, 29), (2, 29), (3, 29), (4, 29), (5, 29),
  (6, 29), (8, 9), (10, 29), (11, 29), (12, 29), (13, 29), (14, 29), (16, 29), (17, 29), (7, 19),
  (20, 29), (21, 29), (22, 29), (15, 23), (24, 29), (25, 29), (18, 26), (27, 29), (28, 29),
  (2, 30), (3, 30), (4, 30), (6, 30), (7, 30), (8, 30), (9, 30), (12, 30), (11, 13), (15, 30),
  (10, 16), (17, 30), (5, 20), (1, 21), (22, 30), (0, 23), (24, 30), (26, 30), (25, 27),
  (28, 30), (29, 30), (2, 31), (3, 31), (4, 31), (5, 31), (7, 31), (8, 31), (9, 31), (13, 31),
  (12, 14), (15, 31), (16, 31), (10, 17), (18, 31), (19, 31), (6, 20), (21, 31), (1, 22),
  (23, 31), (0, 24), (25, 31), (26, 31), (27, 31), (28, 31), (29, 31), (30, 31), (1, 32)]

/-- Slice 4 (`71` pairs) of `rank2Witnesses`. -/
def rank2Wits4 : List (Fin 35 × Fin 35) := [
  (3, 32), (4, 32), (5, 32), (7, 32), (8, 32), (9, 32), (13, 32), (12, 15), (14, 16), (17, 32),
  (11, 18), (20, 32), (6, 21), (2, 22), (24, 32), (0, 25), (26, 32), (23, 27), (28, 32),
  (29, 32), (19, 30), (31, 32), (0, 33), (3, 33), (4, 33), (5, 33), (6, 33), (7, 33), (9, 33),
  (10, 33), (11, 33), (12, 33), (14, 15), (16, 33), (17, 33), (13, 19), (22, 33), (8, 23),
  (2, 24), (1, 25), (26, 33), (21, 27), (20, 28), (29, 33), (18, 30), (31, 33), (32, 33),
  (0, 34), (1, 34), (2, 34), (3, 34), (6, 34), (7, 34), (9, 34), (12, 34), (13, 34), (15, 34),
  (17, 18), (16, 19), (22, 34), (23, 34), (21, 24), (20, 25), (8, 26), (5, 27), (4, 28),
  (29, 34), (14, 30), (11, 31), (10, 32), (33, 34)]

/-- Canonical witness pair `(i, j)` (`i < j`) for each of the `451` rank-two flats. -/
def rank2Witnesses : List (Fin 35 × Fin 35) :=
  rank2Wits0 ++ rank2Wits1 ++ rank2Wits2 ++ rank2Wits3 ++ rank2Wits4

/-- All `487` candidate flat masks (`1` rank 0, `35` rank 1, `451` rank 2). -/
def allFlats : List ℕ := 0 :: rank1Flats ++ rank2Flats

private inductive NatBST
  | leaf : NatBST
  | node : ℕ → NatBST → NatBST → NatBST

private def NatBST.mem (x : ℕ) : NatBST → Bool
  | .leaf => false
  | .node v l r => if x == v then true else if x < v then l.mem x else r.mem x

private def NatBST.ofSortedDepth : ℕ → ℕ → List ℕ → NatBST × List ℕ
  | 0, _, l => (.leaf, l)
  | d + 1, n, l =>
    if n == 0 then (.leaf, l)
    else
      let m := (n - 1) / 2
      let p1 := ofSortedDepth d m l
      match p1.2 with
      | [] => (p1.1, [])
      | v :: rest2 =>
        let p2 := ofSortedDepth d (n - 1 - m) rest2
        (.node v p1.1 p2.1, p2.2)

private lemma NatBST.ofSortedDepth_spec (d : ℕ) :
    ∀ n l t rest, NatBST.ofSortedDepth d n l = (t, rest) →
      (∀ z ∈ rest, z ∈ l) ∧ (∀ x, t.mem x = true → x ∈ l) := by
  induction d with
  | zero =>
    intro n l t rest heq
    simp only [NatBST.ofSortedDepth, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
    exact ⟨fun _ h ↦ h, fun x hx ↦ by simp [NatBST.mem] at hx⟩
  | succ d ih =>
    intro n l t rest heq
    dsimp only [NatBST.ofSortedDepth] at heq
    by_cases hn0 : n = 0
    · have hb : (n == 0) = true := beq_iff_eq.mpr hn0
      rw [hb] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨fun _ h ↦ h, fun x hx ↦ by simp [NatBST.mem] at hx⟩
    · have hb : (n == 0) = false := beq_false_of_ne hn0
      rw [hb] at heq
      rcases hL : NatBST.ofSortedDepth d ((n - 1) / 2) l with ⟨lT, r1⟩
      have ihL := ih ((n - 1) / 2) l lT r1 hL
      rw [hL] at heq
      cases r1 with
      | nil =>
        dsimp only at heq
        rcases heq with ⟨rfl, rfl⟩
        exact And.intro (fun _ h ↦ nomatch h) ihL.2
      | cons v r2 =>
        dsimp only at heq
        rcases hR : NatBST.ofSortedDepth d (n - 1 - (n - 1) / 2) r2 with ⟨rT, r3⟩
        have ihR := ih (n - 1 - (n - 1) / 2) r2 rT r3 hR
        rw [hR] at heq
        rcases heq with ⟨rfl, rfl⟩
        have hv_l : v ∈ l := ihL.1 v List.mem_cons_self
        have hr2_l : ∀ z ∈ r2, z ∈ l := fun z hz ↦ ihL.1 z (List.mem_cons_of_mem _ hz)
        refine ⟨fun z hz ↦ hr2_l z (ihR.1 z hz), fun x hx ↦ ?_⟩
        simp only [NatBST.mem] at hx; split_ifs at hx with h1 h2
        · exact (beq_iff_eq.mp h1) ▸ hv_l
        · exact ihL.2 x hx
        · exact hr2_l x (ihR.2 x hx)

private def listStrictSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => a < b && listStrictSorted (b :: t)

private lemma listStrictSorted_gt_all (a : ℕ) (l : List ℕ)
    (h : listStrictSorted (a :: l) = true) : ∀ x ∈ l, a < x := by
  induction l generalizing a with
  | nil => simp
  | cons b t ih =>
    simp only [listStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact h.1
    · exact lt_trans h.1 (ih b h.2 x hxt)

private lemma listStrictSorted_nodup (l : List ℕ) (h : listStrictSorted l = true) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons]
    refine ⟨fun ha ↦ (listStrictSorted_gt_all a t h a ha).false, ih ?_⟩
    cases t with
    | nil => rfl
    | cons b u =>
      simp only [listStrictSorted, Bool.and_eq_true] at h
      exact h.2

private lemma nodup_append_lt {l₁ l₂ : List ℕ} (h1 : l₁.Nodup) (h2 : l₂.Nodup)
    (b : ℕ) (hb1 : ∀ x ∈ l₁, x < b) (hb2 : ∀ y ∈ l₂, b ≤ y) : (l₁ ++ l₂).Nodup :=
  List.nodup_append.mpr ⟨h1, h2, fun x hx y hy eq ↦ by
    have := hb1 x hx; have := hb2 y hy; omega⟩

/-- `rank2Flats` has exact length `451`. -/
theorem rank2Flats_length : rank2Flats.length = 451 := by
  have h0 : rank2Flats0.length = 95 := by decide
  have h1 : rank2Flats1.length = 95 := by decide
  have h2 : rank2Flats2.length = 95 := by decide
  have h3 : rank2Flats3.length = 95 := by decide
  have h4 : rank2Flats4.length = 71 := by decide
  simp [rank2Flats, h0, h1, h2, h3, h4]

/-- `rank2Flats` contains no duplicates. -/
theorem rank2Flats_nodup : rank2Flats.Nodup := by
  have s0 : listStrictSorted rank2Flats0 = true := by decide
  have s1 : listStrictSorted rank2Flats1 = true := by decide
  have s2 : listStrictSorted rank2Flats2 = true := by decide
  have s3 : listStrictSorted rank2Flats3 = true := by decide
  have s4 : listStrictSorted rank2Flats4 = true := by decide
  have b01 : rank2Flats0.all (· < 40960) = true ∧ rank2Flats1.all (40960 ≤ ·) = true :=
    ⟨by decide, by decide⟩
  have b12 : rank2Flats1.all (· < 4202496) = true ∧ rank2Flats2.all (4202496 ≤ ·) = true :=
    ⟨by decide, by decide⟩
  have b23 : rank2Flats2.all (· < 150994944) = true ∧ rank2Flats3.all (150994944 ≤ ·) = true :=
    ⟨by decide, by decide⟩
  have b34 : rank2Flats3.all (· < 4294967304) = true ∧ rank2Flats4.all (4294967304 ≤ ·) = true :=
    ⟨by decide, by decide⟩
  have hn01 := nodup_append_lt (listStrictSorted_nodup _ s0) (listStrictSorted_nodup _ s1)
    40960 (fun x hx ↦ decide_eq_true_eq.mp (List.all_eq_true.mp b01.1 x hx))
    (fun y hy ↦ decide_eq_true_eq.mp (List.all_eq_true.mp b01.2 y hy))
  have hn02 := nodup_append_lt hn01 (listStrictSorted_nodup _ s2) 4202496
    (fun x hx ↦ by
      rcases List.mem_append.mp hx with hx0 | hx1
      · exact lt_trans (decide_eq_true_eq.mp (List.all_eq_true.mp b01.1 x hx0))
          (by decide : 40960 < 4202496)
      · exact decide_eq_true_eq.mp (List.all_eq_true.mp b12.1 x hx1))
    (fun y hy ↦ decide_eq_true_eq.mp (List.all_eq_true.mp b12.2 y hy))
  have hn03 := nodup_append_lt hn02 (listStrictSorted_nodup _ s3) 150994944
    (fun x hx ↦ by
      rcases List.mem_append.mp hx with hx01 | hx2
      · rcases List.mem_append.mp hx01 with hx0 | hx1
        · exact lt_trans (decide_eq_true_eq.mp (List.all_eq_true.mp b01.1 x hx0))
            (by decide : 40960 < 150994944)
        · exact lt_trans (decide_eq_true_eq.mp (List.all_eq_true.mp b12.1 x hx1))
            (by decide : 4202496 < 150994944)
      · exact decide_eq_true_eq.mp (List.all_eq_true.mp b23.1 x hx2))
    (fun y hy ↦ decide_eq_true_eq.mp (List.all_eq_true.mp b23.2 y hy))
  exact nodup_append_lt hn03 (listStrictSorted_nodup _ s4) 4294967304
    (fun x hx ↦ by
      rcases List.mem_append.mp hx with hx02 | hx3
      · rcases List.mem_append.mp hx02 with hx01 | hx2
        · rcases List.mem_append.mp hx01 with hx0 | hx1
          · exact lt_trans (decide_eq_true_eq.mp (List.all_eq_true.mp b01.1 x hx0))
              (by decide : 40960 < 4294967304)
          · exact lt_trans (decide_eq_true_eq.mp (List.all_eq_true.mp b12.1 x hx1))
              (by decide : 4202496 < 4294967304)
        · exact lt_trans (decide_eq_true_eq.mp (List.all_eq_true.mp b23.1 x hx2))
            (by decide : 150994944 < 4294967304)
      · exact decide_eq_true_eq.mp (List.all_eq_true.mp b34.1 x hx3))
    (fun y hy ↦ decide_eq_true_eq.mp (List.all_eq_true.mp b34.2 y hy))

/-- Every rank-two flat in `rank2Flats` is nonzero and disjoint from `rank1Flats`. -/
theorem rank2Flats_disjoint_low : ∀ m ∈ rank2Flats, m ≠ 0 ∧ m ∉ rank1Flats := by
  have d0 : rank2Flats0.all (fun m ↦ m != 0 && !rank1Flats.elem m) = true := by decide
  have d1 : rank2Flats1.all (fun m ↦ m != 0 && !rank1Flats.elem m) = true := by decide
  have d2 : rank2Flats2.all (fun m ↦ m != 0 && !rank1Flats.elem m) = true := by decide
  have d3 : rank2Flats3.all (fun m ↦ m != 0 && !rank1Flats.elem m) = true := by decide
  have d4 : rank2Flats4.all (fun m ↦ m != 0 && !rank1Flats.elem m) = true := by decide
  have huse : ∀ (fl : List ℕ) (hall : fl.all (fun m ↦ m != 0 && !rank1Flats.elem m) = true),
      ∀ m ∈ fl, m ≠ 0 ∧ m ∉ rank1Flats := fun fl hall m hm ↦ by
    simpa [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.elem_eq_mem] using
      List.all_eq_true.mp hall m hm
  intro m hm
  simp only [rank2Flats, List.mem_append] at hm
  rcases hm with (((hm0 | hm1) | hm2) | hm3) | hm4
  · exact huse _ d0 m hm0
  · exact huse _ d1 m hm1
  · exact huse _ d2 m hm2
  · exact huse _ d3 m hm3
  · exact huse _ d4 m hm4

private def checkRange (lo hi : ℕ) : Bool :=
  let b0 := (NatBST.ofSortedDepth 7 95 rank2Flats0).1
  let b1 := (NatBST.ofSortedDepth 7 95 rank2Flats1).1
  let b2 := (NatBST.ofSortedDepth 7 95 rank2Flats2).1
  let b3 := (NatBST.ofSortedDepth 7 95 rank2Flats3).1
  let b4 := (NatBST.ofSortedDepth 7 71 rank2Flats4).1
  (List.range 35).all fun i ↦
    if lo ≤ i && i < hi then
      (List.range 35).all fun j ↦
        if i < j then
          if h : i < 35 ∧ j < 35 then
            let m := flatMask2 ⟨i, h.1⟩ ⟨j, h.2⟩
            b0.mem m || b1.mem m || b2.mem m || b3.mem m || b4.mem m
          else true
        else true
    else true

private lemma checkRange_mem {lo hi : ℕ} (hc : checkRange lo hi = true)
    {i j : Fin 35} (hlo : lo ≤ i.val) (hhi : i.val < hi) (hij : i < j) :
    flatMask2 i j ∈ rank2Flats := by
  simp only [checkRange, List.all_eq_true, List.mem_range] at hc
  have hi' := hc i.val i.isLt
  have hcond : (lo ≤ i.val && i.val < hi) = true := by simp [hlo, hhi]
  simp only [hcond, ↓reduceIte, List.all_eq_true, List.mem_range] at hi'
  have hj' := hi' j.val j.isLt
  have hlt : i.val < j.val := hij
  simp only [hlt, ↓reduceIte, i.isLt, j.isLt, and_self, ↓reduceDIte, Bool.or_eq_true] at hj'
  have hm0 : (NatBST.ofSortedDepth 7 95 rank2Flats0).1.mem (flatMask2 i j) = true →
      flatMask2 i j ∈ rank2Flats0 := fun hm ↦
    (NatBST.ofSortedDepth_spec 7 95 rank2Flats0 _ _ rfl).2 _ hm
  have hm1 : (NatBST.ofSortedDepth 7 95 rank2Flats1).1.mem (flatMask2 i j) = true →
      flatMask2 i j ∈ rank2Flats1 := fun hm ↦
    (NatBST.ofSortedDepth_spec 7 95 rank2Flats1 _ _ rfl).2 _ hm
  have hm2 : (NatBST.ofSortedDepth 7 95 rank2Flats2).1.mem (flatMask2 i j) = true →
      flatMask2 i j ∈ rank2Flats2 := fun hm ↦
    (NatBST.ofSortedDepth_spec 7 95 rank2Flats2 _ _ rfl).2 _ hm
  have hm3 : (NatBST.ofSortedDepth 7 95 rank2Flats3).1.mem (flatMask2 i j) = true →
      flatMask2 i j ∈ rank2Flats3 := fun hm ↦
    (NatBST.ofSortedDepth_spec 7 95 rank2Flats3 _ _ rfl).2 _ hm
  have hm4 : (NatBST.ofSortedDepth 7 71 rank2Flats4).1.mem (flatMask2 i j) = true →
      flatMask2 i j ∈ rank2Flats4 := fun hm ↦
    (NatBST.ofSortedDepth_spec 7 71 rank2Flats4 _ _ rfl).2 _ hm
  simp only [rank2Flats, List.mem_append]
  rcases hj' with (((h | h) | h) | h) | h
  · exact Or.inl (Or.inl (Or.inl (Or.inl (hm0 h))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (hm1 h))))
  · exact Or.inl (Or.inl (Or.inr (hm2 h)))
  · exact Or.inl (Or.inr (hm3 h))
  · exact Or.inr (hm4 h)

private lemma flatMask2_batch0 : checkRange 0 2 = true := by decide
private lemma flatMask2_batch1 : checkRange 2 4 = true := by decide
private lemma flatMask2_batch2 : checkRange 4 6 = true := by decide
private lemma flatMask2_batch3 : checkRange 6 8 = true := by decide
private lemma flatMask2_batch4 : checkRange 8 11 = true := by decide
private lemma flatMask2_batch5 : checkRange 11 14 = true := by decide
private lemma flatMask2_batch6 : checkRange 14 18 = true := by decide
private lemma flatMask2_batch7 : checkRange 18 23 = true := by decide
private lemma flatMask2_batch8 : checkRange 23 28 = true := by decide
private lemma flatMask2_batch9 : checkRange 28 35 = true := by decide

/-- Every pair `(i, j)` with `i < j` produces a flat in `rank2Flats`. -/
theorem flatMask2_mem_rank2Flats {i j : Fin 35} (hij : i < j) :
    flatMask2 i j ∈ rank2Flats := by
  rcases (by omega :
    (0 ≤ i.val ∧ i.val < 2) ∨ (2 ≤ i.val ∧ i.val < 4) ∨ (4 ≤ i.val ∧ i.val < 6) ∨
    (6 ≤ i.val ∧ i.val < 8) ∨ (8 ≤ i.val ∧ i.val < 11) ∨ (11 ≤ i.val ∧ i.val < 14) ∨
    (14 ≤ i.val ∧ i.val < 18) ∨ (18 ≤ i.val ∧ i.val < 23) ∨
    (23 ≤ i.val ∧ i.val < 28) ∨ (28 ≤ i.val ∧ i.val < 35)) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact checkRange_mem flatMask2_batch0 h1 h2 hij
  · exact checkRange_mem flatMask2_batch1 h1 h2 hij
  · exact checkRange_mem flatMask2_batch2 h1 h2 hij
  · exact checkRange_mem flatMask2_batch3 h1 h2 hij
  · exact checkRange_mem flatMask2_batch4 h1 h2 hij
  · exact checkRange_mem flatMask2_batch5 h1 h2 hij
  · exact checkRange_mem flatMask2_batch6 h1 h2 hij
  · exact checkRange_mem flatMask2_batch7 h1 h2 hij
  · exact checkRange_mem flatMask2_batch8 h1 h2 hij
  · exact checkRange_mem flatMask2_batch9 h1 h2 hij

private lemma exists_wit_of_slice {fl : List ℕ} {wt : List (Fin 35 × Fin 35)}
    (hlen : fl.length = wt.length)
    (hall : (fl.zip wt).all (fun p ↦ decide (p.2.1 < p.2.2) &&
      (flatMask2 p.2.1 p.2.2 == p.1)) = true)
    {m : ℕ} (hm : m ∈ fl) : ∃ i j : Fin 35, i < j ∧ flatMask2 i j = m := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hm
  have hp : (fl.zip wt)[k]'(by rw [List.length_zip, ← hlen, min_self]; exact hk) ∈ fl.zip wt :=
    List.getElem_mem _
  have hchk := List.all_eq_true.mp hall _ hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.getElem_zip] at hchk
  exact ⟨_, _, hchk.1, hchk.2⟩

/-- Every mask in `rank2Flats` is realized by some pair `i < j`. -/
theorem mem_rank2Flats_iff {m : ℕ} :
    m ∈ rank2Flats ↔ ∃ i j : Fin 35, i < j ∧ flatMask2 i j = m := by
  refine ⟨fun hm ↦ ?_, fun ⟨i, j, hij, eq⟩ ↦ eq ▸ flatMask2_mem_rank2Flats hij⟩
  have w0 : (rank2Flats0.zip rank2Wits0).all
      (fun p ↦ decide (p.2.1 < p.2.2) && (flatMask2 p.2.1 p.2.2 == p.1)) = true := by decide
  have w1 : (rank2Flats1.zip rank2Wits1).all
      (fun p ↦ decide (p.2.1 < p.2.2) && (flatMask2 p.2.1 p.2.2 == p.1)) = true := by decide
  have w2 : (rank2Flats2.zip rank2Wits2).all
      (fun p ↦ decide (p.2.1 < p.2.2) && (flatMask2 p.2.1 p.2.2 == p.1)) = true := by decide
  have w3 : (rank2Flats3.zip rank2Wits3).all
      (fun p ↦ decide (p.2.1 < p.2.2) && (flatMask2 p.2.1 p.2.2 == p.1)) = true := by decide
  have w4 : (rank2Flats4.zip rank2Wits4).all
      (fun p ↦ decide (p.2.1 < p.2.2) && (flatMask2 p.2.1 p.2.2 == p.1)) = true := by decide
  simp only [rank2Flats, List.mem_append] at hm
  rcases hm with (((hm0 | hm1) | hm2) | hm3) | hm4
  · exact exists_wit_of_slice (by decide) w0 hm0
  · exact exists_wit_of_slice (by decide) w1 hm1
  · exact exists_wit_of_slice (by decide) w2 hm2
  · exact exists_wit_of_slice (by decide) w3 hm3
  · exact exists_wit_of_slice (by decide) w4 hm4

/-- `rank1Flats` has length `35`. -/
theorem rank1Flats_length : rank1Flats.length = 35 := by simp [rank1Flats]

/-- `rank1Flats` is duplicate-free. -/
theorem rank1Flats_nodup : rank1Flats.Nodup := by
  rw [rank1Flats, List.nodup_map_iff_inj_on (List.nodup_finRange 35)]
  intro a _ b _ hab
  have h : 2 ^ a.val = 2 ^ b.val := hab
  exact Fin.ext (Nat.pow_right_injective (by norm_num) h)

/-- `allFlats` has exact length `487`. -/
theorem allFlats_length : allFlats.length = 487 := by
  simp [allFlats, rank1Flats_length, rank2Flats_length]

/-- All `487` flats in `allFlats` are pairwise distinct. -/
theorem allFlats_nodup : allFlats.Nodup := by
  have h0 : (0 : ℕ) ∉ rank1Flats := by
    simp only [rank1Flats, List.mem_map, List.mem_finRange, true_and, not_exists]
    intro r hr; exact absurd hr.symm (by positivity)
  have hdisj : List.Disjoint (0 :: rank1Flats) rank2Flats := by
    intro m hm1 hm2
    have h := rank2Flats_disjoint_low m hm2
    rcases List.mem_cons.mp hm1 with rfl | hm1'
    · exact h.1 rfl
    · exact h.2 hm1'
  rw [allFlats, List.nodup_append]
  exact ⟨List.nodup_cons.mpr ⟨h0, rank1Flats_nodup⟩, rank2Flats_nodup,
    fun a ha b hb eq ↦ hdisj ha (eq ▸ hb)⟩

/-- **Main classification of low-rank profiles (`M-prop:six-classification` (1))**: every
strictly increasing `6`-letter alphabet has its `zeroMask2` in the corresponding rank stratum
(`0`, `rank1Flats`, or `rank2Flats`) whenever `shortRelRank 2 T ≤ 2`. -/
theorem six_zeroMask2_mem_rank_split {T : Fin 6 → ℝ} (hT : StrictMono T) :
    (shortRelRank 2 T = 0 → zeroMask2 T = 0) ∧
    (shortRelRank 2 T = 1 → zeroMask2 T ∈ rank1Flats) ∧
    (shortRelRank 2 T = 2 → zeroMask2 T ∈ rank2Flats) := by
  let V := shortRelSubspace 2 T
  let S : Set (Fin 35) := {r : Fin 35 | sixHypRows r ∈ zeroProfile 2 T}
  have hS_iff : ∀ r : Fin 35, r ∈ S ↔ sixDelQ r ∈ V := fun r ↦ by
    refine ⟨fun hr' ↦ deleteZero_mem_shortRelSubspace hr', fun hV ↦ ?_⟩
    change sixHypRows r ∈ zeroProfile 2 T
    rw [sixHypRows_mem_zeroProfile_iff, (sixHypRows_isBalanced r).dotReal_eq_sum_translateZero T]
    have hker := (mem_realKernel_iff.mp (translateZero_mem_realKernel 2 T)) (sixDelQ r) hV
    simpa only [sixDelQ_def, sixDel_def, Rat.cast_intCast] using hker
  have hV_eq : V = Submodule.span ℚ (sixDelQ '' S) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨r, hr', eq⟩ ↦ eq ▸
      deleteZero_mem_shortRelSubspace hr')
    dsimp [V]; rw [shortRelSubspace_def, Submodule.span_le]
    rintro v ⟨δ, hδ, rfl⟩
    by_cases h0 : δ = 0
    · have hv0 : (fun x ↦ (deleteZero δ x : ℚ)) = 0 := by ext x; simp [h0, deleteZero_apply]
      rw [hv0]; exact Submodule.zero_mem _
    · obtain ⟨r, hr' | hr'⟩ := exists_sixHypRows_of_mem_zeroProfile hT hδ h0
      · have hmem : r ∈ S := by simpa [S, hr'] using hδ
        exact Submodule.subset_span ⟨r, hmem, by ext x; simp [hr', sixDelQ_def, sixDel_apply]⟩
      · have hmem : r ∈ S := (neg_sixHypRows_mem_zeroProfile_iff T r).mp (hr' ▸ hδ)
        have hv : (fun x ↦ (deleteZero δ x : ℚ)) = -sixDelQ r := by
          ext x; simp [hr', sixDelQ_def, sixDel_apply, deleteZero_apply]
        rw [hv]; exact Submodule.neg_mem _ (Submodule.subset_span ⟨r, hmem, rfl⟩)
  have hdim_V : Module.finrank ℚ V = shortRelRank 2 T := (shortRelRank_def 2 T).symm
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp (hdim_V.trans h0)
    have hzero : maskFrom (fun _ ↦ false) 35 0 = 0 := by decide
    rw [zeroMask2_def]; refine Eq.trans ((maskFrom_eq_iff _ _ 35).mpr ?_) hzero
    intro k hk; simp only [hk, ↓reduceDIte]
    have hnot : sixHypRows ⟨k, hk⟩ ∉ zeroProfile 2 T := fun hm ↦
      sixDelQ_ne_zero ⟨k, hk⟩ (by simpa [hbot] using (hS_iff ⟨k, hk⟩).mp hm)
    simp [hnot]
  · have hne_bot : V ≠ ⊥ := fun hb ↦ by
      have := hdim_V.symm.trans (by rw [hb, finrank_bot]); omega
    have hSne : S.Nonempty := by
      by_contra hE
      rw [Set.not_nonempty_iff_eq_empty] at hE
      apply hne_bot; rw [hV_eq, hE, Set.image_empty, Submodule.span_empty]
    obtain ⟨i, hi⟩ := hSne
    have hle : Submodule.span ℚ {sixDelQ i} ≤ V :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ((hS_iff i).mp hi))
    have hspan_eq : Submodule.span ℚ {sixDelQ i} = V :=
      Submodule.eq_of_le_of_finrank_eq hle (by
        rw [finrank_span_singleton (sixDelQ_ne_zero i), hdim_V, h1])
    have hmask : zeroMask2 T = 2 ^ i.val := by
      have hpow : maskFrom (fun k ↦ decide (k = i.val)) 35 0 = 2 ^ i.val := by
        rw [maskFrom_eq_sum]
        simp only [decide_eq_true_eq, ← Fin.ext_iff, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
      rw [zeroMask2_def]; refine Eq.trans ((maskFrom_eq_iff _ _ 35).mpr ?_) hpow
      intro k hk; simp only [hk, ↓reduceDIte]
      have hiff : sixHypRows ⟨k, hk⟩ ∈ zeroProfile 2 T ↔ k = i.val := by
        change ⟨k, hk⟩ ∈ S ↔ k = i.val
        rw [hS_iff, ← hspan_eq, sixDelQ_mem_span_singleton_iff, Fin.ext_iff]
      by_cases hki : k = i.val
      · have hi_mem : sixHypRows i ∈ zeroProfile 2 T := hi
        simp [hki, hi_mem]
      · have hkm : sixHypRows ⟨k, hk⟩ ∉ zeroProfile 2 T := fun h ↦ hki (hiff.mp h)
        simp [hki, hkm]
    rw [hmask, rank1Flats, List.mem_map]
    exact ⟨i, List.mem_finRange i, rfl⟩
  · have hne_bot : V ≠ ⊥ := fun hb ↦ by
      have := hdim_V.symm.trans (by rw [hb, finrank_bot]); omega
    have hSne : S.Nonempty := by
      by_contra hE; rw [Set.not_nonempty_iff_eq_empty] at hE
      apply hne_bot; rw [hV_eq, hE, Set.image_empty, Submodule.span_empty]
    obtain ⟨i, hi⟩ := hSne
    have hex_j : ∃ j ∈ S, sixDelQ j ∉ Submodule.span ℚ {sixDelQ i} := by
      by_contra hsub; push Not at hsub
      have hVle : V ≤ Submodule.span ℚ {sixDelQ i} := by
        rw [hV_eq, Submodule.span_le]
        rintro _ ⟨r, hr', rfl⟩; exact hsub r hr'
      have hle_rank := Submodule.finrank_mono hVle
      rw [finrank_span_singleton (sixDelQ_ne_zero i), hdim_V, h2] at hle_rank
      omega
    obtain ⟨j, hj, hj_notin⟩ := hex_j
    have hij_ne : i ≠ j := fun h ↦ hj_notin (h ▸ Submodule.mem_span_singleton_self _)
    have hpair_eq : ∀ a b : Fin 35, a ∈ S → b ∈ S → a < b →
        V = Submodule.span ℚ {sixDelQ a, sixDelQ b} := fun a b ha hb hab ↦ by
      have hle : Submodule.span ℚ {sixDelQ a, sixDelQ b} ≤ V := by
        rw [Submodule.span_le]
        intro x hx; rcases hx with rfl | rfl <;> exact (hS_iff _).mp ‹_›
      have hcard : Module.finrank ℚ (Submodule.span ℚ {sixDelQ a, sixDelQ b}) = 2 := by
        have hset : {sixDelQ a, sixDelQ b} = Set.range ![sixDelQ a, sixDelQ b] := by
          ext x; constructor
          · rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
          · rintro ⟨k, rfl⟩; fin_cases k <;> simp
        rw [hset, finrank_span_eq_card (sixDelQ_two_linearIndependent hab.ne), Fintype.card_fin]
      exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hcard, hdim_V, h2])).symm
    obtain ⟨a, b, hab, hspan_eq⟩ : ∃ a b : Fin 35, a < b ∧
        V = Submodule.span ℚ {sixDelQ a, sixDelQ b} := by
      rcases lt_or_gt_of_ne hij_ne with hlt | hgt
      · exact ⟨i, j, hlt, hpair_eq i j hi hj hlt⟩
      · exact ⟨j, i, hgt, hpair_eq j i hj hi hgt⟩
    have hmask : zeroMask2 T = flatMask2 a b := by
      rw [zeroMask2_def, flatMask2, maskFrom_eq_iff]
      intro k hk; simp only [hk, ↓reduceDIte]
      have hiff : sixHypRows ⟨k, hk⟩ ∈ zeroProfile 2 T ↔
          inSpan101With (cofactors2 a b) ⟨k, hk⟩ = true := by
        change ⟨k, hk⟩ ∈ S ↔ inSpan101Bool a b ⟨k, hk⟩ = true
        rw [hS_iff, hspan_eq, sixDelQ_mem_span_two_iff_minor3_zmod101 hab.ne,
          inSpan101Bool_eq_true_iff]
      by_cases hsp : inSpan101With (cofactors2 a b) ⟨k, hk⟩ = true
      · simp [hiff.mpr hsp, hsp]
      · simp [show ¬ sixHypRows ⟨k, hk⟩ ∈ zeroProfile 2 T from fun h ↦ hsp (hiff.mp h), hsp]
    rw [hmask]; exact flatMask2_mem_rank2Flats hab

/-- Every strictly increasing `6`-letter alphabet of rank `≤ 2` has `zeroMask2 T ∈ allFlats`
(and `zeroProfile 2 T = flatZeroProfile m` for some `m ∈ allFlats`). -/
theorem six_zeroProfile_mem_flats {T : Fin 6 → ℝ} (hT : StrictMono T)
    (hr : shortRelRank 2 T ≤ 2) :
    zeroMask2 T ∈ allFlats ∧ ∃ m ∈ allFlats, zeroProfile 2 T = flatZeroProfile m := by
  have hsplit := six_zeroMask2_mem_rank_split hT
  have hmem : zeroMask2 T ∈ allFlats := by
    rw [allFlats, List.mem_append, List.mem_cons]
    rcases (by omega : shortRelRank 2 T = 0 ∨ shortRelRank 2 T = 1 ∨ shortRelRank 2 T = 2) with
      h0 | h1 | h2
    · exact Or.inl (Or.inl (hsplit.1 h0))
    · exact Or.inl (Or.inr (hsplit.2.1 h1))
    · exact Or.inr (hsplit.2.2 h2)
  exact ⟨hmem, zeroMask2 T, hmem, zeroProfile_eq_flatZeroProfile hT⟩

end Flats487

end Papers.arxiv_2609_08915

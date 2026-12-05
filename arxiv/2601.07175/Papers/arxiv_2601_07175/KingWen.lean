module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Radisic, "Optimal Equivariant
   Matchings on the 6-Cube with an Application to the King Wen Sequence", arXiv:2601.07175 (v3),
   https://arxiv.org/abs/2601.07175. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2601_07175.Optimality

import Mathlib.Algebra.BigOperators.Fin

/-!
# The King Wen Sequence as an Optimal Equivariant Matching on the 6-Cube

This module formalizes (under standard Lean axioms) the 64-hexagram King Wen sequence of the
*I Ching*, its binary encoding on `Hexagram = CubeVertex 6`, its 32 consecutive pairs, the
structural partition into 4 palindromic, 4 anti-symmetric, and 24 generic pairs, and the graph
isomorphism identifying the King Wen matching with the unique cost-minimizing reverse-priority
matching `reversePriorityMatching 6 _` of total Hamming cost `120`.

## Main definitions

* `Papers.arxiv_2601_07175.kingWenBinary`: The 64-entry table mapping zero-based King Wen
  indices `i : Fin 64` to 6-bit integers in `{0, ..., 63}`.
* `Papers.arxiv_2601_07175.ofNatHex`, `Papers.arxiv_2601_07175.toNatHex`,
  `Papers.arxiv_2601_07175.hexagramEquivFin64`: Binary encoding and decoding between `Hexagram`
  and 6-bit natural numbers.
* `Papers.arxiv_2601_07175.kingWenHex`, `Papers.arxiv_2601_07175.kingWenEquiv`: The bijection
  `Fin 64 ≃ Hexagram` enumerating the King Wen sequence.
* `Papers.arxiv_2601_07175.kingWenPair`: The 32 consecutive King Wen pairs
  `(kingWenHex (2 * k), kingWenHex (2 * k + 1))` for `k : Fin 32`.
* `Papers.arxiv_2601_07175.kingWenIndexPartner`,
  `Papers.arxiv_2601_07175.kingWenIndexMatching`: The index-level involution `2k ↔ 2k + 1` and
  its perfect matching on the complete graph on `Fin 64`.
* `Papers.arxiv_2601_07175.kingWenMatching`: The King Wen perfect matching on the complete graph
  on `Hexagram`.
* `Papers.arxiv_2601_07175.kingWenMatchingIso`,
  `Papers.arxiv_2601_07175.kingWenIndexMatchingIso`,
  `Papers.arxiv_2601_07175.kingWenSpanningIso`: Explicit graph isomorphisms between the King Wen
  matchings and `reversePriorityMatching 6 _`.

## Main results

* `Papers.arxiv_2601_07175.kingWenHex_bijective`: The King Wen sequence enumerates all `64`
  hexagrams bijectively.
* `Papers.arxiv_2601_07175.kingWenPair_eq_priorityPartner`,
  `Papers.arxiv_2601_07175.kingWenPair_equivariant`,
  `Papers.arxiv_2601_07175.kingWenPair_mem_orbit`: Every King Wen pair follows the
  reverse-priority rule, uses `cubeComp` or `cubeRev`, and lies in a single Klein four-group orbit.
* `Papers.arxiv_2601_07175.kingWenPair_palindrome_count`,
  `Papers.arxiv_2601_07175.kingWenPair_antiSymmetric_count`,
  `Papers.arxiv_2601_07175.kingWenPair_generic_count`,
  `Papers.arxiv_2601_07175.kingWenPair_generic_distTwo_count`,
  `Papers.arxiv_2601_07175.kingWenPair_generic_distFour_count`,
  `Papers.arxiv_2601_07175.kingWenPair_palindrome_spec`,
  `Papers.arxiv_2601_07175.kingWenPair_antiSymmetric_spec`,
  `Papers.arxiv_2601_07175.kingWenPair_generic_spec`: Exact `4 / 4 / 24` (`12` at distance `2`,
  `12` at distance `4`) partition and Hamming distance specifications for the 32 King Wen pairs.
* `Papers.arxiv_2601_07175.kingWenMatching_eq_reversePriorityMatching`,
  `Papers.arxiv_2601_07175.kingWenMatching_cost`,
  `Papers.arxiv_2601_07175.kingWenMatching_isEquivariant`,
  `Papers.arxiv_2601_07175.kingWenMatching_usesCompOrRev`,
  `Papers.arxiv_2601_07175.kingWenMatching_is_unique_optimal`: Identification of
  `kingWenMatching` with `reversePriorityMatching 6 _`, its total Hamming cost `120`, Klein
  four-group equivariance, and unique optimality.

## Source correspondence

Formalizes Section 1, Section 3 (, Cor. 3.4),
Section 4.5 (Cor. 4.12), and Appendix A (64-entry King Wen table) of Radisic (`arXiv:2601.07175v3`)
under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2601_07175

open SimpleGraph

/-! ### King Wen Binary Table and Hexagram Encoding -/

/-- The 64-entry King Wen binary table, mapping zero-based sequence index `i : Fin 64`
(corresponding to traditional King Wen number `i + 1`) to its 6-bit integer representation in
`{0, ..., 63}`, with bit `0` representing the bottom line. -/
def kingWenBinary : Fin 64 → ℕ := ![
  63, 0, 17, 34, 23, 58, 2, 16, 55, 59, 7, 56, 61, 47, 4, 8,
  25, 38, 3, 48, 41, 37, 32, 1, 57, 39, 33, 30, 18, 45, 28, 14,
  60, 15, 40, 5, 53, 43, 20, 10, 35, 49, 31, 62, 24, 6, 26, 22,
  29, 46, 9, 36, 52, 11, 13, 44, 54, 27, 50, 19, 51, 12, 21, 42
]

/-- Definitional unfolding of `kingWenBinary`. -/
theorem kingWenBinary_def :
    kingWenBinary = ![
      63, 0, 17, 34, 23, 58, 2, 16, 55, 59, 7, 56, 61, 47, 4, 8,
      25, 38, 3, 48, 41, 37, 32, 1, 57, 39, 33, 30, 18, 45, 28, 14,
      60, 15, 40, 5, 53, 43, 20, 10, 35, 49, 31, 62, 24, 6, 26, 22,
      29, 46, 9, 36, 52, 11, 13, 44, 54, 27, 50, 19, 51, 12, 21, 42
    ] :=
  rfl

/-- Every entry of `kingWenBinary` is strictly less than `64`. -/
theorem kingWenBinary_lt_64 (i : Fin 64) : kingWenBinary i < 64 := by
  revert i
  decide

/-- Decode a natural number `n` into a `Hexagram` by reading its low `6` binary bits, with
coordinate `0` as the least significant bit. -/
def ofNatHex (n : ℕ) : Hexagram :=
  fun i ↦ ⟨(n / 2 ^ i.val) % 2, Nat.mod_lt _ (by positivity)⟩

/-- Definitional unfolding of `ofNatHex`. -/
theorem ofNatHex_def (n : ℕ) :
    ofNatHex n = fun i ↦ ⟨(n / 2 ^ i.val) % 2, Nat.mod_lt _ (by positivity)⟩ :=
  rfl

/-- Coordinatewise evaluation of `ofNatHex`. -/
@[simp]
theorem ofNatHex_apply (n : ℕ) (i : Fin 6) :
    ofNatHex n i = ⟨(n / 2 ^ i.val) % 2, Nat.mod_lt _ (by positivity)⟩ :=
  rfl

/-- Encode a `Hexagram` as a 6-bit natural number `∑ i : Fin 6, (h i).val * 2 ^ i.val`. -/
def toNatHex (h : Hexagram) : ℕ :=
  ∑ i : Fin 6, (h i).val * 2 ^ i.val

/-- Definitional unfolding of `toNatHex`. -/
theorem toNatHex_def (h : Hexagram) :
    toNatHex h = ∑ i : Fin 6, (h i).val * 2 ^ i.val :=
  rfl

/-- Every encoded hexagram `toNatHex h` is strictly less than `64`. -/
theorem toNatHex_lt_64 (h : Hexagram) : toNatHex h < 64 := by
  rw [toNatHex_def, Fin.sum_univ_six]
  have h0 : (h 0).val < 2 := (h 0).isLt
  have h1 : (h 1).val < 2 := (h 1).isLt
  have h2 : (h 2).val < 2 := (h 2).isLt
  have h3 : (h 3).val < 2 := (h 3).isLt
  have h4 : (h 4).val < 2 := (h 4).isLt
  have h5 : (h 5).val < 2 := (h 5).isLt
  norm_num
  omega

private lemma toNatHex_ofNatHex_aux :
    ∀ a b : Fin 8, toNatHex (ofNatHex (8 * a.val + b.val)) = 8 * a.val + b.val := by
  decide

/-- Encoding after decoding recovers any natural number `n < 64`. -/
theorem toNatHex_ofNatHex {n : ℕ} (hn : n < 64) : toNatHex (ofNatHex n) = n := by
  have hn8 : 8 * (n / 8) + n % 8 = n := by omega
  have h := toNatHex_ofNatHex_aux ⟨n / 8, by omega⟩ ⟨n % 8, by omega⟩
  dsimp only at h
  rwa [hn8] at h

/-- Decoding after encoding recovers every `Hexagram`. -/
theorem ofNatHex_toNatHex (h : Hexagram) : ofNatHex (toNatHex h) = h := by
  ext i
  rw [ofNatHex_apply, toNatHex_def, Fin.sum_univ_six]
  have h0 : (h 0).val < 2 := (h 0).isLt
  have h1 : (h 1).val < 2 := (h 1).isLt
  have h2 : (h 2).val < 2 := (h 2).isLt
  have h3 : (h 3).val < 2 := (h 3).isLt
  have h4 : (h 4).val < 2 := (h 4).isLt
  have h5 : (h 5).val < 2 := (h 5).isLt
  fin_cases i <;> simp <;> omega

/-- Explicit equivalence between `Hexagram` and `Fin 64` via binary encoding. -/
def hexagramEquivFin64 : Hexagram ≃ Fin 64 where
  toFun h := ⟨toNatHex h, toNatHex_lt_64 h⟩
  invFun i := ofNatHex i.val
  left_inv h := ofNatHex_toNatHex h
  right_inv i := Fin.ext (toNatHex_ofNatHex i.isLt)

/-! ### King Wen Hexagram Bijection and Consecutive Pairs -/

/-- The `i`-th hexagram in the King Wen sequence for `i : Fin 64`. -/
def kingWenHex (i : Fin 64) : Hexagram :=
  ofNatHex (kingWenBinary i)

/-- Definitional unfolding of `kingWenHex`. -/
theorem kingWenHex_def (i : Fin 64) : kingWenHex i = ofNatHex (kingWenBinary i) :=
  rfl

/-- Coordinatewise evaluation of `kingWenHex`. -/
@[simp]
theorem kingWenHex_apply (i : Fin 64) (j : Fin 6) :
    kingWenHex i j = ⟨(kingWenBinary i / 2 ^ j.val) % 2, Nat.mod_lt _ (by positivity)⟩ :=
  rfl

private lemma kingWenFold_left :
    ∀ a b : Fin 8,
      Fin.foldl 64
        (fun acc j ↦
          if kingWenBinary j = kingWenBinary ⟨8 * a.val + b.val, by omega⟩
          then j else acc) 0 =
        ⟨8 * a.val + b.val, by omega⟩ := by
  decide

private lemma kingWenFold_right :
    ∀ a b : Fin 8,
      kingWenBinary
        (Fin.foldl 64
          (fun acc j ↦ if kingWenBinary j = 8 * a.val + b.val then j else acc) 0) =
        8 * a.val + b.val := by
  decide

/-- Explicit equivalence `Fin 64 ≃ Hexagram` enumerating the King Wen sequence. -/
def kingWenEquiv : Fin 64 ≃ Hexagram where
  toFun := kingWenHex
  invFun h :=
    Fin.foldl 64 (fun acc i ↦ if kingWenBinary i = toNatHex h then i else acc) 0
  left_inv i := by
    dsimp only
    rw [kingWenHex_def, toNatHex_ofNatHex (kingWenBinary_lt_64 i)]
    have hi : i = ⟨8 * (i.val / 8) + i.val % 8, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hi]
    exact kingWenFold_left ⟨i.val / 8, by omega⟩ ⟨i.val % 8, by omega⟩
  right_inv h := by
    dsimp only
    rw [kingWenHex_def]
    have hx : toNatHex h = 8 * (toNatHex h / 8) + toNatHex h % 8 := by omega
    have hlt : toNatHex h < 64 := toNatHex_lt_64 h
    have hres := kingWenFold_right ⟨toNatHex h / 8, by omega⟩ ⟨toNatHex h % 8, by omega⟩
    dsimp only at hres
    rw [hx, hres, ← hx]
    exact ofNatHex_toNatHex h

/-- Evaluation of `kingWenEquiv` at `i : Fin 64`. -/
@[simp]
theorem kingWenEquiv_apply (i : Fin 64) : kingWenEquiv i = kingWenHex i :=
  rfl

/-- The King Wen map `kingWenHex : Fin 64 → Hexagram` is bijective. -/
theorem kingWenHex_bijective : Function.Bijective kingWenHex :=
  kingWenEquiv.bijective

/-- The `k`-th consecutive King Wen pair `(kingWenHex (2k), kingWenHex (2k + 1))` for
`k : Fin 32`. -/
def kingWenPair (k : Fin 32) : Hexagram × Hexagram :=
  (kingWenHex ⟨2 * k.val, by omega⟩, kingWenHex ⟨2 * k.val + 1, by omega⟩)

/-- Definitional unfolding of `kingWenPair`. -/
theorem kingWenPair_def (k : Fin 32) :
    kingWenPair k = (kingWenHex ⟨2 * k.val, by omega⟩, kingWenHex ⟨2 * k.val + 1, by omega⟩) :=
  rfl

/-- First component of `kingWenPair k`. -/
theorem kingWenPair_fst (k : Fin 32) :
    (kingWenPair k).1 = kingWenHex ⟨2 * k.val, by omega⟩ :=
  rfl

/-- Second component of `kingWenPair k`. -/
theorem kingWenPair_snd (k : Fin 32) :
    (kingWenPair k).2 = kingWenHex ⟨2 * k.val + 1, by omega⟩ :=
  rfl

/-! ### Fast 6-Bit Arithmetic Bridges and King Wen Pair Properties -/

private def natComp6 (x : ℕ) : ℕ := 63 - x

private def natRev6 (x : ℕ) : ℕ :=
  (x % 2) * 32 + ((x / 2) % 2) * 16 + ((x / 4) % 2) * 8 +
  ((x / 8) % 2) * 4 + ((x / 16) % 2) * 2 + ((x / 32) % 2)

private def natPriorityPartner6 (x : ℕ) : ℕ :=
  if natRev6 x = x then natComp6 x else natRev6 x

private def natBitDiff (a b : ℕ) : ℕ :=
  if a % 2 = b % 2 then 0 else 1

private def natHammingDist6 (x y : ℕ) : ℕ :=
  natBitDiff x y + natBitDiff (x / 2) (y / 2) + natBitDiff (x / 4) (y / 4) +
  natBitDiff (x / 8) (y / 8) + natBitDiff (x / 16) (y / 16) + natBitDiff (x / 32) (y / 32)

private lemma natRev6_lt_64 (x : ℕ) : natRev6 x < 64 := by
  rw [natRev6]
  omega

private lemma ofNatHex_natComp6_aux :
    ∀ a b : Fin 8,
      ofNatHex (natComp6 (8 * a.val + b.val)) = cubeComp (ofNatHex (8 * a.val + b.val)) := by
  decide

private lemma ofNatHex_natComp6 {x : ℕ} (hx : x < 64) :
    ofNatHex (natComp6 x) = cubeComp (ofNatHex x) := by
  have hx8 : 8 * (x / 8) + x % 8 = x := by omega
  have h := ofNatHex_natComp6_aux ⟨x / 8, by omega⟩ ⟨x % 8, by omega⟩
  dsimp only at h
  rwa [hx8] at h

private lemma ofNatHex_natRev6_aux :
    ∀ a b : Fin 8,
      ofNatHex (natRev6 (8 * a.val + b.val)) = cubeRev (ofNatHex (8 * a.val + b.val)) := by
  decide

private lemma ofNatHex_natRev6 {x : ℕ} (hx : x < 64) :
    ofNatHex (natRev6 x) = cubeRev (ofNatHex x) := by
  have hx8 : 8 * (x / 8) + x % 8 = x := by omega
  have h := ofNatHex_natRev6_aux ⟨x / 8, by omega⟩ ⟨x % 8, by omega⟩
  dsimp only at h
  rwa [hx8] at h

private lemma ofNatHex_eq_iff {x y : ℕ} (hx : x < 64) (hy : y < 64) :
    ofNatHex x = ofNatHex y ↔ x = y := by
  constructor
  · intro h
    have h' := congrArg toNatHex h
    rwa [toNatHex_ofNatHex hx, toNatHex_ofNatHex hy] at h'
  · rintro rfl
    rfl

private lemma isPalindrome_ofNatHex_iff {x : ℕ} (hx : x < 64) :
    IsPalindrome (ofNatHex x) ↔ natRev6 x = x := by
  rw [isPalindrome_def, ← ofNatHex_natRev6 hx, ofNatHex_eq_iff (natRev6_lt_64 x) hx]

private lemma isAntiSymmetric_ofNatHex_iff {x : ℕ} (hx : x < 64) :
    IsAntiSymmetric (ofNatHex x) ↔ natRev6 x = natComp6 x := by
  rw [isAntiSymmetric_iff_cubeRev_eq_cubeComp, ← ofNatHex_natRev6 hx, ← ofNatHex_natComp6 hx,
    ofNatHex_eq_iff (natRev6_lt_64 x) (by rw [natComp6]; omega)]

private lemma ofNatHex_natPriorityPartner6 {x : ℕ} (hx : x < 64) :
    ofNatHex (natPriorityPartner6 x) = priorityPartner (ofNatHex x) := by
  rw [priorityPartner_def, natPriorityPartner6]
  by_cases hp : IsPalindrome (ofNatHex x)
  · have hnat : natRev6 x = x := (isPalindrome_ofNatHex_iff hx).mp hp
    simp only [hp, hnat, ↓reduceIte]
    exact ofNatHex_natComp6 hx
  · have hnat : natRev6 x ≠ x := (isPalindrome_ofNatHex_iff hx).not.mp hp
    simp only [hp, hnat, ↓reduceIte]
    exact ofNatHex_natRev6 hx

private lemma ite_ne_eq_natBitDiff (a b : ℕ) :
    (if ¬(a % 2 = b % 2) then 1 else 0) = natBitDiff a b := by
  rw [natBitDiff]
  split_ifs <;> rfl

private lemma hammingDist_ofNatHex (x y : ℕ) :
    hammingDist (ofNatHex x) (ofNatHex y) = natHammingDist6 x y := by
  rw [hammingDist, Finset.card_filter, Fin.sum_univ_six]
  simp only [ofNatHex_apply, ne_eq, Fin.ext_iff, natHammingDist6, ite_ne_eq_natBitDiff]
  norm_num

/-- Every King Wen pair `(h₁, h₂)` satisfies `h₂ = priorityPartner h₁`. -/
theorem kingWenPair_eq_priorityPartner (k : Fin 32) :
    (kingWenPair k).2 = priorityPartner (kingWenPair k).1 := by
  rw [kingWenPair_fst, kingWenPair_snd, kingWenHex_def, kingWenHex_def,
    ← ofNatHex_natPriorityPartner6 (kingWenBinary_lt_64 ⟨2 * k.val, by omega⟩)]
  have hcheck : ∀ j : Fin 32,
      kingWenBinary ⟨2 * j.val + 1, by omega⟩ =
        natPriorityPartner6 (kingWenBinary ⟨2 * j.val, by omega⟩) := by
    decide
  exact congrArg ofNatHex (hcheck k)

/-- Every King Wen pair `(h₁, h₂)` satisfies `h₂ = cubeComp h₁` or `h₂ = cubeRev h₁`. -/
theorem kingWenPair_equivariant (k : Fin 32) :
    (kingWenPair k).2 = cubeComp (kingWenPair k).1 ∨
      (kingWenPair k).2 = cubeRev (kingWenPair k).1 := by
  rw [kingWenPair_eq_priorityPartner k]
  by_cases hp : IsPalindrome (kingWenPair k).1
  · exact Or.inl (priorityPartner_of_isPalindrome hp)
  · exact Or.inr (priorityPartner_of_not_isPalindrome hp)

/-- Exactly `4` of the `32` King Wen pairs have palindromic first hexagram. -/
theorem kingWenPair_palindrome_count :
    (Finset.univ.filter fun k : Fin 32 ↦ IsPalindrome (kingWenPair k).1).card = 4 := by
  have hfilt : (Finset.univ.filter fun k : Fin 32 ↦ IsPalindrome (kingWenPair k).1) =
      Finset.univ.filter fun k : Fin 32 ↦
        natRev6 (kingWenBinary ⟨2 * k.val, by omega⟩) =
          kingWenBinary ⟨2 * k.val, by omega⟩ := by
    refine Finset.filter_congr fun k _ ↦ ?_
    rw [kingWenPair_fst, kingWenHex_def]
    exact isPalindrome_ofNatHex_iff (kingWenBinary_lt_64 ⟨2 * k.val, by omega⟩)
  rw [hfilt]
  decide

/-- Exactly `4` of the `32` King Wen pairs have anti-symmetric first hexagram. -/
theorem kingWenPair_antiSymmetric_count :
    (Finset.univ.filter fun k : Fin 32 ↦ IsAntiSymmetric (kingWenPair k).1).card = 4 := by
  have hfilt : (Finset.univ.filter fun k : Fin 32 ↦ IsAntiSymmetric (kingWenPair k).1) =
      Finset.univ.filter fun k : Fin 32 ↦
        natRev6 (kingWenBinary ⟨2 * k.val, by omega⟩) =
          natComp6 (kingWenBinary ⟨2 * k.val, by omega⟩) := by
    refine Finset.filter_congr fun k _ ↦ ?_
    rw [kingWenPair_fst, kingWenHex_def]
    exact isAntiSymmetric_ofNatHex_iff (kingWenBinary_lt_64 ⟨2 * k.val, by omega⟩)
  rw [hfilt]
  decide

/-- Exactly `24` of the `32` King Wen pairs are generic (neither palindromic nor
anti-symmetric). -/
theorem kingWenPair_generic_count :
    (Finset.univ.filter fun k : Fin 32 ↦
      ¬IsPalindrome (kingWenPair k).1 ∧ ¬IsAntiSymmetric (kingWenPair k).1).card = 24 := by
  have hfilt : (Finset.univ.filter fun k : Fin 32 ↦
        ¬IsPalindrome (kingWenPair k).1 ∧ ¬IsAntiSymmetric (kingWenPair k).1) =
      Finset.univ.filter fun k : Fin 32 ↦
        ¬(natRev6 (kingWenBinary ⟨2 * k.val, by omega⟩) =
            kingWenBinary ⟨2 * k.val, by omega⟩) ∧
        ¬(natRev6 (kingWenBinary ⟨2 * k.val, by omega⟩) =
            natComp6 (kingWenBinary ⟨2 * k.val, by omega⟩)) := by
    refine Finset.filter_congr fun k _ ↦ ?_
    rw [kingWenPair_fst, kingWenHex_def,
      isPalindrome_ofNatHex_iff (kingWenBinary_lt_64 ⟨2 * k.val, by omega⟩),
      isAntiSymmetric_ofNatHex_iff (kingWenBinary_lt_64 ⟨2 * k.val, by omega⟩)]
  rw [hfilt]
  decide

/-- Exactly `12` of the `32` King Wen pairs are generic with Hamming distance `2`. -/
theorem kingWenPair_generic_distTwo_count :
    (Finset.univ.filter fun k : Fin 32 ↦
      ¬IsPalindrome (kingWenPair k).1 ∧ ¬IsAntiSymmetric (kingWenPair k).1 ∧
        hammingDist (kingWenPair k).1 (kingWenPair k).2 = 2).card = 12 := by
  have hfilt : (Finset.univ.filter fun k : Fin 32 ↦
        ¬IsPalindrome (kingWenPair k).1 ∧ ¬IsAntiSymmetric (kingWenPair k).1 ∧
          hammingDist (kingWenPair k).1 (kingWenPair k).2 = 2) =
      Finset.univ.filter fun k : Fin 32 ↦
        ¬(natRev6 (kingWenBinary ⟨2 * k.val, by omega⟩) =
            kingWenBinary ⟨2 * k.val, by omega⟩) ∧
        ¬(natRev6 (kingWenBinary ⟨2 * k.val, by omega⟩) =
            natComp6 (kingWenBinary ⟨2 * k.val, by omega⟩)) ∧
        natHammingDist6 (kingWenBinary ⟨2 * k.val, by omega⟩)
          (kingWenBinary ⟨2 * k.val + 1, by omega⟩) = 2 := by
    refine Finset.filter_congr fun k _ ↦ ?_
    rw [kingWenPair_fst, kingWenPair_snd, kingWenHex_def, kingWenHex_def,
      isPalindrome_ofNatHex_iff (kingWenBinary_lt_64 ⟨2 * k.val, by omega⟩),
      isAntiSymmetric_ofNatHex_iff (kingWenBinary_lt_64 ⟨2 * k.val, by omega⟩),
      hammingDist_ofNatHex]
  rw [hfilt]
  decide

/-- Exactly `12` of the `32` King Wen pairs are generic with Hamming distance `4`. -/
theorem kingWenPair_generic_distFour_count :
    (Finset.univ.filter fun k : Fin 32 ↦
      ¬IsPalindrome (kingWenPair k).1 ∧ ¬IsAntiSymmetric (kingWenPair k).1 ∧
        hammingDist (kingWenPair k).1 (kingWenPair k).2 = 4).card = 12 := by
  have hfilt : (Finset.univ.filter fun k : Fin 32 ↦
        ¬IsPalindrome (kingWenPair k).1 ∧ ¬IsAntiSymmetric (kingWenPair k).1 ∧
          hammingDist (kingWenPair k).1 (kingWenPair k).2 = 4) =
      Finset.univ.filter fun k : Fin 32 ↦
        ¬(natRev6 (kingWenBinary ⟨2 * k.val, by omega⟩) =
            kingWenBinary ⟨2 * k.val, by omega⟩) ∧
        ¬(natRev6 (kingWenBinary ⟨2 * k.val, by omega⟩) =
            natComp6 (kingWenBinary ⟨2 * k.val, by omega⟩)) ∧
        natHammingDist6 (kingWenBinary ⟨2 * k.val, by omega⟩)
          (kingWenBinary ⟨2 * k.val + 1, by omega⟩) = 4 := by
    refine Finset.filter_congr fun k _ ↦ ?_
    rw [kingWenPair_fst, kingWenPair_snd, kingWenHex_def, kingWenHex_def,
      isPalindrome_ofNatHex_iff (kingWenBinary_lt_64 ⟨2 * k.val, by omega⟩),
      isAntiSymmetric_ofNatHex_iff (kingWenBinary_lt_64 ⟨2 * k.val, by omega⟩),
      hammingDist_ofNatHex]
  rw [hfilt]
  decide

/-- Every palindromic King Wen pair is matched by bitwise complement `cubeComp` and has Hamming
distance `6`. -/
theorem kingWenPair_palindrome_spec (k : Fin 32) (hp : IsPalindrome (kingWenPair k).1) :
    (kingWenPair k).2 = cubeComp (kingWenPair k).1 ∧
      hammingDist (kingWenPair k).1 (kingWenPair k).2 = 6 := by
  have h2 : (kingWenPair k).2 = cubeComp (kingWenPair k).1 := by
    rw [kingWenPair_eq_priorityPartner k, priorityPartner_of_isPalindrome hp]
  refine ⟨h2, ?_⟩
  rw [h2, hammingDist_cubeComp]

/-- Every anti-symmetric King Wen pair is matched by `cubeRev = cubeComp` and has Hamming
distance `6`. -/
theorem kingWenPair_antiSymmetric_spec (k : Fin 32) (ha : IsAntiSymmetric (kingWenPair k).1) :
    (kingWenPair k).2 = cubeRev (kingWenPair k).1 ∧
      cubeRev (kingWenPair k).1 = cubeComp (kingWenPair k).1 ∧
      hammingDist (kingWenPair k).1 (kingWenPair k).2 = 6 := by
  have hnp : ¬IsPalindrome (kingWenPair k).1 :=
    not_isPalindrome_of_isAntiSymmetric (by omega : 1 ≤ 6) ha
  have h2 : (kingWenPair k).2 = cubeRev (kingWenPair k).1 := by
    rw [kingWenPair_eq_priorityPartner k, priorityPartner_of_not_isPalindrome hnp]
  have hrc : cubeRev (kingWenPair k).1 = cubeComp (kingWenPair k).1 :=
    (isAntiSymmetric_iff_cubeRev_eq_cubeComp (kingWenPair k).1).mp ha
  refine ⟨h2, hrc, ?_⟩
  rw [h2, hrc, hammingDist_cubeComp]

/-- Every generic King Wen pair is matched by bit reversal `cubeRev` and has Hamming distance
`2` or `4`. -/
theorem kingWenPair_generic_spec (k : Fin 32)
    (hp : ¬IsPalindrome (kingWenPair k).1) (ha : ¬IsAntiSymmetric (kingWenPair k).1) :
    (kingWenPair k).2 = cubeRev (kingWenPair k).1 ∧
      (hammingDist (kingWenPair k).1 (kingWenPair k).2 = 2 ∨
        hammingDist (kingWenPair k).1 (kingWenPair k).2 = 4) := by
  have h2 : (kingWenPair k).2 = cubeRev (kingWenPair k).1 := by
    rw [kingWenPair_eq_priorityPartner k, priorityPartner_of_not_isPalindrome hp]
  refine ⟨h2, ?_⟩
  rw [kingWenPair_fst, kingWenPair_snd, kingWenHex_def, kingWenHex_def, hammingDist_ofNatHex]
  have hdist : ∀ j : Fin 32,
      natHammingDist6 (kingWenBinary ⟨2 * j.val, by omega⟩)
        (kingWenBinary ⟨2 * j.val + 1, by omega⟩) = 2 ∨
      natHammingDist6 (kingWenBinary ⟨2 * j.val, by omega⟩)
        (kingWenBinary ⟨2 * j.val + 1, by omega⟩) = 4 ∨
      natHammingDist6 (kingWenBinary ⟨2 * j.val, by omega⟩)
        (kingWenBinary ⟨2 * j.val + 1, by omega⟩) = 6 := by
    decide
  have hne6 : natHammingDist6 (kingWenBinary ⟨2 * k.val, by omega⟩)
      (kingWenBinary ⟨2 * k.val + 1, by omega⟩) ≠ 6 := by
    rw [← hammingDist_ofNatHex, ← kingWenHex_def, ← kingWenHex_def, ← kingWenPair_fst,
      ← kingWenPair_snd, h2, ne_eq, hammingDist_cubeRev_eq_iff]
    exact ha
  rcases hdist k with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd h hne6

/-- Both elements of every King Wen pair lie in the same Klein four-group orbit. -/
theorem kingWenPair_mem_orbit (k : Fin 32) :
    (kingWenPair k).2 ∈ kleinOrbit (kingWenPair k).1 := by
  rw [kleinOrbit_eq_insert]
  rcases kingWenPair_equivariant k with h | h <;> simp [h]

/-! ### King Wen Matchings, Graph Isomorphisms, and Optimality -/

/-- The index-level involution on `Fin 64` pairing `2k` with `2k + 1`. -/
def kingWenIndexPartner (i : Fin 64) : Fin 64 :=
  if h : i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩

/-- Definitional unfolding of `kingWenIndexPartner`. -/
theorem kingWenIndexPartner_def (i : Fin 64) :
    kingWenIndexPartner i =
      if h : i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩ :=
  rfl

private lemma kingWenIndexPartner_even {i : Fin 64} (heven : i.val % 2 = 0) :
    kingWenIndexPartner i = ⟨i.val + 1, by omega⟩ := by
  rw [kingWenIndexPartner_def]
  split_ifs
  rfl

private lemma kingWenIndexPartner_odd {i : Fin 64} (hodd : ¬(i.val % 2 = 0)) :
    kingWenIndexPartner i = ⟨i.val - 1, by omega⟩ := by
  rw [kingWenIndexPartner_def]
  split_ifs
  rfl

/-- `kingWenIndexPartner` is an involution on `Fin 64`. -/
theorem kingWenIndexPartner_involutive : Function.Involutive kingWenIndexPartner := by
  intro i
  by_cases heven : i.val % 2 = 0
  · rw [kingWenIndexPartner_even heven,
      kingWenIndexPartner_odd (by dsimp only; omega)]
    ext
    dsimp only
    omega
  · rw [kingWenIndexPartner_odd heven,
      kingWenIndexPartner_even (by dsimp only; omega)]
    ext
    dsimp only
    omega

/-- `kingWenIndexPartner` has no fixed points on `Fin 64`. -/
theorem kingWenIndexPartner_ne_self (i : Fin 64) : kingWenIndexPartner i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [kingWenIndexPartner_def] at hv
  split_ifs at hv <;> simp only at hv <;> omega

private lemma fin64_even_or_odd (i : Fin 64) :
    (∃ k : Fin 32, i = ⟨2 * k.val, by omega⟩ ∧
      kingWenIndexPartner i = ⟨2 * k.val + 1, by omega⟩) ∨
    (∃ k : Fin 32, i = ⟨2 * k.val + 1, by omega⟩ ∧
      kingWenIndexPartner i = ⟨2 * k.val, by omega⟩) := by
  by_cases heven : i.val % 2 = 0
  · refine Or.inl ⟨⟨i.val / 2, by omega⟩, Fin.ext (by simp only; omega), ?_⟩
    rw [kingWenIndexPartner_even heven]
    exact Fin.ext (by simp only; omega)
  · refine Or.inr ⟨⟨i.val / 2, by omega⟩, Fin.ext (by simp only; omega), ?_⟩
    rw [kingWenIndexPartner_odd heven]
    exact Fin.ext (by simp only; omega)

private lemma kingWenHex_kingWenIndexPartner (i : Fin 64) :
    kingWenHex (kingWenIndexPartner i) = priorityPartner (kingWenHex i) := by
  rcases fin64_even_or_odd i with ⟨k, rfl, hip⟩ | ⟨k, rfl, hip⟩
  · rw [hip, ← kingWenPair_fst, ← kingWenPair_snd]
    exact kingWenPair_eq_priorityPartner k
  · rw [hip, ← kingWenPair_fst, ← kingWenPair_snd]
    rw [kingWenPair_eq_priorityPartner k, priorityPartner_involutive 6]

/-- The King Wen index matching on the complete graph on `Fin 64`, pairing `2k` and `2k + 1`. -/
def kingWenIndexMatching : Subgraph (⊤ : SimpleGraph (Fin 64)) :=
  matchingOfInvol ⊤ kingWenIndexPartner kingWenIndexPartner_involutive
    fun i ↦ (top_adj i (kingWenIndexPartner i)).mpr (kingWenIndexPartner_ne_self i).symm

/-- Two indices `i, j : Fin 64` are adjacent in `kingWenIndexMatching` if and only if
`j = kingWenIndexPartner i`. -/
@[simp]
theorem kingWenIndexMatching_adj (i j : Fin 64) :
    kingWenIndexMatching.Adj i j ↔ j = kingWenIndexPartner i :=
  matchingOfInvol_adj ⊤ kingWenIndexPartner kingWenIndexPartner_involutive
    (fun w ↦ (top_adj w (kingWenIndexPartner w)).mpr (kingWenIndexPartner_ne_self w).symm) i j

/-- `kingWenIndexMatching` is a perfect matching on `Fin 64`. -/
theorem kingWenIndexMatching_isPerfectMatching : kingWenIndexMatching.IsPerfectMatching :=
  matchingOfInvol_isPerfectMatching ⊤ kingWenIndexPartner kingWenIndexPartner_involutive
    fun i ↦ (top_adj i (kingWenIndexPartner i)).mpr (kingWenIndexPartner_ne_self i).symm

/-- The King Wen matching on the complete graph on `Hexagram`, obtained by transporting
`kingWenIndexMatching` along the bijection `kingWenEquiv`. -/
def kingWenMatching : Subgraph (⊤ : SimpleGraph Hexagram) :=
  kingWenIndexMatching.map (SimpleGraph.Iso.completeGraph kingWenEquiv).toHom

/-- Definitional unfolding of `kingWenMatching` as the pushforward of `kingWenIndexMatching`. -/
theorem kingWenMatching_def :
    kingWenMatching =
      kingWenIndexMatching.map (SimpleGraph.Iso.completeGraph kingWenEquiv).toHom :=
  rfl

private lemma completeGraph_kingWenEquiv_apply (i : Fin 64) :
    (SimpleGraph.Iso.completeGraph kingWenEquiv).toHom i = kingWenHex i :=
  rfl

/-- Two hexagrams `u` and `v` are adjacent in `kingWenMatching` if and only if `{u, v}` is one
of the `32` consecutive King Wen pairs. -/
@[simp]
theorem kingWenMatching_adj (u v : Hexagram) :
    kingWenMatching.Adj u v ↔
      ∃ k : Fin 32,
        (u = (kingWenPair k).1 ∧ v = (kingWenPair k).2) ∨
        (u = (kingWenPair k).2 ∧ v = (kingWenPair k).1) := by
  rw [kingWenMatching_def, Subgraph.map_adj]
  simp only [Relation.Map, completeGraph_kingWenEquiv_apply, kingWenIndexMatching_adj]
  constructor
  · rintro ⟨i, j, rfl, rfl, rfl⟩
    rcases fin64_even_or_odd i with ⟨k, rfl, hip⟩ | ⟨k, rfl, hip⟩
    · refine ⟨k, Or.inl ⟨?_, ?_⟩⟩
      · rw [kingWenPair_fst]
      · rw [hip, kingWenPair_snd]
    · refine ⟨k, Or.inr ⟨?_, ?_⟩⟩
      · rw [kingWenPair_snd]
      · rw [hip, kingWenPair_fst]
  · rintro ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · refine ⟨⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩, ?_, rfl, rfl⟩
      rw [kingWenIndexPartner_even (by dsimp only; omega)]
    · refine ⟨⟨2 * k.val + 1, by omega⟩, ⟨2 * k.val, by omega⟩, ?_, rfl, rfl⟩
      rw [kingWenIndexPartner_odd (by dsimp only; omega)]
      exact Fin.ext (by dsimp only; omega)

/-- The King Wen matching on `Hexagram` is equal to `reversePriorityMatching 6 _`. -/
theorem kingWenMatching_eq_reversePriorityMatching :
    kingWenMatching = reversePriorityMatching 6 (by omega) := by
  refine Subgraph.ext (Set.ext fun u ↦ ?_) (funext₂ fun u v ↦ propext ?_)
  · rw [kingWenMatching_def, Subgraph.map_verts]
    have himg : (SimpleGraph.Iso.completeGraph kingWenEquiv).toHom ''
        kingWenIndexMatching.verts = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro x
      exact ⟨kingWenEquiv.symm x, kingWenIndexMatching_isPerfectMatching.2 _,
        kingWenEquiv.apply_symm_apply x⟩
    rw [himg]
    simp only [Set.mem_univ, true_iff]
    exact (reversePriorityMatching_isPerfectMatching 6 (by omega)).2 u
  · rw [reversePriorityMatching_adj, kingWenMatching_adj]
    constructor
    · rintro ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact kingWenPair_eq_priorityPartner k
      · rw [kingWenPair_eq_priorityPartner k, priorityPartner_involutive 6]
    · rintro rfl
      obtain ⟨i, hi⟩ : ∃ i : Fin 64, kingWenHex i = u :=
        ⟨kingWenEquiv.symm u, kingWenEquiv.apply_symm_apply u⟩
      rcases fin64_even_or_odd i with ⟨k, rfl, hip⟩ | ⟨k, rfl, hip⟩
      · refine ⟨k, Or.inl ⟨?_, ?_⟩⟩
        · rw [kingWenPair_fst, hi]
        · rw [kingWenPair_snd, ← hip, kingWenHex_kingWenIndexPartner, hi]
      · refine ⟨k, Or.inr ⟨?_, ?_⟩⟩
        · rw [kingWenPair_snd, hi]
        · rw [kingWenPair_fst, ← hip, kingWenHex_kingWenIndexPartner, hi]

/-- The King Wen matching `kingWenMatching` equals the involution-induced matching for
`priorityPartner` on `Hexagram`. -/
theorem kingWenMatching_eq_matchingOfInvol :
    kingWenMatching =
      matchingOfInvol ⊤ priorityPartner (priorityPartner_involutive 6)
        (fun v ↦ (top_adj v (priorityPartner v)).mpr
          (priorityPartner_ne_self (by omega : 1 ≤ 6) v).symm) :=
  kingWenMatching_eq_reversePriorityMatching

/-- `kingWenMatching` is a perfect matching on `Hexagram`. -/
theorem kingWenMatching_isPerfectMatching : kingWenMatching.IsPerfectMatching := by
  rw [kingWenMatching_eq_reversePriorityMatching]
  exact reversePriorityMatching_isPerfectMatching 6 (by omega)

/-- Explicit graph isomorphism from `kingWenMatching.coe` to
`(reversePriorityMatching 6 _).coe`. -/
def kingWenMatchingIso :
    kingWenMatching.coe ≃g (reversePriorityMatching 6 (by omega)).coe where
  toFun v := ⟨v.1, kingWenMatching_eq_reversePriorityMatching ▸ v.2⟩
  invFun v := ⟨v.1, kingWenMatching_eq_reversePriorityMatching.symm ▸ v.2⟩
  left_inv v := by
    ext
    rfl
  right_inv v := by
    ext
    rfl
  map_rel_iff' := by
    intro u v
    exact iff_of_eq
      (congrFun (congrFun (congrArg Subgraph.Adj kingWenMatching_eq_reversePriorityMatching)
        u.1) v.1).symm

/-- Explicit graph isomorphism from `kingWenIndexMatching.coe` to
`(reversePriorityMatching 6 _).coe`. -/
def kingWenIndexMatchingIso :
    kingWenIndexMatching.coe ≃g (reversePriorityMatching 6 (by omega)).coe where
  toFun i := ⟨kingWenHex i.1,
    (reversePriorityMatching_isPerfectMatching 6 (by omega)).2 (kingWenHex i.1)⟩
  invFun h := ⟨kingWenEquiv.symm h.1,
    kingWenIndexMatching_isPerfectMatching.2 (kingWenEquiv.symm h.1)⟩
  left_inv i := Subtype.ext (kingWenEquiv.left_inv i.1)
  right_inv h := Subtype.ext (kingWenEquiv.right_inv h.1)
  map_rel_iff' := by
    intro i j
    change (reversePriorityMatching 6 (by omega)).Adj (kingWenHex i.1) (kingWenHex j.1) ↔
      kingWenIndexMatching.Adj i.1 j.1
    rw [reversePriorityMatching_adj, kingWenIndexMatching_adj,
      ← kingWenHex_kingWenIndexPartner i.1, kingWenHex_bijective.injective.eq_iff]

/-- Explicit graph isomorphism from the spanning graph `kingWenIndexMatching.spanningCoe` on
`Fin 64` to `(reversePriorityMatching 6 _).spanningCoe` on `Hexagram`. -/
def kingWenSpanningIso :
    kingWenIndexMatching.spanningCoe ≃g (reversePriorityMatching 6 (by omega)).spanningCoe where
  toEquiv := kingWenEquiv
  map_rel_iff' := by
    intro i j
    simp only [Subgraph.spanningCoe_adj, kingWenEquiv_apply, reversePriorityMatching_adj,
      kingWenIndexMatching_adj]
    rw [← kingWenHex_kingWenIndexPartner i, kingWenHex_bijective.injective.eq_iff]

/-- The total Hamming cost of `kingWenMatching` is `120`. -/
theorem kingWenMatching_cost :
    matchingCost hammingDist hammingDist_comm kingWenMatching = 120 := by
  rw [kingWenMatching_eq_reversePriorityMatching]
  exact matchingCost_reversePriorityMatching_six

/-- `kingWenMatching` is equivariant under the Klein four-group `kleinPermSubgroup 6`. -/
theorem kingWenMatching_isEquivariant :
    IsEquivariantMatching (kleinPermSubgroup 6) kingWenMatching := by
  rw [kingWenMatching_eq_reversePriorityMatching]
  exact isEquivariantMatching_reversePriorityMatching 6 (by omega)

/-- Every edge of `kingWenMatching` pairs a hexagram with its complement `cubeComp` or its
reversal `cubeRev`. -/
theorem kingWenMatching_usesCompOrRev : UsesCompOrRev kingWenMatching := by
  rw [kingWenMatching_eq_reversePriorityMatching]
  exact usesCompOrRev_reversePriorityMatching 6 (by omega)

/-- `kingWenMatching` is the unique cost-minimizing perfect matching on `Hexagram` among all
perfect matchings satisfying `UsesCompOrRev` (and hence in particular among all
`kleinPermSubgroup 6`-equivariant perfect matchings satisfying `UsesCompOrRev`). -/
theorem kingWenMatching_is_unique_optimal
    {M : Subgraph (⊤ : SimpleGraph Hexagram)}
    (hM : M.IsPerfectMatching) (hCompRev : UsesCompOrRev M)
    (hCost : matchingCost hammingDist hammingDist_comm M ≤
      matchingCost hammingDist hammingDist_comm kingWenMatching) :
    M = kingWenMatching := by
  rw [kingWenMatching_eq_reversePriorityMatching] at hCost ⊢
  exact reversePriorityMatching_unique_optimal (by omega) hM hCompRev hCost

end Papers.arxiv_2601_07175

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Sóstai, "A Linear-Size
   Block-Partition Fibonacci Encoding for Gödel Numbering", arXiv:2603.25307 (v1),
   https://arxiv.org/abs/2603.25307v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25307.Defs
import PaperLib.Data.Nat.Zeckendorf
import Mathlib.Tactic.NormNum

/-!
# Block-Partition Fibonacci Encoding: Correctness and Worked Examples

Correctness theorems for the block-partition Fibonacci encoding (non-adjacency, injectivity,
valid codes, length recovery, and computable decoding) together with the 10-symbol Peano
arithmetic alphabet, gap values, and worked examples from `arXiv:2603.25307v1`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_25307.encodedIndices_isZeckendorfSupport`,
  `Papers.arxiv_2603_25307.zeckendorfSupport_encode`,
  `Papers.arxiv_2603_25307.zeckendorf_encode`: non-adjacency of selected Fibonacci indices
  and exact recovery of the Zeckendorf support and canonical Zeckendorf list of `encode s`.
- `Papers.arxiv_2603_25307.encode_injective`: injectivity of `encode` on finite strings.
- `Papers.arxiv_2603_25307.IsValidCode`,
  `Papers.arxiv_2603_25307.isValidCode_iff_mem_range`,
  `Papers.arxiv_2603_25307.isValidCode_iff_blocks`: characterization of valid codes as the
  exact image of `encode`.
- `Papers.arxiv_2603_25307.recoverLength`, `Papers.arxiv_2603_25307.length_recovery`,
  `Papers.arxiv_2603_25307.length_recovery_max'`: string length recovery from `Z(n)` and from
  its maximum index.
- `Papers.arxiv_2603_25307.decode`, `Papers.arxiv_2603_25307.decode_encode`,
  `Papers.arxiv_2603_25307.decode_unique`, `Papers.arxiv_2603_25307.encodeEquiv`:
  computable decoder and bijection between finite strings and valid codes.
- `Papers.arxiv_2603_25307.PeanoSymbol`, `Papers.arxiv_2603_25307.peanoCode`,
  `Papers.arxiv_2603_25307.encodePeano`, `Papers.arxiv_2603_25307.table1_gaps`,
  `Papers.arxiv_2603_25307.example_0eq0`, `Papers.arxiv_2603_25307.example_s0eqs0`:
  concrete 10-symbol Peano alphabet and verified worked examples.

## Source correspondence

- `main.tex` (`arXiv:2603.25307v1`):
  - Section 3.1, alphabet table (`PeanoSymbol`, `peanoCode`, `encodePeano`)
  - Section 3.2, Table 1 (`table1_gaps`)
  - Section 3.3, Example 3.3 / `ex:0eq0` (`example_0eq0_terms`, `example_0eq0`,
    `example_0eq0_decode`) and Example 3.4 / `ex:s0eqs0` (`example_s0eqs0`,
    `example_s0eqs0_digits`)
  - Section 4.1, Lemma 4.1 / `lem:nonadj` (`encodedIndices_isZeckendorfSupport`,
    `zeckendorfSupport_encode`, `zeckendorf_encode`)
  - Section 4.2, Theorem 4.2 / `thm:inj` (`encode_injective`)
  - Section 4.3, Definition 4.3 / `def:valid` (`IsValidCode`, `isValidCode_iff_mem_range`,
    `isValidCode_iff_blocks`, `gapIndex_not_mem_zeckendorfSupport_of_isValidCode`)
  - Section 4.3, Lemma 4.4 / `lem:length` (`recoverLength`, `length_recovery`,
    `length_recovery_max'`)
  - Section 4.4, Theorem 4.5 / `thm:decode` (`decodePos`, `decodeSymbolCode`, `decode`,
    `decode_encode`, `encode_of_decode_eq_some`, `isValidCode_iff_isSome_decode`,
    `decode_unique`, `encodeEquiv`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_25307

/-! ### Non-adjacency -/

/-- The Fibonacci indices selected by the block-partition encoding of any string `s` form a valid
Zeckendorf support (all indices are at least `2` and any two distinct indices differ by at least
`2`). -/
theorem encodedIndices_isZeckendorfSupport {k : ℕ} (s : List (Fin k)) :
    IsZeckendorfSupport (encodedIndices s) := by
  rw [isZeckendorfSupport_iff]
  refine ⟨?_, ?_⟩
  · intro e he
    rcases mem_encodedIndices_iff.mp he with ⟨i, rfl⟩
    exact two_le_blockIndex k i.val (s.get i)
  · intro a ha b hb hab
    rcases mem_encodedIndices_iff.mp ha with ⟨i, rfl⟩
    rcases mem_encodedIndices_iff.mp hb with ⟨j, rfl⟩
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · exact blockIndex_add_two_le_of_lt hij (s.get i) (s.get j)
    · have heq : i = j := Fin.ext hij
      subst heq
      exact absurd hab (lt_irrefl _)
    · have hba : blockIndex k j.val (s.get j) + 2 ≤ blockIndex k i.val (s.get i) :=
        blockIndex_add_two_le_of_lt hij (s.get j) (s.get i)
      omega

/-- The Zeckendorf support of `encode s` equals `encodedIndices s`. -/
theorem zeckendorfSupport_encode {k : ℕ} (s : List (Fin k)) :
    zeckendorfSupport (encode s) = encodedIndices s := by
  rw [encode_eq_sum_encodedIndices,
    zeckendorfSupport_sum_fib (encodedIndices_isZeckendorfSupport s)]

private theorem list_isZeckendorfRep_of_pairwise_add_two {l : List ℕ}
    (h2 : ∀ e ∈ l, 2 ≤ e) (hpair : l.Pairwise (fun a b ↦ b + 2 ≤ a)) :
    l.IsZeckendorfRep := by
  induction l with
  | nil => exact List.IsZeckendorfRep_nil
  | cons a t ih =>
    rw [List.isZeckendorfRep_cons_iff]
    rw [List.pairwise_cons] at hpair
    refine ⟨h2 a List.mem_cons_self, ?_, ih (fun e he ↦ h2 e (List.mem_cons_of_mem a he)) hpair.2⟩
    intro b hb
    exact hpair.1 b (List.mem_of_head? hb)

private theorem encodedIndexList_reverse_isZeckendorfRep {k : ℕ} (s : List (Fin k)) :
    (encodedIndexList s).reverse.IsZeckendorfRep := by
  apply list_isZeckendorfRep_of_pairwise_add_two
  · intro e he
    rw [List.mem_reverse, List.mem_iff_getElem] at he
    rcases he with ⟨i, hi, rfl⟩
    rw [getElem_encodedIndexList]
    exact two_le_blockIndex k i _
  · rw [List.pairwise_reverse, List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [getElem_encodedIndexList, getElem_encodedIndexList]
    exact blockIndex_add_two_le_of_lt hij _ _

private theorem sum_map_fib_encodedIndexList_reverse {k : ℕ} (s : List (Fin k)) :
    ((encodedIndexList s).reverse.map Nat.fib).sum = encode s := by
  rw [List.map_reverse, List.sum_reverse, encode_eq_sum_mapIdx]
  congr 1
  apply List.ext_getElem
  · simp [length_encodedIndexList]
  · intro i h₁ h₂
    simp only [List.getElem_map, getElem_encodedIndexList, List.getElem_mapIdx]

/-- The canonical descending Zeckendorf list of `encode s` is `(encodedIndexList s).reverse`. -/
theorem zeckendorf_encode {k : ℕ} (s : List (Fin k)) :
    Nat.zeckendorf (encode s) = (encodedIndexList s).reverse := by
  rw [← sum_map_fib_encodedIndexList_reverse s]
  exact Nat.zeckendorf_sum_fib (encodedIndexList_reverse_isZeckendorfRep s)

/-! ### Injectivity -/

/-- The block-partition Fibonacci encoding is injective on finite strings over `Fin k`. -/
theorem encode_injective (k : ℕ) : Function.Injective (@encode k) := by
  intro s t hst
  have hsupp : encodedIndices s = encodedIndices t := by
    rw [← zeckendorfSupport_encode s, ← zeckendorfSupport_encode t, hst]
  have hlen : s.length = t.length := by
    rw [← card_encodedIndices s, ← card_encodedIndices t, hsupp]
  apply List.ext_getElem hlen
  intro i hs ht
  have hmem : blockIndex k i s[i] ∈ encodedIndices t := by
    rw [← hsupp, mem_encodedIndices_iff]
    exact ⟨⟨i, hs⟩, rfl⟩
  rcases mem_encodedIndices_iff.mp hmem with ⟨j, hj⟩
  rcases eq_of_blockIndex_eq hj with ⟨hji, hval⟩
  have hj_eq : j = ⟨i, ht⟩ := Fin.ext hji
  subst hj_eq
  exact hval.symm

/-! ### Valid Codes and Length Recovery -/

/-- A natural number `n` is a valid code over a `k`-symbol alphabet if `n = 0` or there exist
`m ≥ 1` and a unique symbol assignment `c : Fin m → Fin k` whose selected block indices equal
`zeckendorfSupport n`. -/
def IsValidCode (k n : ℕ) : Prop :=
  n = 0 ∨ ∃ (m : ℕ), 1 ≤ m ∧
    ∃! c : Fin m → Fin k,
      zeckendorfSupport n = Finset.univ.image (fun i : Fin m ↦ blockIndex k i.val (c i))

/-- Definitional unfolding of `IsValidCode`. -/
theorem isValidCode_iff {k n : ℕ} :
    IsValidCode k n ↔
      n = 0 ∨ ∃ (m : ℕ), 1 ≤ m ∧
        ∃! c : Fin m → Fin k,
          zeckendorfSupport n = Finset.univ.image (fun i : Fin m ↦ blockIndex k i.val (c i)) := by
  rfl

/-- Zero is a valid code for every alphabet size `k` (encoding the empty string). -/
@[simp]
theorem isValidCode_zero (k : ℕ) : IsValidCode k 0 :=
  Or.inl rfl

private theorem image_blockIndex_injective_fun {k m : ℕ} {c₁ c₂ : Fin m → Fin k}
    (h : Finset.univ.image (fun i : Fin m ↦ blockIndex k i.val (c₁ i)) =
      Finset.univ.image (fun i : Fin m ↦ blockIndex k i.val (c₂ i))) :
    c₁ = c₂ := by
  funext i
  have hmem : blockIndex k i.val (c₁ i) ∈
      Finset.univ.image (fun j : Fin m ↦ blockIndex k j.val (c₂ j)) := by
    rw [← h]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
  rcases eq_of_blockIndex_eq hj with ⟨hji, hval⟩
  have hj_eq : j = i := Fin.ext hji
  subst hj_eq
  exact hval.symm

/-- Every encoded string yields a valid code. -/
theorem isValidCode_encode {k : ℕ} (s : List (Fin k)) : IsValidCode k (encode s) := by
  cases s with
  | nil =>
    rw [encode_nil]
    exact isValidCode_zero k
  | cons a tl =>
    right
    refine ⟨(a :: tl).length, by simp, fun i ↦ (a :: tl).get i, ?_, ?_⟩
    · rw [zeckendorfSupport_encode, encodedIndices_def]
    · intro c' hc'
      rw [zeckendorfSupport_encode, encodedIndices_def] at hc'
      exact image_blockIndex_injective_fun hc'.symm

/-- The image of `encode` is precisely the set of valid codes. -/
theorem isValidCode_iff_mem_range {k n : ℕ} :
    IsValidCode k n ↔ n ∈ Set.range (@encode k) := by
  constructor
  · rintro (rfl | ⟨m, _, c, hc, _⟩)
    · exact ⟨[], encode_nil⟩
    · refine ⟨List.ofFn c, ?_⟩
      have hidx : encodedIndices (List.ofFn c) = zeckendorfSupport n := by
        rw [hc, encodedIndices_def]
        ext e
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          refine ⟨⟨i.val, by simpa using i.isLt⟩, ?_⟩
          simp
        · rintro ⟨i, rfl⟩
          refine ⟨⟨i.val, by simp⟩, ?_⟩
          simp
      rw [encode_eq_sum_encodedIndices, hidx, sum_fib_zeckendorfSupport]
  · rintro ⟨s, rfl⟩
    exact isValidCode_encode s

/-- Blockwise characterization of valid codes: `n = 0`, or there exists `m ≥ 1` such that every
index in `Z(n)` lies in some block `B_i` (`i < m`) and each block `B_i` (`i < m`) intersects
`Z(n)` in a single index. -/
theorem isValidCode_iff_blocks {k n : ℕ} :
    IsValidCode k n ↔
      n = 0 ∨ ∃ (m : ℕ), 1 ≤ m ∧
        (∀ e ∈ zeckendorfSupport n, ∃ i < m, e ∈ positionBlock k i) ∧
        ∀ i < m, (zeckendorfSupport n ∩ positionBlock k i).card = 1 := by
  constructor
  · rintro (rfl | ⟨m, hm, c, hc, _⟩)
    · exact Or.inl rfl
    · right
      refine ⟨m, hm, ?_, ?_⟩
      · intro e he
        rw [hc, Finset.mem_image] at he
        rcases he with ⟨i, _, rfl⟩
        exact ⟨i.val, i.isLt, blockIndex_mem_positionBlock k i.val (c i)⟩
      · intro i hi
        have hsing :
            zeckendorfSupport n ∩ positionBlock k i = {blockIndex k i (c ⟨i, hi⟩)} := by
          ext e
          simp only [Finset.mem_inter, Finset.mem_singleton, hc, Finset.mem_image,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨j, rfl⟩, hbi⟩
            have hbj : blockIndex k j.val (c j) ∈ positionBlock k j.val :=
              blockIndex_mem_positionBlock k j.val (c j)
            have hji : j.val = i := by
              by_contra hne
              exact Finset.disjoint_left.mp (positionBlock_disjoint hne) hbj hbi
            have hj_eq : j = ⟨i, hi⟩ := Fin.ext hji
            subst hj_eq
            rfl
          · rintro rfl
            exact ⟨⟨⟨i, hi⟩, rfl⟩, blockIndex_mem_positionBlock k i (c ⟨i, hi⟩)⟩
        rw [hsing, Finset.card_singleton]
  · rintro (rfl | ⟨m, hm, hcov, hcard⟩)
    · exact isValidCode_zero k
    · right
      have huniqElem : ∀ i : Fin m,
          ∃ e, zeckendorfSupport n ∩ positionBlock k i.val = {e} := fun i ↦
        Finset.card_eq_one.mp (hcard i.val i.isLt)
      have hsum_mem : ∀ i : Fin m,
          (zeckendorfSupport n ∩ positionBlock k i.val).sum id ∈
            zeckendorfSupport n ∩ positionBlock k i.val := by
        intro i
        rcases huniqElem i with ⟨e, he⟩
        rw [he, Finset.sum_singleton, id_eq]
        exact Finset.mem_singleton_self e
      let c : Fin m → Fin k := fun i ↦
        ⟨(zeckendorfSupport n ∩ positionBlock k i.val).sum id - (2 + i.val * (k + 1)), by
          have hpb := (Finset.mem_inter.mp (hsum_mem i)).2
          rw [mem_positionBlock_iff] at hpb
          omega⟩
      have hc_eq : ∀ i : Fin m,
          blockIndex k i.val (c i) = (zeckendorfSupport n ∩ positionBlock k i.val).sum id := by
        intro i
        have hpb := (Finset.mem_inter.mp (hsum_mem i)).2
        rw [mem_positionBlock_iff] at hpb
        rw [blockIndex_def]
        dsimp only [c]
        omega
      refine ⟨m, hm, c, ?_, fun c' hc' ↦ ?_⟩
      · ext e
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · intro he
          rcases hcov e he with ⟨i, hi, hbi⟩
          refine ⟨⟨i, hi⟩, ?_⟩
          rw [hc_eq ⟨i, hi⟩]
          rcases huniqElem ⟨i, hi⟩ with ⟨e', he'⟩
          have he_in : e ∈ zeckendorfSupport n ∩ positionBlock k i :=
            Finset.mem_inter.mpr ⟨he, hbi⟩
          rw [he', Finset.mem_singleton] at he_in
          rw [he', Finset.sum_singleton, id_eq, he_in]
        · rintro ⟨i, rfl⟩
          rw [hc_eq i]
          exact (Finset.mem_inter.mp (hsum_mem i)).1
      · have heq :
            Finset.univ.image (fun i : Fin m ↦ blockIndex k i.val (c' i)) =
              Finset.univ.image (fun i : Fin m ↦ blockIndex k i.val (c i)) := by
          rw [← hc']
          ext e
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · intro he
            rcases hcov e he with ⟨i, hi, hbi⟩
            refine ⟨⟨i, hi⟩, ?_⟩
            rw [hc_eq ⟨i, hi⟩]
            rcases huniqElem ⟨i, hi⟩ with ⟨e', he'⟩
            have he_in : e ∈ zeckendorfSupport n ∩ positionBlock k i :=
              Finset.mem_inter.mpr ⟨he, hbi⟩
            rw [he', Finset.mem_singleton] at he_in
            rw [he', Finset.sum_singleton, id_eq, he_in]
          · rintro ⟨i, rfl⟩
            rw [hc_eq i]
            exact (Finset.mem_inter.mp (hsum_mem i)).1
        exact image_blockIndex_injective_fun heq

/-- No gap index belongs to the Zeckendorf support of a valid code. -/
theorem gapIndex_not_mem_zeckendorfSupport_of_isValidCode {k n i : ℕ}
    (hn : IsValidCode k n) : gapIndex k i ∉ zeckendorfSupport n := by
  rcases isValidCode_iff_blocks.mp hn with rfl | ⟨_, _, hcov, _⟩
  · simp [zeckendorfSupport_zero]
  · intro hmem
    rcases hcov _ hmem with ⟨j, _, hj⟩
    exact gapIndex_not_mem_positionBlock k i j hj

/-- The recovered string length `|Z(n)|` of a valid code `n`. -/
def recoverLength (n : ℕ) : ℕ :=
  (zeckendorfSupport n).card

/-- Definitional equation for `recoverLength`. -/
theorem recoverLength_def (n : ℕ) : recoverLength n = (zeckendorfSupport n).card := by
  rfl

/-- The recovered length of `0` is `0`. -/
@[simp]
theorem recoverLength_zero : recoverLength 0 = 0 := by
  simp [recoverLength_def]

/-- `recoverLength` recovers the exact length of any encoded string. -/
theorem recoverLength_encode {k : ℕ} (s : List (Fin k)) :
    recoverLength (encode s) = s.length := by
  rw [recoverLength_def, zeckendorfSupport_encode, card_encodedIndices]

/-- Length recovery for valid codes: `0` has length `0`, and any positive valid code `n` encodes
a string of length `|Z(n)|`. -/
theorem length_recovery {k n : ℕ} (hn : IsValidCode k n) (s : List (Fin k))
    (hs : encode s = n) :
    s.length = if n = 0 then 0 else (zeckendorfSupport n).card := by
  rcases hn with rfl | ⟨m, hm, c, hc, _⟩
  · simp [encode_eq_zero_iff.mp hs]
  · have hne : n ≠ 0 := by
      intro h0
      subst h0
      rw [zeckendorfSupport_zero] at hc
      have hmem : blockIndex k 0 (c ⟨0, hm⟩) ∈ (∅ : Finset ℕ) := by
        rw [hc]
        exact Finset.mem_image.mpr ⟨⟨0, hm⟩, Finset.mem_univ _, rfl⟩
      exact Finset.notMem_empty _ hmem
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne), ← hs, zeckendorfSupport_encode,
      card_encodedIndices]

/-- Equivalent length recovery formula from the maximum index `e_max = max Z(n)` of a positive
valid code: `|s| = ⌊(e_max - 2) / β⌋ + 1`. -/
theorem length_recovery_max' {k n : ℕ} (hn : IsValidCode k n) (hpos : 0 < n)
    (s : List (Fin k)) (hs : encode s = n) :
    s.length =
      ((zeckendorfSupport n).max' (zeckendorfSupport_nonempty_iff.mpr hpos) - 2) /
        blockSize k + 1 := by
  rcases hn with rfl | ⟨m, hm, _, _, _⟩
  · omega
  · have hs_ne : s ≠ [] := encode_pos_iff.mp (hs.symm ▸ hpos)
    have hlen_pos : 0 < s.length := List.length_pos_of_ne_nil hs_ne
    let last : Fin s.length := ⟨s.length - 1, Nat.sub_lt hlen_pos Nat.one_pos⟩
    have hmax :
        (zeckendorfSupport n).max' (zeckendorfSupport_nonempty_iff.mpr hpos) =
          blockIndex k last.val (s.get last) := by
      apply le_antisymm
      · rw [Finset.max'_le_iff]
        intro e he
        rw [← hs, zeckendorfSupport_encode, mem_encodedIndices_iff] at he
        rcases he with ⟨i, rfl⟩
        rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt i.isLt) with hlt | heq
        · have hsep : blockIndex k i.val (s.get i) + 2 ≤ blockIndex k last.val (s.get last) :=
            blockIndex_add_two_le_of_lt hlt (s.get i) (s.get last)
          omega
        · have hi : i = last := Fin.ext heq
          subst hi
          exact le_rfl
      · apply Finset.le_max'
        rw [← hs, zeckendorfSupport_encode, mem_encodedIndices_iff]
        exact ⟨last, rfl⟩
    rw [hmax, blockIndex_div_blockSize]
    dsimp only [last]
    omega

/-! ### Decoding -/

/-- Recovered 0-indexed string position `⌊(e - 2) / β⌋` from a Fibonacci index `e`. -/
def decodePos (k e : ℕ) : ℕ :=
  (e - 2) / blockSize k

/-- Definitional equation for `decodePos`. -/
theorem decodePos_def (k e : ℕ) : decodePos k e = (e - 2) / blockSize k := by
  rfl

/-- `decodePos` recovers the position `i` from `blockIndex k i c`. -/
@[simp]
theorem decodePos_blockIndex (k i : ℕ) (c : Fin k) :
    decodePos k (blockIndex k i c) = i :=
  blockIndex_div_blockSize k i c

/-- Recovered symbol code `(e - 2) mod β` from a Fibonacci index `e`. -/
def decodeSymbolCode (k e : ℕ) : ℕ :=
  (e - 2) % blockSize k

/-- Definitional equation for `decodeSymbolCode`. -/
theorem decodeSymbolCode_def (k e : ℕ) : decodeSymbolCode k e = (e - 2) % blockSize k := by
  rfl

/-- `decodeSymbolCode` recovers the symbol code `c.val` from `blockIndex k i c`. -/
@[simp]
theorem decodeSymbolCode_blockIndex (k i : ℕ) (c : Fin k) :
    decodeSymbolCode k (blockIndex k i c) = c.val :=
  blockIndex_mod_blockSize k i c

private def decodeAux (k : ℕ) : ℕ → List ℕ → Option (List (Fin k))
  | _, [] => some []
  | i, e :: rest =>
    if h : 2 ≤ e ∧ decodePos k e = i ∧ decodeSymbolCode k e < k then
      (decodeAux k (i + 1) rest).map (⟨decodeSymbolCode k e, h.2.2⟩ :: ·)
    else
      none

private theorem decodeAux_eq_some_iff {k : ℕ} :
    ∀ (i : ℕ) (l : List ℕ) (s : List (Fin k)),
      decodeAux k i l = some s ↔ l = s.mapIdx fun j c ↦ blockIndex k (i + j) c := by
  intro i l
  induction l generalizing i with
  | nil =>
    intro s
    cases s with
    | nil => simp [decodeAux]
    | cons a tl => simp [decodeAux]
  | cons e rest ih =>
    intro s
    constructor
    · intro h
      rw [decodeAux] at h
      split_ifs at h with hcond
      rcases Option.map_eq_some_iff.mp h with ⟨tl, htl, rfl⟩
      have hrest : rest = tl.mapIdx fun j c ↦ blockIndex k (i + 1 + j) c :=
        (ih (i + 1) tl).mp htl
      have he : blockIndex k i ⟨decodeSymbolCode k e, hcond.2.2⟩ = e := by
        rw [blockIndex_def, ← blockSize_def]
        dsimp only
        rw [← hcond.2.1, decodePos_def, decodeSymbolCode_def]
        have hdiv := Nat.div_add_mod' (e - 2) (blockSize k)
        omega
      simp only [List.mapIdx_cons, Nat.add_zero, he, hrest, List.cons.injEq, true_and]
      congr 1
      funext j c
      rw [Nat.add_assoc, Nat.add_comm 1 j]
    · intro h
      cases s with
      | nil => cases h
      | cons c tl =>
        simp only [List.mapIdx_cons, Nat.add_zero, List.cons.injEq] at h
        rcases h with ⟨rfl, hrest⟩
        have hrest' : rest = tl.mapIdx fun j c' ↦ blockIndex k (i + 1 + j) c' := by
          rw [hrest]
          congr 1
          funext j c'
          rw [Nat.add_assoc, Nat.add_comm 1 j]
        have hcond : 2 ≤ blockIndex k i c ∧
            decodePos k (blockIndex k i c) = i ∧
            decodeSymbolCode k (blockIndex k i c) < k :=
          ⟨two_le_blockIndex k i c, decodePos_blockIndex k i c,
            by rw [decodeSymbolCode_blockIndex]; exact c.isLt⟩
        rw [decodeAux]
        split_ifs
        rw [(ih (i + 1) tl).mpr hrest', Option.map_some]
        congr 2
        exact Fin.ext (decodeSymbolCode_blockIndex k i c)

/-- Computable decoder for the block-partition Fibonacci encoding: returns `some []` for `n = 0`,
and otherwise inspects `(Nat.zeckendorf n).reverse` in ascending position order, verifying each
index lies in its position block `B_i` and extracting `(i, c)` via `decodePos` and
`decodeSymbolCode`. -/
def decode (k n : ℕ) : Option (List (Fin k)) :=
  if n = 0 then
    some []
  else
    decodeAux k 0 (Nat.zeckendorf n).reverse

/-- Decoding `0` returns the empty string. -/
@[simp]
theorem decode_zero (k : ℕ) : decode k 0 = some [] := by
  simp [decode]

/-- `decode k n = some s` if and only if `encode s = n`. -/
theorem decode_eq_some_iff {k n : ℕ} {s : List (Fin k)} :
    decode k n = some s ↔ encode s = n := by
  by_cases hn : n = 0
  · subst hn
    simp only [decode_zero, Option.some.injEq, encode_eq_zero_iff]
    exact eq_comm
  · rw [decode, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hn), decodeAux_eq_some_iff]
    have hmap : (s.mapIdx fun j c ↦ blockIndex k (0 + j) c) = encodedIndexList s := by
      rw [encodedIndexList_def]
      congr 1
      funext j c
      rw [Nat.zero_add]
    rw [hmap]
    constructor
    · intro hrev
      have hzeck : Nat.zeckendorf n = (encodedIndexList s).reverse := by
        rw [← hrev, List.reverse_reverse]
      rw [← sum_map_fib_encodedIndexList_reverse s, ← hzeck, Nat.sum_zeckendorf_fib]
    · intro hs
      rw [← hs, zeckendorf_encode, List.reverse_reverse]

/-- Decoding an encoded string recovers the original string. -/
@[simp]
theorem decode_encode {k : ℕ} (s : List (Fin k)) : decode k (encode s) = some s :=
  decode_eq_some_iff.mpr rfl

/-- If `decode k n = some s`, then `encode s = n`. -/
theorem encode_of_decode_eq_some {k n : ℕ} {s : List (Fin k)}
    (h : decode k n = some s) : encode s = n :=
  decode_eq_some_iff.mp h

/-- A natural number `n` is a valid code if and only if `decode k n` succeeds. -/
theorem isValidCode_iff_isSome_decode {k n : ℕ} :
    IsValidCode k n ↔ (decode k n).isSome := by
  rw [isValidCode_iff_mem_range, Option.isSome_iff_exists]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s, decode_encode s⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, encode_of_decode_eq_some hs⟩

/-- Every valid code `n` uniquely determines a string `s` with `encode s = n`. -/
theorem decode_unique {k n : ℕ} (hn : IsValidCode k n) :
    ∃! s : List (Fin k), encode s = n := by
  rcases isValidCode_iff_mem_range.mp hn with ⟨s, hs⟩
  exact ⟨s, hs, fun t ht ↦ encode_injective k (ht.trans hs.symm)⟩

/-- Bijection between finite strings over `Fin k` and valid codes `{n : ℕ // IsValidCode k n}`. -/
def encodeEquiv (k : ℕ) : List (Fin k) ≃ {n : ℕ // IsValidCode k n} where
  toFun s := ⟨encode s, isValidCode_encode s⟩
  invFun n := (decode k n.1).get (isValidCode_iff_isSome_decode.mp n.2)
  left_inv s := by simp [decode_encode]
  right_inv n := Subtype.ext (encode_of_decode_eq_some (Option.some_get _).symm)

/-- Forward action of `encodeEquiv`. -/
@[simp]
theorem encodeEquiv_apply (k : ℕ) (s : List (Fin k)) :
    (encodeEquiv k s : ℕ) = encode s := by
  rfl

/-- Inverse action of `encodeEquiv` via the computable decoder. -/
@[simp]
theorem encodeEquiv_symm_apply (k : ℕ) (n : {n : ℕ // IsValidCode k n}) :
    (encodeEquiv k).symm n = (decode k n.1).get (isValidCode_iff_isSome_decode.mp n.2) := by
  rfl

/-! ### 10-Symbol Peano Arithmetic Alphabet and Worked Examples -/

/-- The 10-symbol illustrative alphabet drawn from Peano arithmetic:
`0, S, +, ·, =, ¬, →, ∀, (, )`. -/
inductive PeanoSymbol : Type
  | zero
  | succ
  | add
  | mul
  | eq
  | not
  | imp
  | forallQ
  | lparen
  | rparen
  deriving DecidableEq, Repr

/-- Symbol code assignment `peanoCode : PeanoSymbol ≃ Fin 10` mapping
`0, S, +, ·, =, ¬, →, ∀, (, )` to `0, 1, ..., 9`. -/
def peanoCode : PeanoSymbol ≃ Fin 10 where
  toFun
    | .zero => 0
    | .succ => 1
    | .add => 2
    | .mul => 3
    | .eq => 4
    | .not => 5
    | .imp => 6
    | .forallQ => 7
    | .lparen => 8
    | .rparen => 9
  invFun n :=
    match n.val with
    | 0 => .zero
    | 1 => .succ
    | 2 => .add
    | 3 => .mul
    | 4 => .eq
    | 5 => .not
    | 6 => .imp
    | 7 => .forallQ
    | 8 => .lparen
    | _ => .rparen
  left_inv s := by cases s <;> rfl
  right_inv n := by
    fin_cases n <;> rfl

/-- Symbol code of `PeanoSymbol.zero`. -/
@[simp] theorem peanoCode_zero : peanoCode .zero = 0 := by rfl
/-- Symbol code of `PeanoSymbol.succ`. -/
@[simp] theorem peanoCode_succ : peanoCode .succ = 1 := by rfl
/-- Symbol code of `PeanoSymbol.add`. -/
@[simp] theorem peanoCode_add : peanoCode .add = 2 := by rfl
/-- Symbol code of `PeanoSymbol.mul`. -/
@[simp] theorem peanoCode_mul : peanoCode .mul = 3 := by rfl
/-- Symbol code of `PeanoSymbol.eq`. -/
@[simp] theorem peanoCode_eq : peanoCode .eq = 4 := by rfl
/-- Symbol code of `PeanoSymbol.not`. -/
@[simp] theorem peanoCode_not : peanoCode .not = 5 := by rfl
/-- Symbol code of `PeanoSymbol.imp`. -/
@[simp] theorem peanoCode_imp : peanoCode .imp = 6 := by rfl
/-- Symbol code of `PeanoSymbol.forallQ`. -/
@[simp] theorem peanoCode_forallQ : peanoCode .forallQ = 7 := by rfl
/-- Symbol code of `PeanoSymbol.lparen`. -/
@[simp] theorem peanoCode_lparen : peanoCode .lparen = 8 := by rfl
/-- Symbol code of `PeanoSymbol.rparen`. -/
@[simp] theorem peanoCode_rparen : peanoCode .rparen = 9 := by rfl

/-- Block-partition Fibonacci encoding of a string over `PeanoSymbol`. -/
def encodePeano (s : List PeanoSymbol) : ℕ :=
  encode (s.map peanoCode)

/-- Definitional equation for `encodePeano`. -/
theorem encodePeano_def (s : List PeanoSymbol) :
    encodePeano s = encode (s.map peanoCode) := by
  rfl

private def fibPair : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 =>
    let p := fibPair n
    (p.2, p.1 + p.2)

private theorem fibPair_eq (n : ℕ) : fibPair n = (Nat.fib n, Nat.fib (n + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fibPair, ih, Nat.fib_add_two]

private theorem fib_eq_of_fibPair {n v : ℕ} (h : (fibPair n).1 = v) : Nat.fib n = v := by
  rw [← h, fibPair_eq]

/-- The three unused gap Fibonacci numbers for the 10-symbol alphabet at positions `0`, `1`, and
`2` are `F_12 = 144`, `F_23 = 28657`, and `F_34 = 5702887`. -/
theorem table1_gaps :
    Nat.fib (gapIndex 10 0) = 144 ∧
      Nat.fib (gapIndex 10 1) = 28657 ∧
      Nat.fib (gapIndex 10 2) = 5702887 := by
  simp only [gapIndex_def]
  exact ⟨fib_eq_of_fibPair rfl, fib_eq_of_fibPair rfl, fib_eq_of_fibPair rfl⟩

/-- Individual Fibonacci terms in the encoding of `0=0`: `F_2 = 1`, `F_17 = 1597`, and
`F_24 = 46368`. -/
theorem example_0eq0_terms :
    Nat.fib (blockIndex 10 0 (peanoCode .zero)) = 1 ∧
      Nat.fib (blockIndex 10 1 (peanoCode .eq)) = 1597 ∧
      Nat.fib (blockIndex 10 2 (peanoCode .zero)) = 46368 := by
  simp only [blockIndex_def, peanoCode_zero, peanoCode_eq, Fin.val_zero]
  exact ⟨fib_eq_of_fibPair rfl, fib_eq_of_fibPair rfl, fib_eq_of_fibPair rfl⟩

/-- The encoding of `0=0` is `47966`. -/
theorem example_0eq0 : encodePeano [.zero, .eq, .zero] = 47966 := by
  rw [encodePeano_def, encode_eq_sum_mapIdx]
  simp only [List.map_cons, List.map_nil, List.mapIdx_cons, List.mapIdx_nil,
    peanoCode_zero, peanoCode_eq, List.sum_cons, List.sum_nil, add_zero, blockIndex_def]
  have h2 : Nat.fib 2 = 1 := fib_eq_of_fibPair rfl
  have h17 : Nat.fib 17 = 1597 := fib_eq_of_fibPair rfl
  have h24 : Nat.fib 24 = 46368 := fib_eq_of_fibPair rfl
  norm_num [h2, h17, h24]

/-- Decoding `47966` over the 10-symbol alphabet recovers the symbol codes `[0, 4, 0]`. -/
theorem example_0eq0_decode : decode 10 47966 = some [0, 4, 0] := by
  have h : encode ([0, 4, 0] : List (Fin 10)) = 47966 := by
    simpa [encodePeano_def] using example_0eq0
  rw [← h, decode_encode]

/-- The encoding of `S(0)=S(0)` is `218940885227777216907`. -/
theorem example_s0eqs0 :
    encodePeano [.succ, .lparen, .zero, .rparen, .eq, .succ, .lparen, .zero, .rparen] =
      218940885227777216907 := by
  rw [encodePeano_def, encode_eq_sum_mapIdx]
  simp only [List.map_cons, List.map_nil, List.mapIdx_cons, List.mapIdx_nil,
    peanoCode_zero, peanoCode_succ, peanoCode_eq, peanoCode_lparen, peanoCode_rparen,
    List.sum_cons, List.sum_nil, add_zero, blockIndex_def]
  have h3 : Nat.fib 3 = 2 := fib_eq_of_fibPair rfl
  have h21 : Nat.fib 21 = 10946 := fib_eq_of_fibPair rfl
  have h24 : Nat.fib 24 = 46368 := fib_eq_of_fibPair rfl
  have h44 : Nat.fib 44 = 701408733 := fib_eq_of_fibPair rfl
  have h50 : Nat.fib 50 = 12586269025 := fib_eq_of_fibPair rfl
  have h58 : Nat.fib 58 = 591286729879 := fib_eq_of_fibPair rfl
  have h76 : Nat.fib 76 = 3416454622906707 := fib_eq_of_fibPair rfl
  have h79 : Nat.fib 79 = 14472334024676221 := fib_eq_of_fibPair rfl
  have h99 : Nat.fib 99 = 218922995834555169026 := fib_eq_of_fibPair rfl
  norm_num [h3, h21, h24, h44, h50, h58, h76, h79, h99]

/-- The encoding of `S(0)=S(0)` is a 21-digit decimal number. -/
theorem example_s0eqs0_digits :
    decimalDigits
      (encodePeano [.succ, .lparen, .zero, .rparen, .eq, .succ, .lparen, .zero, .rparen]) = 21 := by
  rw [example_s0eqs0]
  apply le_antisymm
  · exact decimalDigits_le_iff.mpr (by norm_num)
  · exact Nat.succ_le_of_lt (lt_decimalDigits_iff.mpr (by norm_num))

end Papers.arxiv_2603_25307

end

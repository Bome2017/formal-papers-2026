module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Yuling Li, Zhaojun Lan, Gennian Ge,
   "Bounds and Constructions of Codes for Ordered Composite DNA Sequences", arXiv:2602.16406
   (v1), https://arxiv.org/abs/2602.16406. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.BinaryHamming
public import PaperLib.InformationTheory.Coding.Enumerative.Cover
public import TauCeti.InformationTheory.Coding.Systematic.Basic
public import TauCeti.InformationTheory.Hamming

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Enumerative Coding, Radix Bijection, and Shortened Binary Hamming Codes

Formalization of the enumerative and linear-algebraic inner building blocks for Section 6.1 of
*Bounds and Constructions of Codes for Ordered Composite DNA Sequences* (`arXiv:2602.16406v1`):
the Schalkwijk–Kabal constant-weight bijection $f_{n,w}$ and its inverse algorithm $g_{n,w}$
(Algorithm 2), little-endian base-`b` radix bijection `finRadixEquiv`, and shortened binary
Hamming codes $\mathcal{C}(l)$ ($l \ge 3$) with systematic generator matrices $G(l)$ and
syndrome single-error correction.

## Main declarations

* `onePositions`, `constWeightVecs`, `card_constWeightVecs`, `constWeightVecsEquivWords`:
  constant-weight binary vectors of length `n` and Hamming weight `w`, linked bijectively to
  `InformationTheory.constWeightWords n w`.
* `schalkwijkPos`, `schalkwijkIndex`, `schalkwijkRank`, `schalkwijkIndex_eq_coverIndex_reverse`,
  `schalkwijkIndex_lt_choose`, `schalkwijkRank_le_choose`, `schalkwijkIndex_lt_iff`,
  `schalkwijkIndex_injOn`, `image_schalkwijkIndex`, `image_schalkwijkRank`: 1-based positions
  $i_1 < \dots < i_w$, Schalkwijk–Kabal index/rank identified with `InformationTheory.coverIndex`,
  and bijectivity onto `Fin (n.choose w)` and `Icc 1 (n.choose w)`.
* `schalkwijkDecodeLoop`, `schalkwijkDecodeZero`, `schalkwijkDecode`, `schalkwijkDecode_mem`,
  `schalkwijkRank_schalkwijkDecode`, `schalkwijkDecode_schalkwijkRank`, `constWeightEquivFin`,
  `schalkwijk_example_3_1`, `schalkwijk_example_3_2`: greedy decoding algorithm $g_{n,w}$
  (Algorithm 2), two-sided inverse lemma, bundled equivalence, and $\Sigma_2^3(1), \Sigma_2^3(2)$
  concrete evaluations.
* `finRadixEncode`, `finRadixDecode`, `finRadixEncode_def`, `finRadixDecode_def`,
  `finRadixEncode_lt`, `finRadixEncode_finRadixDecode`, `finRadixDecode_finRadixEncode`,
  `finRadixEquiv`: little-endian base-`b` radix bijection `(Fin d → Fin b) ≃ Fin (b ^ d)`.
* `finTwoToZModTwo`, `zmodTwoToFinTwo`, `finTwoVecEquivZModTwo`,
  `finTwoVecEquivZModTwo_hammingDist`, `hammingRedundancy`, `hammingRedundancy_eq_natCeil_logb`,
  `hammingRedundancy_lt_self`, `two_pow_hammingRedundancy_lt`, `hammingCols`,
  `hammingShortenedParityMatrix`, `hammingShortenedCode`,
  `hammingShortenedCode_eq_reindex_shorten`, `three_le_hammingNorm_of_mem_hammingShortenedCode`,
  `hammingInfoPos`, `hammingSysEncode`, `hammingGeneratorMatrix`,
  `vecMul_hammingGeneratorMatrix`, `isGeneratorMatrix_hammingGeneratorMatrix`,
  `isInformationSet_hammingShortenedCode`, `finrank_hammingShortenedCode`,
  `natCard_hammingShortenedCode`, `hammingErrorCorrect`, `hammingErrorCorrect_eq`:
  shortened binary Hamming codes $\mathcal{C}(l)$ obtained by puncturing `TauCeti.binaryHammingCode`
  at non-unit columns, systematic generator matrix $G(l)$, and syndrome error correction.

## Source correspondence

* `main.tex`, Section 6.1:
  * Shortened binary Hamming code $\mathcal{C}(l)$ and generator $G(l)$ (lines 1312, 1323, 1450):
    `hammingRedundancy`, `hammingCols`, `hammingShortenedCode`, `hammingGeneratorMatrix`,
    `hammingErrorCorrect`.
  * Constant-weight mapping $f_{n,w}$ and examples (lines 1340–1353): `schalkwijkPos`,
    `schalkwijkIndex`, `schalkwijkRank`, `schalkwijk_example_3_1`, `schalkwijk_example_3_2`.
  * Algorithm 2 (`\label{alg_inversef}`) and inverse Lemma (lines 1355–1385):
    `schalkwijkDecodeLoop`, `schalkwijkDecode`, `schalkwijkRank_schalkwijkDecode`,
    `schalkwijkDecode_schalkwijkRank`, `constWeightEquivFin`.

## Formalization notes

None for the two-sided bijection (`Lem`, lines 1355–1358); note that the order induced by
$f_{n,w}$ on $\Sigma_2^n(w)$ is colexicographic / reversed-lexicographic with $0 < 1$
(`(List.ofFn a).reverse < (List.ofFn b).reverse`), which coincides with $1 < 0$ lexicographic
order on $n = 3$ (lines 1350–1351) but differs from left-to-right $1 < 0$ order for $n \ge 4$
(e.g. $f_{4,2}(0110) = 3 < 4 = f_{4,2}(1001)$).
-/

@[expose] public section

namespace Papers.arxiv_2602_16406

open Finset

/-! ### 1. Constant-weight binary vectors and link to `InformationTheory.constWeightWords` -/

section ConstWeightVecs

/-- Positions `i : Fin n` where a binary vector `a : Fin n → Fin 2` equals `1`. -/
def onePositions {n : ℕ} (a : Fin n → Fin 2) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ a i = 1

theorem onePositions_def {n : ℕ} (a : Fin n → Fin 2) :
    onePositions a = Finset.univ.filter fun i ↦ a i = 1 :=
  rfl

@[simp, grind =]
theorem mem_onePositions {n : ℕ} {a : Fin n → Fin 2} {i : Fin n} :
    i ∈ onePositions a ↔ a i = 1 := by
  simp [onePositions_def]

private lemma finTwo_eq_zero_or_one (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

/-- Cardinality of `onePositions a` equals `hammingNorm a`. -/
@[simp]
theorem card_onePositions {n : ℕ} (a : Fin n → Fin 2) :
    (onePositions a).card = hammingNorm a := by
  rw [onePositions_def, hammingNorm]
  congr 1
  ext i
  rcases finTwo_eq_zero_or_one (a i) with h | h <;> simp [h]

/-- Binary vectors of length `n` and Hamming weight `w`. -/
def constWeightVecs (n w : ℕ) : Finset (Fin n → Fin 2) :=
  Finset.univ.filter fun a ↦ hammingNorm a = w

theorem constWeightVecs_def (n w : ℕ) :
    constWeightVecs n w = Finset.univ.filter fun a ↦ hammingNorm a = w :=
  rfl

@[simp, grind =]
theorem mem_constWeightVecs {n w : ℕ} {a : Fin n → Fin 2} :
    a ∈ constWeightVecs n w ↔ hammingNorm a = w := by
  simp [constWeightVecs_def]

private lemma count_one_listOfFn {n : ℕ} (a : Fin n → Fin 2) :
    (List.ofFn a).count 1 = hammingNorm a := by
  rw [← card_onePositions a, onePositions_def, List.count_eq_length_filter]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.filter_cons, Finset.card_filter, Fin.sum_univ_succ,
      ← Finset.card_filter, ← ih (fun i ↦ a i.succ)]
    rcases finTwo_eq_zero_or_one (a 0) with h0 | h0 <;> simp [h0, Nat.add_comm]

/-- `List.ofFn a` lies in `InformationTheory.constWeightWords n w` iff `hammingNorm a = w`. -/
theorem listOfFn_mem_constWeightWords_iff {n w : ℕ} (a : Fin n → Fin 2) :
    List.ofFn a ∈ InformationTheory.constWeightWords n w ↔ hammingNorm a = w := by
  rw [InformationTheory.mem_constWeightWords, List.length_ofFn, count_one_listOfFn]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩

/-- `(List.ofFn a).reverse` lies in `InformationTheory.constWeightWords n w` iff
`hammingNorm a = w`. -/
theorem listOfFn_reverse_mem_constWeightWords_iff {n w : ℕ} (a : Fin n → Fin 2) :
    (List.ofFn a).reverse ∈ InformationTheory.constWeightWords n w ↔ hammingNorm a = w := by
  rw [InformationTheory.mem_constWeightWords, List.length_reverse, List.length_ofFn,
    List.count_reverse, count_one_listOfFn]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩

/-- Canonical bijection between `constWeightVecs n w` and
`InformationTheory.constWeightWords n w`. -/
def constWeightVecsEquivWords (n w : ℕ) :
    constWeightVecs n w ≃ InformationTheory.constWeightWords n w where
  toFun a := ⟨List.ofFn a.1, (listOfFn_mem_constWeightWords_iff a.1).mpr
    (mem_constWeightVecs.mp a.2)⟩
  invFun l :=
    ⟨fun i ↦ l.1[i.val]'(by
        have hlen := (InformationTheory.mem_constWeightWords.mp l.2).1
        omega),
      mem_constWeightVecs.mpr ((listOfFn_mem_constWeightWords_iff _).mp (by
        have hlen := (InformationTheory.mem_constWeightWords.mp l.2).1
        have hof : List.ofFn (fun i : Fin n ↦ l.1[i.val]'(by omega)) = l.1 :=
          List.ext_getElem (by simp [hlen]) (fun i h1 h2 ↦ by simp)
        rw [hof]
        exact l.2))⟩
  left_inv a := Subtype.ext (funext fun i ↦ by simp)
  right_inv l := Subtype.ext (List.ext_getElem
    (by simp [(InformationTheory.mem_constWeightWords.mp l.2).1])
    (fun i h1 h2 ↦ by simp))

/-- Number of binary vectors of length `n` and Hamming weight `w` is `Nat.choose n w`. -/
@[simp]
theorem card_constWeightVecs (n w : ℕ) :
    (constWeightVecs n w).card = n.choose w := by
  rw [← Fintype.card_coe, Fintype.card_congr (constWeightVecsEquivWords n w),
    Fintype.card_coe, InformationTheory.card_constWeightWords]

end ConstWeightVecs

/-! ### 2. Schalkwijk–Kabal map $f_{n,w}$ and link to `Cover.coverIndex` -/

section SchalkwijkRank

/-- 1-based position $i_j$ of the $j$-th `1` in a binary vector `a : Fin n → Fin 2`
(for 0-based `j : Fin (onePositions a).card`). -/
def schalkwijkPos {n : ℕ} (a : Fin n → Fin 2) (j : Fin (onePositions a).card) : ℕ :=
  ((onePositions a).orderEmbOfFin rfl j).val + 1

theorem schalkwijkPos_def {n : ℕ} (a : Fin n → Fin 2) (j : Fin (onePositions a).card) :
    schalkwijkPos a j = ((onePositions a).orderEmbOfFin rfl j).val + 1 :=
  rfl

theorem schalkwijkPos_strictMono {n : ℕ} (a : Fin n → Fin 2) :
    StrictMono (schalkwijkPos a) := by
  intro j₁ j₂ hj
  have h := ((onePositions a).orderEmbOfFin rfl).strictMono hj
  change ((onePositions a).orderEmbOfFin rfl j₁).val <
    ((onePositions a).orderEmbOfFin rfl j₂).val at h
  simp only [schalkwijkPos_def]
  omega

/-- Zero-based Schalkwijk–Kabal index $\sum_{j=1}^w \binom{i_j - 1}{j}$. -/
def schalkwijkIndex {n : ℕ} (a : Fin n → Fin 2) : ℕ :=
  ∑ j : Fin (onePositions a).card,
    ((onePositions a).orderEmbOfFin rfl j).val.choose (j.val + 1)

theorem schalkwijkIndex_def {n : ℕ} (a : Fin n → Fin 2) :
    schalkwijkIndex a =
      ∑ j : Fin (onePositions a).card,
        ((onePositions a).orderEmbOfFin rfl j).val.choose (j.val + 1) :=
  rfl

/-- One-based Schalkwijk–Kabal rank $f_{n,w}(\mathbf{a}) = 1 + \sum_{j=1}^w \binom{i_j - 1}{j}$. -/
def schalkwijkRank {n : ℕ} (a : Fin n → Fin 2) : ℕ :=
  1 + schalkwijkIndex a

theorem schalkwijkRank_def {n : ℕ} (a : Fin n → Fin 2) :
    schalkwijkRank a = 1 + schalkwijkIndex a :=
  rfl

private lemma count_lt_onePositions_orderEmbOfFin {n : ℕ} (a : Fin n → Fin 2)
    (j : Fin (onePositions a).card) :
    ((onePositions a).filter (· < (onePositions a).orderEmbOfFin rfl j)).card = j.val := by
  let emb := (onePositions a).orderEmbOfFin rfl
  have himg : (Finset.univ.filter fun t : Fin (onePositions a).card ↦ t < j).image emb =
      (onePositions a).filter (· < emb j) := by
    ext i; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, htj, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem (onePositions a) rfl t, emb.strictMono htj⟩
    · rintro ⟨hi, hij⟩
      have hmem : i ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hi
      obtain ⟨t, rfl⟩ := hmem; exact ⟨t, emb.lt_iff_lt.mp hij, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ emb.injective]
  have himg_val :
      ((Finset.univ.filter fun t : Fin (onePositions a).card ↦ t < j).image Fin.val) =
        Finset.range j.val := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨_, htj, h⟩ ↦ h ▸ htj, fun hm ↦ ⟨⟨m, lt_trans hm j.isLt⟩, hm, rfl⟩⟩
  rw [← Finset.card_image_of_injOn Fin.val_injective.injOn, himg_val, Finset.card_range]

/-- Unordered sum form of `schalkwijkIndex`: sum over `i ∈ onePositions a` of
`i.val.choose (((onePositions a).filter (· < i)).card + 1)`. -/
theorem schalkwijkIndex_eq_sum_onePositions {n : ℕ} (a : Fin n → Fin 2) :
    schalkwijkIndex a =
      ∑ i ∈ onePositions a, i.val.choose (((onePositions a).filter (· < i)).card + 1) := by
  rw [schalkwijkIndex_def]
  let emb := (onePositions a).orderEmbOfFin rfl
  refine Finset.sum_bij (fun j _ ↦ emb j)
    (fun j _ ↦ Finset.orderEmbOfFin_mem (onePositions a) rfl j)
    (fun _ _ _ _ h ↦ emb.injective h)
    (fun i hi ↦ by
      have hmem : i ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hi
      obtain ⟨j, hj⟩ := hmem; exact ⟨j, Finset.mem_univ j, hj⟩)
    (fun j _ ↦ by rw [count_lt_onePositions_orderEmbOfFin a j])

private lemma count_one_take_listOfFn {n : ℕ} (a : Fin n → Fin 2) (k : ℕ) :
    ((List.ofFn a).take k).count 1 =
      ((onePositions a).filter fun t : Fin n ↦ t.val < k).card := by
  rw [onePositions_def]
  induction n generalizing k with
  | zero => simp
  | succ m ih =>
    cases k with
    | zero => simp
    | succ k' =>
      rw [List.ofFn_succ, List.take_succ_cons, List.count_cons, Finset.filter_filter,
        Finset.card_filter, Fin.sum_univ_succ]
      have hsub : (∑ t : Fin m, if a t.succ = 1 ∧ (t.succ).val < k' + 1 then 1 else 0) =
          ((Finset.univ.filter fun t : Fin m ↦ a t.succ = 1).filter
            fun t : Fin m ↦ t.val < k').card := by
        rw [Finset.filter_filter, Finset.card_filter]
        exact Finset.sum_congr rfl fun t _ ↦ by simp [Fin.val_succ]
      rw [hsub, ← ih (fun t ↦ a t.succ) k']
      rcases finTwo_eq_zero_or_one (a 0) with h0 | h0 <;> simp [h0, Nat.add_comm]

private lemma card_onePositions_filter_ge {n : ℕ} (a : Fin n → Fin 2) (i : Fin n)
    (hi : a i = 1) :
    ((onePositions a).filter (· < i)).card + 1 +
        ((List.ofFn a).drop (i.val + 1)).count 1 = hammingNorm a := by
  have hsplit := congrArg (List.count (1 : Fin 2)) (List.take_append_drop (i.val + 1) (List.ofFn a))
  rw [List.count_append, count_one_listOfFn] at hsplit
  have htake : ((List.ofFn a).take (i.val + 1)).count 1 =
      ((onePositions a).filter (· < i)).card + 1 := by
    rw [count_one_take_listOfFn]
    have hfilt : (onePositions a).filter (fun t : Fin n ↦ t.val < i.val + 1) =
        insert i ((onePositions a).filter (· < i)) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_insert, mem_onePositions, Fin.lt_def]
      constructor
      · rintro ⟨ht, hlt⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h1 | h1
        · exact Or.inr ⟨ht, h1⟩
        · exact Or.inl (Fin.ext h1)
      · rintro (rfl | ⟨ht, hlt⟩)
        · exact ⟨hi, Nat.lt_succ_self _⟩
        · exact ⟨ht, Nat.lt_succ_of_lt hlt⟩
    rw [hfilt, Finset.card_insert_of_notMem (by simp [Finset.mem_filter])]
  rwa [htake] at hsplit

/-- Exact link to Cover's enumerative coding: `schalkwijkIndex a` equals
`InformationTheory.coverIndex Finset.univ (InformationTheory.constWeightWords n w)
(List.ofFn a).reverse`. -/
theorem schalkwijkIndex_eq_coverIndex_reverse {n w : ℕ} {a : Fin n → Fin 2}
    (ha : hammingNorm a = w) :
    schalkwijkIndex a =
      InformationTheory.coverIndex (Finset.univ : Finset (Fin 2))
        (InformationTheory.constWeightWords n w) (List.ofFn a).reverse := by
  have hx := (listOfFn_reverse_mem_constWeightWords_iff a).mpr ha
  rw [InformationTheory.coverIndex_constWeightWords hx, schalkwijkIndex_eq_sum_onePositions]
  refine Finset.sum_bij (fun i _ ↦ (⟨n - 1 - i.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    rw [List.getElem_reverse (by simp; omega)]
    have hget : (List.ofFn a)[(List.ofFn a).length - 1 - (n - 1 - i.val)]'(by simp; omega) =
        a i := by
      rw [List.getElem_ofFn]; congr 1; ext; simp only [List.length_ofFn]; omega
    rw [hget]; exact mem_onePositions.mp hi
  · intro _ _ _ _ h; exact Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega)
  · intro q hq
    rw [Finset.mem_filter] at hq
    have hget : ((List.ofFn a).reverse)[q.val]'(by simp) = a ⟨n - 1 - q.val, by omega⟩ := by
      rw [List.getElem_reverse (by simp), List.getElem_ofFn]; congr 1; simp only [List.length_ofFn]
    exact ⟨⟨n - 1 - q.val, by omega⟩, mem_onePositions.mpr (by simpa [hget] using hq.2),
      Fin.ext (by dsimp; omega)⟩
  · intro i hi
    rw [InformationTheory.sum_finTwo_val_eq_count_one]
    have htake : ((List.ofFn a).reverse).take (n - 1 - i.val) =
        ((List.ofFn a).drop (i.val + 1)).reverse := by
      rw [List.take_reverse, List.length_ofFn]; congr 2; have := i.isLt; omega
    rw [htake, List.count_reverse]
    have hsplit := card_onePositions_filter_ge a i (mem_onePositions.mp hi)
    rw [ha] at hsplit
    have hpos : n - (n - 1 - i.val + 1) = i.val := by have := i.isLt; omega
    have hwt : w - ((List.ofFn a).drop (i.val + 1)).count 1 =
        ((onePositions a).filter (· < i)).card + 1 := by omega
    rw [hpos, hwt]

/-- `schalkwijkIndex a` is strictly less than `n.choose w` whenever `hammingNorm a = w`. -/
theorem schalkwijkIndex_lt_choose {n w : ℕ} {a : Fin n → Fin 2} (ha : hammingNorm a = w) :
    schalkwijkIndex a < n.choose w := by
  rw [schalkwijkIndex_eq_coverIndex_reverse ha, ← InformationTheory.card_constWeightWords n w]
  exact InformationTheory.coverIndex_lt_card
    (InformationTheory.constWeightWords_subset_finsetWordsOfLength n w)
    ((listOfFn_reverse_mem_constWeightWords_iff a).mpr ha)

/-- `schalkwijkRank a` is at least `1`. -/
theorem one_le_schalkwijkRank {n : ℕ} (a : Fin n → Fin 2) : 1 ≤ schalkwijkRank a := by
  rw [schalkwijkRank_def]
  omega

/-- `schalkwijkRank a ≤ n.choose w` whenever `hammingNorm a = w`. -/
theorem schalkwijkRank_le_choose {n w : ℕ} {a : Fin n → Fin 2} (ha : hammingNorm a = w) :
    schalkwijkRank a ≤ n.choose w := by
  rw [schalkwijkRank_def]
  have h := schalkwijkIndex_lt_choose ha
  omega

/-- `schalkwijkIndex` strictly preserves reversed lexicographic order `(List.ofFn a).reverse <
(List.ofFn b).reverse` on constant-weight binary vectors. -/
theorem schalkwijkIndex_lt_iff {n w : ℕ} {a b : Fin n → Fin 2}
    (ha : hammingNorm a = w) (hb : hammingNorm b = w) :
    schalkwijkIndex a < schalkwijkIndex b ↔ (List.ofFn a).reverse < (List.ofFn b).reverse := by
  rw [schalkwijkIndex_eq_coverIndex_reverse ha, schalkwijkIndex_eq_coverIndex_reverse hb]
  exact InformationTheory.coverIndex_lt_iff
    (InformationTheory.constWeightWords_subset_finsetWordsOfLength n w)
    ((listOfFn_reverse_mem_constWeightWords_iff a).mpr ha)
    ((listOfFn_reverse_mem_constWeightWords_iff b).mpr hb)

/-- `schalkwijkRank` strictly preserves reversed lexicographic order `(List.ofFn a).reverse <
(List.ofFn b).reverse` on constant-weight binary vectors. -/
theorem schalkwijkRank_lt_iff {n w : ℕ} {a b : Fin n → Fin 2}
    (ha : hammingNorm a = w) (hb : hammingNorm b = w) :
    schalkwijkRank a < schalkwijkRank b ↔ (List.ofFn a).reverse < (List.ofFn b).reverse := by
  rw [schalkwijkRank_def, schalkwijkRank_def, Nat.add_lt_add_iff_left]
  exact schalkwijkIndex_lt_iff ha hb

/-- `schalkwijkIndex` is injective on `constWeightVecs n w`. -/
theorem schalkwijkIndex_injOn (n w : ℕ) :
    Set.InjOn schalkwijkIndex (constWeightVecs n w : Set (Fin n → Fin 2)) := by
  intro a ha b hb heq
  rw [mem_coe, mem_constWeightVecs] at ha hb
  have hrev : (List.ofFn a).reverse = (List.ofFn b).reverse :=
    InformationTheory.coverIndex_injOn
      (InformationTheory.constWeightWords_subset_finsetWordsOfLength n w)
      ((listOfFn_reverse_mem_constWeightWords_iff a).mpr ha)
      ((listOfFn_reverse_mem_constWeightWords_iff b).mpr hb)
      (by simpa [schalkwijkIndex_eq_coverIndex_reverse ha,
        schalkwijkIndex_eq_coverIndex_reverse hb] using heq)
  have hof : List.ofFn a = List.ofFn b := List.reverse_injective hrev
  exact funext fun i ↦ by
    have := congrArg (fun l : List (Fin 2) ↦ l[i.val]?) hof
    simpa using this

/-- `schalkwijkRank` is injective on `constWeightVecs n w`. -/
theorem schalkwijkRank_injOn (n w : ℕ) :
    Set.InjOn schalkwijkRank (constWeightVecs n w : Set (Fin n → Fin 2)) := by
  intro a ha b hb heq
  apply schalkwijkIndex_injOn n w ha hb
  rw [schalkwijkRank_def, schalkwijkRank_def] at heq
  omega

/-- Image of `constWeightVecs n w` under `schalkwijkIndex` is `Finset.range (n.choose w)`. -/
theorem image_schalkwijkIndex (n w : ℕ) :
    (constWeightVecs n w).image schalkwijkIndex = Finset.range (n.choose w) := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro m hm
    rcases Finset.mem_image.mp hm with ⟨a, ha, rfl⟩
    exact Finset.mem_range.mpr (schalkwijkIndex_lt_choose (mem_constWeightVecs.mp ha))
  · rw [Finset.card_image_of_injOn (schalkwijkIndex_injOn n w), card_constWeightVecs,
      Finset.card_range]

/-- Image of `constWeightVecs n w` under `schalkwijkRank` is `Finset.Icc 1 (n.choose w)`. -/
theorem image_schalkwijkRank (n w : ℕ) :
    (constWeightVecs n w).image schalkwijkRank = Finset.Icc 1 (n.choose w) := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro m hm
    rcases Finset.mem_image.mp hm with ⟨a, ha, rfl⟩
    exact Finset.mem_Icc.mpr ⟨one_le_schalkwijkRank a,
      schalkwijkRank_le_choose (mem_constWeightVecs.mp ha)⟩
  · rw [Finset.card_image_of_injOn (schalkwijkRank_injOn n w), card_constWeightVecs,
      Nat.card_Icc]
    omega

end SchalkwijkRank

/-! ### 3. Greedy decoding algorithm $g_{n,w}$ (Algorithm 2) and two-sided inverse -/

section SchalkwijkDecode

/-- Greedy loop of Algorithm 2 (`\label{alg_inversef}`): scans $n_0 = n, n - 1, \dots, 1$
while $w_0 \ge 1$, setting $a[n_0] \gets 1$ and subtracting $\binom{n_0 - 1}{w_0}$ when
$\mathrm{temp} \ge \binom{n_0 - 1}{w_0}$. -/
def schalkwijkDecodeLoop : ℕ → ℕ → ℕ → (ℕ → Fin 2) → (ℕ → Fin 2)
  | 0, _, _, a => a
  | _ + 1, 0, _, a => a
  | m + 1, w + 1, temp, a =>
    if m.choose (w + 1) ≤ temp then
      schalkwijkDecodeLoop m w (temp - m.choose (w + 1)) (Function.update a m 1)
    else
      schalkwijkDecodeLoop m (w + 1) temp a

/-- Zero-based Schalkwijk–Kabal decoder mapping `temp < n.choose w` to `Fin n → Fin 2`. -/
def schalkwijkDecodeZero (n w temp : ℕ) : Fin n → Fin 2 :=
  fun j ↦ schalkwijkDecodeLoop n w temp (fun _ ↦ 0) j.val

/-- Algorithm 2 (`g_{n,w}`): 1-based inverse of `schalkwijkRank` mapping `i ∈ [1, n.choose w]`
to `Fin n → Fin 2`. -/
def schalkwijkDecode (n w i : ℕ) : Fin n → Fin 2 :=
  schalkwijkDecodeZero n w (i - 1)

theorem schalkwijkDecode_def (n w i : ℕ) :
    schalkwijkDecode n w i = schalkwijkDecodeZero n w (i - 1) :=
  rfl

private lemma schalkwijkDecodeLoop_ge (n w temp : ℕ) (a : ℕ → Fin 2) (k : ℕ) (hk : n ≤ k) :
    schalkwijkDecodeLoop n w temp a k = a k := by
  induction n generalizing w temp a with
  | zero => rfl
  | succ m ih =>
    cases w with
    | zero => rfl
    | succ v =>
      simp only [schalkwijkDecodeLoop]
      split_ifs
      · rw [ih v _ _ (by omega), Function.update_of_ne (by omega)]
      · exact ih (v + 1) temp a (by omega)

private lemma schalkwijkDecodeLoop_eq_of_eqOn (n w temp : ℕ) {a₁ a₂ : ℕ → Fin 2}
    (h : ∀ k < n, a₁ k = a₂ k) :
    ∀ k < n, schalkwijkDecodeLoop n w temp a₁ k = schalkwijkDecodeLoop n w temp a₂ k := by
  induction n generalizing w temp a₁ a₂ with
  | zero => intro k hk; omega
  | succ m ih =>
    cases w with
    | zero => exact h
    | succ v =>
      intro k hk; simp only [schalkwijkDecodeLoop]; split_ifs
      · by_cases hkm : k < m
        · exact ih v _ (fun j hj ↦ by
            simp [Function.update_of_ne (by omega : j ≠ m), h j (by omega)]) k hkm
        · have hkm_eq : k = m := by omega
          subst k; simp [schalkwijkDecodeLoop_ge m v _ _ m le_rfl]
      · by_cases hkm : k < m
        · exact ih (v + 1) temp (fun j hj ↦ h j (by omega)) k hkm
        · have hkm_eq : k = m := by omega
          subst k; rw [schalkwijkDecodeLoop_ge m (v + 1) _ _ m le_rfl,
            schalkwijkDecodeLoop_ge m (v + 1) _ _ m le_rfl]; exact h m hk

@[simp]
private lemma schalkwijkDecodeZero_zero_weight (n temp : ℕ) :
    schalkwijkDecodeZero n 0 temp = fun _ ↦ 0 := by
  ext j; cases n with | zero => exact Fin.elim0 j | succ m => rfl

private lemma schalkwijkDecodeZero_succ_succ (m v temp : ℕ) :
    schalkwijkDecodeZero (m + 1) (v + 1) temp =
      if m.choose (v + 1) ≤ temp then
        Fin.snoc (α := fun _ ↦ Fin 2) (schalkwijkDecodeZero m v (temp - m.choose (v + 1))) 1
      else
        Fin.snoc (α := fun _ ↦ Fin 2) (schalkwijkDecodeZero m (v + 1) temp) 0 := by
  ext j; simp only [schalkwijkDecodeZero, schalkwijkDecodeLoop]; split_ifs with hle
  · refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [schalkwijkDecodeLoop_ge m v _ _ m le_rfl]
    · simp only [Fin.val_castSucc, Fin.snoc_castSucc]
      exact congrArg Fin.val (schalkwijkDecodeLoop_eq_of_eqOn m v (temp - m.choose (v + 1))
        (fun k hk ↦ by simp [Function.update_of_ne (by omega : k ≠ m)]) i.val i.isLt)
  · refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [schalkwijkDecodeLoop_ge m (v + 1) temp _ m le_rfl]
    · simp only [Fin.val_castSucc, Fin.snoc_castSucc]; rfl

private lemma onePositions_snoc_zero {m : ℕ} (a : Fin m → Fin 2) :
    onePositions (Fin.snoc (α := fun _ ↦ Fin 2) a 0) = (onePositions a).image Fin.castSucc := by
  ext j; simp only [mem_onePositions, Finset.mem_image]
  refine Fin.lastCases (by simp) (fun i ↦ ?_) j
  refine ⟨fun hi ↦ ⟨i, by simpa using hi, rfl⟩, fun ⟨t, ht, hti⟩ ↦ ?_⟩
  have hteq := Fin.castSucc_injective m hti; subst hteq; simpa using ht

private lemma onePositions_snoc_one {m : ℕ} (a : Fin m → Fin 2) :
    onePositions (Fin.snoc (α := fun _ ↦ Fin 2) a 1) =
      insert (Fin.last m) ((onePositions a).image Fin.castSucc) := by
  ext j; simp only [mem_onePositions, Finset.mem_insert, Finset.mem_image]
  refine Fin.lastCases (by simp) (fun i ↦ ?_) j
  refine ⟨fun hi ↦ Or.inr ⟨i, by simpa using hi, rfl⟩, ?_⟩
  rintro (hlast | ⟨t, ht, hti⟩)
  · exact absurd hlast (Fin.castSucc_ne_last i)
  · have hteq := Fin.castSucc_injective m hti; subst hteq; simpa using ht

private lemma hammingNorm_snoc_zero {m : ℕ} (a : Fin m → Fin 2) :
    hammingNorm (Fin.snoc (α := fun _ ↦ Fin 2) a 0) = hammingNorm a := by
  rw [← card_onePositions, ← card_onePositions, onePositions_snoc_zero,
    Finset.card_image_of_injective _ (Fin.castSucc_injective m)]

private lemma hammingNorm_snoc_one {m : ℕ} (a : Fin m → Fin 2) :
    hammingNorm (Fin.snoc (α := fun _ ↦ Fin 2) a 1) = hammingNorm a + 1 := by
  rw [← card_onePositions, ← card_onePositions, onePositions_snoc_one, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective _ (Fin.castSucc_injective m)]
  rw [Finset.mem_image]; rintro ⟨i, _, hi⟩; exact Fin.castSucc_ne_last i hi

private lemma schalkwijkIndex_snoc_zero {m : ℕ} (a : Fin m → Fin 2) :
    schalkwijkIndex (Fin.snoc (α := fun _ ↦ Fin 2) a 0) = schalkwijkIndex a := by
  rw [schalkwijkIndex_eq_sum_onePositions, schalkwijkIndex_eq_sum_onePositions,
    onePositions_snoc_zero, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective m h)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfilt : ((onePositions a).image Fin.castSucc).filter (· < i.castSucc) =
      ((onePositions a).filter (· < i)).image Fin.castSucc := by
    ext j; simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨⟨t, ht, h⟩, hlt⟩ ↦ ⟨t, ⟨ht, Fin.castSucc_lt_castSucc_iff.mp (h ▸ hlt)⟩, h⟩,
      fun ⟨t, ⟨ht, hlt⟩, h⟩ ↦ ⟨⟨t, ht, h⟩, h ▸ Fin.castSucc_lt_castSucc_iff.mpr hlt⟩⟩
  rw [hfilt, Finset.card_image_of_injective _ (Fin.castSucc_injective m), Fin.val_castSucc]

private lemma schalkwijkIndex_snoc_one {m : ℕ} (a : Fin m → Fin 2) :
    schalkwijkIndex (Fin.snoc (α := fun _ ↦ Fin 2) a 1) =
      schalkwijkIndex a + m.choose (hammingNorm a + 1) := by
  rw [schalkwijkIndex_eq_sum_onePositions, schalkwijkIndex_eq_sum_onePositions,
    onePositions_snoc_one, Finset.sum_insert]
  · have hlast_filt :
        (insert (Fin.last m) ((onePositions a).image Fin.castSucc)).filter (· < Fin.last m) =
          (onePositions a).image Fin.castSucc := by
      ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image]
      refine ⟨fun ⟨h, hlt⟩ ↦ h.elim (fun h' ↦ absurd hlt (h' ▸ lt_irrefl _)) id,
        fun ⟨t, ht, h⟩ ↦ ⟨Or.inr ⟨t, ht, h⟩, h ▸ Fin.castSucc_lt_last t⟩⟩
    rw [hlast_filt, Finset.card_image_of_injective _ (Fin.castSucc_injective m),
      card_onePositions, Fin.val_last,
      Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective m h)]
    have hrest : ∑ i ∈ onePositions a, (i.castSucc).val.choose
          (((insert (Fin.last m) ((onePositions a).image Fin.castSucc)).filter
              (· < i.castSucc)).card + 1) =
        ∑ i ∈ onePositions a, i.val.choose (((onePositions a).filter (· < i)).card + 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfilt :
          (insert (Fin.last m) ((onePositions a).image Fin.castSucc)).filter (· < i.castSucc) =
            ((onePositions a).filter (· < i)).image Fin.castSucc := by
        ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image]
        constructor
        · rintro ⟨rfl | ⟨t, ht, rfl⟩, hlt⟩
          · exact absurd hlt (not_lt_of_gt (Fin.castSucc_lt_last i))
          · exact ⟨t, ⟨ht, Fin.castSucc_lt_castSucc_iff.mp hlt⟩, rfl⟩
        · rintro ⟨t, ⟨ht, hlt⟩, rfl⟩
          exact ⟨Or.inr ⟨t, ht, rfl⟩, Fin.castSucc_lt_castSucc_iff.mpr hlt⟩
      rw [hfilt, Finset.card_image_of_injective _ (Fin.castSucc_injective m), Fin.val_castSucc]
    rw [hrest, add_comm]
  · rw [Finset.mem_image]; rintro ⟨i, _, hi⟩; exact Fin.castSucc_ne_last i hi

/-- Correctness of zero-based `schalkwijkDecodeZero`: for `temp < n.choose w`, the decoded
vector has Hamming weight `w` and Schalkwijk index `temp`. -/
theorem hammingNorm_and_schalkwijkIndex_decodeZero :
    ∀ (n w temp : ℕ), temp < n.choose w →
      hammingNorm (schalkwijkDecodeZero n w temp) = w ∧
        schalkwijkIndex (schalkwijkDecodeZero n w temp) = temp := by
  intro n
  induction n with
  | zero =>
    intro w temp hlt
    cases w with
    | zero =>
      simp only [Nat.choose_zero_right] at hlt
      have ht : temp = 0 := by omega
      subst ht
      refine ⟨by simp [hammingNorm], ?_⟩
      simp [schalkwijkIndex_eq_sum_onePositions, onePositions_def]
    | succ v =>
      simp at hlt
  | succ m ih =>
    intro w temp hlt
    cases w with
    | zero =>
      simp only [Nat.choose_zero_right] at hlt
      have ht : temp = 0 := by omega
      subst ht
      rw [schalkwijkDecodeZero_zero_weight]
      refine ⟨by simp [hammingNorm], ?_⟩
      simp [schalkwijkIndex_eq_sum_onePositions, onePositions_def]
    | succ v =>
      rw [schalkwijkDecodeZero_succ_succ]
      split_ifs with hle
      · have hpas := Nat.choose_succ_succ m v
        simp only [Nat.succ_eq_add_one] at hpas
        have hlt' : temp - m.choose (v + 1) < m.choose v := by omega
        obtain ⟨hnorm, hidx⟩ := ih v (temp - m.choose (v + 1)) hlt'
        rw [hammingNorm_snoc_one, hnorm, schalkwijkIndex_snoc_one, hnorm, hidx]
        exact ⟨rfl, Nat.sub_add_cancel hle⟩
      · have hlt' : temp < m.choose (v + 1) := Nat.lt_of_not_ge hle
        obtain ⟨hnorm, hidx⟩ := ih (v + 1) temp hlt'
        rw [hammingNorm_snoc_zero, hnorm, schalkwijkIndex_snoc_zero, hidx]
        exact ⟨rfl, rfl⟩

/-- Every `i ∈ [1, n.choose w]` is decoded by `schalkwijkDecode n w` to a binary vector of
length `n` and Hamming weight `w`. -/
theorem schalkwijkDecode_mem {n w i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n.choose w) :
    schalkwijkDecode n w i ∈ constWeightVecs n w := by
  rw [mem_constWeightVecs, schalkwijkDecode_def]
  exact (hammingNorm_and_schalkwijkIndex_decodeZero n w (i - 1) (by omega)).1

/-- **Right-inverse (Lemma, line 1356)**: $f_{n,w}(g_{n,w}(i)) = i$ for all
$i \in [\binom{n}{w}]$. -/
theorem schalkwijkRank_schalkwijkDecode {n w i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n.choose w) :
    schalkwijkRank (schalkwijkDecode n w i) = i := by
  rw [schalkwijkRank_def, schalkwijkDecode_def,
    (hammingNorm_and_schalkwijkIndex_decodeZero n w (i - 1) (by omega)).2]
  omega

/-- **Left-inverse (Lemma, line 1356)**: $g_{n,w}(f_{n,w}(\mathbf{a})) = \mathbf{a}$ for all
$\mathbf{a} \in \Sigma_2^n(w)$. -/
theorem schalkwijkDecode_schalkwijkRank {n w : ℕ} {a : Fin n → Fin 2}
    (ha : hammingNorm a = w) :
    schalkwijkDecode n w (schalkwijkRank a) = a := by
  apply schalkwijkRank_injOn n w
  · exact mem_constWeightVecs.mpr (by
      rw [schalkwijkDecode_def]
      exact (hammingNorm_and_schalkwijkIndex_decodeZero n w (schalkwijkRank a - 1) (by
        rw [schalkwijkRank_def]
        simpa using schalkwijkIndex_lt_choose ha)).1)
  · exact mem_constWeightVecs.mpr ha
  · exact schalkwijkRank_schalkwijkDecode (one_le_schalkwijkRank a) (schalkwijkRank_le_choose ha)

/-- Zero-based right inverse: `schalkwijkIndex (schalkwijkDecodeZero n w m) = m`. -/
theorem schalkwijkIndex_schalkwijkDecodeZero {n w m : ℕ} (hm : m < n.choose w) :
    schalkwijkIndex (schalkwijkDecodeZero n w m) = m :=
  (hammingNorm_and_schalkwijkIndex_decodeZero n w m hm).2

/-- Zero-based left inverse: `schalkwijkDecodeZero n w (schalkwijkIndex a) = a`. -/
theorem schalkwijkDecodeZero_schalkwijkIndex {n w : ℕ} {a : Fin n → Fin 2}
    (ha : hammingNorm a = w) :
    schalkwijkDecodeZero n w (schalkwijkIndex a) = a := by
  simpa [schalkwijkDecode_def, schalkwijkRank_def] using schalkwijkDecode_schalkwijkRank ha

/-- Canonical equivalence `constWeightVecs n w ≃ Fin (n.choose w)` via Schalkwijk–Kabal
encoding and Algorithm 2 decoding. -/
def constWeightEquivFin (n w : ℕ) : constWeightVecs n w ≃ Fin (n.choose w) where
  toFun a := ⟨schalkwijkIndex a.1, schalkwijkIndex_lt_choose (mem_constWeightVecs.mp a.2)⟩
  invFun m :=
    ⟨schalkwijkDecodeZero n w m.val,
      mem_constWeightVecs.mpr (hammingNorm_and_schalkwijkIndex_decodeZero n w m.val m.isLt).1⟩
  left_inv a := Subtype.ext (schalkwijkDecodeZero_schalkwijkIndex (mem_constWeightVecs.mp a.2))
  right_inv m := Fin.ext (schalkwijkIndex_schalkwijkDecodeZero m.isLt)

@[simp]
theorem constWeightEquivFin_apply (n w : ℕ) (a : constWeightVecs n w) :
    (constWeightEquivFin n w a).val = schalkwijkIndex a.1 :=
  rfl

@[simp]
theorem constWeightEquivFin_symm_apply (n w : ℕ) (m : Fin (n.choose w)) :
    ((constWeightEquivFin n w).symm m : Fin n → Fin 2) = schalkwijkDecodeZero n w m.val :=
  rfl

/-- Concrete verification of the paper's example (`ll. 1348-1353`) for $\Sigma_2^3(1)$:
$f_{3,1}(100) = 1$, $f_{3,1}(010) = 2$, $f_{3,1}(001) = 3$, and $g_{3,1}$ inverts them. -/
theorem schalkwijk_example_3_1 :
    schalkwijkRank ![1, 0, 0] = 1 ∧
      schalkwijkRank ![0, 1, 0] = 2 ∧
      schalkwijkRank ![0, 0, 1] = 3 ∧
      schalkwijkDecode 3 1 1 = ![1, 0, 0] ∧
      schalkwijkDecode 3 1 2 = ![0, 1, 0] ∧
      schalkwijkDecode 3 1 3 = ![0, 0, 1] := by
  simp only [schalkwijkRank_def, schalkwijkIndex_eq_sum_onePositions]
  decide

/-- Concrete verification of the paper's example (`ll. 1348-1353`) for $\Sigma_2^3(2)$:
$f_{3,2}(110) = 1$, $f_{3,2}(101) = 2$, $f_{3,2}(011) = 3$, and $g_{3,2}$ inverts them. -/
theorem schalkwijk_example_3_2 :
    schalkwijkRank ![1, 1, 0] = 1 ∧
      schalkwijkRank ![1, 0, 1] = 2 ∧
      schalkwijkRank ![0, 1, 1] = 3 ∧
      schalkwijkDecode 3 2 1 = ![1, 1, 0] ∧
      schalkwijkDecode 3 2 2 = ![1, 0, 1] ∧
      schalkwijkDecode 3 2 3 = ![0, 1, 1] := by
  simp only [schalkwijkRank_def, schalkwijkIndex_eq_sum_onePositions]
  decide

end SchalkwijkDecode

/-! ### 4. Little-endian base-`b` radix bijection `(Fin d → Fin b) ≃ Fin (b ^ d)` -/

section RadixCoding

/-- Little-endian base-`b` encoding $\sum_{i=0}^{d-1} v_i b^i$. -/
def finRadixEncode (b : ℕ) {d : ℕ} (v : Fin d → Fin b) : ℕ :=
  ∑ i : Fin d, (v i).val * b ^ i.val

theorem finRadixEncode_def (b : ℕ) {d : ℕ} (v : Fin d → Fin b) :
    finRadixEncode b v = ∑ i : Fin d, (v i).val * b ^ i.val :=
  rfl

/-- Little-endian base-`b` decoding of `n` into `Fin d → Fin b` (for `1 ≤ b`). -/
def finRadixDecode (b d : ℕ) (hb : 1 ≤ b) (n : ℕ) : Fin d → Fin b :=
  fun i ↦ ⟨(n / b ^ i.val) % b, Nat.mod_lt _ hb⟩

theorem finRadixDecode_def (b d : ℕ) (hb : 1 ≤ b) (n : ℕ) :
    finRadixDecode b d hb n = fun i ↦ ⟨(n / b ^ i.val) % b, Nat.mod_lt _ hb⟩ :=
  rfl

/-- Every length-`d` base-`b` vector encodes to an integer strictly less than `b ^ d`. -/
lemma finRadixEncode_lt (b : ℕ) (hb : 1 ≤ b) :
    ∀ {d : ℕ} (v : Fin d → Fin b), finRadixEncode b v < b ^ d
  | 0, _ => by simp [finRadixEncode]
  | d + 1, v => by
    rw [finRadixEncode, Fin.sum_univ_succ]
    have htail : (∑ i : Fin d, (v i.succ).val * b ^ (i.succ).val) =
        b * finRadixEncode b (fun i ↦ v i.succ) := by
      rw [finRadixEncode, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.val_succ, pow_succ']; ring
    have h0 := (v 0).isLt
    have hih := finRadixEncode_lt b hb (fun i ↦ v i.succ)
    simp only [Fin.val_zero, pow_zero, mul_one]
    rw [htail, pow_succ']; nlinarith

/-- Right-inverse property of little-endian base-`b` encoding/decoding on `[0, b ^ d)`. -/
lemma finRadixEncode_finRadixDecode (b : ℕ) (hb : 1 ≤ b) :
    ∀ (d n : ℕ), n < b ^ d → finRadixEncode b (finRadixDecode b d hb n) = n
  | 0, n, hn => by simp at hn; simp [finRadixEncode, hn]
  | d + 1, n, hn => by
    rw [finRadixEncode, Fin.sum_univ_succ]
    have h0 : (finRadixDecode b (d + 1) hb n 0).val = n % b := by simp [finRadixDecode]
    have htail : (∑ i : Fin d, (finRadixDecode b (d + 1) hb n i.succ).val * b ^ (i.succ).val) =
        b * finRadixEncode b (finRadixDecode b d hb (n / b)) := by
      rw [finRadixEncode, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsucc : (finRadixDecode b (d + 1) hb n i.succ).val =
          (finRadixDecode b d hb (n / b) i).val := by
        simp [finRadixDecode, Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]
      rw [hsucc, Fin.val_succ, pow_succ']; ring
    have hnd : n / b < b ^ d := Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])
    have hih := finRadixEncode_finRadixDecode b hb d (n / b) hnd
    simp only [Fin.val_zero, pow_zero, mul_one]
    rw [h0, htail, hih, add_comm, Nat.div_add_mod]

/-- Left-inverse property of little-endian base-`b` encoding/decoding on `Fin d → Fin b`. -/
lemma finRadixDecode_finRadixEncode (b : ℕ) (hb : 1 ≤ b) :
    ∀ {d : ℕ} (v : Fin d → Fin b), finRadixDecode b d hb (finRadixEncode b v) = v
  | 0, v => funext fun i ↦ Fin.elim0 i
  | d + 1, v => by
    have hsplit : finRadixEncode b v = (v 0).val + b * finRadixEncode b (fun i ↦ v i.succ) := by
      rw [finRadixEncode, Fin.sum_univ_succ, finRadixEncode, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.val_succ, pow_succ']; ring
    have h0 := (v 0).isLt
    have hmod : finRadixEncode b v % b = (v 0).val := by
      rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    have hdiv : finRadixEncode b v / b = finRadixEncode b (fun i ↦ v i.succ) := by
      rw [hsplit, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt h0, zero_add]
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa [finRadixDecode, Fin.val_zero] using hmod
    · have hj : (finRadixDecode b (d + 1) hb (finRadixEncode b v) j.succ).val =
          (finRadixDecode b d hb (finRadixEncode b (fun t ↦ v t.succ)) j).val := by
        simp [finRadixDecode, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
      exact hj.trans
        (congrArg Fin.val (congrFun (finRadixDecode_finRadixEncode b hb (fun t ↦ v t.succ)) j))

/-- Canonical radix equivalence `(Fin d → Fin b) ≃ Fin (b ^ d)` for `1 ≤ b`. -/
def finRadixEquiv (b d : ℕ) (hb : 1 ≤ b) : (Fin d → Fin b) ≃ Fin (b ^ d) where
  toFun v := ⟨finRadixEncode b v, finRadixEncode_lt b hb v⟩
  invFun n := finRadixDecode b d hb n.val
  left_inv v := finRadixDecode_finRadixEncode b hb v
  right_inv n := Fin.ext (finRadixEncode_finRadixDecode b hb d n.val n.isLt)

end RadixCoding

/-! ### 5. Shortened binary Hamming codes $\mathcal{C}(l)$ ($l \ge 3$) -/

section HammingShortened

open Matrix

/-- Conversion from `Fin 2` to `ZMod 2`. -/
def finTwoToZModTwo (b : Fin 2) : ZMod 2 := (b.val : ZMod 2)

/-- Conversion from `ZMod 2` to `Fin 2`. -/
def zmodTwoToFinTwo (z : ZMod 2) : Fin 2 := ⟨z.val, ZMod.val_lt z⟩

theorem finTwoToZModTwo_def (b : Fin 2) : finTwoToZModTwo b = (b.val : ZMod 2) :=
  rfl

theorem zmodTwoToFinTwo_def (z : ZMod 2) : zmodTwoToFinTwo z = ⟨z.val, ZMod.val_lt z⟩ :=
  rfl

@[simp]
lemma zmodTwoToFinTwo_finTwoToZModTwo (b : Fin 2) : zmodTwoToFinTwo (finTwoToZModTwo b) = b := by
  fin_cases b <;> rfl

@[simp]
lemma finTwoToZModTwo_zmodTwoToFinTwo (z : ZMod 2) : finTwoToZModTwo (zmodTwoToFinTwo z) = z := by
  fin_cases z <;> rfl

/-- Equivalence `(Fin l → Fin 2) ≃ (Fin l → ZMod 2)`. -/
def finTwoVecEquivZModTwo (l : ℕ) : (Fin l → Fin 2) ≃ (Fin l → ZMod 2) where
  toFun v j := finTwoToZModTwo (v j)
  invFun x j := zmodTwoToFinTwo (x j)
  left_inv v := funext fun j ↦ zmodTwoToFinTwo_finTwoToZModTwo (v j)
  right_inv x := funext fun j ↦ finTwoToZModTwo_zmodTwoToFinTwo (x j)

@[simp]
theorem finTwoVecEquivZModTwo_apply (l : ℕ) (v : Fin l → Fin 2) (j : Fin l) :
    finTwoVecEquivZModTwo l v j = finTwoToZModTwo (v j) :=
  rfl

@[simp]
theorem finTwoVecEquivZModTwo_symm_apply (l : ℕ) (x : Fin l → ZMod 2) (j : Fin l) :
    (finTwoVecEquivZModTwo l).symm x j = zmodTwoToFinTwo (x j) :=
  rfl

lemma finTwoVecEquivZModTwo_hammingDist {l : ℕ} (a b : Fin l → Fin 2) :
    hammingDist (finTwoVecEquivZModTwo l a) (finTwoVecEquivZModTwo l b) = hammingDist a b := by
  simp only [TauCeti.hammingDist_eq_ncard_setOf_ne]
  congr 1; ext j
  simp only [Set.mem_ofPred_eq, finTwoVecEquivZModTwo_apply, ne_eq]
  constructor <;> intro h heq
  · exact h (congrArg finTwoToZModTwo heq)
  · have h' := congrArg zmodTwoToFinTwo heq
    simp only [zmodTwoToFinTwo_finTwoToZModTwo] at h'
    exact h h'

/-- Big-endian `r`-bit `ZMod 2` vector representation of `m : ℕ`. -/
def natToBitVecBE (r m : ℕ) : Fin r → ZMod 2 :=
  fun i ↦ finTwoToZModTwo (finRadixDecode 2 r (by decide) m i.rev)

/-- Inverse conversion from a big-endian `r`-bit `ZMod 2` vector to `ℕ`. -/
def bitVecToNatBE {r : ℕ} (v : Fin r → ZMod 2) : ℕ :=
  finRadixEncode 2 (fun i : Fin r ↦ zmodTwoToFinTwo (v i.rev))

lemma bitVecToNatBE_natToBitVecBE {r m : ℕ} (hm : m < 2 ^ r) :
    bitVecToNatBE (natToBitVecBE r m) = m := by
  have hcomp : (fun i : Fin r ↦ zmodTwoToFinTwo (natToBitVecBE r m i.rev)) =
      finRadixDecode 2 r (by decide) m := by
    ext i; rw [natToBitVecBE, zmodTwoToFinTwo_finTwoToZModTwo, Fin.rev_rev]
  rw [bitVecToNatBE, hcomp, finRadixEncode_finRadixDecode 2 (by decide) r m hm]

lemma natToBitVecBE_injOn (r : ℕ) :
    Set.InjOn (natToBitVecBE r) (Finset.Ico 1 (2 ^ r) : Set ℕ) := by
  intro m₁ hm₁ m₂ hm₂ heq
  rw [mem_coe, Finset.mem_Ico] at hm₁ hm₂
  have h1 := bitVecToNatBE_natToBitVecBE hm₁.2
  have h2 := bitVecToNatBE_natToBitVecBE hm₂.2
  rw [heq] at h1; exact h1.symm.trans h2

lemma natToBitVecBE_ne_zero {r m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < 2 ^ r) :
    natToBitVecBE r m ≠ 0 := by
  intro h0
  have hb := congrArg bitVecToNatBE h0
  rw [bitVecToNatBE_natToBitVecBE hm2] at hb
  have hz : bitVecToNatBE (0 : Fin r → ZMod 2) = 0 := by
    simp [bitVecToNatBE, finRadixEncode, zmodTwoToFinTwo_def]
  omega

lemma natToBitVecBE_two_pow_rev (r : ℕ) (t : Fin r) :
    natToBitVecBE r (2 ^ t.rev.val) = Pi.single t 1 := by
  ext i
  simp only [natToBitVecBE, finRadixDecode, finTwoToZModTwo, Pi.single_apply]
  by_cases hi : i = t
  · subst hi; simp
  · have hne : i.rev.val ≠ t.rev.val := fun h ↦ hi (Fin.rev_injective (Fin.ext h))
    simp only [hi, ↓reduceIte]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [Nat.pow_div hlt.le (by decide),
        Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))]; rfl
    · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) hgt), Nat.zero_mod]; rfl

/-- Redundancy $r(l) = \lceil \log_2(l + 1) \rceil$ of the shortened binary Hamming code
$\mathcal{C}(l)$ (`l. 1312`). -/
def hammingRedundancy (l : ℕ) : ℕ :=
  Nat.clog 2 (l + 1)

theorem hammingRedundancy_def (l : ℕ) : hammingRedundancy l = Nat.clog 2 (l + 1) :=
  rfl

theorem hammingRedundancy_eq_natCeil_logb (l : ℕ) :
    hammingRedundancy l = ⌈Real.logb 2 ((l + 1 : ℕ) : ℝ)⌉₊ := by
  have hpos : 0 < l + 1 := Nat.succ_pos l
  have hposR : (0 : ℝ) < ((l + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hpos
  rw [hammingRedundancy_def]
  rcases Nat.eq_or_lt_of_le hpos with h1 | hgt
  · have hl0 : l = 0 := by omega
    subst hl0; simp
  · have hclog_pos : 0 < Nat.clog 2 (l + 1) :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by simpa using hgt)
    have hlt : (2 : ℝ) ^ ((Nat.clog 2 (l + 1) - 1 : ℕ) : ℝ) < ((l + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_lt_of_lt_clog (Nat.pred_lt hclog_pos.ne')
    have hle : ((l + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((Nat.clog 2 (l + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_pow_clog (by decide) (l + 1)
    have h1lt2 : (1 : ℝ) < 2 := by linarith
    exact ((Nat.ceil_eq_iff hclog_pos.ne').mpr
      ⟨(Real.lt_logb_iff_rpow_lt h1lt2 hposR).mpr hlt,
       (Real.logb_le_iff_le_rpow h1lt2 hposR).mpr hle⟩).symm

lemma le_two_pow_hammingRedundancy_sub_one (l : ℕ) :
    l ≤ 2 ^ hammingRedundancy l - 1 := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (l + 1)
  rw [hammingRedundancy_def]; omega

private lemma add_one_le_two_pow_sub_one : ∀ {l : ℕ}, 3 ≤ l → l + 1 ≤ 2 ^ (l - 1)
  | 0, hl | 1, hl | 2, hl => by omega
  | 3, _ => by decide
  | l + 4, _ => by
    have ih := add_one_le_two_pow_sub_one (l := l + 3) (by omega)
    have h4 : 4 ≤ 2 ^ (l + 2) :=
      le_trans (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ l + 2))
    rw [show l + 4 - 1 = (l + 2) + 1 by omega, pow_succ]
    rw [show l + 3 - 1 = l + 2 by omega] at ih
    omega

lemma hammingRedundancy_lt_self {l : ℕ} (hl : 3 ≤ l) : hammingRedundancy l < l := by
  rw [hammingRedundancy_def]
  have hle : Nat.clog 2 (l + 1) ≤ l - 1 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (add_one_le_two_pow_sub_one hl)
  omega

lemma two_pow_hammingRedundancy_lt {l : ℕ} (hl : 1 ≤ l) :
    2 ^ hammingRedundancy l < 2 * (l + 1) := by
  rw [hammingRedundancy_def]
  set r := Nat.clog 2 (l + 1)
  have hpos : 0 < r :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by simpa using Nat.succ_lt_succ hl)
  have hlt : 2 ^ (r - 1) < l + 1 := Nat.pow_lt_of_lt_clog (Nat.sub_lt hpos Nat.one_pos)
  have hpred : r - 1 + 1 = r := Nat.sub_add_cancel hpos
  rw [← hpred, pow_succ']; omega

/-- Integers in `[1, 2^r)` whose big-endian vectors are the `r` weight-1 unit columns. -/
def unitHammingNums (r : ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Fin r)).image fun t ↦ 2 ^ t.rev.val

/-- Non-unit nonzero column indices in `[1, 2^r)`. -/
def nonUnitHammingNums (r : ℕ) : Finset ℕ :=
  Finset.Ico 1 (2 ^ r) \ unitHammingNums r

/-- Retained `l` column integers of $\hat{H}_l$ (`l. 1312`): all `r(l)` weight-1 columns plus
the first `l - r(l)` non-unit columns in increasing (lexicographic) order. -/
def retainedHammingNums (l : ℕ) : Finset ℕ :=
  let r := hammingRedundancy l
  unitHammingNums r ∪ (((nonUnitHammingNums r).sort (· ≤ ·)).take (l - r)).toFinset

private lemma two_pow_rev_injective (r : ℕ) :
    Function.Injective (fun t : Fin r ↦ 2 ^ t.rev.val) := fun _ _ heq ↦
  Fin.rev_injective (Fin.ext (Nat.pow_right_injective (by decide : 1 < 2) heq))

lemma unitHammingNums_subset_Ico (r : ℕ) : unitHammingNums r ⊆ Finset.Ico 1 (2 ^ r) := by
  rintro m hm; rcases Finset.mem_image.mp hm with ⟨t, _, rfl⟩
  exact Finset.mem_Ico.mpr ⟨Nat.one_le_pow _ _ (by decide),
    Nat.pow_lt_pow_right (by decide : 1 < 2) t.rev.isLt⟩

lemma card_unitHammingNums (r : ℕ) : (unitHammingNums r).card = r := by
  rw [unitHammingNums, Finset.card_image_of_injective _ (two_pow_rev_injective r),
    Finset.card_univ, Fintype.card_fin]

lemma card_nonUnitHammingNums (r : ℕ) :
    (nonUnitHammingNums r).card = 2 ^ r - 1 - r := by
  rw [nonUnitHammingNums, Finset.card_sdiff_of_subset (unitHammingNums_subset_Ico r),
    Nat.card_Ico, card_unitHammingNums]

lemma unitHammingNums_subset_retained (l : ℕ) :
    unitHammingNums (hammingRedundancy l) ⊆ retainedHammingNums l :=
  Finset.subset_union_left

lemma retainedHammingNums_subset_Ico (l : ℕ) :
    retainedHammingNums l ⊆ Finset.Ico 1 (2 ^ hammingRedundancy l) := by
  intro m hm; rw [retainedHammingNums] at hm
  rcases Finset.mem_union.mp hm with h1 | h2
  · exact unitHammingNums_subset_Ico _ h1
  · rw [List.mem_toFinset] at h2
    have hsort := List.mem_of_mem_take h2
    rw [Finset.mem_sort, nonUnitHammingNums] at hsort
    exact (Finset.mem_sdiff.mp hsort).1

lemma card_retainedHammingNums {l : ℕ} (hl : 3 ≤ l) : (retainedHammingNums l).card = l := by
  set r := hammingRedundancy l
  have hr_lt : r < l := hammingRedundancy_lt_self hl
  have hl_le : l ≤ 2 ^ r - 1 := le_two_pow_hammingRedundancy_sub_one l
  set tail := ((nonUnitHammingNums r).sort (· ≤ ·)).take (l - r)
  have hlen : tail.length = l - r := by
    rw [List.length_take, Finset.length_sort, card_nonUnitHammingNums]
    exact Nat.min_eq_left (by omega)
  have hdisj : Disjoint (unitHammingNums r) tail.toFinset := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    rw [List.mem_toFinset] at hm2
    have hsort := List.mem_of_mem_take hm2
    rw [Finset.mem_sort, nonUnitHammingNums] at hsort
    exact (Finset.mem_sdiff.mp hsort).2 hm1
  rw [retainedHammingNums, Finset.card_union_of_disjoint hdisj, card_unitHammingNums,
    List.toFinset_card_of_nodup (Finset.sort_nodup _ _).take, hlen]; omega

/-- Embedding `Fin l ↪ TauCeti.NonzeroBitVec (hammingRedundancy l)` giving the `l` columns of
the shortened binary Hamming parity-check matrix $\hat{H}_l$ (`l. 1312`). -/
def hammingCols (l : ℕ) (hl : 3 ≤ l) :
    Fin l ↪ TauCeti.NonzeroBitVec (hammingRedundancy l) where
  toFun j :=
    let m := (retainedHammingNums l).orderEmbOfFin (card_retainedHammingNums hl) j
    have hm := Finset.mem_Ico.mp (retainedHammingNums_subset_Ico l
      (Finset.orderEmbOfFin_mem (retainedHammingNums l) (card_retainedHammingNums hl) j))
    ⟨natToBitVecBE (hammingRedundancy l) m, natToBitVecBE_ne_zero hm.1 hm.2⟩
  inj' j₁ j₂ h := by
    have hm₁ := retainedHammingNums_subset_Ico l
      (Finset.orderEmbOfFin_mem (retainedHammingNums l) (card_retainedHammingNums hl) j₁)
    have hm₂ := retainedHammingNums_subset_Ico l
      (Finset.orderEmbOfFin_mem (retainedHammingNums l) (card_retainedHammingNums hl) j₂)
    exact ((retainedHammingNums l).orderEmbOfFin (card_retainedHammingNums hl)).injective
      (natToBitVecBE_injOn (hammingRedundancy l) hm₁ hm₂ (congrArg Subtype.val h))

/-- Parity-check matrix $\hat{H}_l$ of size `hammingRedundancy l × l` over `ZMod 2`. -/
def hammingShortenedParityMatrix (l : ℕ) (hl : 3 ≤ l) :
    Matrix (Fin (hammingRedundancy l)) (Fin l) (ZMod 2) :=
  Matrix.of fun i j ↦ (hammingCols l hl j).1 i

/-- The shortened binary Hamming code $\mathcal{C}(l) = \ker(\hat{H}_l)$ for `l ≥ 3`. -/
noncomputable def hammingShortenedCode (l : ℕ) (hl : 3 ≤ l) :
    TauCeti.LinearCode (ZMod 2) (Fin l) :=
  (hammingShortenedParityMatrix l hl).checkedBy

theorem hammingShortenedCode_def (l : ℕ) (hl : 3 ≤ l) :
    hammingShortenedCode l hl = (hammingShortenedParityMatrix l hl).checkedBy :=
  rfl

theorem mem_hammingShortenedCode_iff {l : ℕ} (hl : 3 ≤ l) {x : Fin l → ZMod 2} :
    x ∈ hammingShortenedCode l hl ↔ ∑ j : Fin l, x j • (hammingCols l hl j).1 = 0 := by
  rw [hammingShortenedCode_def, Matrix.mem_checkedBy_iff, funext_iff]
  conv_rhs => rw [funext_iff]
  simp only [Matrix.mulVec, dotProduct, hammingShortenedParityMatrix, Matrix.of_apply,
    Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Identification of `hammingShortenedCode l hl` with `TauCeti.shorten` of
`TauCeti.binaryHammingCode (hammingRedundancy l)` to `Set.range (hammingCols l hl)`. -/
theorem hammingShortenedCode_eq_reindex_shorten (l : ℕ) (hl : 3 ≤ l) :
    hammingShortenedCode l hl =
      TauCeti.reindex
        (TauCeti.shorten (TauCeti.binaryHammingCode (hammingRedundancy l))
          (Set.range (hammingCols l hl)))
        (Equiv.ofInjective (hammingCols l hl) (hammingCols l hl).injective) := by
  let e := Equiv.ofInjective (hammingCols l hl) (hammingCols l hl).injective
  ext x
  rw [mem_hammingShortenedCode_iff hl, TauCeti.mem_reindex]
  constructor
  · intro hx
    refine ⟨x ∘ e.symm, ?_, fun j ↦ by dsimp only [e]; simp⟩
    rw [TauCeti.mem_shorten_iff_extend_mem, TauCeti.mem_binaryHammingCode_iff]
    let xext := Subtype.val.extend (x ∘ e.symm) (0 : TauCeti.NonzeroBitVec _ → ZMod 2)
    have hsub : ∑ v : TauCeti.NonzeroBitVec (hammingRedundancy l), xext v • v.1 =
        ∑ v ∈ Finset.univ.image (hammingCols l hl), xext v • v.1 := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
      have hnot : v ∉ Set.range (hammingCols l hl) := fun ⟨j, hj⟩ ↦
        hv (hj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
      simp [xext, Function.extend_val_apply' hnot]
    rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ (hammingCols l hl).injective h)]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hx
    have hj : xext (hammingCols l hl j) = x j := by
      have h1 : hammingCols l hl j = (e j).1 := rfl
      rw [h1]; dsimp [xext]
      rw [Subtype.val_injective.extend_apply (x ∘ e.symm) 0 (e j)]; simp
    rw [hj]
  · rintro ⟨y, hy, hyx⟩
    rw [TauCeti.mem_shorten] at hy
    rcases hy with ⟨z, hz, hzoff, hzy⟩
    rw [TauCeti.mem_binaryHammingCode_iff] at hz
    have hsplit : ∑ v : TauCeti.NonzeroBitVec (hammingRedundancy l), z v • v.1 =
        ∑ v ∈ Finset.univ.image (hammingCols l hl), z v • v.1 := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
      have hnot : v ∉ Set.range (hammingCols l hl) := fun ⟨j, hj⟩ ↦
        hv (hj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
      rw [hzoff v hnot, zero_smul]
    rw [hsplit, Finset.sum_image (fun _ _ _ _ h ↦ (hammingCols l hl).injective h)] at hz
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hz
    have hzx : z (hammingCols l hl j) = x j := (hzy (e j)).trans (hyx j)
    rw [hzx]

/-- Every nonzero codeword of `hammingShortenedCode l hl` has Hamming weight at least `3`. -/
theorem three_le_hammingNorm_of_mem_hammingShortenedCode {l : ℕ} (hl : 3 ≤ l)
    {x : Fin l → ZMod 2} (hx : x ∈ hammingShortenedCode l hl) (hx0 : x ≠ 0) :
    3 ≤ hammingNorm x := by
  let e := Equiv.ofInjective (hammingCols l hl) (hammingCols l hl).injective
  rw [hammingShortenedCode_eq_reindex_shorten l hl, TauCeti.mem_reindex] at hx
  rcases hx with ⟨y, hy, hyx⟩
  rw [TauCeti.mem_shorten] at hy
  rcases hy with ⟨z, hz, hzoff, hzy⟩
  have hzx : ∀ j : Fin l, z (hammingCols l hl j) = x j := fun j ↦ (hzy (e j)).trans (hyx j)
  have hz0 : z ≠ 0 := fun h0 ↦ hx0 (funext fun j ↦ by rw [← hzx j, h0]; rfl)
  have h3 := TauCeti.three_le_hammingNorm_of_mem_binaryHammingCode hz hz0
  have hnorm : hammingNorm z = hammingNorm x := by
    simp only [hammingNorm]
    refine Finset.card_bij (fun v hv ↦ e.symm ⟨v, by_contra fun hnot ↦
        (Finset.mem_filter.mp hv).2 (hzoff v hnot)⟩)
      (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hv' : v ∈ Set.range (hammingCols l hl) :=
          by_contra fun hnot ↦ (Finset.mem_filter.mp hv).2 (hzoff v hnot)
        have hveq : hammingCols l hl (e.symm ⟨v, hv'⟩) = v :=
          congrArg Subtype.val (e.apply_symm_apply ⟨v, hv'⟩)
        rw [← hzx, hveq]; exact (Finset.mem_filter.mp hv).2⟩)
      (fun _ _ _ _ h ↦ by
        have hsub := congrArg (fun j ↦ (e j).1) h
        dsimp only [e] at hsub; simpa using hsub)
      (fun j hj ↦ ⟨hammingCols l hl j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hzx j]; exact (Finset.mem_filter.mp hj).2⟩,
        e.injective (Subtype.ext (congrArg Subtype.val
          (e.apply_symm_apply ⟨hammingCols l hl j, ⟨j, rfl⟩⟩)))⟩)
  omega

/-- Index in `Fin l` of the `t`-th weight-1 unit column of $\hat{H}_l$. -/
def hammingUnitPos (l : ℕ) (hl : 3 ≤ l) (t : Fin (hammingRedundancy l)) : Fin l :=
  ((retainedHammingNums l).orderIsoOfFin (card_retainedHammingNums hl)).symm
    ⟨2 ^ t.rev.val, unitHammingNums_subset_retained l
      (Finset.mem_image_of_mem _ (Finset.mem_univ t))⟩

private lemma hammingCols_hammingUnitPos (l : ℕ) (hl : 3 ≤ l)
    (t : Fin (hammingRedundancy l)) :
    (hammingCols l hl (hammingUnitPos l hl t)).1 = Pi.single t 1 := by
  have hm : ((retainedHammingNums l).orderEmbOfFin (card_retainedHammingNums hl))
      (hammingUnitPos l hl t) = 2 ^ t.rev.val := by
    let iso := (retainedHammingNums l).orderIsoOfFin (card_retainedHammingNums hl)
    change (iso (iso.symm _)).1 = 2 ^ t.rev.val; simp
  change natToBitVecBE (hammingRedundancy l)
    (((retainedHammingNums l).orderEmbOfFin (card_retainedHammingNums hl))
      (hammingUnitPos l hl t)) = Pi.single t 1
  rw [hm, natToBitVecBE_two_pow_rev]

private lemma hammingUnitPos_injective (l : ℕ) (hl : 3 ≤ l) :
    Function.Injective (hammingUnitPos l hl) := fun t₁ t₂ h ↦ by
  have hc := congrArg (fun j ↦ (hammingCols l hl j).1 t₁) h
  rw [hammingCols_hammingUnitPos, hammingCols_hammingUnitPos, Pi.single_eq_same,
    Pi.single_apply] at hc
  by_contra hne; simp [hne] at hc

/-- Canonical information coordinates of $\mathcal{C}(l)$: the `l - r(l)` non-unit columns. -/
def hammingInfoFinset (l : ℕ) (hl : 3 ≤ l) : Finset (Fin l) :=
  Finset.univ \ Finset.univ.image (hammingUnitPos l hl)

lemma card_hammingInfoFinset {l : ℕ} (hl : 3 ≤ l) :
    (hammingInfoFinset l hl).card = l - hammingRedundancy l := by
  rw [hammingInfoFinset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, Finset.card_image_of_injective _ (hammingUnitPos_injective l hl),
    Finset.card_univ, Fintype.card_fin]

/-- Increasing enumeration `Fin (l - r(l)) ↪o Fin l` of the information coordinates. -/
def hammingInfoPos (l : ℕ) (hl : 3 ≤ l) :
    Fin (l - hammingRedundancy l) ↪o Fin l :=
  (hammingInfoFinset l hl).orderEmbOfFin (card_hammingInfoFinset hl)

lemma hammingInfoPos_mem {l : ℕ} (hl : 3 ≤ l) (i : Fin (l - hammingRedundancy l)) :
    hammingInfoPos l hl i ∈ hammingInfoFinset l hl :=
  Finset.orderEmbOfFin_mem (hammingInfoFinset l hl) (card_hammingInfoFinset hl) i

private lemma hammingInfoPos_symm_eq {l : ℕ} (hl : 3 ≤ l) {j : Fin l}
    (hj : j ∈ hammingInfoFinset l hl) :
    hammingInfoPos l hl
      (((hammingInfoFinset l hl).orderIsoOfFin (card_hammingInfoFinset hl)).symm ⟨j, hj⟩) = j := by
  let iso := (hammingInfoFinset l hl).orderIsoOfFin (card_hammingInfoFinset hl)
  change (iso (iso.symm ⟨j, hj⟩)).1 = j; simp

private lemma hammingInfo_symm_pos {l : ℕ} (hl : 3 ≤ l) (i : Fin (l - hammingRedundancy l)) :
    ((hammingInfoFinset l hl).orderIsoOfFin (card_hammingInfoFinset hl)).symm
      ⟨hammingInfoPos l hl i, hammingInfoPos_mem hl i⟩ = i := by
  let iso := (hammingInfoFinset l hl).orderIsoOfFin (card_hammingInfoFinset hl)
  exact iso.symm_apply_apply i

private lemma sum_hammingInfoFinset {l : ℕ} (hl : 3 ≤ l) {M : Type*} [AddCommMonoid M]
    (f : Fin l → M) :
    ∑ j ∈ hammingInfoFinset l hl, f j =
      ∑ i : Fin (l - hammingRedundancy l), f (hammingInfoPos l hl i) := by
  let iso := (hammingInfoFinset l hl).orderIsoOfFin (card_hammingInfoFinset hl)
  refine Finset.sum_bij (fun j hj ↦ iso.symm ⟨j, hj⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ heq ↦ by simpa using congrArg (fun i ↦ (iso i).1) heq)
    (fun i _ ↦ ⟨hammingInfoPos l hl i, hammingInfoPos_mem hl i, hammingInfo_symm_pos hl i⟩)
    (fun j hj ↦ by rw [hammingInfoPos_symm_eq hl hj])

private lemma hammingCode_unitCoord_eq {l : ℕ} (hl : 3 ≤ l) {x : Fin l → ZMod 2}
    (hx : x ∈ hammingShortenedCode l hl) (t : Fin (hammingRedundancy l)) :
    x (hammingUnitPos l hl t) =
      ∑ j ∈ hammingInfoFinset l hl, x j * (hammingCols l hl j).1 t := by
  rw [mem_hammingShortenedCode_iff hl] at hx
  have hcomp := congrFun hx t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcomp
  have huniv : Finset.univ = hammingInfoFinset l hl ∪ Finset.univ.image (hammingUnitPos l hl) := by
    ext j; simp [hammingInfoFinset]
  rw [huniv, Finset.sum_union disjoint_sdiff_self_left,
    Finset.sum_image (fun _ _ _ _ h ↦ hammingUnitPos_injective l hl h)] at hcomp
  have hunit : ∑ s : Fin (hammingRedundancy l),
      x (hammingUnitPos l hl s) * (hammingCols l hl (hammingUnitPos l hl s)).1 t =
      x (hammingUnitPos l hl t) := by
    rw [Finset.sum_eq_single t]
    · rw [hammingCols_hammingUnitPos, Pi.single_eq_same, mul_one]
    · intro s _ hs; rw [hammingCols_hammingUnitPos, Pi.single_eq_of_ne (Ne.symm hs), mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ t))
  rw [hunit] at hcomp
  have hz : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
  exact hz _ _ hcomp

/-- Computable systematic encoder for `hammingShortenedCode l hl` mapping `y : Fin (l - r) → ZMod 2`
to the unique codeword extending `y` on `hammingInfoFinset l hl`. -/
def hammingSysEncode (l : ℕ) (hl : 3 ≤ l) (y : Fin (l - hammingRedundancy l) → ZMod 2) :
    Fin l → ZMod 2 :=
  fun j ↦
    if hj : j ∈ hammingInfoFinset l hl then
      y (((hammingInfoFinset l hl).orderIsoOfFin (card_hammingInfoFinset hl)).symm ⟨j, hj⟩)
    else
      ∑ t : Fin (hammingRedundancy l),
        if j = hammingUnitPos l hl t then
          ∑ i : Fin (l - hammingRedundancy l),
            y i * (hammingCols l hl (hammingInfoPos l hl i)).1 t
        else 0

lemma hammingSysEncode_infoPos {l : ℕ} (hl : 3 ≤ l)
    (y : Fin (l - hammingRedundancy l) → ZMod 2) (i : Fin (l - hammingRedundancy l)) :
    hammingSysEncode l hl y (hammingInfoPos l hl i) = y i := by
  simp only [hammingSysEncode, hammingInfoPos_mem hl i, ↓reduceDIte, hammingInfo_symm_pos]

lemma hammingSysEncode_unitPos {l : ℕ} (hl : 3 ≤ l)
    (y : Fin (l - hammingRedundancy l) → ZMod 2) (t : Fin (hammingRedundancy l)) :
    hammingSysEncode l hl y (hammingUnitPos l hl t) =
      ∑ i : Fin (l - hammingRedundancy l),
        y i * (hammingCols l hl (hammingInfoPos l hl i)).1 t := by
  have hnot : hammingUnitPos l hl t ∉ hammingInfoFinset l hl := by simp [hammingInfoFinset]
  simp only [hammingSysEncode, hnot, ↓reduceDIte]
  rw [Finset.sum_eq_single t]
  · simp
  · intro s _ hs
    have hne : hammingUnitPos l hl t ≠ hammingUnitPos l hl s :=
      fun h ↦ hs (hammingUnitPos_injective l hl h).symm
    simp [hne]
  · intro hnot'; exact False.elim (hnot' (Finset.mem_univ t))

lemma hammingSysEncode_mem {l : ℕ} (hl : 3 ≤ l)
    (y : Fin (l - hammingRedundancy l) → ZMod 2) :
    hammingSysEncode l hl y ∈ hammingShortenedCode l hl := by
  rw [mem_hammingShortenedCode_iff hl]
  ext t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have huniv : Finset.univ = hammingInfoFinset l hl ∪ Finset.univ.image (hammingUnitPos l hl) := by
    ext j; simp [hammingInfoFinset]
  rw [huniv, Finset.sum_union disjoint_sdiff_self_left,
    Finset.sum_image (fun _ _ _ _ h ↦ hammingUnitPos_injective l hl h), sum_hammingInfoFinset hl]
  have h1 : ∑ i : Fin (l - hammingRedundancy l),
      hammingSysEncode l hl y (hammingInfoPos l hl i) *
        (hammingCols l hl (hammingInfoPos l hl i)).1 t =
      ∑ i : Fin (l - hammingRedundancy l),
        y i * (hammingCols l hl (hammingInfoPos l hl i)).1 t :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hammingSysEncode_infoPos]
  have h2 : ∑ s : Fin (hammingRedundancy l),
      hammingSysEncode l hl y (hammingUnitPos l hl s) *
        (hammingCols l hl (hammingUnitPos l hl s)).1 t =
      ∑ i : Fin (l - hammingRedundancy l),
        y i * (hammingCols l hl (hammingInfoPos l hl i)).1 t := by
    rw [Finset.sum_eq_single t]
    · rw [hammingCols_hammingUnitPos, Pi.single_eq_same, mul_one, hammingSysEncode_unitPos]
    · intro s _ hs; rw [hammingCols_hammingUnitPos, Pi.single_eq_of_ne (Ne.symm hs), mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ t))
  rw [h1, h2]
  exact (by decide : ∀ a : ZMod 2, a + a = 0) _

private lemma eq_hammingSysEncode_of_mem {l : ℕ} (hl : 3 ≤ l) {x : Fin l → ZMod 2}
    (hx : x ∈ hammingShortenedCode l hl) :
    x = hammingSysEncode l hl (fun i ↦ x (hammingInfoPos l hl i)) := by
  ext j
  by_cases hj : j ∈ hammingInfoFinset l hl
  · rw [← hammingInfoPos_symm_eq hl hj, hammingSysEncode_infoPos]
  · have hj_im : ∃ t, hammingUnitPos l hl t = j := by simpa [hammingInfoFinset] using hj
    rcases hj_im with ⟨t, rfl⟩
    rw [hammingCode_unitCoord_eq hl hx t, hammingSysEncode_unitPos, sum_hammingInfoFinset hl]

theorem isInformationSet_hammingShortenedCode (l : ℕ) (hl : 3 ≤ l) :
    TauCeti.IsInformationSet (hammingShortenedCode l hl)
      (hammingInfoFinset l hl : Set (Fin l)) := by
  rw [TauCeti.isInformationSet_def]
  constructor
  · intro x y hxy
    apply Subtype.ext
    rw [eq_hammingSysEncode_of_mem hl x.2, eq_hammingSysEncode_of_mem hl y.2]
    congr 1; ext i; exact congrFun hxy ⟨hammingInfoPos l hl i, hammingInfoPos_mem hl i⟩
  · intro m
    let y : Fin (l - hammingRedundancy l) → ZMod 2 :=
      fun i ↦ m ⟨hammingInfoPos l hl i, hammingInfoPos_mem hl i⟩
    refine ⟨⟨hammingSysEncode l hl y, hammingSysEncode_mem hl y⟩, ?_⟩
    ext ⟨j, hj⟩
    have hij := hammingInfoPos_symm_eq hl hj
    change hammingSysEncode l hl y j = m ⟨j, hj⟩
    conv_lhs => rw [← hij]
    rw [hammingSysEncode_infoPos]; simp [y, hij]

@[simp]
theorem finrank_hammingShortenedCode (l : ℕ) (hl : 3 ≤ l) :
    Module.finrank (ZMod 2) (hammingShortenedCode l hl) = l - hammingRedundancy l := by
  have hinfo := (isInformationSet_hammingShortenedCode l hl).ncard_eq_finrank
  rw [Set.ncard_coe_finset, card_hammingInfoFinset hl] at hinfo
  exact hinfo.symm

@[simp]
theorem natCard_hammingShortenedCode (l : ℕ) (hl : 3 ≤ l) :
    Nat.card (hammingShortenedCode l hl) = 2 ^ (l - hammingRedundancy l) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_hammingShortenedCode l hl,
    Nat.card_eq_fintype_card, ZMod.card]

/-- Systematic generator matrix $G(l)$ of `hammingShortenedCode l hl` (`ll. 1323`, `1450`),
indexed by information coordinates `Fin (l - r(l))` and columns `Fin l`. -/
def hammingGeneratorMatrix (l : ℕ) (hl : 3 ≤ l) :
    Matrix (Fin (l - hammingRedundancy l)) (Fin l) (ZMod 2) :=
  Matrix.of fun i j ↦ hammingSysEncode l hl (Pi.single i 1) j

lemma vecMul_hammingGeneratorMatrix {l : ℕ} (hl : 3 ≤ l)
    (y : Fin (l - hammingRedundancy l) → ZMod 2) :
    y ᵥ* hammingGeneratorMatrix l hl = hammingSysEncode l hl y := by
  ext j
  simp only [Matrix.vecMul, dotProduct, hammingGeneratorMatrix, Matrix.of_apply]
  by_cases hj : j ∈ hammingInfoFinset l hl
  · let i₀ := ((hammingInfoFinset l hl).orderIsoOfFin (card_hammingInfoFinset hl)).symm ⟨j, hj⟩
    have hij := hammingInfoPos_symm_eq hl hj
    have hsys := hammingSysEncode_infoPos hl y i₀
    rw [hij] at hsys; rw [hsys]
    have hterm : ∀ i : Fin (l - hammingRedundancy l),
        hammingSysEncode l hl (Pi.single i 1) j =
          (Pi.single (M := fun _ ↦ ZMod 2) i 1) i₀ := fun i ↦ by
      have h := hammingSysEncode_infoPos hl (Pi.single (M := fun _ ↦ ZMod 2) i 1) i₀
      rwa [hij] at h
    simp_rw [hterm]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne (Ne.symm hi)]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i₀))
  · have hj_im : ∃ t, hammingUnitPos l hl t = j := by simpa [hammingInfoFinset] using hj
    rcases hj_im with ⟨t, rfl⟩
    rw [hammingSysEncode_unitPos]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hammingSysEncode_unitPos]
    have hterm : ∑ i' : Fin (l - hammingRedundancy l),
        (Pi.single (M := fun _ ↦ ZMod 2) i 1) i' *
          (hammingCols l hl (hammingInfoPos l hl i')).1 t =
        (hammingCols l hl (hammingInfoPos l hl i)).1 t := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'; simp [Pi.single_eq_of_ne hi']
      · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
    rw [hterm]

theorem isGeneratorMatrix_hammingGeneratorMatrix (l : ℕ) (hl : 3 ≤ l) :
    (hammingShortenedCode l hl).IsGeneratorMatrix (hammingGeneratorMatrix l hl) := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_def]
  ext x; rw [Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨y, rfl⟩; rw [vecMul_hammingGeneratorMatrix]; exact hammingSysEncode_mem hl y
  · intro hx; refine ⟨fun i ↦ x (hammingInfoPos l hl i), ?_⟩
    rw [vecMul_hammingGeneratorMatrix]; exact (eq_hammingSysEncode_of_mem hl hx).symm

/-- Link between the computable generator `hammingGeneratorMatrix l hl` and TauCeti's
`IsInformationSet.generatorMatrix`. -/
theorem isInformationSet_generatorMatrix_eq_hammingGeneratorMatrix (l : ℕ) (hl : 3 ≤ l) :
    (isInformationSet_hammingShortenedCode l hl).generatorMatrix =
      (hammingGeneratorMatrix l hl).submatrix
        ((hammingInfoFinset l hl).orderIsoOfFin (card_hammingInfoFinset hl)).symm id := by
  have hinfo := isInformationSet_hammingShortenedCode l hl
  refine hinfo.generatorMatrix_eq_of_row_mem_of_submatrix_eq_one
    (fun r ↦ hammingSysEncode_mem hl _) ?_
  ext r₁ r₂
  simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply, hammingGeneratorMatrix,
    Matrix.of_apply]
  have hr2 := hammingInfoPos_symm_eq hl r₂.2
  conv_lhs => rw [← hr2]
  rw [hammingSysEncode_infoPos]; simp [Pi.single_apply, eq_comm]

/-- Computable single-error syndrome decoder for `hammingShortenedCode l hl`. -/
def hammingErrorCorrect (l : ℕ) (hl : 3 ≤ l) (d : Fin l → ZMod 2) : Fin l → ZMod 2 :=
  let s := (hammingShortenedParityMatrix l hl) *ᵥ d
  if s = 0 then d
  else match (List.finRange l).find? (fun j : Fin l ↦ decide ((hammingCols l hl j).1 = s)) with
    | some j => d + Pi.single j 1
    | none => d

private lemma zmodTwo_sub_add_cancel (a b : ZMod 2) : a + b + b = a := by
  fin_cases a <;> fin_cases b <;> rfl

theorem hammingErrorCorrect_eq {l : ℕ} (hl : 3 ≤ l) {c d : Fin l → ZMod 2}
    (hc : c ∈ hammingShortenedCode l hl) (hd : hammingDist c d ≤ 1) :
    hammingErrorCorrect l hl d = c := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with h0 | h1
  · have hcd : c = d := hammingDist_eq_zero.mp h0; subst hcd
    have hs : (hammingShortenedParityMatrix l hl) *ᵥ c = 0 := by
      rwa [hammingShortenedCode_def, Matrix.mem_checkedBy_iff] at hc
    simp [hammingErrorCorrect, hs]
  · obtain ⟨j, hj⟩ := (TauCeti.hammingDist_eq_one_iff_exists_single c d).mp h1
    have hsc : (hammingShortenedParityMatrix l hl) *ᵥ c = 0 := by
      rwa [hammingShortenedCode_def, Matrix.mem_checkedBy_iff] at hc
    have hs : (hammingShortenedParityMatrix l hl) *ᵥ d = (hammingCols l hl j).1 := by
      rw [hj, Matrix.mulVec_add, hsc, zero_add]
      ext t; simp only [Matrix.mulVec, dotProduct, hammingShortenedParityMatrix, Matrix.of_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [Pi.single_eq_of_ne hj']
      · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
    have hsnz : (hammingShortenedParityMatrix l hl) *ᵥ d ≠ 0 := hs ▸ (hammingCols l hl j).2
    have hfind : (List.finRange l).find? (fun k : Fin l ↦
        decide ((hammingCols l hl k).1 = (hammingShortenedParityMatrix l hl) *ᵥ d)) = some j := by
      cases hres : (List.finRange l).find? (fun k : Fin l ↦
          decide ((hammingCols l hl k).1 = (hammingShortenedParityMatrix l hl) *ᵥ d)) with
      | none =>
        exfalso; have hf := List.find?_eq_none.mp hres j (List.mem_finRange j); simp [hs] at hf
      | some k =>
        have hk := List.find?_some hres
        simp only [decide_eq_true_eq] at hk
        exact congrArg some ((hammingCols l hl).injective (TauCeti.NonzeroBitVec.ext (hk.trans hs)))
    simp only [hammingErrorCorrect, hsnz, ↓reduceIte, hfind]
    rw [hj]
    ext i; exact zmodTwo_sub_add_cancel _ _

end HammingShortened

end Papers.arxiv_2602_16406

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Steven E. Landsburg, "Some Integer Sequences Arising From Game Theory", arXiv:2607.17102v1 (2026),
https://arxiv.org/abs/2607.17102. Original paper copyright (c) 2026 Steven E. Landsburg, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2607_17102/README.md. -/

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Papers.arxiv_2607_17102.Defs

import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring

/-!
# Box-Labeling Bijection and Explicit Double-Sum Formula (`arXiv:2607.17102v1`, Section 1)

Combinatorial formalization of Construction 1.4 and Theorem 1.5 from Section 1 of Steven E.
Landsburg, *Some Integer Sequences Arising From Game Theory* (`arXiv:2607.17102v1`).

To enumerate simple $(i, j)$-protocols with $f$ simultaneous turns `[AB]`, Construction 1.4 forms a
row of $2i + 1$ boxes numbered $1, \dots, 2i + 1$ with even-box set $E = \{2, 4, \dots, 2i\}$:
1. Choose an $(f, r)$-subset $F \subseteq E$ of cardinality $f$ whose complement $E \setminus F$
   breaks into $r$ runs of consecutive even integers, in $\binom{f + 1}{r}\binom{i - f - 1}{r - 1}$
   ways (`card_frSubsets`).
2. Label boxes in $F$ by `[AB]`, boxes in $E \setminus F$ by `[A]`, and the $i - f - r$ forced odd
   boxes sitting directly between consecutive `[A]`-boxes by `[B]`
   (`card_forcedBoxes_of_mem_frSubsets`).
3. Choose $r - i + j$ of the remaining $f + r + 1$ unlabeled odd boxes
   (`card_unlabeledBoxes_of_mem_frSubsets`) to label `[B]` in $\binom{f + r + 1}{r + j - i}$ ways
   (`card_bChoices_of_mem_frSubsets`).
4. Discard the remaining unlabeled odd boxes (`readBoxProtocol`), obtaining a bijection onto simple
   $(i, j)$-protocols (`boxConfigEquivSimpleProtocol`) and yielding the double binomial sum of
   Theorem 1.5 (`tNum_eq_double_sum`).

## Main declarations

- `Papers.«arxiv-2607.17102».extChoose`: extended integer binomial coefficient with convention
  $\binom{-1}{-1} = 1$.
- `Papers.«arxiv-2607.17102».evenBoxes`, `Papers.«arxiv-2607.17102».oddBoxes`,
  `Papers.«arxiv-2607.17102».forcedBoxes`, `Papers.«arxiv-2607.17102».unlabeledBoxes`,
  `Papers.«arxiv-2607.17102».complementRuns`, `Papers.«arxiv-2607.17102».IsFRSubset`,
  `Papers.«arxiv-2607.17102».frSubsets`: $(f, r)$-subsets of $E = \{2, 4, \dots, 2i\}$ and forced
  vs. unlabeled odd boxes.
- `Papers.«arxiv-2607.17102».card_forcedBoxes_of_mem_frSubsets`,
  `Papers.«arxiv-2607.17102».card_unlabeledBoxes_of_mem_frSubsets`,
  `Papers.«arxiv-2607.17102».card_frSubsets`,
  `Papers.«arxiv-2607.17102».card_bChoices_of_mem_frSubsets`: intermediate box counts in
  Construction 1.4.
- `Papers.«arxiv-2607.17102».BoxConfig`, `Papers.«arxiv-2607.17102».readBoxProtocol`,
  `Papers.«arxiv-2607.17102».boxConfigEquivSimpleProtocol`,
  `Papers.«arxiv-2607.17102».card_simpleProtocol_countAB_eq`: box-labeling bijection and per-$f$
  enumeration of simple $(i, j)$-protocols.
- `Papers.«arxiv-2607.17102».tNum_eq_double_sum`: explicit double-sum formula for $t(i, j)$ when
  $j \le i$.

## Source correspondence

All references point to `vercounts-arxiv.tex`:
- Section 1, Construction 1.4 (`lines 116–140`): `evenBoxes`, `oddBoxes`, `forcedBoxes`,
  `unlabeledBoxes`, `complementRuns`, `IsFRSubset`, `frSubsets`, `card_frSubsets`,
  `card_forcedBoxes_of_mem_frSubsets`, `card_unlabeledBoxes_of_mem_frSubsets`,
  `card_bChoices_of_mem_frSubsets`, `BoxConfig`, `readBoxProtocol`, `boxConfigEquivSimpleProtocol`,
  `card_simpleProtocol_countAB_eq`.
- Section 1, Theorem 1.5 (`lines 144–146`, eq. `(1.1)`): `extChoose`, `tNum_eq_double_sum`.
-/

@[expose] public section

namespace Papers.arxiv_2607_17102

/-! ### Extended integer binomial coefficient -/

/-- Extended binomial coefficient on integers with convention $\binom{-1}{-1} = 1$,
$\binom{n}{k} = \mathrm{Nat.choose}\;n\;k$ for $n, k \ge 0$, and $0$ otherwise. -/
def extChoose (n k : ℤ) : ℕ :=
  if n = -1 ∧ k = -1 then 1 else if 0 ≤ n ∧ 0 ≤ k then n.toNat.choose k.toNat else 0

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».extChoose`. -/
theorem extChoose_def (n k : ℤ) :
    extChoose n k =
      if n = -1 ∧ k = -1 then 1 else if 0 ≤ n ∧ 0 ≤ k then n.toNat.choose k.toNat else 0 := rfl

@[simp] theorem extChoose_neg_one_neg_one : extChoose (-1) (-1) = 1 := rfl

@[simp] theorem extChoose_natCast (n k : ℕ) : extChoose n k = n.choose k := by
  simp [extChoose]

private lemma extChoose_of_neg_right {n k : ℤ} (hk : k < 0) (hne : ¬(n = -1 ∧ k = -1)) :
    extChoose n k = 0 := by
  rw [extChoose, ite_eq_right hne, ite_eq_right]; omega

private lemma extChoose_neg_one_right (n : ℤ) :
    extChoose n (-1) = if n = -1 then 1 else 0 := by
  by_cases hn : n = -1
  · subst hn; rfl
  · rw [ite_eq_right hn, extChoose_of_neg_right (by omega) (by omega)]

private lemma extChoose_of_neg_left {n k : ℤ} (hn : n < 0) (hk : 0 ≤ k) : extChoose n k = 0 := by
  rw [extChoose, ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma extChoose_eq_zero_of_lt {n k : ℤ} (hk : 0 ≤ k) (h : n < k) : extChoose n k = 0 := by
  by_cases hn : n < 0
  · exact extChoose_of_neg_left hn hk
  · rw [extChoose, ite_eq_right (by omega), ite_eq_left (⟨by omega, hk⟩ : 0 ≤ n ∧ 0 ≤ k)]
    exact Nat.choose_eq_zero_of_lt (by omega)

/-! ### Even boxes $E = \{2, 4, \dots, 2i\}$, forced odd boxes, and $(f, r)$-subsets -/

/-- The set $E = \{2, 4, \dots, 2i\}$ of even-numbered boxes among $1, \dots, 2i + 1$. -/
def evenBoxes (i : ℕ) : Finset ℕ :=
  (Finset.Icc 1 i).image (fun k ↦ 2 * k)

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».evenBoxes`. -/
theorem evenBoxes_def (i : ℕ) :
    evenBoxes i = (Finset.Icc 1 i).image (fun k ↦ 2 * k) := rfl

@[simp] theorem card_evenBoxes (i : ℕ) : (evenBoxes i).card = i := by
  rw [evenBoxes_def, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Nat.card_Icc]
  omega

@[simp] theorem mem_evenBoxes {i x : ℕ} :
    x ∈ evenBoxes i ↔ ∃ k, 1 ≤ k ∧ k ≤ i ∧ x = 2 * k := by
  simp [evenBoxes, and_assoc, eq_comm]

@[simp] theorem evenBoxes_zero : evenBoxes 0 = ∅ := rfl

/-- Recursive decomposition $E_{i + 1} = \mathrm{insert}\;(2(i + 1))\;E_i$. -/
theorem evenBoxes_succ (i : ℕ) :
    evenBoxes (i + 1) = insert (2 * (i + 1)) (evenBoxes i) := by
  ext x
  simp only [mem_evenBoxes, Finset.mem_insert]
  constructor
  · rintro ⟨k, hk1, hki, rfl⟩
    rcases eq_or_lt_of_le hki with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨k, hk1, by omega, rfl⟩
  · rintro (rfl | ⟨k, hk1, hki, rfl⟩)
    · exact ⟨i + 1, by omega, le_rfl, rfl⟩
    · exact ⟨k, hk1, by omega, rfl⟩

private lemma not_mem_evenBoxes_two_mul_succ (i : ℕ) : 2 * (i + 1) ∉ evenBoxes i := by
  rw [mem_evenBoxes]; rintro ⟨k, _, hki, hk⟩; omega

/-- The set $\{1, 3, \dots, 2i + 1\}$ of odd-numbered boxes among $1, \dots, 2i + 1$. -/
def oddBoxes (i : ℕ) : Finset ℕ :=
  (Finset.range (i + 1)).image (fun k ↦ 2 * k + 1)

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».oddBoxes`. -/
theorem oddBoxes_def (i : ℕ) :
    oddBoxes i = (Finset.range (i + 1)).image (fun k ↦ 2 * k + 1) := rfl

@[simp] theorem card_oddBoxes (i : ℕ) : (oddBoxes i).card = i + 1 := by
  rw [oddBoxes_def, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]

@[simp] theorem mem_oddBoxes {i x : ℕ} :
    x ∈ oddBoxes i ↔ ∃ k ≤ i, x = 2 * k + 1 := by
  simp [oddBoxes, eq_comm]

/-- Recursive decomposition of `oddBoxes (i + 1)`. -/
theorem oddBoxes_succ (i : ℕ) :
    oddBoxes (i + 1) = insert (2 * i + 3) (oddBoxes i) := by
  ext x
  simp only [mem_oddBoxes, Finset.mem_insert]
  constructor
  · rintro ⟨k, hki, rfl⟩
    rcases eq_or_lt_of_le hki with rfl | hlt
    · exact Or.inl (by omega)
    · exact Or.inr ⟨k, by omega, rfl⟩
  · rintro (rfl | ⟨k, hki, rfl⟩)
    · exact ⟨i + 1, le_rfl, by omega⟩
    · exact ⟨k, by omega, rfl⟩

/-- The set of forced odd boxes $2k + 1$ ($1 \le k \le i - 1$) sitting directly between two even
boxes $2k, 2k + 2 \in E \setminus F$ labeled `[A]`. -/
def forcedBoxes (i : ℕ) (F : Finset ℕ) : Finset ℕ :=
  (oddBoxes i).filter fun b ↦
    b - 1 ∈ evenBoxes i \ F ∧ b + 1 ∈ evenBoxes i \ F

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».forcedBoxes`. -/
theorem forcedBoxes_def (i : ℕ) (F : Finset ℕ) :
    forcedBoxes i F =
      (oddBoxes i).filter fun b ↦ b - 1 ∈ evenBoxes i \ F ∧ b + 1 ∈ evenBoxes i \ F := rfl

/-- Every forced box is an odd-numbered box in `oddBoxes i`. -/
theorem forcedBoxes_subset_oddBoxes (i : ℕ) (F : Finset ℕ) :
    forcedBoxes i F ⊆ oddBoxes i :=
  Finset.filter_subset _ _

/-- The unlabeled odd boxes remaining after step 5, namely `oddBoxes i \ forcedBoxes i F`. -/
def unlabeledBoxes (i : ℕ) (F : Finset ℕ) : Finset ℕ :=
  oddBoxes i \ forcedBoxes i F

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».unlabeledBoxes`. -/
theorem unlabeledBoxes_def (i : ℕ) (F : Finset ℕ) :
    unlabeledBoxes i F = oddBoxes i \ forcedBoxes i F := rfl

/-- The number of runs of consecutive even integers in $E \setminus F$, computed by counting
run-starts (elements $x \in E \setminus F$ with $x - 2 \notin E \setminus F$). -/
def complementRuns (i : ℕ) (F : Finset ℕ) : ℕ :=
  ((evenBoxes i \ F).filter fun x ↦ x - 2 ∉ evenBoxes i \ F).card

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».complementRuns`. -/
theorem complementRuns_def (i : ℕ) (F : Finset ℕ) :
    complementRuns i F =
      ((evenBoxes i \ F).filter fun x ↦ x - 2 ∉ evenBoxes i \ F).card := rfl

@[simp] theorem complementRuns_zero (F : Finset ℕ) : complementRuns 0 F = 0 := by
  simp [complementRuns]

/-- Predicate characterizing an $(f, r)$-subset $F \subseteq E = \{2, 4, \dots, 2i\}$:
$F \subseteq E$, $|F| = f$, and $E \setminus F$ has $r$ runs of consecutive even integers. -/
def IsFRSubset (i f r : ℕ) (F : Finset ℕ) : Prop :=
  F ⊆ evenBoxes i ∧ F.card = f ∧ complementRuns i F = r

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».IsFRSubset`. -/
theorem IsFRSubset_def (i f r : ℕ) (F : Finset ℕ) :
    IsFRSubset i f r F = (F ⊆ evenBoxes i ∧ F.card = f ∧ complementRuns i F = r) := rfl

instance instDecidablePredIsFRSubset (i f r : ℕ) : DecidablePred (IsFRSubset i f r) :=
  fun F ↦ by rw [IsFRSubset_def]; infer_instance

/-- The finite set of all $(f, r)$-subsets of $E = \{2, 4, \dots, 2i\}$. -/
def frSubsets (i f r : ℕ) : Finset (Finset ℕ) :=
  ((evenBoxes i).powersetCard f).filter fun F ↦ complementRuns i F = r

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».frSubsets`. -/
theorem frSubsets_def (i f r : ℕ) :
    frSubsets i f r = ((evenBoxes i).powersetCard f).filter fun F ↦ complementRuns i F = r := rfl

@[simp] theorem mem_frSubsets {i f r : ℕ} {F : Finset ℕ} :
    F ∈ frSubsets i f r ↔ IsFRSubset i f r F := by
  simp [frSubsets, IsFRSubset, Finset.mem_powersetCard, and_assoc]

/-! ### Forced-box count, unlabeled-box count, and $(f, r)$-subset cardinality -/

/-- Partition of $E \setminus F$ into run-starts and elements preceded by an adjacent `[A]`-box
yields `complementRuns i F + (forcedBoxes i F).card = (evenBoxes i \ F).card`. -/
theorem complementRuns_add_card_forcedBoxes (i : ℕ) (F : Finset ℕ) :
    complementRuns i F + (forcedBoxes i F).card = (evenBoxes i \ F).card := by
  let S := evenBoxes i \ F
  have hbij : (forcedBoxes i F).card = (S.filter fun x ↦ x - 2 ∈ S).card := by
    refine Finset.card_bij (fun b _ ↦ b + 1) ?_ ?_ ?_
    · intro b hb
      simp only [forcedBoxes, Finset.mem_filter, mem_oddBoxes] at hb
      rcases hb with ⟨⟨k, hki, rfl⟩, hb_prev, hb_next⟩
      simp only [S, Finset.mem_filter]
      exact ⟨hb_next, by simpa [show 2 * k + 1 + 1 - 2 = 2 * k by omega,
        show 2 * k + 1 - 1 = 2 * k by omega] using hb_prev⟩
    · intro b₁ _ b₂ _ h; omega
    · intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_sdiff, mem_evenBoxes] at hx
      rcases hx with ⟨⟨⟨k, hk1, hki, rfl⟩, hxF⟩, ⟨⟨k', hk'1, _, hk'eq⟩, hx2F⟩⟩
      refine ⟨2 * k - 1, ?_, by omega⟩
      simp only [forcedBoxes, Finset.mem_filter, mem_oddBoxes, Finset.mem_sdiff, mem_evenBoxes]
      refine ⟨⟨k - 1, by omega, by omega⟩, ?_, ?_⟩
      · refine ⟨⟨k - 1, by omega, by omega, by omega⟩, ?_⟩
        simpa [show 2 * k - 1 - 1 = 2 * k - 2 by omega] using hx2F
      · refine ⟨⟨k, hk1, hki, by omega⟩, ?_⟩
        simpa [show 2 * k - 1 + 1 = 2 * k by omega] using hxF
  rw [complementRuns_def, hbij, add_comm]
  exact Finset.card_filter_add_card_filter_not (s := S) (fun x ↦ x - 2 ∈ S)

/-- For any $(f, r)$-subset $F$ of $E = \{2, 4, \dots, 2i\}$, $r \le i - f$ and the number of
forced odd boxes is $i - f - r$. -/
theorem card_forcedBoxes_of_mem_frSubsets {i f r : ℕ} {F : Finset ℕ} (hF : F ∈ frSubsets i f r) :
    r ≤ i - f ∧ (forcedBoxes i F).card = i - f - r := by
  rw [mem_frSubsets, IsFRSubset_def] at hF
  rcases hF with ⟨hsub, hcard, hruns⟩
  have hsdiff : (evenBoxes i \ F).card = i - f := by
    rw [Finset.card_sdiff_of_subset hsub, card_evenBoxes, hcard]
  have hsum := complementRuns_add_card_forcedBoxes i F
  rw [hruns, hsdiff] at hsum
  omega

/-- For any $(f, r)$-subset $F$ of $E = \{2, 4, \dots, 2i\}$, the number of unlabeled odd boxes
remaining before step 6 is $f + r + 1$. -/
theorem card_unlabeledBoxes_of_mem_frSubsets {i f r : ℕ} {F : Finset ℕ}
    (hF : F ∈ frSubsets i f r) :
    (unlabeledBoxes i F).card = f + r + 1 := by
  obtain ⟨hsub, hcard, _⟩ := mem_frSubsets.1 hF
  have hf_le : f ≤ i := by
    have h := Finset.card_le_card hsub
    rwa [card_evenBoxes, hcard] at h
  obtain ⟨hr_le, hforced⟩ := card_forcedBoxes_of_mem_frSubsets hF
  rw [unlabeledBoxes_def, Finset.card_sdiff_of_subset (forcedBoxes_subset_oddBoxes i F),
    card_oddBoxes, hforced]
  omega

private lemma complementRuns_insert_last (i : ℕ) (F : Finset ℕ) :
    complementRuns (i + 1) (insert (2 * (i + 1)) F) = complementRuns i F := by
  have hsdiff : evenBoxes (i + 1) \ insert (2 * (i + 1)) F = evenBoxes i \ F := by
    ext x
    simp only [evenBoxes_succ, Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hxi, hnot⟩
      · exact False.elim (hnot (Or.inl rfl))
      · exact ⟨hxi, fun hxF ↦ hnot (Or.inr hxF)⟩
    · rintro ⟨hxi, hxF⟩
      refine ⟨Or.inr hxi, ?_⟩
      rintro (rfl | hmem)
      · exact not_mem_evenBoxes_two_mul_succ i hxi
      · exact hxF hmem
  simp only [complementRuns_def, hsdiff]

private lemma complementRuns_keep_last {i : ℕ} {F : Finset ℕ} (hF : F ⊆ evenBoxes i) :
    complementRuns (i + 1) F =
      if 2 * i ∈ evenBoxes i \ F then complementRuns i F else complementRuns i F + 1 := by
  have hnotF : 2 * (i + 1) ∉ F := fun h ↦ not_mem_evenBoxes_two_mul_succ i (hF h)
  have hsdiff : evenBoxes (i + 1) \ F = insert (2 * (i + 1)) (evenBoxes i \ F) := by
    ext x
    simp only [evenBoxes_succ, Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hxi, hxF⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hxi, hxF⟩
    · rintro (rfl | ⟨hxi, hxF⟩)
      · exact ⟨Or.inl rfl, hnotF⟩
      · exact ⟨Or.inr hxi, hxF⟩
  have hnot_sdiff : 2 * (i + 1) ∉ evenBoxes i \ F := fun h ↦
    not_mem_evenBoxes_two_mul_succ i (Finset.sdiff_subset h)
  have hfilt_congr :
      ((evenBoxes i \ F).filter fun x ↦ x - 2 ∉ insert (2 * (i + 1)) (evenBoxes i \ F)) =
        (evenBoxes i \ F).filter fun x ↦ x - 2 ∉ evenBoxes i \ F := by
    refine Finset.filter_congr fun x hx ↦ ?_
    have hx_mem := mem_evenBoxes.1 (Finset.sdiff_subset hx)
    rcases hx_mem with ⟨k, _, hki, rfl⟩
    simp [show 2 * k - 2 ≠ 2 * (i + 1) by omega]
  rw [complementRuns_def, hsdiff, Finset.filter_insert]
  have hpred : (2 * (i + 1) - 2 ∈ insert (2 * (i + 1)) (evenBoxes i \ F)) ↔
      2 * i ∈ evenBoxes i \ F := by
    simp [show 2 * (i + 1) - 2 = 2 * i by omega, show 2 * i ≠ 2 * (i + 1) by omega]
  by_cases h2i : 2 * i ∈ evenBoxes i \ F
  · rw [ite_eq_left h2i, ite_eq_right (by rw [hpred]; exact not_not.2 h2i), hfilt_congr,
      complementRuns_def]
  · rw [ite_eq_right h2i, ite_eq_left (by rw [hpred]; exact h2i),
      Finset.card_insert_of_notMem (fun hm ↦ hnot_sdiff (Finset.mem_filter.1 hm).1),
      hfilt_congr, complementRuns_def]

private def frSubsetsPrevIn (i f r : ℕ) : Finset (Finset ℕ) :=
  (frSubsets i f r).filter fun F ↦ 2 * i ∈ F

private def frSubsetsPrevOut (i f r : ℕ) : Finset (Finset ℕ) :=
  (frSubsets i f r).filter fun F ↦ 2 * i ∉ F

private lemma card_frSubsets_split (i f r : ℕ) :
    (frSubsetsPrevIn i f r).card + (frSubsetsPrevOut i f r).card = (frSubsets i f r).card :=
  Finset.card_filter_add_card_filter_not (fun F ↦ 2 * i ∈ F)

private lemma frSubsetsPrevIn_zero_right (i r : ℕ) :
    (frSubsetsPrevIn i 0 r).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro F hF
  simp only [frSubsetsPrevIn, Finset.mem_filter, mem_frSubsets, IsFRSubset_def] at hF
  rcases hF with ⟨⟨_, hcard, _⟩, hmem⟩
  rw [Finset.card_eq_zero.1 hcard] at hmem
  exact Finset.notMem_empty _ hmem

private lemma frSubsetsPrevOut_zero_runs {i f : ℕ} (hi : 1 ≤ i) :
    (frSubsetsPrevOut i f 0).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro F hF
  simp only [frSubsetsPrevOut, Finset.mem_filter, mem_frSubsets, IsFRSubset_def] at hF
  rcases hF with ⟨⟨_, _, hruns⟩, hnot⟩
  have hmem_sdiff : 2 * i ∈ evenBoxes i \ F :=
    Finset.mem_sdiff.2 ⟨mem_evenBoxes.2 ⟨i, hi, le_rfl, rfl⟩, hnot⟩
  have hne : (evenBoxes i \ F).Nonempty := ⟨2 * i, hmem_sdiff⟩
  let m := (evenBoxes i \ F).min' hne
  have hm_mem : m ∈ evenBoxes i \ F := Finset.min'_mem _ hne
  have hm_start : m - 2 ∉ evenBoxes i \ F := by
    intro hm2
    have hle : m ≤ m - 2 := Finset.min'_le _ (m - 2) hm2
    rcases mem_evenBoxes.1 (Finset.sdiff_subset hm_mem) with ⟨k, hk1, _, hmeq⟩
    omega
  have hpos : 0 < complementRuns i F :=
    Finset.card_pos.2 ⟨m, Finset.mem_filter.2 ⟨hm_mem, hm_start⟩⟩
  omega

private lemma card_frSubsetsPrevIn_succ (i f r : ℕ) :
    (frSubsetsPrevIn (i + 1) (f + 1) r).card = (frSubsets i f r).card := by
  refine Finset.card_bij (fun F _ ↦ F.erase (2 * (i + 1))) ?_ ?_ ?_
  · intro F hF
    simp only [frSubsetsPrevIn, Finset.mem_filter, mem_frSubsets, IsFRSubset_def] at hF ⊢
    rcases hF with ⟨⟨hsub, hcard, hruns⟩, hmem⟩
    have hsub' : F.erase (2 * (i + 1)) ⊆ evenBoxes i := by
      intro x hx
      rcases Finset.mem_erase.1 hx with ⟨hne, hxF⟩
      rcases Finset.mem_insert.1 (evenBoxes_succ i ▸ hsub hxF) with rfl | hxi
      · exact False.elim (hne rfl)
      · exact hxi
    have hins : insert (2 * (i + 1)) (F.erase (2 * (i + 1))) = F := Finset.insert_erase hmem
    refine ⟨hsub', ?_, ?_⟩
    · have hc := Finset.card_erase_of_mem hmem; omega
    · rw [← complementRuns_insert_last i (F.erase (2 * (i + 1))), hins, hruns]
  · intro F₁ hF₁ F₂ hF₂ heq
    have hm₁ := (Finset.mem_filter.1 hF₁).2
    have hm₂ := (Finset.mem_filter.1 hF₂).2
    rw [← Finset.insert_erase hm₁, ← Finset.insert_erase hm₂, heq]
  · intro G hG
    rcases mem_frSubsets.1 hG with ⟨hsub, hcard, hruns⟩
    have hnot : 2 * (i + 1) ∉ G := fun h ↦ not_mem_evenBoxes_two_mul_succ i (hsub h)
    refine ⟨insert (2 * (i + 1)) G, ?_, Finset.erase_insert hnot⟩
    simp only [frSubsetsPrevIn, Finset.mem_filter, mem_frSubsets, IsFRSubset_def]
    refine ⟨⟨?_, ?_, ?_⟩, Finset.mem_insert_self _ _⟩
    · rw [evenBoxes_succ]; exact Finset.insert_subset_insert _ hsub
    · exact Finset.card_insert_of_notMem hnot ▸ congrArg (· + 1) hcard
    · rw [complementRuns_insert_last i G, hruns]

private lemma card_frSubsetsPrevOut_succ_zero (f r : ℕ) :
    (frSubsetsPrevOut 1 f r).card = if f = 0 ∧ r = 1 then 1 else 0 := by
  by_cases hfr : f = 0 ∧ r = 1
  · rcases hfr with ⟨rfl, rfl⟩
    decide
  · rw [ite_eq_right hfr, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro F hF
    simp only [frSubsetsPrevOut, Finset.mem_filter, mem_frSubsets, IsFRSubset_def] at hF
    rcases hF with ⟨⟨hsub, hcard, hruns⟩, hnot⟩
    have hF_empty : F = ∅ := by
      ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx
      rcases mem_evenBoxes.1 (hsub hx) with ⟨k, hk1, hk1', rfl⟩
      have hk : k = 1 := by omega
      subst hk; exact hnot hx
    subst hF_empty
    have hr1 : complementRuns 1 ∅ = 1 := by decide
    exact hfr ⟨hcard.symm, by omega⟩

private lemma card_frSubsetsPrevOut_succ_succ (i f r : ℕ) :
    (frSubsetsPrevOut (i + 2) f (r + 1)).card =
      (frSubsetsPrevOut (i + 1) f (r + 1)).card + (frSubsetsPrevIn (i + 1) f r).card := by
  let S₁ := (frSubsetsPrevOut (i + 2) f (r + 1)).filter fun F ↦ 2 * (i + 1) ∉ F
  let S₂ := (frSubsetsPrevOut (i + 2) f (r + 1)).filter fun F ↦ 2 * (i + 1) ∈ F
  have hsplit : S₁.card + S₂.card = (frSubsetsPrevOut (i + 2) f (r + 1)).card := by
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not (fun F ↦ 2 * (i + 1) ∈ F)
  have hS₁ : S₁ = frSubsetsPrevOut (i + 1) f (r + 1) := by
    ext F
    simp only [S₁, frSubsetsPrevOut, Finset.mem_filter, mem_frSubsets, IsFRSubset_def]
    constructor
    · rintro ⟨⟨⟨hsub, hcard, hruns⟩, hnot2⟩, hnot1⟩
      have hsub' : F ⊆ evenBoxes (i + 1) := by
        intro x hx
        rcases Finset.mem_insert.1 (evenBoxes_succ (i + 1) ▸ hsub hx) with rfl | hxi
        · exact False.elim (hnot2 hx)
        · exact hxi
      have h2i_sdiff : 2 * (i + 1) ∈ evenBoxes (i + 1) \ F :=
        Finset.mem_sdiff.2 ⟨mem_evenBoxes.2 ⟨i + 1, by omega, le_rfl, rfl⟩, hnot1⟩
      rw [complementRuns_keep_last hsub', ite_eq_left h2i_sdiff] at hruns
      exact ⟨⟨hsub', hcard, hruns⟩, hnot1⟩
    · rintro ⟨⟨hsub', hcard, hruns⟩, hnot1⟩
      have hnot2 : 2 * (i + 2) ∉ F := fun h ↦ not_mem_evenBoxes_two_mul_succ (i + 1) (hsub' h)
      have hsub : F ⊆ evenBoxes (i + 2) :=
        hsub'.trans (evenBoxes_succ (i + 1) ▸ Finset.subset_insert _ _)
      have h2i_sdiff : 2 * (i + 1) ∈ evenBoxes (i + 1) \ F :=
        Finset.mem_sdiff.2 ⟨mem_evenBoxes.2 ⟨i + 1, by omega, le_rfl, rfl⟩, hnot1⟩
      refine ⟨⟨⟨hsub, hcard, ?_⟩, hnot2⟩, hnot1⟩
      rw [complementRuns_keep_last hsub', ite_eq_left h2i_sdiff, hruns]
  have hS₂ : S₂ = frSubsetsPrevIn (i + 1) f r := by
    ext F
    simp only [S₂, frSubsetsPrevOut, frSubsetsPrevIn, Finset.mem_filter, mem_frSubsets,
      IsFRSubset_def]
    constructor
    · rintro ⟨⟨⟨hsub, hcard, hruns⟩, hnot2⟩, hin1⟩
      have hsub' : F ⊆ evenBoxes (i + 1) := by
        intro x hx
        rcases Finset.mem_insert.1 (evenBoxes_succ (i + 1) ▸ hsub hx) with rfl | hxi
        · exact False.elim (hnot2 hx)
        · exact hxi
      have h2i_sdiff : 2 * (i + 1) ∉ evenBoxes (i + 1) \ F := fun hm ↦
        (Finset.mem_sdiff.1 hm).2 hin1
      rw [complementRuns_keep_last hsub', ite_eq_right h2i_sdiff] at hruns
      exact ⟨⟨hsub', hcard, by omega⟩, hin1⟩
    · rintro ⟨⟨hsub', hcard, hruns⟩, hin1⟩
      have hnot2 : 2 * (i + 2) ∉ F := fun h ↦ not_mem_evenBoxes_two_mul_succ (i + 1) (hsub' h)
      have hsub : F ⊆ evenBoxes (i + 2) :=
        hsub'.trans (evenBoxes_succ (i + 1) ▸ Finset.subset_insert _ _)
      have h2i_sdiff : 2 * (i + 1) ∉ evenBoxes (i + 1) \ F := fun hm ↦
        (Finset.mem_sdiff.1 hm).2 hin1
      refine ⟨⟨⟨hsub, hcard, ?_⟩, hnot2⟩, hin1⟩
      rw [complementRuns_keep_last hsub', ite_eq_right h2i_sdiff, hruns]
  rw [← hsplit, hS₁, hS₂]

private lemma extChoose_pascal_int_nat {d : ℤ} (R : ℕ) (h : ¬(d = -1 ∧ R = 0)) :
    extChoose d (R : ℤ) = extChoose (d - 1) (R : ℤ) + extChoose (d - 1) ((R : ℤ) - 1) := by
  by_cases hd : d ≤ 0
  · by_cases hd0 : d = 0
    · subst hd0; rcases R with _ | R
      · decide
      · rw [show ((0 : ℤ) - 1) = -1 by ring, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
          extChoose_natCast 0 (R + 1), extChoose_of_neg_left (by omega) (by omega),
          extChoose_of_neg_left (by omega) (by omega)]; simp
    · rw [extChoose_of_neg_left (by omega) (by omega), extChoose_of_neg_left (by omega) (by omega)]
      rcases R with _ | R
      · rw [Nat.cast_zero, zero_sub, extChoose_neg_one_right, ite_eq_right (by omega)]
      · rw [extChoose_of_neg_left (by omega) (by omega)]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = (m : ℤ) + 1 := ⟨(d - 1).toNat, by omega⟩
    rw [add_sub_cancel_right, show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega]
    rcases R with _ | R
    · rw [Nat.cast_zero, zero_sub, extChoose_neg_one_right, ite_eq_right (by omega),
        show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, extChoose_natCast, extChoose_natCast,
        Nat.choose_zero_right, Nat.choose_zero_right, add_zero]
    · rw [show ((R + 1 : ℕ) : ℤ) - 1 = (R : ℤ) by omega, extChoose_natCast, extChoose_natCast,
        extChoose_natCast, Nat.choose_succ_succ, add_comm]

private lemma card_frSubsetsPrev_pair (i : ℕ) :
    ∀ f r : ℕ,
      (frSubsets i f r).card =
          (f + 1).choose r * extChoose ((i : ℤ) - f - 1) ((r : ℤ) - 1) ∧
        (1 ≤ i → 1 ≤ r → (frSubsetsPrevOut i f r).card =
          f.choose (r - 1) * extChoose ((i : ℤ) - f - 1) ((r : ℤ) - 1)) := by
  induction i using Nat.strongRecOn with
  | ind n ih =>
    intro f r
    rcases n with _ | i
    · refine ⟨?_, fun h _ ↦ by omega⟩
      rcases f with _ | f
      · rcases r with _ | r
        · decide
        · have hemp : frSubsets 0 0 (r + 1) = ∅ := by ext F; simp [frSubsets]
          have hd0 : ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - 1 < 0 := by omega
          rw [hemp, Finset.card_empty, show ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) by omega,
            extChoose_of_neg_left hd0 (by omega), mul_zero]
      · have hemp : frSubsets 0 (f + 1) r = ∅ := by
          ext F
          simp only [frSubsets, evenBoxes_zero, Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hmem, _⟩
          have hc : F.card = f + 1 := (Finset.mem_powersetCard.1 hmem).2
          have hle : F.card ≤ (∅ : Finset ℕ).card :=
            Finset.card_le_card (Finset.mem_powersetCard.1 hmem).1
          rw [Finset.card_empty] at hle; omega
        rw [hemp, Finset.card_empty]
        rcases r with _ | r
        · have hd : ((0 : ℕ) : ℤ) - ((f + 1 : ℕ) : ℤ) - 1 ≠ -1 := by omega
          rw [show ((0 : ℕ) : ℤ) - 1 = -1 by omega, extChoose_neg_one_right,
            ite_eq_right hd, mul_zero]
        · have hd : ((0 : ℕ) : ℤ) - ((f + 1 : ℕ) : ℤ) - 1 < 0 := by omega
          rw [show ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) by omega,
            extChoose_of_neg_left hd (by omega), mul_zero]
    · have hout_pos : ∀ r' : ℕ,
          (frSubsetsPrevOut (i + 1) f (r' + 1)).card =
            f.choose r' * extChoose (((i + 1 : ℕ) : ℤ) - f - 1) (r' : ℤ) := by
        intro r'
        rcases i with _ | i'
        · rw [card_frSubsetsPrevOut_succ_zero]
          rcases f with _ | f'
          · rcases r' with _ | r''
            · decide
            · rw [ite_eq_right (by omega), Nat.choose_zero_succ, zero_mul]
          · have hd : ((1 : ℕ) : ℤ) - ((f' + 1 : ℕ) : ℤ) - 1 < 0 := by omega
            rw [ite_eq_right (by omega), extChoose_of_neg_left hd (by omega), mul_zero]
        · rw [card_frSubsetsPrevOut_succ_succ i' f r',
            (ih (i' + 1) (by omega) f (r' + 1)).2 (by omega) (by omega),
            Nat.add_sub_cancel, show ((r' + 1 : ℕ) : ℤ) - 1 = (r' : ℤ) by omega]
          rcases f with _ | f'
          · rw [frSubsetsPrevIn_zero_right, add_zero]
            rcases r' with _ | r''
            · rw [Nat.choose_zero_right, one_mul,
                show (((i' + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - 1) = ((i' : ℕ) : ℤ) by omega,
                show (((i' + 1 + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - 1) = ((i' + 1 : ℕ) : ℤ) by omega,
                extChoose_natCast, extChoose_natCast,
                Nat.choose_zero_right, Nat.choose_zero_right]
            · simp [Nat.choose_zero_succ]
          · rw [card_frSubsetsPrevIn_succ i' f' r', (ih i' (by omega) f' r').1,
              show (((i' + 1 : ℕ) : ℤ) - ((f' + 1 : ℕ) : ℤ) - 1) =
                (((i' + 1 + 1 : ℕ) : ℤ) - ((f' + 1 : ℕ) : ℤ) - 1) - 1 by omega,
              show ((i' : ℤ) - (f' : ℤ) - 1) =
                (((i' + 1 + 1 : ℕ) : ℤ) - ((f' + 1 : ℕ) : ℤ) - 1) - 1 by omega]
            by_cases hex : (((i' + 1 + 1 : ℕ) : ℤ) - ((f' + 1 : ℕ) : ℤ) - 1) = -1 ∧ r' = 0
            · rcases hex with ⟨hd, rfl⟩
              have hd_neg : (((i' + 1 + 1 : ℕ) : ℤ) - ((f' + 1 : ℕ) : ℤ) - 1) < 0 := by omega
              have hd2_neg : (((i' + 1 + 1 : ℕ) : ℤ) - ((f' + 1 : ℕ) : ℤ) - 1) - 1 < 0 := by omega
              have hne : (((i' + 1 + 1 : ℕ) : ℤ) - ((f' + 1 : ℕ) : ℤ) - 1) - 1 ≠ -1 := by omega
              rw [extChoose_of_neg_left hd_neg (by omega),
                extChoose_of_neg_left hd2_neg (by omega),
                show ((0 : ℕ) : ℤ) - 1 = -1 by omega, extChoose_neg_one_right,
                ite_eq_right hne, mul_zero, add_zero]
            · rw [extChoose_pascal_int_nat r' hex]
              ring
      refine ⟨?_, fun _ hr ↦ ?_⟩
      · rcases r with _ | r'
        · rw [← card_frSubsets_split, frSubsetsPrevOut_zero_runs (by omega), add_zero,
            Nat.choose_zero_right, one_mul, show ((0 : ℕ) : ℤ) - 1 = -1 by omega,
            extChoose_neg_one_right]
          rcases f with _ | f'
          · have hne : (((i + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - 1) ≠ -1 := by omega
            rw [frSubsetsPrevIn_zero_right, ite_eq_right hne]
          · rw [card_frSubsetsPrevIn_succ i f' 0, (ih i (by omega) f' 0).1,
              Nat.choose_zero_right, one_mul, show ((0 : ℕ) : ℤ) - 1 = -1 by omega,
              extChoose_neg_one_right,
              show (((i + 1 : ℕ) : ℤ) - ((f' + 1 : ℕ) : ℤ) - 1) = (i : ℤ) - f' - 1 by omega]
        · rw [← card_frSubsets_split, hout_pos r',
            show ((r' + 1 : ℕ) : ℤ) - 1 = (r' : ℤ) by omega]
          rcases f with _ | f'
          · rw [frSubsetsPrevIn_zero_right, zero_add]
            rcases r' with _ | r''
            · simp
            · rw [Nat.choose_zero_succ, zero_mul,
                Nat.choose_eq_zero_of_lt (by omega : 1 < r'' + 1 + 1), zero_mul]
          · rw [card_frSubsetsPrevIn_succ i f' (r' + 1), (ih i (by omega) f' (r' + 1)).1,
              show ((r' + 1 : ℕ) : ℤ) - 1 = (r' : ℤ) by omega,
              show (((i + 1 : ℕ) : ℤ) - ((f' + 1 : ℕ) : ℤ) - 1) = (i : ℤ) - f' - 1 by omega,
              show f' + 1 + 1 = (f' + 1) + 1 from rfl, Nat.choose_succ_succ (f' + 1) r']
            ring
      · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        simpa only [Nat.add_sub_cancel, show ((r' + 1 : ℕ) : ℤ) - 1 = (r' : ℤ) by omega] using
          hout_pos r'

/-- The number of $(f, r)$-subsets of $E = \{2, 4, \dots, 2i\}$ equals
$\binom{f + 1}{r}\binom{i - f - 1}{r - 1}$ with the convention $\binom{-1}{-1} = 1$. -/
theorem card_frSubsets (i f r : ℕ) :
    (frSubsets i f r).card = (f + 1).choose r * extChoose ((i : ℤ) - f - 1) ((r : ℤ) - 1) :=
  (card_frSubsetsPrev_pair i f r).1

/-- For any $(f, r)$-subset $F \in \mathrm{frSubsets}\;i\;f\;r$, choosing $r + j - i$ of the
$f + r + 1$ unlabeled odd boxes can be done in $\binom{f + r + 1}{r + j - i}$ ways. -/
theorem card_bChoices_of_mem_frSubsets {i f r : ℕ} (j : ℕ) {F : Finset ℕ}
    (hF : F ∈ frSubsets i f r) :
    ((unlabeledBoxes i F).powersetCard (r + j - i)).card = (f + r + 1).choose (r + j - i) := by
  rw [Finset.card_powersetCard, card_unlabeledBoxes_of_mem_frSubsets hF]

/-! ### Box configurations and bijection with simple $(i, j)$-protocols -/

/-- Number of simultaneous turns `.AB` in a stage word `w`. -/
def countAB (w : List ProtocolSymbol) : ℕ := w.count .AB

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».countAB`. -/
theorem countAB_def (w : List ProtocolSymbol) : countAB w = w.count .AB := rfl

@[simp] theorem countAB_nil : countAB [] = 0 := rfl

@[simp] theorem countAB_cons (s : ProtocolSymbol) (w : List ProtocolSymbol) :
    countAB (s :: w) = countAB w + (if s = .AB then 1 else 0) := by
  cases s <;> simp [countAB]

@[simp] theorem countAB_append (u v : List ProtocolSymbol) :
    countAB (u ++ v) = countAB u + countAB v := by
  simp [countAB, List.count_append]

/-- In any stage word, `.AB` can occur at most `countA w` and at most `countB w` times. -/
theorem countAB_le_countA_and_countB :
    ∀ w : List ProtocolSymbol, countAB w ≤ countA w ∧ countAB w ≤ countB w
  | [] => ⟨le_rfl, le_rfl⟩
  | s :: w => by
    obtain ⟨ha, hb⟩ := countAB_le_countA_and_countB w
    cases s <;> simp <;> omega

/-- Complete box-labeling configuration `(F, S)` for move counts `(i, j)`:
- `F ⊆ evenBoxes i`: even boxes labeled `[AB]` (remaining even boxes in `evenBoxes i \ F` are
  labeled `[A]`);
- `S ⊆ unlabeledBoxes i F`: chosen non-forced odd boxes labeled `[B]` (forced odd boxes in
  `forcedBoxes i F` are also labeled `[B]`), such that total `[AB]` plus `[B]` boxes equal `j`. -/
@[ext]
structure BoxConfig (i j : ℕ) where
  /-- Subset $F \subseteq E$ of even boxes labeled `[AB]`. -/
  abSet : Finset ℕ
  /-- Subset $S \subseteq \mathrm{unlabeledBoxes}\;i\;F$ of optional odd boxes labeled `[B]`. -/
  optBSet : Finset ℕ
  /-- `abSet` consists of even-numbered boxes in $\{2, 4, \dots, 2i\}$. -/
  abSet_subset : abSet ⊆ evenBoxes i
  /-- `optBSet` consists of non-forced odd-numbered boxes. -/
  optBSet_subset : optBSet ⊆ unlabeledBoxes i abSet
  /-- Total `[AB]` boxes plus forced and chosen `[B]` boxes equal Bob's move count `j`. -/
  total_b_eq : abSet.card + (forcedBoxes i abSet).card + optBSet.card = j
  deriving DecidableEq

/-- Canonical `Fintype` instance on `BoxConfig i j`. -/
instance instFintypeBoxConfig (i j : ℕ) : Fintype (BoxConfig i j) :=
  Fintype.ofEquiv
    { p : Finset.powerset (evenBoxes i) × Finset.powerset (oddBoxes i) //
        p.2.1 ⊆ unlabeledBoxes i p.1.1 ∧
          p.1.1.card + (forcedBoxes i p.1.1).card + p.2.1.card = j }
    { toFun := fun x ↦
        ⟨x.1.1.1, x.1.2.1, Finset.mem_powerset.1 x.1.1.2, x.2.1, x.2.2⟩
      invFun := fun c ↦
        ⟨(⟨c.abSet, Finset.mem_powerset.2 c.abSet_subset⟩,
          ⟨c.optBSet, Finset.mem_powerset.2
            (c.optBSet_subset.trans Finset.sdiff_subset)⟩),
          c.optBSet_subset, c.total_b_eq⟩
      left_inv := fun _ ↦ by ext <;> rfl
      right_inv := fun _ ↦ by ext <;> rfl }

/-- Read the protocol word from even-box subset `F` and `[B]`-labeled odd boxes `B` starting at
Alice's `a`-th remaining move (`k` even boxes left). -/
def readFrom (a : ℕ) (F B : Finset ℕ) : ℕ → List ProtocolSymbol
  | 0 => if 2 * a + 1 ∈ B then [.B] else []
  | k + 1 =>
      (if 2 * a + 1 ∈ B then [.B] else []) ++
        [if 2 * (a + 1) ∈ F then .AB else .A] ++
        readFrom (a + 1) F B k

/-- Discard all unlabeled boxes from `1, ..., 2i + 1` and read the remaining box labels
left-to-right. -/
def readBoxProtocol {i j : ℕ} (c : BoxConfig i j) : List ProtocolSymbol :=
  readFrom 0 c.abSet (forcedBoxes i c.abSet ∪ c.optBSet) i

/-- Definitional unfolding of `Papers.«arxiv-2607.17102».readBoxProtocol`. -/
theorem readBoxProtocol_def {i j : ℕ} (c : BoxConfig i j) :
    readBoxProtocol c = readFrom 0 c.abSet (forcedBoxes i c.abSet ∪ c.optBSet) i := rfl

/-- Inverse reconstruction of `(abSet, allBSet)` from a stage word `w` starting at Alice-move
offset `a`. -/
def encodeFrom : ℕ → List ProtocolSymbol → Finset ℕ × Finset ℕ
  | _, [] => (∅, ∅)
  | a, .A :: rest => encodeFrom (a + 1) rest
  | a, .AB :: rest =>
      let p := encodeFrom (a + 1) rest
      (insert (2 * (a + 1)) p.1, p.2)
  | a, .B :: rest =>
      let p := encodeFrom a rest
      (p.1, insert (2 * a + 1) p.2)

private lemma isNoAdjacentSolo_cons_not_B {w : List ProtocolSymbol} (hw : IsNoAdjacentSolo w)
    (hB : ∀ rest, w ≠ .B :: rest) : IsNoAdjacentSolo (.B :: w) := by
  cases w with
  | nil => simp
  | cons s rest =>
    cases s with
    | A => exact ⟨by decide, by decide, hw⟩
    | B => exact False.elim (hB rest rfl)
    | AB => exact ⟨by decide, by decide, hw⟩

private lemma readFrom_noAdj (a i : ℕ) (F B : Finset ℕ) :
    ∀ k, a + k = i →
      (∀ m, a ≤ m → m + 2 ≤ i → 2 * (m + 1) ∉ F → 2 * (m + 2) ∉ F → 2 * m + 3 ∈ B) →
      IsNoAdjacentSolo (readFrom a F B k)
  | 0, _, _ => by
    dsimp only [readFrom]
    split_ifs <;> simp
  | k + 1, haki, hforce => by
    dsimp only [readFrom]
    have ih := readFrom_noAdj (a + 1) i F B k (by omega)
      (fun m hm1 hm2 ↦ hforce m (by omega) hm2)
    have htail : IsNoAdjacentSolo
        ([if 2 * (a + 1) ∈ F then ProtocolSymbol.AB else .A] ++ readFrom (a + 1) F B k) := by
      simp only [List.singleton_append]
      by_cases hF1 : 2 * (a + 1) ∈ F
      · rw [ite_eq_left hF1]
        cases hnext : readFrom (a + 1) F B k with
        | nil => simp
        | cons s rest =>
          rw [hnext] at ih
          refine ⟨?_, ?_, ih⟩
          · intro h; cases h.1
          · intro h; cases h.1
      · rw [ite_eq_right hF1]
        cases k with
        | zero =>
          dsimp only [readFrom]
          split_ifs <;> simp
        | succ k' =>
          dsimp only [readFrom] at ih ⊢
          by_cases hBnext : 2 * (a + 1) + 1 ∈ B
          · rw [ite_eq_left hBnext] at ih ⊢
            simp only [List.cons_append] at ih ⊢
            exact ⟨by decide, by decide, ih⟩
          · rw [ite_eq_right hBnext, List.nil_append, List.singleton_append] at ih ⊢
            by_cases hF2 : 2 * (a + 1 + 1) ∈ F
            · rw [ite_eq_left hF2] at ih ⊢
              exact ⟨by decide, by decide, ih⟩
            · exfalso
              have hforced := hforce a le_rfl (by omega) hF1
                (by simpa [show 2 * (a + 2) = 2 * (a + 1 + 1) by omega] using hF2)
              exact hBnext (by simpa [show 2 * a + 3 = 2 * (a + 1) + 1 by omega] using hforced)
    by_cases hBa : 2 * a + 1 ∈ B
    · rw [ite_eq_left hBa, List.singleton_append, List.cons_append]
      refine isNoAdjacentSolo_cons_not_B htail ?_
      intro rest hcontra
      simp only [List.singleton_append, List.cons.injEq] at hcontra
      rcases hcontra with ⟨hhead, _⟩
      by_cases hF1 : 2 * (a + 1) ∈ F
      · rw [ite_eq_left hF1] at hhead; cases hhead
      · rw [ite_eq_right hF1] at hhead; cases hhead
    · rw [ite_eq_right hBa, List.nil_append]
      exact htail

private lemma readFrom_countA (a : ℕ) (F B : Finset ℕ) :
    ∀ k, countA (readFrom a F B k) = k
  | 0 => by dsimp only [readFrom]; split_ifs <;> simp
  | k + 1 => by
    dsimp only [readFrom]
    have ih := readFrom_countA (a + 1) F B k
    split_ifs <;> simp [ih]

private lemma card_range_succ_filter_zero (k : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.range (k + 1)).filter p).card =
      (if p 0 then 1 else 0) + ((Finset.range k).filter fun t ↦ p (t + 1)).card := by
  have hunion : Finset.range (k + 1) = {0} ∪ (Finset.range k).image (· + 1) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
    constructor
    · intro hx
      rcases x with _ | t
      · exact Or.inl rfl
      · exact Or.inr ⟨t, by omega, rfl⟩
    · rintro (rfl | ⟨t, ht, rfl⟩) <;> omega
  have hdisj : Disjoint ({0} : Finset ℕ) ((Finset.range k).image (· + 1)) := by
    simp [Finset.disjoint_singleton_left]
  rw [hunion, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), Finset.filter_singleton]
  have himg : (((Finset.range k).image (· + 1)).filter p) =
      ((Finset.range k).filter fun t ↦ p (t + 1)).image (· + 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨⟨t, ht, hx⟩, hp⟩ ↦ ⟨t, ⟨ht, hx ▸ hp⟩, hx⟩,
      fun ⟨t, ⟨ht, hp⟩, hx⟩ ↦ ⟨⟨t, ht, hx⟩, hx ▸ hp⟩⟩
  rw [himg, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]
  split_ifs <;> simp

private lemma readFrom_countAB (a : ℕ) (F B : Finset ℕ) :
    ∀ k, countAB (readFrom a F B k) =
      ((Finset.range k).filter fun t ↦ 2 * (a + 1 + t) ∈ F).card
  | 0 => by dsimp only [readFrom]; split_ifs <;> simp
  | k + 1 => by
    dsimp only [readFrom]
    have ih := readFrom_countAB (a + 1) F B k
    have hshift := card_range_succ_filter_zero k (fun t ↦ 2 * (a + 1 + t) ∈ F)
    have hcongr : ((Finset.range k).filter fun t ↦ 2 * (a + 1 + (t + 1)) ∈ F) =
        ((Finset.range k).filter fun t ↦ 2 * (a + 1 + 1 + t) ∈ F) := by
      refine Finset.filter_congr fun t _ ↦ ?_
      rw [show a + 1 + (t + 1) = a + 1 + 1 + t by omega]
    rw [hshift, hcongr, add_zero]
    split_ifs <;> simp [ih] <;> omega

private lemma readFrom_countB (a : ℕ) (F B : Finset ℕ) :
    ∀ k, countB (readFrom a F B k) =
      ((Finset.range k).filter fun t ↦ 2 * (a + 1 + t) ∈ F).card +
        ((Finset.range (k + 1)).filter fun t ↦ 2 * (a + t) + 1 ∈ B).card
  | 0 => by
    dsimp only [readFrom]
    simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, zero_add,
      Finset.range_one, Finset.filter_singleton, add_zero]
    split_ifs <;> simp
  | k + 1 => by
    dsimp only [readFrom]
    have ih := readFrom_countB (a + 1) F B k
    have hshiftF := card_range_succ_filter_zero k (fun t ↦ 2 * (a + 1 + t) ∈ F)
    have hcongrF : ((Finset.range k).filter fun t ↦ 2 * (a + 1 + (t + 1)) ∈ F) =
        ((Finset.range k).filter fun t ↦ 2 * (a + 1 + 1 + t) ∈ F) := by
      refine Finset.filter_congr fun t _ ↦ ?_
      rw [show a + 1 + (t + 1) = a + 1 + 1 + t by omega]
    have hshiftB := card_range_succ_filter_zero (k + 1) (fun t ↦ 2 * (a + t) + 1 ∈ B)
    have hcongrB : ((Finset.range (k + 1)).filter fun t ↦ 2 * (a + (t + 1)) + 1 ∈ B) =
        ((Finset.range (k + 1)).filter fun t ↦ 2 * (a + 1 + t) + 1 ∈ B) := by
      refine Finset.filter_congr fun t _ ↦ ?_
      rw [show a + (t + 1) = a + 1 + t by omega]
    rw [hshiftF, hcongrF, show k + 1 + 1 = (k + 1) + 1 from rfl, hshiftB, hcongrB]
    simp only [add_zero]
    split_ifs <;> simp [ih] <;> omega

private lemma card_filter_evenBoxes {i : ℕ} {F : Finset ℕ} (hF : F ⊆ evenBoxes i) :
    ((Finset.range i).filter fun t ↦ 2 * (0 + 1 + t) ∈ F).card = F.card := by
  refine Finset.card_bij (fun t _ ↦ 2 * (t + 1)) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, zero_add] at ht
    simpa [add_comm] using ht.2
  · intro _ _ _ _ h; omega
  · intro x hx
    rcases mem_evenBoxes.1 (hF hx) with ⟨k, hk1, hki, rfl⟩
    refine ⟨k - 1, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range, zero_add]
    exact ⟨by omega, by simpa [show 2 * (1 + (k - 1)) = 2 * k by omega] using hx⟩

private lemma card_filter_oddBoxes {i : ℕ} {B : Finset ℕ} (hB : B ⊆ oddBoxes i) :
    ((Finset.range (i + 1)).filter fun t ↦ 2 * (0 + t) + 1 ∈ B).card = B.card := by
  refine Finset.card_bij (fun t _ ↦ 2 * t + 1) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, zero_add] at ht
    exact ht.2
  · intro _ _ _ _ h; omega
  · intro x hx
    rcases mem_oddBoxes.1 (hB hx) with ⟨k, hki, rfl⟩
    refine ⟨k, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range, zero_add]
    exact ⟨by omega, hx⟩

/-- Reading a `BoxConfig i j` yields a valid simple $(i, j)$-protocol with `c.abSet.card`
occurrences of `.AB`. -/
theorem isSimpleProtocol_readBoxProtocol {i j : ℕ} (c : BoxConfig i j) :
    IsSimpleProtocol i j (readBoxProtocol c) ∧ countAB (readBoxProtocol c) = c.abSet.card := by
  let B := forcedBoxes i c.abSet ∪ c.optBSet
  have hB_sub : B ⊆ oddBoxes i :=
    Finset.union_subset (forcedBoxes_subset_oddBoxes i c.abSet)
      (c.optBSet_subset.trans Finset.sdiff_subset)
  have hdisj : Disjoint (forcedBoxes i c.abSet) c.optBSet :=
    Disjoint.mono_right c.optBSet_subset disjoint_sdiff_self_right
  have hB_card : B.card = (forcedBoxes i c.abSet).card + c.optBSet.card :=
    Finset.card_union_of_disjoint hdisj
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · refine readFrom_noAdj 0 i c.abSet B i (zero_add i) ?_
    intro m _ hm2 hF1 hF2
    refine Finset.mem_union_left _ ?_
    simp only [forcedBoxes, Finset.mem_filter, mem_oddBoxes, Finset.mem_sdiff, mem_evenBoxes]
    refine ⟨⟨m + 1, by omega, by omega⟩, ?_, ?_⟩
    · refine ⟨⟨m + 1, by omega, by omega, by omega⟩, ?_⟩
      simpa [show 2 * m + 3 - 1 = 2 * (m + 1) by omega] using hF1
    · refine ⟨⟨m + 2, by omega, hm2, by omega⟩, ?_⟩
      simpa [show 2 * m + 3 + 1 = 2 * (m + 2) by omega] using hF2
  · exact readFrom_countA 0 c.abSet B i
  · rw [readBoxProtocol_def, readFrom_countB, card_filter_evenBoxes c.abSet_subset,
      card_filter_oddBoxes hB_sub, hB_card, ← add_assoc, c.total_b_eq]
  · rw [readBoxProtocol_def, readFrom_countAB, card_filter_evenBoxes c.abSet_subset]

private lemma encodeFrom_readFrom (F B : Finset ℕ) :
    ∀ k a, encodeFrom a (readFrom a F B k) =
      (F ∩ (Finset.range k).image (fun t ↦ 2 * (a + 1 + t)),
        B ∩ (Finset.range (k + 1)).image (fun t ↦ 2 * (a + t) + 1))
  | 0, a => by
    dsimp only [readFrom]
    simp only [Finset.range_zero, Finset.image_empty, Finset.inter_empty, zero_add,
      Finset.range_one, Finset.image_singleton, add_zero]
    by_cases hBa : 2 * a + 1 ∈ B
    · rw [ite_eq_left hBa]
      dsimp only [encodeFrom]
      refine Prod.ext rfl ?_
      ext x
      simp only [Finset.notMem_empty, Finset.mem_insert, or_false, Finset.mem_inter,
        Finset.mem_singleton]
      exact ⟨fun h ↦ ⟨h ▸ hBa, h⟩, fun h ↦ h.2⟩
    · rw [ite_eq_right hBa]
      dsimp only [encodeFrom]
      refine Prod.ext rfl ?_
      ext x
      simp only [Finset.notMem_empty, Finset.mem_inter, Finset.mem_singleton, false_iff, not_and]
      rintro hx rfl
      exact hBa hx
  | k + 1, a => by
    dsimp only [readFrom]
    have ih := encodeFrom_readFrom F B k (a + 1)
    have hstep : encodeFrom a
        ([if 2 * (a + 1) ∈ F then ProtocolSymbol.AB else .A] ++ readFrom (a + 1) F B k) =
        (if 2 * (a + 1) ∈ F then
            insert (2 * (a + 1)) (encodeFrom (a + 1) (readFrom (a + 1) F B k)).1
          else (encodeFrom (a + 1) (readFrom (a + 1) F B k)).1,
          (encodeFrom (a + 1) (readFrom (a + 1) F B k)).2) := by
      by_cases hF1 : 2 * (a + 1) ∈ F
      · rw [ite_eq_left hF1, ite_eq_left hF1, List.singleton_append]; rfl
      · rw [ite_eq_right hF1, ite_eq_right hF1, List.singleton_append]; rfl
    have hall : encodeFrom a
        ((if 2 * a + 1 ∈ B then [ProtocolSymbol.B] else []) ++
          [if 2 * (a + 1) ∈ F then ProtocolSymbol.AB else .A] ++ readFrom (a + 1) F B k) =
        (if 2 * (a + 1) ∈ F then
            insert (2 * (a + 1)) (encodeFrom (a + 1) (readFrom (a + 1) F B k)).1
          else (encodeFrom (a + 1) (readFrom (a + 1) F B k)).1,
          if 2 * a + 1 ∈ B then
            insert (2 * a + 1) (encodeFrom (a + 1) (readFrom (a + 1) F B k)).2
          else (encodeFrom (a + 1) (readFrom (a + 1) F B k)).2) := by
      rw [List.append_assoc]
      by_cases hBa : 2 * a + 1 ∈ B
      · rw [ite_eq_left hBa, List.singleton_append]
        dsimp only [encodeFrom]
        rw [hstep, ite_eq_left hBa]
      · rw [ite_eq_right hBa, List.nil_append, hstep, ite_eq_right hBa]
    rw [hall, ih]
    refine Prod.ext ?_ ?_
    · ext x
      by_cases hF1 : 2 * (a + 1) ∈ F
      · rw [ite_eq_left hF1]
        simp only [Finset.mem_insert, Finset.mem_inter, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro (rfl | ⟨hxF, t, ht, rfl⟩)
          · exact ⟨hF1, 0, by omega, by omega⟩
          · exact ⟨hxF, t + 1, by omega, by omega⟩
        · rintro ⟨hxF, t, ht, rfl⟩
          rcases t with _ | t'
          · exact Or.inl (by omega)
          · exact Or.inr ⟨hxF, t', by omega, by omega⟩
      · rw [ite_eq_right hF1]
        simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨hxF, t, ht, rfl⟩
          exact ⟨hxF, t + 1, by omega, by omega⟩
        · rintro ⟨hxF, t, ht, rfl⟩
          rcases t with _ | t'
          · exact False.elim (hF1 (by simpa [add_zero] using hxF))
          · exact ⟨hxF, t', by omega, by omega⟩
    · ext x
      by_cases hBa : 2 * a + 1 ∈ B
      · rw [ite_eq_left hBa]
        simp only [Finset.mem_insert, Finset.mem_inter, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro (rfl | ⟨hxB, t, ht, rfl⟩)
          · exact ⟨hBa, 0, by omega, by omega⟩
          · exact ⟨hxB, t + 1, by omega, by omega⟩
        · rintro ⟨hxB, t, ht, rfl⟩
          rcases t with _ | t'
          · exact Or.inl (by omega)
          · exact Or.inr ⟨hxB, t', by omega, by omega⟩
      · rw [ite_eq_right hBa]
        simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨hxB, t, ht, rfl⟩
          exact ⟨hxB, t + 1, by omega, by omega⟩
        · rintro ⟨hxB, t, ht, rfl⟩
          rcases t with _ | t'
          · exact False.elim (hBa (by simpa [add_zero] using hxB))
          · exact ⟨hxB, t', by omega, by omega⟩

private lemma encodeFrom_readFrom_zero {i : ℕ} {F B : Finset ℕ}
    (hF : F ⊆ evenBoxes i) (hB : B ⊆ oddBoxes i) :
    encodeFrom 0 (readFrom 0 F B i) = (F, B) := by
  rw [encodeFrom_readFrom]
  refine Prod.ext ?_ ?_
  · ext x
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_range, zero_add]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, by
      rcases mem_evenBoxes.1 (hF hx) with ⟨k, hk1, hki, rfl⟩
      exact ⟨k - 1, by omega, by omega⟩⟩⟩
  · ext x
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_range, zero_add]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, by
      rcases mem_oddBoxes.1 (hB hx) with ⟨k, hki, rfl⟩
      exact ⟨k, by omega, rfl⟩⟩⟩

private lemma encodeFrom_mem_bounds :
    ∀ (w : List ProtocolSymbol) (a : ℕ),
      (∀ x ∈ (encodeFrom a w).1, ∃ t < countA w, x = 2 * (a + 1 + t)) ∧
      (∀ y ∈ (encodeFrom a w).2, ∃ t < countA w + 1, y = 2 * (a + t) + 1)
  | [], _ => by simp [encodeFrom]
  | .A :: rest, a => by
    obtain ⟨h1, h2⟩ := encodeFrom_mem_bounds rest (a + 1)
    dsimp only [encodeFrom]
    simp only [countA_cons, ProtocolSymbol.hasA_A, ite_true]
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · rcases h1 x hx with ⟨t, ht, rfl⟩
      exact ⟨t + 1, by omega, by omega⟩
    · rcases h2 y hy with ⟨t, ht, rfl⟩
      exact ⟨t + 1, by omega, by omega⟩
  | .AB :: rest, a => by
    obtain ⟨h1, h2⟩ := encodeFrom_mem_bounds rest (a + 1)
    dsimp only [encodeFrom]
    simp only [countA_cons, ProtocolSymbol.hasA_AB, ite_true, Finset.mem_insert]
    refine ⟨?_, fun y hy ↦ ?_⟩
    · rintro x (rfl | hx)
      · exact ⟨0, by omega, by omega⟩
      · rcases h1 x hx with ⟨t, ht, rfl⟩
        exact ⟨t + 1, by omega, by omega⟩
    · rcases h2 y hy with ⟨t, ht, rfl⟩
      exact ⟨t + 1, by omega, by omega⟩
  | .B :: rest, a => by
    obtain ⟨h1, h2⟩ := encodeFrom_mem_bounds rest a
    dsimp only [encodeFrom]
    simp only [countA_cons, ProtocolSymbol.hasA_B, Bool.false_eq_true, ite_false, add_zero,
      Finset.mem_insert]
    refine ⟨h1, ?_⟩
    rintro y (rfl | hy)
    · exact ⟨0, by omega, by omega⟩
    · exact h2 y hy

private lemma readFrom_congr {a : ℕ} {F₁ F₂ B₁ B₂ : Finset ℕ} :
    ∀ k,
      (∀ t < k, (2 * (a + 1 + t) ∈ F₁ ↔ 2 * (a + 1 + t) ∈ F₂)) →
      (∀ t < k + 1, (2 * (a + t) + 1 ∈ B₁ ↔ 2 * (a + t) + 1 ∈ B₂)) →
      readFrom a F₁ B₁ k = readFrom a F₂ B₂ k
  | 0, _, hB => by
    dsimp only [readFrom]
    have h0 := hB 0 (by omega)
    simp only [add_zero] at h0
    by_cases h1 : 2 * a + 1 ∈ B₁
    · rw [ite_eq_left h1, ite_eq_left (h0.1 h1)]
    · rw [ite_eq_right h1, ite_eq_right (fun h2 ↦ h1 (h0.2 h2))]
  | k + 1, hF, hB => by
    dsimp only [readFrom]
    have hB0 := hB 0 (by omega)
    have hF0 := hF 0 (by omega)
    simp only [add_zero] at hB0 hF0
    have hf1 : ∀ t < k, 2 * (a + 1 + 1 + t) ∈ F₁ ↔ 2 * (a + 1 + 1 + t) ∈ F₂ :=
      fun t ht ↦ by
        simpa [show a + 1 + (t + 1) = a + 1 + 1 + t by omega] using hF (t + 1) (by omega)
    have hb1 : ∀ t < k + 1, 2 * (a + 1 + t) + 1 ∈ B₁ ↔ 2 * (a + 1 + t) + 1 ∈ B₂ :=
      fun t ht ↦ by
        simpa [show a + (t + 1) = a + 1 + t by omega] using hB (t + 1) (by omega)
    have ih := readFrom_congr (a := a + 1) (F₁ := F₁) (F₂ := F₂) (B₁ := B₁) (B₂ := B₂) k hf1 hb1
    rw [ih]
    have hb_eq : (if 2 * a + 1 ∈ B₁ then [ProtocolSymbol.B] else []) =
        (if 2 * a + 1 ∈ B₂ then [ProtocolSymbol.B] else []) := by
      by_cases h : 2 * a + 1 ∈ B₁
      · rw [ite_eq_left h, ite_eq_left (hB0.1 h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (hB0.2 h'))]
    have hf_eq : (if 2 * (a + 1) ∈ F₁ then ProtocolSymbol.AB else .A) =
        (if 2 * (a + 1) ∈ F₂ then ProtocolSymbol.AB else .A) := by
      by_cases h : 2 * (a + 1) ∈ F₁
      · rw [ite_eq_left h, ite_eq_left (hF0.1 h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (hF0.2 h'))]
    rw [hb_eq, hf_eq]

private lemma isNoAdjacentSolo_tail :
    ∀ {s : ProtocolSymbol} {rest : List ProtocolSymbol},
      IsNoAdjacentSolo (s :: rest) → IsNoAdjacentSolo rest
  | _, [], _ => trivial
  | _, _ :: _, h => h.2.2

private lemma readFrom_encodeFrom :
    ∀ (w : List ProtocolSymbol), IsNoAdjacentSolo w → ∀ a : ℕ,
      readFrom a (encodeFrom a w).1 (encodeFrom a w).2 (countA w) = w
  | [], _, _ => by
    simp [encodeFrom, readFrom]
  | [s], _, _ => by
    cases s <;> simp [encodeFrom, readFrom]
  | s₁ :: s₂ :: rest, hw, a => by
    rcases hw with ⟨hnotA, hnotB, hw'⟩
    cases s₁ with
    | A =>
      have hcA : countA (.A :: s₂ :: rest) = countA (s₂ :: rest) + 1 := by simp
      dsimp only [encodeFrom]
      rw [hcA]
      have ih := readFrom_encodeFrom (s₂ :: rest) hw' (a + 1)
      obtain ⟨hb1, hb2⟩ := encodeFrom_mem_bounds (s₂ :: rest) (a + 1)
      have hnotB0 : 2 * a + 1 ∉ (encodeFrom (a + 1) (s₂ :: rest)).2 := by
        intro hm; rcases hb2 _ hm with ⟨t, _, heq⟩; omega
      have hnotF0 : 2 * (a + 1) ∉ (encodeFrom (a + 1) (s₂ :: rest)).1 := by
        intro hm; rcases hb1 _ hm with ⟨t, _, heq⟩; omega
      dsimp only [readFrom]
      rw [ite_eq_right hnotB0, ite_eq_right hnotF0, List.nil_append, List.singleton_append, ih]
    | AB =>
      have hcA : countA (.AB :: s₂ :: rest) = countA (s₂ :: rest) + 1 := by simp
      dsimp only [encodeFrom]
      rw [hcA]
      have ih := readFrom_encodeFrom (s₂ :: rest) hw' (a + 1)
      obtain ⟨hb1, hb2⟩ := encodeFrom_mem_bounds (s₂ :: rest) (a + 1)
      have hnotB0 : 2 * a + 1 ∉ (encodeFrom (a + 1) (s₂ :: rest)).2 := by
        intro hm; rcases hb2 _ hm with ⟨t, _, heq⟩; omega
      have hmemF0 : 2 * (a + 1) ∈ insert (2 * (a + 1)) (encodeFrom (a + 1) (s₂ :: rest)).1 :=
        Finset.mem_insert_self _ _
      dsimp only [readFrom]
      rw [ite_eq_right hnotB0, ite_eq_left hmemF0, List.nil_append, List.singleton_append]
      have hcongr : readFrom (a + 1)
          (insert (2 * (a + 1)) (encodeFrom (a + 1) (s₂ :: rest)).1)
          (encodeFrom (a + 1) (s₂ :: rest)).2 (countA (s₂ :: rest)) =
          readFrom (a + 1)
          (encodeFrom (a + 1) (s₂ :: rest)).1
          (encodeFrom (a + 1) (s₂ :: rest)).2 (countA (s₂ :: rest)) := by
        refine readFrom_congr _ (fun t _ ↦ ?_) (fun _ _ ↦ Iff.rfl)
        rw [Finset.mem_insert]
        exact ⟨fun h ↦ h.resolve_left (by omega), Or.inr⟩
      rw [hcongr, ih]
    | B =>
      cases s₂ with
      | B => exact False.elim (hnotB ⟨rfl, rfl⟩)
      | A =>
        have hw'' : IsNoAdjacentSolo rest := isNoAdjacentSolo_tail hw'
        have hcA : countA (.B :: .A :: rest) = countA rest + 1 := by simp
        dsimp only [encodeFrom]
        rw [hcA]
        have ih := readFrom_encodeFrom rest hw'' (a + 1)
        obtain ⟨hb1, _⟩ := encodeFrom_mem_bounds rest (a + 1)
        have hnotF0 : 2 * (a + 1) ∉ (encodeFrom (a + 1) rest).1 := by
          intro hm; rcases hb1 _ hm with ⟨t, _, heq⟩; omega
        dsimp only [readFrom]
        rw [ite_eq_left (Finset.mem_insert_self _ _), ite_eq_right hnotF0,
          List.singleton_append, List.cons_append, List.singleton_append]
        have hcongr : readFrom (a + 1) (encodeFrom (a + 1) rest).1
            (insert (2 * a + 1) (encodeFrom (a + 1) rest).2) (countA rest) =
            readFrom (a + 1) (encodeFrom (a + 1) rest).1
            (encodeFrom (a + 1) rest).2 (countA rest) := by
          refine readFrom_congr _ (fun _ _ ↦ Iff.rfl) (fun t _ ↦ ?_)
          rw [Finset.mem_insert]
          exact ⟨fun h ↦ h.resolve_left (by omega), Or.inr⟩
        rw [hcongr, ih]
      | AB =>
        have hw'' : IsNoAdjacentSolo rest := isNoAdjacentSolo_tail hw'
        have hcA : countA (.B :: .AB :: rest) = countA rest + 1 := by simp
        dsimp only [encodeFrom]
        rw [hcA]
        have ih := readFrom_encodeFrom rest hw'' (a + 1)
        dsimp only [readFrom]
        rw [ite_eq_left (Finset.mem_insert_self _ _), ite_eq_left (Finset.mem_insert_self _ _),
          List.singleton_append, List.cons_append, List.singleton_append]
        have hcongr : readFrom (a + 1)
            (insert (2 * (a + 1)) (encodeFrom (a + 1) rest).1)
            (insert (2 * a + 1) (encodeFrom (a + 1) rest).2) (countA rest) =
            readFrom (a + 1) (encodeFrom (a + 1) rest).1
            (encodeFrom (a + 1) rest).2 (countA rest) := by
          refine readFrom_congr _ (fun t _ ↦ ?_) (fun t _ ↦ ?_)
          · rw [Finset.mem_insert]
            exact ⟨fun h ↦ h.resolve_left (by omega), Or.inr⟩
          · rw [Finset.mem_insert]
            exact ⟨fun h ↦ h.resolve_left (by omega), Or.inr⟩
        rw [hcongr, ih]

private lemma encodeFrom_forced :
    ∀ (w : List ProtocolSymbol), IsNoAdjacentSolo w → ∀ (a m : ℕ),
      a ≤ m → m + 2 ≤ a + countA w →
      2 * (m + 1) ∉ (encodeFrom a w).1 → 2 * (m + 2) ∉ (encodeFrom a w).1 →
      2 * m + 3 ∈ (encodeFrom a w).2
  | [], _, _, _, _, hm2, _, _ => by simp at hm2; omega
  | [s], _, _, _, _, hm2, _, _ => by
    cases s <;> simp at hm2 <;> omega
  | s₁ :: s₂ :: rest, hw, a, m, hm1, hm2, hF1, hF2 => by
    rcases hw with ⟨hnotA, hnotB, hw'⟩
    cases s₁ with
    | B =>
      have hcA : countA (.B :: s₂ :: rest) = countA (s₂ :: rest) := by simp
      rw [hcA] at hm2
      dsimp only [encodeFrom] at hF1 hF2 ⊢
      exact Finset.mem_insert_of_mem
        (encodeFrom_forced (s₂ :: rest) hw' a m hm1 hm2 hF1 hF2)
    | AB =>
      have hcA : countA (.AB :: s₂ :: rest) = countA (s₂ :: rest) + 1 := by simp
      rw [hcA] at hm2
      dsimp only [encodeFrom] at hF1 hF2 ⊢
      have hma : a < m := by
        rcases eq_or_lt_of_le hm1 with rfl | hlt
        · exact False.elim (hF1 (Finset.mem_insert_self _ _))
        · exact hlt
      exact encodeFrom_forced (s₂ :: rest) hw' (a + 1) m (by omega) (by omega)
        (fun h ↦ hF1 (Finset.mem_insert_of_mem h))
        (fun h ↦ hF2 (Finset.mem_insert_of_mem h))
    | A =>
      have hcA : countA (.A :: s₂ :: rest) = countA (s₂ :: rest) + 1 := by simp
      rw [hcA] at hm2
      dsimp only [encodeFrom] at hF1 hF2 ⊢
      rcases eq_or_lt_of_le hm1 with rfl | hlt
      · cases s₂ with
        | A => exact False.elim (hnotA ⟨rfl, rfl⟩)
        | AB =>
          dsimp only [encodeFrom] at hF2
          have hmem : 2 * (a + 2) ∈
              insert (2 * (a + 1 + 1)) (encodeFrom (a + 1 + 1) rest).1 := by
            rw [show 2 * (a + 2) = 2 * (a + 1 + 1) by omega]
            exact Finset.mem_insert_self _ _
          exact False.elim (hF2 hmem)
        | B =>
          dsimp only [encodeFrom]
          rw [show 2 * a + 3 = 2 * (a + 1) + 1 by omega]
          exact Finset.mem_insert_self _ _
      · exact encodeFrom_forced (s₂ :: rest) hw' (a + 1) m (by omega) (by omega) hF1 hF2

private lemma encodeBoxProtocol_forced_subset {i j : ℕ} (p : SimpleProtocol i j) :
    forcedBoxes i (encodeFrom 0 p.1).1 ⊆ (encodeFrom 0 p.1).2 := by
  rcases p with ⟨w, hw, hA, _⟩
  intro y hy
  simp only [forcedBoxes, Finset.mem_filter, mem_oddBoxes, Finset.mem_sdiff, mem_evenBoxes] at hy
  rcases hy with ⟨⟨m, hmi, hy_eq⟩, ⟨⟨k₁, hk₁1, _, hk₁eq⟩, hF1⟩, ⟨⟨k₂, _, hk₂i, hk₂eq⟩, hF2⟩⟩
  have hm1 : k₁ = m := by omega
  have hm2 : k₂ = m + 1 := by omega
  have hy2 : y = 2 * m + 1 := hy_eq
  have h1 : 2 * ((m - 1) + 1) ∉ (encodeFrom 0 w).1 := by
    rwa [show 2 * ((m - 1) + 1) = y - 1 by omega]
  have h2 : 2 * ((m - 1) + 2) ∉ (encodeFrom 0 w).1 := by
    rwa [show 2 * ((m - 1) + 2) = y + 1 by omega]
  have hforced := encodeFrom_forced w hw 0 (m - 1) (by omega) (by omega) h1 h2
  rwa [show 2 * (m - 1) + 3 = y by omega] at hforced

/-- Inverse map sending a simple $(i, j)$-protocol `p` back to its unique `BoxConfig i j`. -/
def encodeBoxProtocol {i j : ℕ} (p : SimpleProtocol i j) : BoxConfig i j where
  abSet := (encodeFrom 0 p.1).1
  optBSet := (encodeFrom 0 p.1).2 \ forcedBoxes i (encodeFrom 0 p.1).1
  abSet_subset := by
    rcases p with ⟨w, _, hA, _⟩
    intro x hx
    rcases (encodeFrom_mem_bounds w 0).1 x hx with ⟨t, ht, rfl⟩
    exact mem_evenBoxes.2 ⟨t + 1, by omega, by omega, by omega⟩
  optBSet_subset := by
    rcases p with ⟨w, _, hA, _⟩
    refine Finset.sdiff_subset_sdiff ?_ (Finset.Subset.refl _)
    intro y hy
    rcases (encodeFrom_mem_bounds w 0).2 y hy with ⟨t, ht, rfl⟩
    exact mem_oddBoxes.2 ⟨t, by omega, by omega⟩
  total_b_eq := by
    have hforced_sub := encodeBoxProtocol_forced_subset p
    rcases p with ⟨w, hw, hA, hB⟩
    dsimp only at hforced_sub ⊢
    have hF_sub : (encodeFrom 0 w).1 ⊆ evenBoxes i := by
      intro x hx
      rcases (encodeFrom_mem_bounds w 0).1 x hx with ⟨t, ht, rfl⟩
      exact mem_evenBoxes.2 ⟨t + 1, by omega, by omega, by omega⟩
    have hB_sub : (encodeFrom 0 w).2 ⊆ oddBoxes i := by
      intro y hy
      rcases (encodeFrom_mem_bounds w 0).2 y hy with ⟨t, ht, rfl⟩
      exact mem_oddBoxes.2 ⟨t, by omega, by omega⟩
    have hread : readFrom 0 (encodeFrom 0 w).1 (encodeFrom 0 w).2 i = w := by
      rw [← hA]; exact readFrom_encodeFrom w hw 0
    have hunion : forcedBoxes i (encodeFrom 0 w).1 ∪
        ((encodeFrom 0 w).2 \ forcedBoxes i (encodeFrom 0 w).1) = (encodeFrom 0 w).2 :=
      Finset.union_sdiff_of_subset hforced_sub
    have hc : (forcedBoxes i (encodeFrom 0 w).1).card +
        ((encodeFrom 0 w).2 \ forcedBoxes i (encodeFrom 0 w).1).card = (encodeFrom 0 w).2.card := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right, hunion]
    have hcntB := readFrom_countB 0 (encodeFrom 0 w).1 (encodeFrom 0 w).2 i
    rw [hread, hB, card_filter_evenBoxes hF_sub, card_filter_oddBoxes hB_sub] at hcntB
    omega

/-- Explicit combinatorial bijection between box-labeling configurations `BoxConfig i j` and
simple $(i, j)$-protocols `SimpleProtocol i j`. -/
def boxConfigEquivSimpleProtocol (i j : ℕ) : BoxConfig i j ≃ SimpleProtocol i j where
  toFun c := ⟨readBoxProtocol c, (isSimpleProtocol_readBoxProtocol c).1⟩
  invFun := encodeBoxProtocol
  left_inv c := by
    let B := forcedBoxes i c.abSet ∪ c.optBSet
    have hB_sub : B ⊆ oddBoxes i :=
      Finset.union_subset (forcedBoxes_subset_oddBoxes i c.abSet)
        (c.optBSet_subset.trans Finset.sdiff_subset)
    have hdisj : Disjoint (forcedBoxes i c.abSet) c.optBSet :=
      Disjoint.mono_right c.optBSet_subset disjoint_sdiff_self_right
    have henc : encodeFrom 0 (readBoxProtocol c) = (c.abSet, B) :=
      encodeFrom_readFrom_zero c.abSet_subset hB_sub
    have henc1 : (encodeFrom 0 (readBoxProtocol c)).1 = c.abSet := congrArg Prod.fst henc
    have henc2 : (encodeFrom 0 (readBoxProtocol c)).2 = B := congrArg Prod.snd henc
    have hsdiff : B \ forcedBoxes i c.abSet = c.optBSet := by
      ext y
      simp only [B, Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hy1 | hy2, hnot⟩
        · exact False.elim (hnot hy1)
        · exact hy2
      · intro hy
        exact ⟨Or.inr hy, Finset.disjoint_right.1 hdisj hy⟩
    apply BoxConfig.ext
    · exact henc1
    · change (encodeFrom 0 (readBoxProtocol c)).2 \
        forcedBoxes i (encodeFrom 0 (readBoxProtocol c)).1 = c.optBSet
      rw [henc1, henc2, hsdiff]
  right_inv p := by
    have hforced_sub := encodeBoxProtocol_forced_subset p
    rcases p with ⟨w, hw, hA, hB⟩
    apply Subtype.ext
    dsimp only [encodeBoxProtocol, readBoxProtocol] at hforced_sub ⊢
    rw [Finset.union_sdiff_of_subset hforced_sub, ← hA]
    exact readFrom_encodeFrom w hw 0

@[simp] theorem countAB_boxConfigEquivSimpleProtocol {i j : ℕ} (c : BoxConfig i j) :
    countAB (boxConfigEquivSimpleProtocol i j c).1 = c.abSet.card :=
  (isSimpleProtocol_readBoxProtocol c).2

/-! ### Per-$f$ protocol count and explicit double-sum formula -/

private lemma frSubsets_eq_empty_of_gt_succ {i f r : ℕ} (hr : f + 1 < r) :
    frSubsets i f r = ∅ := by
  have hc := card_frSubsets i f r
  rw [Nat.choose_eq_zero_of_lt hr, zero_mul] at hc
  exact Finset.card_eq_zero.1 hc

/-- For $j \le i$ and any $f \in \mathbb{N}$, the number of simple $(i, j)$-protocols with exactly
$f$ occurrences of `.AB` equals
$$\sum_{r = i - j}^{\min(f + 1, i - f)}
  \binom{f + 1}{r}\binom{i - f - 1}{r - 1}\binom{f + r + 1}{r + j - i}.$$ -/
theorem card_simpleProtocol_countAB_eq {i j : ℕ} (hji : j ≤ i) (f : ℕ) :
    Fintype.card { p : SimpleProtocol i j // countAB p.1 = f } =
      ∑ r ∈ Finset.Icc (i - j) (min (f + 1) (i - f)),
        (f + 1).choose r * extChoose ((i : ℤ) - f - 1) ((r : ℤ) - 1) *
          (f + r + 1).choose (r + j - i) := by
  have hequiv1 : { c : BoxConfig i j // c.abSet.card = f } ≃
      { p : SimpleProtocol i j // countAB p.1 = f } :=
    { toFun := fun x ↦ ⟨boxConfigEquivSimpleProtocol i j x.1,
        (countAB_boxConfigEquivSimpleProtocol x.1).trans x.2⟩
      invFun := fun y ↦ ⟨(boxConfigEquivSimpleProtocol i j).symm y.1, by
        have h := countAB_boxConfigEquivSimpleProtocol ((boxConfigEquivSimpleProtocol i j).symm y.1)
        rw [(boxConfigEquivSimpleProtocol i j).apply_symm_apply] at h
        exact h.symm.trans y.2⟩
      left_inv := fun x ↦ Subtype.ext ((boxConfigEquivSimpleProtocol i j).symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext ((boxConfigEquivSimpleProtocol i j).apply_symm_apply y.1) }
  rw [← Fintype.card_congr hequiv1]
  let S : Finset ((Finset ℕ) × (Finset ℕ)) :=
    (Finset.Icc (i - j) (min (f + 1) (i - f))).biUnion fun r ↦
      (frSubsets i f r).biUnion fun F ↦
        ((unlabeledBoxes i F).powersetCard (r + j - i)).image fun B ↦ (F, B)
  have hcardS : Fintype.card { c : BoxConfig i j // c.abSet.card = f } = S.card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨c, hc⟩ ↦ ⟨(c.abSet, c.optBSet), ?_⟩
        invFun := fun ⟨p, hp⟩ ↦ ?_
        left_inv := ?_
        right_inv := ?_ }
    · let r := complementRuns i c.abSet
      have hF_mem : c.abSet ∈ frSubsets i f r :=
        mem_frSubsets.2 ⟨c.abSet_subset, hc, rfl⟩
      have hf_le : f ≤ i := by
        have h := Finset.card_le_card c.abSet_subset
        rwa [card_evenBoxes, hc] at h
      obtain ⟨hr_le1, hforced⟩ := card_forcedBoxes_of_mem_frSubsets hF_mem
      have hr_le2 : r ≤ f + 1 := by
        by_contra hlt
        rw [frSubsets_eq_empty_of_gt_succ (by omega)] at hF_mem
        exact Finset.notMem_empty _ hF_mem
      have htot := c.total_b_eq
      rw [hc, hforced] at htot
      have hr_ge : i - j ≤ r := by omega
      have hopt_card : c.optBSet.card = r + j - i := by omega
      simp only [S, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
        Finset.mem_powersetCard]
      exact ⟨r, ⟨hr_ge, le_min hr_le2 hr_le1⟩, c.abSet, hF_mem, c.optBSet,
        ⟨c.optBSet_subset, hopt_card⟩, rfl⟩
    · simp only [S, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
        Finset.mem_powersetCard] at hp
      have hvalid : p.1 ⊆ evenBoxes i ∧ p.2 ⊆ unlabeledBoxes i p.1 ∧
          p.1.card + (forcedBoxes i p.1).card + p.2.card = j ∧ p.1.card = f := by
        rcases hp with ⟨r, ⟨hr_ge, hr_le⟩, F, hF, B, ⟨hB_sub, hB_card⟩, hp_eq⟩
        subst hp_eq
        obtain ⟨hF_sub, hF_card, _⟩ := mem_frSubsets.1 hF
        obtain ⟨hr_le1, hforced⟩ := card_forcedBoxes_of_mem_frSubsets hF
        have hf_le : f ≤ i := by
          have h := Finset.card_le_card hF_sub
          rwa [card_evenBoxes, hF_card] at h
        refine ⟨hF_sub, hB_sub, ?_, hF_card⟩
        rw [hF_card, hforced, hB_card]
        omega
      exact ⟨⟨p.1, p.2, hvalid.1, hvalid.2.1, hvalid.2.2.1⟩, hvalid.2.2.2⟩
    · rintro ⟨c, _⟩; apply Subtype.ext; ext <;> rfl
    · rintro ⟨⟨F, B⟩, _⟩; rfl
  rw [hcardS]
  dsimp only [S]
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.card_biUnion]
    · have hconst : ∀ F ∈ frSubsets i f r,
          (((unlabeledBoxes i F).powersetCard (r + j - i)).image fun B ↦ (F, B)).card =
            (f + r + 1).choose (r + j - i) := by
        intro F hF
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
          card_bChoices_of_mem_frSubsets j hF]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const_nat (fun _ _ ↦ rfl), card_frSubsets]
    · intro F₁ _ F₂ _ hne
      refine Finset.disjoint_left.2 fun x hx₁ hx₂ ↦ hne ?_
      rcases Finset.mem_image.1 hx₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.1 hx₂ with ⟨_, _, heq⟩
      exact (Prod.mk.inj heq).1.symm
  · intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.2 fun x hx₁ hx₂ ↦ hne ?_
    simp only [Finset.mem_biUnion, Finset.mem_image] at hx₁ hx₂
    rcases hx₁ with ⟨F₁, hF₁, B₁, _, rfl⟩
    rcases hx₂ with ⟨F₂, hF₂, B₂, _, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, _⟩
    exact (mem_frSubsets.1 hF₁).2.2.symm.trans (mem_frSubsets.1 hF₂).2.2

/-- Explicit double-sum formula for $t(i, j)$ when $j \le i$:
$$t(i, j) = \sum_{f = 0}^{j} \sum_{r = i - j}^{\min(f + 1, i - f)}
  \binom{f + 1}{r}\binom{i - f - 1}{r - 1}\binom{f + r + 1}{r + j - i},$$
with the convention $\binom{-1}{-1} = 1$ captured by `extChoose`. -/
theorem tNum_eq_double_sum {i j : ℕ} (hji : j ≤ i) :
    tNum i j = ∑ f ∈ Finset.range (j + 1), ∑ r ∈ Finset.Icc (i - j) (min (f + 1) (i - f)),
      (f + 1).choose r * extChoose ((i : ℤ) - f - 1) ((r : ℤ) - 1) *
        (f + r + 1).choose (r + j - i) := by
  simp_rw [← card_simpleProtocol_countAB_eq hji]
  have hpart : Fintype.card (SimpleProtocol i j) =
      ∑ f ∈ Finset.range (j + 1),
        (Finset.univ.filter fun p : SimpleProtocol i j ↦ countAB p.1 = f).card := by
    rw [← Finset.card_univ]
    symm
    refine Finset.card_biUnion (fun f₁ _ f₂ _ hne ↦ Finset.disjoint_left.2 fun p hp₁ hp₂ ↦
      hne ((Finset.mem_filter.1 hp₁).2.symm.trans (Finset.mem_filter.1 hp₂).2)) |>.symm.trans ?_
    refine congrArg Finset.card (Finset.ext fun p ↦ ?_)
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    have h1 := (countAB_le_countA_and_countB p.1).2
    have h2 : countB p.1 = j := p.2.2.2
    exact ⟨countAB p.1, by omega, rfl⟩
  rw [tNum_def, hpart]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Fintype.card_subtype]

end Papers.arxiv_2607_17102


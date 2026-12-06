module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taiwo O. Sangodapo, "Convexity of Picture
   Fuzzy Multisets", arXiv:2603.22383 (v1), https://arxiv.org/abs/2603.22383. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ManyValued.PictureFuzzy.Basic
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Topology.UnitInterval

/-!
# Definitions for Picture Fuzzy Sets and Picture Fuzzy Multisets

This module establishes the foundational definitions and order-theoretic properties for picture
fuzzy sets (`PictureFuzzy.PFS`), crisp and fuzzy multisets, and picture fuzzy multisets
(`PictureFuzzyMultiset`) from Section 2 of Taiwo O. Sangodapo, "Convexity of Picture Fuzzy
Multisets" (`arXiv:2603.22383v1`), building on `PaperLib.Logic.ManyValued.PictureFuzzy.Basic`
and Mathlib's `unitInterval` and `Multiset`.

## Main declarations

- `pfs_eq_iff_le_and_le`, `min_add_min_add_max_le_one`, `pfsIInf_le`, `le_pfsIInf`, `pfsCompl`,
  `pfsConvexComb`, `pfsPointConvexComb`: order, indexed-infimum, complement, and convex
  combination operations on `PictureFuzzy.PFS` (Definitions 2.2, 2.4 and Remark 2.1).
- `crispMultisetCount`, `FuzzyMultiset`, `decreasingSeq`, `decreasingSeq_sorted`: crisp multiset
  counts, fuzzy multisets `X → Multiset I`, and decreasing membership sequences (Definitions
  2.6–2.7).
- `PictureFuzzyMultiset`, `PictureFuzzyMultiset.posCount`, `PictureFuzzyMultiset.neutralCount`,
  `PictureFuzzyMultiset.negCount`, `PictureFuzzyMultiset.layer`, `IsTrimPFMS`,
  `instPreorderPictureFuzzyMultiset`, `pfmsInter`, `pfmsUnion`, `pfmsIInf`: picture fuzzy
  multisets with canonical `(0, 0, 1)` bottom layer padding, trimness, layerwise preorder,
  binary intersection and union, and arbitrary nonempty infimum (Definition 2.8).
-/

public section

namespace Papers.arxiv_2603_22383

open unitInterval PictureFuzzy

section PictureFuzzySetOps

variable {X : Type*}

/-- Mutual inclusion characterization of equality for picture fuzzy sets. -/
theorem pfs_eq_iff_le_and_le {A B : PFS X} : A = B ↔ A ≤ B ∧ B ≤ A :=
  ⟨fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩, fun ⟨h₁, h₂⟩ ↦ le_antisymm h₁ h₂⟩

/-- Pointwise simplex inequality used for binary intersections of picture fuzzy sets. -/
lemma min_add_min_add_max_le_one {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (h₁ : a₁ + b₁ + c₁ ≤ 1) (h₂ : a₂ + b₂ + c₂ ≤ 1) :
    min a₁ a₂ + min b₁ b₂ + max c₁ c₂ ≤ 1 := by
  rcases le_total c₁ c₂ with hc | hc
  · rw [max_eq_right hc]; linarith [min_le_right a₁ a₂, min_le_right b₁ b₂]
  · rw [max_eq_left hc]; linarith [min_le_left a₁ a₂, min_le_left b₁ b₂]

/-- An indexed intersection of picture fuzzy sets is bounded above by each constituent. -/
lemma pfsIInf_le {ι : Sort*} [Nonempty ι] (A : ι → PFS X) (i : ι) : PFS.iInter A ≤ A i := by
  rw [PFS.le_iff]
  intro x
  refine ⟨ciInf_le ⟨(0 : ℝ), by rintro _ ⟨j, rfl⟩; exact (A j).pos_nonneg x⟩ i,
    ciInf_le ⟨(0 : ℝ), by rintro _ ⟨j, rfl⟩; exact (A j).neu_nonneg x⟩ i,
    le_ciSup ⟨(1 : ℝ), by rintro _ ⟨j, rfl⟩; exact (A j).neg_le_one x⟩ i⟩

/-- Universal lower-bound property of indexed intersections of picture fuzzy sets. -/
lemma le_pfsIInf {ι : Sort*} [Nonempty ι] {B : PFS X} {A : ι → PFS X}
    (h : ∀ i, B ≤ A i) : B ≤ PFS.iInter A := by
  rw [PFS.le_iff]
  intro x
  refine ⟨le_ciInf fun i ↦ (h i x).1, le_ciInf fun i ↦ (h i x).2.1,
    ciSup_le fun i ↦ (h i x).2.2⟩

/-- Complement of a picture fuzzy set, swapping positive and negative membership grades. -/
def pfsCompl (A : PFS X) : PFS X where
  pos := A.neg
  neu := A.neu
  neg := A.pos
  pos_nonneg := A.neg_nonneg
  neu_nonneg := A.neu_nonneg
  neg_nonneg := A.pos_nonneg
  pos_add_neu_add_neg_le_one x := by linarith [A.pos_add_neu_add_neg_le_one x]

@[simp, grind =]
lemma pfsCompl_pos (A : PFS X) (x : X) : (pfsCompl A).pos x = A.neg x := by simp only [pfsCompl]

@[simp, grind =]
lemma pfsCompl_neu (A : PFS X) (x : X) : (pfsCompl A).neu x = A.neu x := by simp only [pfsCompl]

@[simp, grind =]
lemma pfsCompl_neg (A : PFS X) (x : X) : (pfsCompl A).neg x = A.pos x := by simp only [pfsCompl]

@[simp, grind =]
lemma pfsCompl_pfsCompl (A : PFS X) : pfsCompl (pfsCompl A) = A := by ext <;> simp

private lemma convexComb_sum_le_one {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} (lam : I)
    (h₁ : a₁ + b₁ + c₁ ≤ 1) (h₂ : a₂ + b₂ + c₂ ≤ 1) :
    ((lam : ℝ) * a₁ + (1 - (lam : ℝ)) * a₂) +
    ((lam : ℝ) * b₁ + (1 - (lam : ℝ)) * b₂) +
    ((lam : ℝ) * c₁ + (1 - (lam : ℝ)) * c₂) ≤ 1 := by
  have ht0 : 0 ≤ (lam : ℝ) := unitInterval.nonneg lam
  have ht1 : 0 ≤ 1 - (lam : ℝ) := unitInterval.one_sub_nonneg lam
  nlinarith

/-- Convex combination of two picture fuzzy sets `A` and `B` at weight `lam` in `[0, 1]`. -/
def pfsConvexComb (A B : PFS X) (lam : I) : PFS X where
  pos x := (lam : ℝ) * A.pos x + (1 - (lam : ℝ)) * B.pos x
  neu x := (lam : ℝ) * A.neu x + (1 - (lam : ℝ)) * B.neu x
  neg x := (lam : ℝ) * A.neg x + (1 - (lam : ℝ)) * B.neg x
  pos_nonneg x := add_nonneg (mul_nonneg (unitInterval.nonneg lam) (A.pos_nonneg x))
    (mul_nonneg (unitInterval.one_sub_nonneg lam) (B.pos_nonneg x))
  neu_nonneg x := add_nonneg (mul_nonneg (unitInterval.nonneg lam) (A.neu_nonneg x))
    (mul_nonneg (unitInterval.one_sub_nonneg lam) (B.neu_nonneg x))
  neg_nonneg x := add_nonneg (mul_nonneg (unitInterval.nonneg lam) (A.neg_nonneg x))
    (mul_nonneg (unitInterval.one_sub_nonneg lam) (B.neg_nonneg x))
  pos_add_neu_add_neg_le_one x :=
    convexComb_sum_le_one lam (A.pos_add_neu_add_neg_le_one x) (B.pos_add_neu_add_neg_le_one x)

@[simp, grind =]
lemma pfsConvexComb_pos (A B : PFS X) (lam : I) (x : X) :
    (pfsConvexComb A B lam).pos x = (lam : ℝ) * A.pos x + (1 - (lam : ℝ)) * B.pos x := by
  simp only [pfsConvexComb]

@[simp, grind =]
lemma pfsConvexComb_neu (A B : PFS X) (lam : I) (x : X) :
    (pfsConvexComb A B lam).neu x = (lam : ℝ) * A.neu x + (1 - (lam : ℝ)) * B.neu x := by
  simp only [pfsConvexComb]

@[simp, grind =]
lemma pfsConvexComb_neg (A B : PFS X) (lam : I) (x : X) :
    (pfsConvexComb A B lam).neg x = (lam : ℝ) * A.neg x + (1 - (lam : ℝ)) * B.neg x := by
  simp only [pfsConvexComb]

/-- Two-point picture convex combination of a picture fuzzy set `A` on `X × X` at weight `lam`
in `[0, 1]`. -/
def pfsPointConvexComb (A : PFS X) (lam : I) : PFS (X × X) where
  pos p := (1 - (lam : ℝ)) * A.pos p.1 + (lam : ℝ) * A.pos p.2
  neu p := (1 - (lam : ℝ)) * A.neu p.1 + (lam : ℝ) * A.neu p.2
  neg p := (1 - (lam : ℝ)) * A.neg p.1 + (lam : ℝ) * A.neg p.2
  pos_nonneg p := add_nonneg (mul_nonneg (unitInterval.one_sub_nonneg lam) (A.pos_nonneg p.1))
    (mul_nonneg (unitInterval.nonneg lam) (A.pos_nonneg p.2))
  neu_nonneg p := add_nonneg (mul_nonneg (unitInterval.one_sub_nonneg lam) (A.neu_nonneg p.1))
    (mul_nonneg (unitInterval.nonneg lam) (A.neu_nonneg p.2))
  neg_nonneg p := add_nonneg (mul_nonneg (unitInterval.one_sub_nonneg lam) (A.neg_nonneg p.1))
    (mul_nonneg (unitInterval.nonneg lam) (A.neg_nonneg p.2))
  pos_add_neu_add_neg_le_one p := by
    have h := convexComb_sum_le_one lam
      (A.pos_add_neu_add_neg_le_one p.2) (A.pos_add_neu_add_neg_le_one p.1)
    linarith

@[simp, grind =]
lemma pfsPointConvexComb_pos (A : PFS X) (lam : I) (p : X × X) :
    (pfsPointConvexComb A lam).pos p =
      (1 - (lam : ℝ)) * A.pos p.1 + (lam : ℝ) * A.pos p.2 := by
  simp only [pfsPointConvexComb]

@[simp, grind =]
lemma pfsPointConvexComb_neu (A : PFS X) (lam : I) (p : X × X) :
    (pfsPointConvexComb A lam).neu p =
      (1 - (lam : ℝ)) * A.neu p.1 + (lam : ℝ) * A.neu p.2 := by
  simp only [pfsPointConvexComb]

@[simp, grind =]
lemma pfsPointConvexComb_neg (A : PFS X) (lam : I) (p : X × X) :
    (pfsPointConvexComb A lam).neg p =
      (1 - (lam : ℝ)) * A.neg p.1 + (lam : ℝ) * A.neg p.2 := by
  simp only [pfsPointConvexComb]

end PictureFuzzySetOps

section CrispAndFuzzyMultisets

variable {X : Type*}

/-- Multiplicity count function of a crisp multiset over `X`. -/
def crispMultisetCount [DecidableEq X] (A : Multiset X) : X → ℕ := fun x ↦ A.count x

@[simp, grind =]
lemma crispMultisetCount_apply [DecidableEq X] (A : Multiset X) (x : X) :
    crispMultisetCount A x = A.count x := by simp only [crispMultisetCount]

/-- Fuzzy multiset on `X`, assigning to each element a crisp multiset of grades in `[0, 1]`. -/
abbrev FuzzyMultiset (X : Type*) := X → Multiset I

/-- Decreasingly ordered membership sequence of a fuzzy multiset at `x : X`. -/
noncomputable def decreasingSeq (f : FuzzyMultiset X) (x : X) : List I := (f x).sort (· ≥ ·)

/-- The decreasing membership sequence of a fuzzy multiset is pairwise non-increasing. -/
lemma decreasingSeq_sorted (f : FuzzyMultiset X) (x : X) :
    (decreasingSeq f x).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort (f x) (· ≥ ·)

end CrispAndFuzzyMultisets

section PictureFuzzyMultisetDefs

variable {C : Type*}

/-- A picture fuzzy multiset over a universe `C`, represented by a non-increasing positive
membership sequence and length-matched neutral and negative membership sequences in `[0, 1]`
whose pointwise sums at each multiplicity index are at most `1`. -/
@[ext]
structure PictureFuzzyMultiset (C : Type*) where
  /-- Non-increasing positive membership sequence at each point `r : C`. -/
  posSeq : C → List I
  /-- Neutral membership sequence at each point `r : C`. -/
  neutralSeq : C → List I
  /-- Negative membership sequence at each point `r : C`. -/
  negSeq : C → List I
  /-- Each positive membership sequence is sorted in non-increasing order. -/
  posSeq_sorted : ∀ r : C, (posSeq r).Pairwise (· ≥ ·)
  /-- Neutral membership sequence has the same length as `posSeq` at every `r : C`. -/
  length_neutral : ∀ r : C, (neutralSeq r).length = (posSeq r).length
  /-- Negative membership sequence has the same length as `posSeq` at every `r : C`. -/
  length_neg : ∀ r : C, (negSeq r).length = (posSeq r).length
  /-- At every `r : C` and index `k`, the three membership grades sum to at most `1`. -/
  sum_le_one : ∀ (r : C) (k : Fin (posSeq r).length),
    ((posSeq r)[k] : ℝ) +
    ((neutralSeq r)[k.cast (length_neutral r).symm] : ℝ) +
    ((negSeq r)[k.cast (length_neg r).symm] : ℝ) ≤ 1

/-- Positive membership count function of a picture fuzzy multiset. -/
def PictureFuzzyMultiset.posCount (D : PictureFuzzyMultiset C) : FuzzyMultiset C :=
  fun r ↦ ↑(D.posSeq r)

/-- Neutral membership count function of a picture fuzzy multiset. -/
def PictureFuzzyMultiset.neutralCount (D : PictureFuzzyMultiset C) : FuzzyMultiset C :=
  fun r ↦ ↑(D.neutralSeq r)

/-- Negative membership count function of a picture fuzzy multiset. -/
def PictureFuzzyMultiset.negCount (D : PictureFuzzyMultiset C) : FuzzyMultiset C :=
  fun r ↦ ↑(D.negSeq r)

@[simp, grind =]
lemma PictureFuzzyMultiset.decreasingSeq_posCount (D : PictureFuzzyMultiset C) (r : C) :
    decreasingSeq D.posCount r = D.posSeq r :=
  (Multiset.coe_eq_coe.mp (Multiset.sort_eq (D.posCount r) (· ≥ ·))).eq_of_pairwise
    (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁) (decreasingSeq_sorted D.posCount r)
    (D.posSeq_sorted r)

private lemma list_getD_of_lt {α : Type*} (l : List α) (k : ℕ) (d : α) (hk : k < l.length) :
    l.getD k d = l[k] := by simp [List.getD, List.getElem?_eq_getElem hk]

private lemma list_getD_of_le {α : Type*} (l : List α) (k : ℕ) (d : α) (hk : l.length ≤ k) :
    l.getD k d = d := by simp [List.getD, List.getElem?_eq_none hk]

private lemma list_ofFn_getD {n : ℕ} (f : Fin n → I) (k : ℕ) (d : I) :
    (List.ofFn f).getD k d = if hk : k < n then f ⟨k, hk⟩ else d := by
  by_cases hk : k < n <;> simp [List.getD, hk]

private lemma list_getD_zero_antitone {l : List I} (hl : l.Pairwise (· ≥ ·))
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : l.getD k₂ 0 ≤ l.getD k₁ 0 := by
  by_cases h2 : k₂ < l.length
  · have h1 : k₁ < l.length := hk.trans_lt h2
    rw [list_getD_of_lt _ _ _ h1, list_getD_of_lt _ _ _ h2]
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact le_rfl
    · exact hl.rel_get_of_lt hlt
  · rw [list_getD_of_le _ _ _ (not_lt.mp h2)]
    exact unitInterval.nonneg _

/-- The `k`-th layer picture fuzzy set of a picture fuzzy multiset, padded beyond the sequence
length with the canonical bottom `(0, 0, 1)`. -/
def PictureFuzzyMultiset.layer (D : PictureFuzzyMultiset C) (k : ℕ) : PFS C where
  pos r := ((D.posSeq r).getD k 0 : ℝ)
  neu r := ((D.neutralSeq r).getD k 0 : ℝ)
  neg r := ((D.negSeq r).getD k 1 : ℝ)
  pos_nonneg r := unitInterval.nonneg _
  neu_nonneg r := unitInterval.nonneg _
  neg_nonneg r := unitInterval.nonneg _
  pos_add_neu_add_neg_le_one r := by
    by_cases hk : k < (D.posSeq r).length
    · have hk1 : k < (D.neutralSeq r).length := (D.length_neutral r).symm ▸ hk
      have hk2 : k < (D.negSeq r).length := (D.length_neg r).symm ▸ hk
      rw [list_getD_of_lt _ _ _ hk, list_getD_of_lt _ _ _ hk1, list_getD_of_lt _ _ _ hk2]
      exact D.sum_le_one r ⟨k, hk⟩
    · have hk1 : (D.neutralSeq r).length ≤ k := (D.length_neutral r).symm ▸ not_lt.mp hk
      have hk2 : (D.negSeq r).length ≤ k := (D.length_neg r).symm ▸ not_lt.mp hk
      rw [list_getD_of_le _ _ _ (not_lt.mp hk), list_getD_of_le _ _ _ hk1,
        list_getD_of_le _ _ _ hk2]
      norm_num

@[simp, grind =]
lemma PictureFuzzyMultiset.layer_pos (D : PictureFuzzyMultiset C) (k : ℕ) (r : C) :
    (D.layer k).pos r = ((D.posSeq r).getD k 0 : ℝ) := by
  exact Eq.refl ((D.posSeq r).getD k 0 : ℝ)

@[simp, grind =]
lemma PictureFuzzyMultiset.layer_neu (D : PictureFuzzyMultiset C) (k : ℕ) (r : C) :
    (D.layer k).neu r = ((D.neutralSeq r).getD k 0 : ℝ) := by
  exact Eq.refl ((D.neutralSeq r).getD k 0 : ℝ)

@[simp, grind =]
lemma PictureFuzzyMultiset.layer_neg (D : PictureFuzzyMultiset C) (k : ℕ) (r : C) :
    (D.layer k).neg r = ((D.negSeq r).getD k 1 : ℝ) := by
  exact Eq.refl ((D.negSeq r).getD k 1 : ℝ)

/-- Positive membership grades along layers of a picture fuzzy multiset are antitone in the
layer index `k`. -/
lemma PictureFuzzyMultiset.layer_pos_antitone (D : PictureFuzzyMultiset C) (r : C)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : (D.layer k₂).pos r ≤ (D.layer k₁).pos r := by
  simp only [layer_pos]; exact list_getD_zero_antitone (D.posSeq_sorted r) hk

/-- At any layer index `k` at or beyond the sequence length at `r`, the layer takes the
canonical bottom value `(0, 0, 1)`. -/
lemma PictureFuzzyMultiset.layer_of_ge (D : PictureFuzzyMultiset C) {r : C} {k : ℕ}
    (hk : (D.posSeq r).length ≤ k) :
    (D.layer k).pos r = 0 ∧ (D.layer k).neu r = 0 ∧ (D.layer k).neg r = 1 := by
  have hk1 : (D.neutralSeq r).length ≤ k := (D.length_neutral r).symm ▸ hk
  have hk2 : (D.negSeq r).length ≤ k := (D.length_neg r).symm ▸ hk
  simp only [layer_pos, layer_neu, layer_neg,
    list_getD_of_le _ _ _ hk, list_getD_of_le _ _ _ hk1, list_getD_of_le _ _ _ hk2]
  exact ⟨rfl, rfl, rfl⟩

private lemma list_ext_getD_I {l₁ l₂ : List I} (d : I) (hlen : l₁.length = l₂.length)
    (h : ∀ k : ℕ, (l₁.getD k d : ℝ) = (l₂.getD k d : ℝ)) : l₁ = l₂ := by
  refine List.ext_getElem hlen fun k hk₁ hk₂ ↦ Subtype.ext ?_
  have hk := h k; rwa [list_getD_of_lt _ _ _ hk₁, list_getD_of_lt _ _ _ hk₂] at hk

/-- Two picture fuzzy multisets with equal sequence lengths and identical layers are equal. -/
theorem PictureFuzzyMultiset.ext_layer {D E : PictureFuzzyMultiset C}
    (hlen : ∀ r : C, (D.posSeq r).length = (E.posSeq r).length)
    (hlayer : ∀ k : ℕ, D.layer k = E.layer k) : D = E := by
  refine PictureFuzzyMultiset.ext (funext fun r ↦ ?_) (funext fun r ↦ ?_) (funext fun r ↦ ?_)
  · exact list_ext_getD_I 0 (hlen r) fun k ↦ by
      simpa only [layer_pos] using congrFun (congrArg PFS.pos (hlayer k)) r
  · exact list_ext_getD_I 0
      ((D.length_neutral r).trans ((hlen r).trans (E.length_neutral r).symm))
      fun k ↦ by simpa only [layer_neu] using congrFun (congrArg PFS.neu (hlayer k)) r
  · exact list_ext_getD_I 1
      ((D.length_neg r).trans ((hlen r).trans (E.length_neg r).symm))
      fun k ↦ by simpa only [layer_neg] using congrFun (congrArg PFS.neg (hlayer k)) r

/-- A picture fuzzy multiset is trim if at every point `r` with positive multiplicity length,
its final entry is not the canonical bottom `(0, 0, 1)`. -/
def IsTrimPFMS (D : PictureFuzzyMultiset C) : Prop :=
  ∀ r : C, 0 < (D.posSeq r).length →
    (D.layer ((D.posSeq r).length - 1)).pos r ≠ 0 ∨
    (D.layer ((D.posSeq r).length - 1)).neu r ≠ 0 ∨
    (D.layer ((D.posSeq r).length - 1)).neg r ≠ 1

/-- Characterization of trim picture fuzzy multisets. -/
lemma isTrimPFMS_iff {D : PictureFuzzyMultiset C} :
    IsTrimPFMS D ↔
      ∀ r : C, 0 < (D.posSeq r).length →
        (D.layer ((D.posSeq r).length - 1)).pos r ≠ 0 ∨
        (D.layer ((D.posSeq r).length - 1)).neu r ≠ 0 ∨
        (D.layer ((D.posSeq r).length - 1)).neg r ≠ 1 := by
  simp only [IsTrimPFMS]

/-- Layerwise inclusion preorder on picture fuzzy multisets (`D ≤ E` iff `D.layer k ≤ E.layer k`
for all `k : ℕ`). -/
instance instPreorderPictureFuzzyMultiset : Preorder (PictureFuzzyMultiset C) where
  le D E := ∀ k : ℕ, D.layer k ≤ E.layer k
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ k := (h₁ k).trans (h₂ k)

@[simp, grind =]
lemma pfms_le_iff {D E : PictureFuzzyMultiset C} :
    D ≤ E ↔ ∀ k : ℕ, D.layer k ≤ E.layer k :=
  Iff.rfl

/-- Mutual layerwise inclusion holds if and only if all corresponding layers coincide. -/
theorem pfms_le_and_le_iff {D E : PictureFuzzyMultiset C} :
    D ≤ E ∧ E ≤ D ↔ ∀ k : ℕ, D.layer k = E.layer k := by
  simp only [pfms_le_iff]
  exact ⟨fun ⟨h₁, h₂⟩ k ↦ le_antisymm (h₁ k) (h₂ k), fun h ↦ ⟨fun k ↦ (h k).le, fun k ↦ (h k).ge⟩⟩

/-- If `D` is trim and `D ≤ E` layerwise, then `D` has length at most `E` at every point. -/
lemma IsTrimPFMS.length_le_of_le {D E : PictureFuzzyMultiset C}
    (hD : IsTrimPFMS D) (hle : D ≤ E) (r : C) :
    (D.posSeq r).length ≤ (E.posSeq r).length := by
  by_cases h0 : (D.posSeq r).length = 0
  · omega
  · have hpos : 0 < (D.posSeq r).length := Nat.pos_of_ne_zero h0
    by_contra! hlt
    have hk : (E.posSeq r).length ≤ (D.posSeq r).length - 1 := Nat.le_pred_of_lt hlt
    obtain ⟨hE1, hE2, hE3⟩ := E.layer_of_ge hk
    have hlayer := (PFS.le_iff.mp (pfms_le_iff.mp hle ((D.posSeq r).length - 1))) r
    have hp : (D.layer ((D.posSeq r).length - 1)).pos r = 0 :=
      le_antisymm (hlayer.1.trans_eq hE1) ((D.layer _).pos_nonneg r)
    have hn : (D.layer ((D.posSeq r).length - 1)).neu r = 0 :=
      le_antisymm (hlayer.2.1.trans_eq hE2) ((D.layer _).neu_nonneg r)
    have hg : (D.layer ((D.posSeq r).length - 1)).neg r = 1 :=
      le_antisymm ((D.layer _).neg_le_one r) (hE3.symm.trans_le hlayer.2.2)
    rcases isTrimPFMS_iff.mp hD r hpos with h | h | h <;> exact h (by assumption)

/-- Antisymmetry of the layerwise preorder on trim picture fuzzy multisets. -/
theorem IsTrimPFMS.eq_of_le_of_le {D E : PictureFuzzyMultiset C}
    (hD : IsTrimPFMS D) (hE : IsTrimPFMS E) (hDE : D ≤ E) (hED : E ≤ D) : D = E :=
  PictureFuzzyMultiset.ext_layer
    (fun r ↦ le_antisymm (hD.length_le_of_le hDE r) (hE.length_le_of_le hED r))
    (pfms_le_and_le_iff.mp ⟨hDE, hED⟩)

private def pfmsOfLayers (len : C → ℕ) (layerFn : ℕ → PFS C)
    (hanti : ∀ r : C, ∀ {i j : ℕ}, i ≤ j → (layerFn j).pos r ≤ (layerFn i).pos r) :
    PictureFuzzyMultiset C where
  posSeq r := List.ofFn fun k : Fin (len r) ↦
    ⟨(layerFn k.1).pos r, (layerFn k.1).pos_nonneg r, (layerFn k.1).pos_le_one r⟩
  neutralSeq r := List.ofFn fun k : Fin (len r) ↦
    ⟨(layerFn k.1).neu r, (layerFn k.1).neu_nonneg r, (layerFn k.1).neu_le_one r⟩
  negSeq r := List.ofFn fun k : Fin (len r) ↦
    ⟨(layerFn k.1).neg r, (layerFn k.1).neg_nonneg r, (layerFn k.1).neg_le_one r⟩
  posSeq_sorted r := by rw [List.pairwise_ofFn]; intro i j hij; exact hanti r hij.le
  length_neutral r := by simp
  length_neg r := by simp
  sum_le_one r k := by
    simp only [Fin.getElem_fin, List.getElem_ofFn]
    exact (layerFn k.1).pos_add_neu_add_neg_le_one r

private lemma pfmsOfLayers_posSeq_length (len : C → ℕ) (layerFn : ℕ → PFS C)
    (hanti : ∀ r : C, ∀ {i j : ℕ}, i ≤ j → (layerFn j).pos r ≤ (layerFn i).pos r) (r : C) :
    ((pfmsOfLayers len layerFn hanti).posSeq r).length = len r := by
  simp [pfmsOfLayers]

private lemma pfmsOfLayers_layer (len : C → ℕ) (layerFn : ℕ → PFS C)
    (hanti : ∀ r : C, ∀ {i j : ℕ}, i ≤ j → (layerFn j).pos r ≤ (layerFn i).pos r)
    (hbot : ∀ r : C, ∀ {k : ℕ}, len r ≤ k →
      (layerFn k).pos r = 0 ∧ (layerFn k).neu r = 0 ∧ (layerFn k).neg r = 1) (k : ℕ) :
    (pfmsOfLayers len layerFn hanti).layer k = layerFn k := by
  ext r <;>
    simp only [PictureFuzzyMultiset.layer_pos, PictureFuzzyMultiset.layer_neu,
      PictureFuzzyMultiset.layer_neg, pfmsOfLayers, list_ofFn_getD] <;>
    split_ifs with hk
  · rfl
  · exact (hbot r (not_lt.mp hk)).1.symm
  · rfl
  · exact (hbot r (not_lt.mp hk)).2.1.symm
  · rfl
  · exact (hbot r (not_lt.mp hk)).2.2.symm

/-- Binary intersection of two picture fuzzy multisets, truncated at the minimum length at each
point. -/
def pfmsInter (D E : PictureFuzzyMultiset C) : PictureFuzzyMultiset C :=
  pfmsOfLayers (fun r ↦ min (D.posSeq r).length (E.posSeq r).length)
    (fun k ↦ (D.layer k).inter (E.layer k))
    fun r _ _ hij ↦ inf_le_inf (D.layer_pos_antitone r hij) (E.layer_pos_antitone r hij)

@[simp, grind =]
lemma pfmsInter_posSeq_length (D E : PictureFuzzyMultiset C) (r : C) :
    ((pfmsInter D E).posSeq r).length = min (D.posSeq r).length (E.posSeq r).length :=
  pfmsOfLayers_posSeq_length _ _ _ r

private lemma pfs_inter_eq_bottom_left {A B : PFS C} {r : C}
    (h : A.pos r = 0 ∧ A.neu r = 0 ∧ A.neg r = 1) :
    (A.inter B).pos r = 0 ∧ (A.inter B).neu r = 0 ∧ (A.inter B).neg r = 1 :=
  ⟨by rw [PFS.pos_inter, h.1, min_eq_left (B.pos_nonneg r)],
   by rw [PFS.neu_inter, h.2.1, min_eq_left (B.neu_nonneg r)],
   by rw [PFS.neg_inter, h.2.2, max_eq_left (B.neg_le_one r)]⟩

@[simp, grind =]
lemma pfmsInter_layer (D E : PictureFuzzyMultiset C) (k : ℕ) :
    (pfmsInter D E).layer k = (D.layer k).inter (E.layer k) := by
  refine pfmsOfLayers_layer _ _ _ (fun r k hk ↦ ?_) k
  rcases min_le_iff.mp hk with h | h
  · exact pfs_inter_eq_bottom_left (D.layer_of_ge h)
  · rw [PFS.inter_comm]; exact pfs_inter_eq_bottom_left (E.layer_of_ge h)

/-- Left projection bound for binary intersection of picture fuzzy multisets. -/
lemma pfmsInter_le_left (D E : PictureFuzzyMultiset C) : pfmsInter D E ≤ D := by
  rw [pfms_le_iff]; intro k; rw [pfmsInter_layer]; exact PFS.inter_le_left (D.layer k) (E.layer k)

/-- Right projection bound for binary intersection of picture fuzzy multisets. -/
lemma pfmsInter_le_right (D E : PictureFuzzyMultiset C) : pfmsInter D E ≤ E := by
  rw [pfms_le_iff]; intro k; rw [pfmsInter_layer]; exact PFS.inter_le_right (D.layer k) (E.layer k)

/-- Universal lower-bound property for binary intersection of picture fuzzy multisets. -/
lemma le_pfmsInter {F D E : PictureFuzzyMultiset C} (hFD : F ≤ D) (hFE : F ≤ E) :
    F ≤ pfmsInter D E := by
  rw [pfms_le_iff]; intro k; rw [pfmsInter_layer]; exact PFS.le_inter (hFD k) (hFE k)

/-- Binary union of two picture fuzzy multisets, taken up to the maximum length at each point. -/
def pfmsUnion (D E : PictureFuzzyMultiset C) : PictureFuzzyMultiset C :=
  pfmsOfLayers (fun r ↦ max (D.posSeq r).length (E.posSeq r).length)
    (fun k ↦ (D.layer k).union (E.layer k))
    fun r _ _ hij ↦ sup_le_sup (D.layer_pos_antitone r hij) (E.layer_pos_antitone r hij)

@[simp, grind =]
lemma pfmsUnion_posSeq_length (D E : PictureFuzzyMultiset C) (r : C) :
    ((pfmsUnion D E).posSeq r).length = max (D.posSeq r).length (E.posSeq r).length :=
  pfmsOfLayers_posSeq_length _ _ _ r

@[simp, grind =]
lemma pfmsUnion_layer (D E : PictureFuzzyMultiset C) (k : ℕ) :
    (pfmsUnion D E).layer k = (D.layer k).union (E.layer k) := by
  refine pfmsOfLayers_layer _ _ _ (fun r k hk ↦ ?_) k
  obtain ⟨h1, h2⟩ := max_le_iff.mp hk
  exact ⟨by rw [PFS.pos_union, (D.layer_of_ge h1).1, (E.layer_of_ge h2).1, max_self],
    by rw [PFS.neu_union, (D.layer_of_ge h1).2.1, (E.layer_of_ge h2).2.1, min_self],
    by rw [PFS.neg_union, (D.layer_of_ge h1).2.2, (E.layer_of_ge h2).2.2, min_self]⟩

/-- Arbitrary nonempty intersection (infimum) of a family of picture fuzzy multisets, truncated
at the minimum length across the family at each point. -/
noncomputable def pfmsIInf {ι : Type*} [Nonempty ι] (D : ι → PictureFuzzyMultiset C) :
    PictureFuzzyMultiset C :=
  pfmsOfLayers (fun r ↦ sInf (Set.range fun i ↦ ((D i).posSeq r).length))
    (fun k ↦ PFS.iInter fun i ↦ (D i).layer k)
    fun r _ _ hij ↦ le_ciInf fun m ↦
      (ciInf_le ⟨(0 : ℝ), by rintro _ ⟨q, rfl⟩; exact ((D q).layer _).pos_nonneg r⟩ m).trans
        ((D m).layer_pos_antitone r hij)

@[simp, grind =]
lemma pfmsIInf_posSeq_length {ι : Type*} [Nonempty ι]
    (D : ι → PictureFuzzyMultiset C) (r : C) :
    ((pfmsIInf D).posSeq r).length = sInf (Set.range fun i ↦ ((D i).posSeq r).length) :=
  pfmsOfLayers_posSeq_length _ _ _ r

@[simp, grind =]
lemma pfmsIInf_layer {ι : Type*} [Nonempty ι] (D : ι → PictureFuzzyMultiset C) (k : ℕ) :
    (pfmsIInf D).layer k = PFS.iInter (fun i ↦ (D i).layer k) := by
  refine pfmsOfLayers_layer _ _ _ (fun r k hk ↦ ?_) k
  obtain ⟨i₀, hi₀⟩ := Nat.sInf_mem (Set.range_nonempty fun i ↦ ((D i).posSeq r).length)
  obtain ⟨hp0, hn0, hg1⟩ := (D i₀).layer_of_ge (hi₀.trans_le hk)
  refine ⟨le_antisymm ((ciInf_le ⟨(0 : ℝ), by rintro _ ⟨i, rfl⟩; exact ((D i).layer k).pos_nonneg r⟩
      i₀).trans_eq hp0) (le_ciInf fun i ↦ ((D i).layer k).pos_nonneg r),
    le_antisymm ((ciInf_le ⟨(0 : ℝ), by rintro _ ⟨i, rfl⟩; exact ((D i).layer k).neu_nonneg r⟩
      i₀).trans_eq hn0) (le_ciInf fun i ↦ ((D i).layer k).neu_nonneg r),
    le_antisymm (ciSup_le fun i ↦ ((D i).layer k).neg_le_one r)
      (hg1.symm.trans_le (le_ciSup ⟨(1 : ℝ), by
        rintro _ ⟨i, rfl⟩; exact ((D i).layer k).neg_le_one r⟩ i₀))⟩

/-- An indexed intersection of picture fuzzy multisets is bounded above by each constituent. -/
lemma pfmsIInf_le {ι : Type*} [Nonempty ι] (D : ι → PictureFuzzyMultiset C) (i : ι) :
    pfmsIInf D ≤ D i := by
  rw [pfms_le_iff]; intro k; rw [pfmsIInf_layer]; exact pfsIInf_le (fun j ↦ (D j).layer k) i

/-- Universal lower-bound property for indexed intersections of picture fuzzy multisets. -/
lemma le_pfmsIInf {ι : Type*} [Nonempty ι] {B : PictureFuzzyMultiset C}
    {D : ι → PictureFuzzyMultiset C} (h : ∀ i, B ≤ D i) : B ≤ pfmsIInf D := by
  rw [pfms_le_iff]; intro k; rw [pfmsIInf_layer]; exact le_pfsIInf fun i ↦ h i k

end PictureFuzzyMultisetDefs

end Papers.arxiv_2603_22383

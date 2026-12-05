module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Steve Jackson, "On regulated
   partitions", arXiv:2603.04693 (arXiv:2603.04693v1), https://arxiv.org/abs/2603.04693v1. Original
   paper copyright (c) 2026 Su Gao, Steve Jackson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Grid.IntRect
public import PaperLib.SetTheory.Descriptive.BernoulliFreePart
public import Mathlib.Analysis.BoxIntegral.Box.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Regulated Partitions

This module defines the fundamental objects of Su Gao and Steve Jackson, *On regulated partitions*
(`arXiv:2603.04693v1`), built directly on canonical `Mathlib` and `PaperLib` carriers:
`BoxIntegral.Box (Fin n)` for $n$-dimensional rectangles in $\mathbb{R}^n$,
`Combinatorics.Grid.GenIntRect n` for $n$-dimensional rectangles in $\mathbb{Z}^n$, and
`Descriptive.addFreePart Bool (Fin n → ℤ)` for the free part $F(2^{\mathbb{Z}^n})$ of the Boolean
Bernoulli shift action.

## Main declarations

- Real rectangles, faces, boundary incidence, and $k$-dimensional rectangles:
  `Papers.arxiv_2603_04693.boxFace`, `Papers.arxiv_2603_04693.boundaryIncidence`,
  `Papers.arxiv_2603_04693.boundaryRankBox`, `Papers.arxiv_2603_04693.unitBox`,
  `Papers.arxiv_2603_04693.IsKDimRect`.
- Regulated covers/partitions of $\mathbb{R}^n$ and locally regulated covers/partitions:
  `Papers.arxiv_2603_04693.HasDiscretenessConst`,
  `Papers.arxiv_2603_04693.IsRegulatedCover`,
  `Papers.arxiv_2603_04693.IsRegulatedPartition`,
  `Papers.arxiv_2603_04693.IsLocallyRegulatedCover`,
  `Papers.arxiv_2603_04693.IsLocallyRegulatedPartition`,
  `Papers.arxiv_2603_04693.IsAbout`,
  `Papers.arxiv_2603_04693.IsBoundaryVec`, `Papers.arxiv_2603_04693.boundaryVecs`,
  `Papers.arxiv_2603_04693.boundaryRank`, `Papers.arxiv_2603_04693.containingBoxes`,
  `Papers.arxiv_2603_04693.partitionNum`, `Papers.arxiv_2603_04693.IsGammaRegulated`,
  `Papers.arxiv_2603_04693.IsMinimalRegulated`,
  `Papers.arxiv_2603_04693.IsOrthogonalRegulated`,
  `Papers.arxiv_2603_04693.IsMinimalAbout`,
  `Papers.arxiv_2603_04693.IsMinimalLocallyRegulated`.
- Integer rectangles, $\mathbb{Z}^n \to \mathbb{R}^n$ cube correspondence, and $\mathbb{Z}^n$-action
  regulated partitions:
  `Papers.arxiv_2603_04693.intPointCube`, `Papers.arxiv_2603_04693.intRectCube`,
  `Papers.arxiv_2603_04693.IsIntRectPartition`,
  `Papers.arxiv_2603_04693.inducedRealPartition`,
  `Papers.arxiv_2603_04693.IsGammaRegulatedInt`,
  `Papers.arxiv_2603_04693.IsMinimalRegulatedInt`,
  `Papers.arxiv_2603_04693.IsOrthogonalRegulatedInt`,
  `Papers.arxiv_2603_04693.IsFreeAddAction`,
  `Papers.arxiv_2603_04693.IsBorelAddAction`,
  `Papers.arxiv_2603_04693.IsContinuousAddAction`,
  `Papers.arxiv_2603_04693.IsActionRegulatedPartition`,
  `Papers.arxiv_2603_04693.orbitIntPartition`,
  `Papers.arxiv_2603_04693.IsClopenRegulatedPartition`,
  `Papers.arxiv_2603_04693.IsBorelRegulatedPartition`,
  `Papers.arxiv_2603_04693.IsNondegenerateActionPartition`,
  `Papers.arxiv_2603_04693.IsGammaRegulatedAction`,
  `Papers.arxiv_2603_04693.IsMinimalActionPartition`,
  `Papers.arxiv_2603_04693.continuousRegNum`, `Papers.arxiv_2603_04693.borelRegNum`,
  `Papers.arxiv_2603_04693.gammaC`, `Papers.arxiv_2603_04693.gammaB`.

## Source correspondence

- `RegulatedPartitions20260304.tex` (`arXiv:2603.04693v1`):
  - Section 2: rectangles, faces, boundary incidence $B_R(x)$, locally regulated
    covers/partitions, partitions about $x$,
    boundary vectors, $\beta_{\mathcal{P}}(x)$, $\nu_{\mathcal{P}}(x)$.
  - Sections 3–5: minimal locally
    regulated partitions about $x$ and on $R$, orthogonal regulated partitions.
  - Sections 6 & 8: `\label{znrn1}`, nondegenerate Borel/clopen regulated partitions,
    and regulation numbers $\gamma_c, \gamma_B$.
-/

public section

namespace Papers.arxiv_2603_04693

open BoxIntegral Set
open Combinatorics.Grid (GenIntRect stdBasisVec)

/-! ### 1. Real $n$-Dimensional Rectangles, Faces, and Boundary Incidence -/

section RealRectangles

variable {n : ℕ}

/-- Membership in the closed box `Box.Icc R` coordinatewise. -/
@[scoped simp] lemma mem_boxIcc_iff {R : Box (Fin n)} {x : Fin n → ℝ} :
    x ∈ Box.Icc R ↔ ∀ i : Fin n, R.lower i ≤ x i ∧ x i ≤ R.upper i := by
  change x ∈ Set.Icc R.lower R.upper ↔ _
  simp [Set.mem_Icc, Pi.le_def, forall_and]

/-- Membership in the open box `Box.Ioo R` coordinatewise. -/
@[scoped simp] lemma mem_boxIoo_iff {R : Box (Fin n)} {x : Fin n → ℝ} :
    x ∈ Box.Ioo R ↔ ∀ i : Fin n, R.lower i < x i ∧ x i < R.upper i := by
  change x ∈ Set.univ.pi (fun i ↦ Set.Ioo (R.lower i) (R.upper i)) ↔ _
  simp [Set.mem_pi]

/-- The topological interior of `Box.Icc R` equals `Box.Ioo R`. -/
@[scoped simp] theorem interior_boxIcc (R : Box (Fin n)) :
    interior (Box.Icc R) = Box.Ioo R := by
  rw [Box.Icc_eq_pi, interior_pi_set (Set.toFinite _)]
  ext x
  simp [interior_Icc]

/-- The topological closure of `Box.Ioo R` equals `Box.Icc R`. -/
@[scoped simp] theorem closure_boxIoo (R : Box (Fin n)) :
    closure (Box.Ioo R) = Box.Icc R := by
  have hIoo : Box.Ioo R = Set.univ.pi fun i ↦ Set.Ioo (R.lower i) (R.upper i) := rfl
  rw [hIoo, closure_pi_set, Box.Icc_eq_pi]
  ext x
  simp only [Set.mem_univ_pi, Set.mem_Icc]
  refine forall_congr' fun i ↦ ?_
  rw [closure_Ioo (R.lower_lt_upper i).ne]
  rfl

/-- The topological frontier of `Box.Icc R` equals `Box.Icc R \ Box.Ioo R`. -/
@[scoped simp] theorem frontier_boxIcc (R : Box (Fin n)) :
    frontier (Box.Icc R) = Box.Icc R \ Box.Ioo R := by
  rw [frontier, (Box.isCompact_Icc R).isClosed.closure_eq, interior_boxIcc]

/-- A point of `Box.Icc R` lies in `frontier (Box.Icc R)` iff some coordinate hits a bound. -/
theorem mem_frontier_boxIcc_iff {R : Box (Fin n)} {x : Fin n → ℝ} :
    x ∈ frontier (Box.Icc R) ↔
      x ∈ Box.Icc R ∧ ∃ i : Fin n, x i = R.lower i ∨ x i = R.upper i := by
  rw [frontier_boxIcc, Set.mem_sdiff, mem_boxIoo_iff]
  constructor
  · rintro ⟨hx, hnot⟩
    refine ⟨hx, ?_⟩
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    have hxi := mem_boxIcc_iff.mp hx i
    by_cases hlt : R.lower i < x i
    · exact ⟨i, Or.inr (le_antisymm hxi.2 (hi hlt))⟩
    · exact ⟨i, Or.inl (le_antisymm (le_of_not_gt hlt) hxi.1)⟩
  · rintro ⟨hx, i, hi | hi⟩
    · refine ⟨hx, fun h ↦ ?_⟩
      linarith [(h i).1]
    · refine ⟨hx, fun h ↦ ?_⟩
      linarith [(h i).2]

/-- The standard unit cube $[-1, 1]^n$ in $\mathbb{R}^n$. -/
def unitBox (n : ℕ) : Box (Fin n) where
  lower := fun _ ↦ -1
  upper := fun _ ↦ 1
  lower_lt_upper := fun _ ↦ by norm_num

lemma unitBox_def (n : ℕ) :
    unitBox n = ⟨fun _ ↦ -1, fun _ ↦ 1, fun _ ↦ by norm_num⟩ := by rfl

@[simp] lemma unitBox_lower (n : ℕ) (i : Fin n) : (unitBox n).lower i = -1 := by rfl

@[simp] lemma unitBox_upper (n : ℕ) (i : Fin n) : (unitBox n).upper i = 1 := by rfl

/-- The $(n-1)$-dimensional face of `R : Box (Fin n)` with normal vector $e_i$ on the lower side
(`b = false`, direction $+e_i$) or upper side (`b = true`, direction $-e_i$). -/
def boxFace (R : Box (Fin n)) (i : Fin n) (b : Bool) : Set (Fin n → ℝ) :=
  {x ∈ Box.Icc R | x i = if b then R.upper i else R.lower i}

lemma boxFace_def (R : Box (Fin n)) (i : Fin n) (b : Bool) :
    boxFace R i b = {x ∈ Box.Icc R | x i = if b then R.upper i else R.lower i} := by rfl

@[simp] lemma mem_boxFace_iff {R : Box (Fin n)} {i : Fin n} {b : Bool} {x : Fin n → ℝ} :
    x ∈ boxFace R i b ↔ x ∈ Box.Icc R ∧ x i = if b then R.upper i else R.lower i := by rfl

/-- The boundary incidence sequence $B_R(x) \in \{0, \pm 1\}^n$ of a point $x \in \mathbb{R}^n$ with
respect to an $n$-dimensional rectangle $R$. -/
noncomputable def boundaryIncidence (R : Box (Fin n)) (x : Fin n → ℝ) (i : Fin n) : ℤ :=
  by classical exact if x i = R.lower i then 1 else if x i = R.upper i then -1 else 0

lemma boundaryIncidence_def (R : Box (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    boundaryIncidence R x i =
      (by classical exact if x i = R.lower i then 1 else if x i = R.upper i then -1 else 0) := by
  rfl

lemma boundaryIncidence_eq_one_iff {R : Box (Fin n)} {x : Fin n → ℝ} {i : Fin n} :
    boundaryIncidence R x i = 1 ↔ x i = R.lower i := by
  classical
  unfold boundaryIncidence
  split_ifs with h₁ h₂ <;> simp [h₁]

lemma boundaryIncidence_eq_neg_one_iff {R : Box (Fin n)} {x : Fin n → ℝ} {i : Fin n} :
    boundaryIncidence R x i = -1 ↔ x i = R.upper i := by
  classical
  unfold boundaryIncidence
  have hne : R.lower i ≠ R.upper i := (R.lower_lt_upper i).ne
  split_ifs with h₁ h₂
  · constructor
    · intro h; norm_num at h
    · intro h; exact absurd (h₁.symm.trans h) hne
  · simp [h₂]
  · simp [h₂]

lemma boundaryIncidence_eq_zero_iff {R : Box (Fin n)} {x : Fin n → ℝ} {i : Fin n} :
    boundaryIncidence R x i = 0 ↔ x i ≠ R.lower i ∧ x i ≠ R.upper i := by
  classical
  unfold boundaryIncidence
  split_ifs with h₁ h₂
  · simp [h₁]
  · simp [h₂]
  · simp [h₁, h₂]

lemma boundaryIncidence_mem_sign (R : Box (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    boundaryIncidence R x i = 0 ∨ boundaryIncidence R x i = 1 ∨ boundaryIncidence R x i = -1 := by
  classical
  unfold boundaryIncidence
  split_ifs <;> simp

/-- Boundary rank $\beta_R(x)$ of a point $x$ with respect to a single box $R$. -/
noncomputable def boundaryRankBox (R : Box (Fin n)) (x : Fin n → ℝ) : ℕ :=
  by classical exact (Finset.univ.filter fun i : Fin n ↦ boundaryIncidence R x i ≠ 0).card

lemma boundaryRankBox_def (R : Box (Fin n)) (x : Fin n → ℝ) :
    boundaryRankBox R x =
      (by classical exact (Finset.univ.filter fun i : Fin n ↦ boundaryIncidence R x i ≠ 0).card) :=
  by rfl

/-- A subset $S \subseteq \mathbb{R}^n$ is a $k$-dimensional rectangle if $S = \prod_i [a_i, b_i]$
with $a_i \le b_i$ for all $i$ and strictly $a_i < b_i$ for exactly $k$ coordinates. -/
def IsKDimRect (k : ℕ) (S : Set (Fin n → ℝ)) : Prop :=
  ∃ (a b : Fin n → ℝ), (∀ i : Fin n, a i ≤ b i) ∧
    (by classical exact (Finset.univ.filter fun i : Fin n ↦ a i < b i).card) = k ∧
    S = Set.Icc a b

lemma isKDimRect_def (k : ℕ) (S : Set (Fin n → ℝ)) :
    IsKDimRect k S =
      (∃ (a b : Fin n → ℝ), (∀ i : Fin n, a i ≤ b i) ∧
        (by classical exact (Finset.univ.filter fun i : Fin n ↦ a i < b i).card) = k ∧
        S = Set.Icc a b) := by
  rfl

theorem isKDimRect_n_iff {S : Set (Fin n → ℝ)} :
    IsKDimRect n S ↔ ∃ R : Box (Fin n), Box.Icc R = S := by
  classical
  constructor
  · rintro ⟨a, b, hle, hcard, rfl⟩
    have hall : Finset.univ.filter (fun i : Fin n ↦ a i < b i) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard)
    have hlt : ∀ i : Fin n, a i < b i := fun i ↦ by
      have hi : i ∈ Finset.univ.filter (fun i : Fin n ↦ a i < b i) := by
        rw [hall]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    exact ⟨⟨a, b, hlt⟩, rfl⟩
  · rintro ⟨R, rfl⟩
    refine ⟨R.lower, R.upper, fun i ↦ (R.lower_lt_upper i).le, ?_, rfl⟩
    have : Finset.univ.filter (fun i : Fin n ↦ R.lower i < R.upper i) = Finset.univ :=
      Finset.filter_eq_self.mpr fun i _ ↦ R.lower_lt_upper i
    rw [this]; simp

/-- Pairwise disjointness of open interiors of two boxes is equivalent to their closed
intersection being either empty or a $k$-dimensional rectangle for some $k < n$. -/
theorem disjoint_boxIoo_iff_inter_empty_or_lt_dim {R₁ R₂ : Box (Fin n)} :
    Disjoint (Box.Ioo R₁) (Box.Ioo R₂) ↔
      Box.Icc R₁ ∩ Box.Icc R₂ = ∅ ∨
        ∃ k < n, IsKDimRect k (Box.Icc R₁ ∩ Box.Icc R₂) := by
  classical
  let a : Fin n → ℝ := fun i ↦ max (R₁.lower i) (R₂.lower i)
  let b : Fin n → ℝ := fun i ↦ min (R₁.upper i) (R₂.upper i)
  have hinter : Box.Icc R₁ ∩ Box.Icc R₂ = Set.Icc a b := by
    ext x
    simp only [Set.mem_inter_iff, mem_boxIcc_iff, Set.mem_Icc, Pi.le_def, a, b,
      max_le_iff, le_min_iff]
    constructor
    · intro h
      exact ⟨fun i ↦ ⟨(h.1 i).1, (h.2 i).1⟩, fun i ↦ ⟨(h.1 i).2, (h.2 i).2⟩⟩
    · intro h
      exact ⟨fun i ↦ ⟨(h.1 i).1, (h.2 i).1⟩, fun i ↦ ⟨(h.1 i).2, (h.2 i).2⟩⟩
  constructor
  · intro hdisj
    by_cases hle : ∀ i : Fin n, a i ≤ b i
    · right
      have hnotall : ¬ ∀ i : Fin n, a i < b i := by
        intro hall
        let x : Fin n → ℝ := fun i ↦ (a i + b i) / 2
        have hx₁ : x ∈ Box.Ioo R₁ := mem_boxIoo_iff.mpr fun i ↦ by
          have h1 : R₁.lower i ≤ a i := le_max_left _ _
          have h2 : b i ≤ R₁.upper i := min_le_left _ _
          have h3 : a i < b i := hall i
          constructor <;> dsimp [x] <;> linarith
        have hx₂ : x ∈ Box.Ioo R₂ := mem_boxIoo_iff.mpr fun i ↦ by
          have h1 : R₂.lower i ≤ a i := le_max_right _ _
          have h2 : b i ≤ R₂.upper i := min_le_right _ _
          have h3 : a i < b i := hall i
          constructor <;> dsimp [x] <;> linarith
        exact Set.disjoint_left.mp hdisj hx₁ hx₂
      push Not at hnotall
      obtain ⟨i₀, hi₀⟩ := hnotall
      refine ⟨(Finset.univ.filter fun i : Fin n ↦ a i < b i).card, ?_, a, b, hle, rfl, hinter⟩
      have hssub : Finset.univ.filter (fun i : Fin n ↦ a i < b i) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
        exact ⟨i₀, Finset.mem_univ i₀, by simp [not_lt.mpr hi₀]⟩
      simpa using Finset.card_lt_card hssub
    · left
      rw [hinter]
      ext x
      simp only [Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hax, hxb⟩
      exact hle fun i ↦ le_trans (hax i) (hxb i)
  · intro h
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hlt : ∀ i : Fin n, a i < b i := fun i ↦ by
      have h1 := mem_boxIoo_iff.mp hx₁ i
      have h2 := mem_boxIoo_iff.mp hx₂ i
      exact max_lt (lt_min (h1.1.trans h1.2) (h1.1.trans h2.2))
        (lt_min (h2.1.trans h1.2) (h2.1.trans h2.2))
    rcases h with hemp | ⟨k, hk, a', b', hle', hcard', heq⟩
    · have hmem : x ∈ Box.Icc R₁ ∩ Box.Icc R₂ :=
        ⟨Box.Ioo_subset_Icc R₁ hx₁, Box.Ioo_subset_Icc R₂ hx₂⟩
      rw [hemp] at hmem; exact hmem
    · rw [hinter] at heq
      have h1 : a ≤ b := fun i ↦ (hlt i).le
      have hab_eq : a = a' ∧ b = b' := (Set.Icc_eq_Icc_iff h1).mp heq
      rcases hab_eq with ⟨rfl, rfl⟩
      have hall : Finset.univ.filter (fun i : Fin n ↦ a i < b i) = Finset.univ :=
        Finset.filter_eq_self.mpr fun i _ ↦ hlt i
      rw [hall, Finset.card_univ, Fintype.card_fin] at hcard'
      omega

end RealRectangles

/-! ### 2. Regulated Covers, Regulated Partitions, and Local Counterparts -/

section RegulatedPartitionsRn

variable {n : ℕ}

/-- A collection `P` of $n$-dimensional rectangles has discreteness constant `d > 0` if all
coordinate endpoints of rectangles in `P` belong to a `d`-separated subset `D ⊆ ℝ`. -/
def HasDiscretenessConst (P : Set (Box (Fin n))) (d : ℝ) : Prop :=
  0 < d ∧ ∃ D : Set ℝ,
    (∀ r₁ ∈ D, ∀ r₂ ∈ D, r₁ ≠ r₂ → d < |r₁ - r₂|) ∧
    ∀ R ∈ P, ∀ i : Fin n, R.lower i ∈ D ∧ R.upper i ∈ D

lemma hasDiscretenessConst_def (P : Set (Box (Fin n))) (d : ℝ) :
    HasDiscretenessConst P d =
      (0 < d ∧ ∃ D : Set ℝ,
        (∀ r₁ ∈ D, ∀ r₂ ∈ D, r₁ ≠ r₂ → d < |r₁ - r₂|) ∧
        ∀ R ∈ P, ∀ i : Fin n, R.lower i ∈ D ∧ R.upper i ∈ D) := by
  rfl

/-- A regulated cover of $\mathbb{R}^n$ (Definition `def:regulatedpartition`, (1)–(2)). -/
def IsRegulatedCover (P : Set (Box (Fin n))) : Prop :=
  (∃ d : ℝ, HasDiscretenessConst P d) ∧ ∀ x : Fin n → ℝ, ∃ R ∈ P, x ∈ Box.Icc R

lemma isRegulatedCover_def (P : Set (Box (Fin n))) :
    IsRegulatedCover P =
      ((∃ d : ℝ, HasDiscretenessConst P d) ∧ ∀ x : Fin n → ℝ, ∃ R ∈ P, x ∈ Box.Icc R) := by
  rfl

/-- A regulated partition of $\mathbb{R}^n$ (Definition `def:regulatedpartition`, (1)–(3)). -/
def IsRegulatedPartition (P : Set (Box (Fin n))) : Prop :=
  IsRegulatedCover P ∧ P.PairwiseDisjoint (fun R ↦ Box.Ioo R)

lemma isRegulatedPartition_def (P : Set (Box (Fin n))) :
    IsRegulatedPartition P =
      (IsRegulatedCover P ∧ P.PairwiseDisjoint (fun R ↦ Box.Ioo R)) := by
  rfl

/-- A locally regulated cover of an $n$-dimensional rectangle `R` (Section 2). -/
def IsLocallyRegulatedCover (R : Box (Fin n)) (P : Finset (Box (Fin n))) : Prop :=
  (⋃ Q ∈ P, Box.Icc Q) = Box.Icc R

lemma isLocallyRegulatedCover_def (R : Box (Fin n)) (P : Finset (Box (Fin n))) :
    IsLocallyRegulatedCover R P = ((⋃ Q ∈ P, Box.Icc Q) = Box.Icc R) := by
  rfl

/-- A locally regulated partition of an $n$-dimensional rectangle `R` (Section 2). -/
def IsLocallyRegulatedPartition (R : Box (Fin n)) (P : Finset (Box (Fin n))) : Prop :=
  IsLocallyRegulatedCover R P ∧ (P : Set (Box (Fin n))).PairwiseDisjoint (fun Q ↦ Box.Ioo Q)

lemma isLocallyRegulatedPartition_def (R : Box (Fin n)) (P : Finset (Box (Fin n))) :
    IsLocallyRegulatedPartition R P =
      (IsLocallyRegulatedCover R P ∧
        (P : Set (Box (Fin n))).PairwiseDisjoint (fun Q ↦ Box.Ioo Q)) := by
  rfl

/-- A locally regulated cover/partition `P` of `R` is *about* `x ∈ int(R)` if every face of every
`Q ∈ P` either contains `x` or is contained in a face of `R`. -/
def IsAbout (R : Box (Fin n)) (x : Fin n → ℝ) (P : Finset (Box (Fin n))) : Prop :=
  x ∈ Box.Ioo R ∧
    ∀ Q ∈ P, ∀ (i : Fin n) (b : Bool),
      x ∈ boxFace Q i b ∨ ∃ (j : Fin n) (c : Bool), boxFace Q i b ⊆ boxFace R j c

lemma isAbout_def (R : Box (Fin n)) (x : Fin n → ℝ) (P : Finset (Box (Fin n))) :
    IsAbout R x P =
      (x ∈ Box.Ioo R ∧
        ∀ Q ∈ P, ∀ (i : Fin n) (b : Bool),
          x ∈ boxFace Q i b ∨ ∃ (j : Fin n) (c : Bool), boxFace Q i b ⊆ boxFace R j c) := by
  rfl

/-- Coordinate characterization of `IsAbout R x P` for a locally regulated cover `P` of `R`:
every coordinate interval `[Q.lower i, Q.upper i]` has lower endpoint in `{x i, R.lower i}` and
upper endpoint in `{x i, R.upper i}`. -/
theorem isAbout_iff_coords {R : Box (Fin n)} {x : Fin n → ℝ} {P : Finset (Box (Fin n))}
    (hcov : IsLocallyRegulatedCover R P) :
    IsAbout R x P ↔
      x ∈ Box.Ioo R ∧
      ∀ Q ∈ P, ∀ i : Fin n,
        (Q.lower i = x i ∨ Q.lower i = R.lower i) ∧
        (Q.upper i = x i ∨ Q.upper i = R.upper i) := by
  have hQsub : ∀ Q ∈ P, Q ≤ R := fun Q hQ ↦ by
    rw [Box.le_iff_Icc, ← hcov]
    exact Set.subset_biUnion_of_mem hQ
  constructor
  · rintro ⟨hx, hab⟩
    refine ⟨hx, fun Q hQ i ↦ ?_⟩
    have hle := Box.le_iff_bounds.mp (hQsub Q hQ)
    have hlow : Q.lower i = x i ∨ Q.lower i = R.lower i := by
      rcases hab Q hQ i false with hxf | ⟨j, c, hsub⟩
      · left; exact (mem_boxFace_iff.mp hxf).2.symm
      · right
        let m : Fin n → ℝ := fun k ↦
          if k = i then Q.lower i else (Q.lower k + Q.upper k) / 2
        have hmQ : m ∈ boxFace Q i false := by
          refine ⟨mem_boxIcc_iff.mpr fun k ↦ ?_, by simp [m]⟩
          by_cases hki : k = i
          · subst hki; simp [m, (Q.lower_lt_upper k).le]
          · simp only [m, hki, ↓reduceIte]
            have := Q.lower_lt_upper k; constructor <;> linarith
        have hmR := mem_boxFace_iff.mp (hsub hmQ)
        have hji : j = i := by
          by_contra hne
          have h1 : R.lower j ≤ Q.lower j := hle.1 j
          have h2 : Q.upper j ≤ R.upper j := hle.2 j
          have h3 : Q.lower j < Q.upper j := Q.lower_lt_upper j
          have hmj : m j = (Q.lower j + Q.upper j) / 2 := by simp [m, hne]
          have heq := hmR.2; rw [hmj] at heq
          cases c <;> simp at heq <;> linarith
        subst hji
        have heq := hmR.2; simp [m] at heq
        cases c
        · simpa using heq
        · exfalso; simp at heq
          have := Q.lower_lt_upper j; have := hle.2 j; linarith
    have hupp : Q.upper i = x i ∨ Q.upper i = R.upper i := by
      rcases hab Q hQ i true with hxf | ⟨j, c, hsub⟩
      · left; exact (mem_boxFace_iff.mp hxf).2.symm
      · right
        let m : Fin n → ℝ := fun k ↦
          if k = i then Q.upper i else (Q.lower k + Q.upper k) / 2
        have hmQ : m ∈ boxFace Q i true := by
          refine ⟨mem_boxIcc_iff.mpr fun k ↦ ?_, by simp [m]⟩
          by_cases hki : k = i
          · subst hki; simp [m, (Q.lower_lt_upper k).le]
          · simp only [m, hki, ↓reduceIte]
            have := Q.lower_lt_upper k; constructor <;> linarith
        have hmR := mem_boxFace_iff.mp (hsub hmQ)
        have hji : j = i := by
          by_contra hne
          have h1 : R.lower j ≤ Q.lower j := hle.1 j
          have h2 : Q.upper j ≤ R.upper j := hle.2 j
          have h3 : Q.lower j < Q.upper j := Q.lower_lt_upper j
          have hmj : m j = (Q.lower j + Q.upper j) / 2 := by simp [m, hne]
          have heq := hmR.2; rw [hmj] at heq
          cases c <;> simp at heq <;> linarith
        subst hji
        have heq := hmR.2; simp [m] at heq
        cases c
        · exfalso; simp at heq
          have := Q.lower_lt_upper j; have := hle.1 j; linarith
        · simpa using heq
    exact ⟨hlow, hupp⟩
  · rintro ⟨hx, hcoord⟩
    refine ⟨hx, fun Q hQ i b ↦ ?_⟩
    have hxQ : x ∈ Box.Icc Q := mem_boxIcc_iff.mpr fun k ↦ by
      have hxk := mem_boxIoo_iff.mp hx k
      rcases (hcoord Q hQ k).1 with h1 | h1 <;> rcases (hcoord Q hQ k).2 with h2 | h2 <;>
        constructor <;> linarith
    cases b
    · rcases (hcoord Q hQ i).1 with h1 | h1
      · exact Or.inl ⟨hxQ, h1.symm⟩
      · refine Or.inr ⟨i, false, fun y hy ↦ ?_⟩
        exact ⟨Box.le_iff_Icc.mp (hQsub Q hQ) hy.1, by simpa [h1] using hy.2⟩
    · rcases (hcoord Q hQ i).2 with h2 | h2
      · exact Or.inl ⟨hxQ, h2.symm⟩
      · refine Or.inr ⟨i, true, fun y hy ↦ ?_⟩
        exact ⟨Box.le_iff_Icc.mp (hQsub Q hQ) hy.1, by simpa [h2] using hy.2⟩

/-- Coordinate `i` (representing $e_i$) is a boundary vector of `x` with respect to `P`. -/
def IsBoundaryVec (P : Set (Box (Fin n))) (x : Fin n → ℝ) (i : Fin n) : Prop :=
  ∃ Q ∈ P, x ∈ Box.Icc Q ∧ boundaryIncidence Q x i ≠ 0

lemma isBoundaryVec_def (P : Set (Box (Fin n))) (x : Fin n → ℝ) (i : Fin n) :
    IsBoundaryVec P x i = (∃ Q ∈ P, x ∈ Box.Icc Q ∧ boundaryIncidence Q x i ≠ 0) := by
  rfl

/-- The finset of boundary vector coordinates of `x` with respect to `P`. -/
noncomputable def boundaryVecs (P : Set (Box (Fin n))) (x : Fin n → ℝ) : Finset (Fin n) :=
  by classical exact Finset.univ.filter fun i : Fin n ↦ IsBoundaryVec P x i

lemma boundaryVecs_def (P : Set (Box (Fin n))) (x : Fin n → ℝ) :
    boundaryVecs P x =
      (by classical exact Finset.univ.filter fun i : Fin n ↦ IsBoundaryVec P x i) := by
  rfl

@[simp] lemma mem_boundaryVecs_iff {P : Set (Box (Fin n))} {x : Fin n → ℝ} {i : Fin n} :
    i ∈ boundaryVecs P x ↔ IsBoundaryVec P x i := by
  classical
  simp [boundaryVecs]

/-- The boundary rank $\beta_{\mathcal{P}}(x)$ of `x` with respect to `P`. -/
noncomputable def boundaryRank (P : Set (Box (Fin n))) (x : Fin n → ℝ) : ℕ :=
  (boundaryVecs P x).card

lemma boundaryRank_def (P : Set (Box (Fin n))) (x : Fin n → ℝ) :
    boundaryRank P x = (boundaryVecs P x).card := by
  rfl

lemma boundaryRank_le (P : Set (Box (Fin n))) (x : Fin n → ℝ) :
    boundaryRank P x ≤ n := by
  rw [boundaryRank_def]
  simpa using Finset.card_le_univ (boundaryVecs P x)

/-- The set of rectangles in `P` containing `x`. -/
def containingBoxes (P : Set (Box (Fin n))) (x : Fin n → ℝ) : Set (Box (Fin n)) :=
  {Q ∈ P | x ∈ Box.Icc Q}

lemma containingBoxes_def (P : Set (Box (Fin n))) (x : Fin n → ℝ) :
    containingBoxes P x = {Q ∈ P | x ∈ Box.Icc Q} := by
  rfl

@[simp] lemma mem_containingBoxes_iff {P : Set (Box (Fin n))} {x : Fin n → ℝ} {Q : Box (Fin n)} :
    Q ∈ containingBoxes P x ↔ Q ∈ P ∧ x ∈ Box.Icc Q := by
  rfl

/-- The partition number $\nu_{\mathcal{P}}(x)$ of `x` with respect to `P`. -/
noncomputable def partitionNum (P : Set (Box (Fin n))) (x : Fin n → ℝ) : ℕ :=
  (containingBoxes P x).ncard

lemma partitionNum_def (P : Set (Box (Fin n))) (x : Fin n → ℝ) :
    partitionNum P x = (containingBoxes P x).ncard := by
  rfl

/-- For any finite collection `P : Finset (Box (Fin n))`, `partitionNum P x` equals the cardinality
of the filtered finset `{Q ∈ P | x ∈ Box.Icc Q}`. -/
theorem partitionNum_finset (P : Finset (Box (Fin n))) (x : Fin n → ℝ) :
    partitionNum (P : Set (Box (Fin n))) x =
      (by classical exact (P.filter fun Q ↦ x ∈ Box.Icc Q).card) := by
  classical
  rw [partitionNum_def, containingBoxes_def]
  have heq : {Q : Box (Fin n) | Q ∈ (P : Set (Box (Fin n))) ∧ x ∈ Box.Icc Q} =
      ((P.filter fun Q ↦ x ∈ Box.Icc Q : Finset (Box (Fin n))) : Set (Box (Fin n))) := by
    ext Q; simp
  rw [heq, Set.ncard_coe_finset]

/-- In any collection of boxes with a discreteness constant and pairwise disjoint interiors,
every point `x ∈ ℝ^n` is contained in at most $2^n$ boxes (and hence finitely many). -/
theorem finite_and_ncard_le_two_pow_containingBoxes {P : Set (Box (Fin n))} {d : ℝ}
    (hd : HasDiscretenessConst P d) (hdisj : P.PairwiseDisjoint (fun Q ↦ Box.Ioo Q))
    (x : Fin n → ℝ) :
    (containingBoxes P x).Finite ∧ (containingBoxes P x).ncard ≤ 2 ^ n := by
  classical
  rcases hd with ⟨hdpos, D, hsep, hmemD⟩
  let δ : ℝ := d / 3
  have hδpos : 0 < δ := by positivity
  have hex : ∀ Q ∈ containingBoxes P x,
      ∃ σ : Fin n → Bool, (fun i ↦ x i + if σ i then δ else -δ) ∈ Box.Ioo Q := by
    intro Q ⟨hQP, hxQ⟩
    have hcoord : ∀ i : Fin n, ∃ b : Bool,
        Q.lower i < x i + (if b then δ else -δ) ∧ x i + (if b then δ else -δ) < Q.upper i := by
      intro i
      have hbounds := mem_boxIcc_iff.mp hxQ i
      have hgap : d < Q.upper i - Q.lower i := by
        have hlt := Q.lower_lt_upper i
        have := hsep (Q.upper i) (hmemD Q hQP i).2 (Q.lower i) (hmemD Q hQP i).1 hlt.ne'
        rwa [abs_of_pos (sub_pos.mpr hlt)] at this
      by_cases hmid : x i ≤ (Q.lower i + Q.upper i) / 2
      · refine ⟨true, ?_, ?_⟩ <;> simp only [↓reduceIte, δ] <;> linarith
      · refine ⟨false, ?_, ?_⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte, δ] <;> linarith
    choose σ hσ using hcoord
    exact ⟨σ, mem_boxIoo_iff.mpr hσ⟩
  let f : containingBoxes P x → (Fin n → Bool) := fun Q ↦ (hex Q.1 Q.2).choose
  have hf_inj : Function.Injective f := by
    intro Q₁ Q₂ hfeq
    by_contra hne
    have h1 : (fun i ↦ x i + if f Q₁ i then δ else -δ) ∈ Box.Ioo Q₁.1 := (hex Q₁.1 Q₁.2).choose_spec
    have h2 : (fun i ↦ x i + if f Q₂ i then δ else -δ) ∈ Box.Ioo Q₂.1 := (hex Q₂.1 Q₂.2).choose_spec
    rw [hfeq] at h1
    exact Set.disjoint_left.mp (hdisj Q₁.2.1 Q₂.2.1 (Subtype.coe_ne_coe.mpr hne)) h1 h2
  have hfin : Finite (containingBoxes P x) := Finite.of_injective f hf_inj
  have hfinSet : (containingBoxes P x).Finite := Set.toFinite _
  refine ⟨hfinSet, ?_⟩
  have hcard : Nat.card (containingBoxes P x) ≤ Nat.card (Fin n → Bool) :=
    Nat.card_le_card_of_injective f hf_inj
  have hpow : Nat.card (Fin n → Bool) = 2 ^ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hncard : (containingBoxes P x).ncard = Nat.card (containingBoxes P x) := rfl
  omega

/-- Every regulated partition of $\mathbb{R}^n$ has $\nu_{\mathcal{P}}(x) \le 2^n$ everywhere. -/
theorem partitionNum_le_two_pow {P : Set (Box (Fin n))} (hP : IsRegulatedPartition P)
    (x : Fin n → ℝ) :
    partitionNum P x ≤ 2 ^ n :=
  let ⟨_, hd⟩ := hP.1.1
  (finite_and_ncard_le_two_pow_containingBoxes hd hP.2 x).2

/-- A $\gamma$-regulated partition of $\mathbb{R}^n$ (Definition `gammareg` (1)). -/
def IsGammaRegulated (γ : ℕ) (P : Set (Box (Fin n))) : Prop :=
  IsRegulatedPartition P ∧ ∀ x : Fin n → ℝ, partitionNum P x ≤ γ

lemma isGammaRegulated_def (γ : ℕ) (P : Set (Box (Fin n))) :
    IsGammaRegulated γ P = (IsRegulatedPartition P ∧ ∀ x : Fin n → ℝ, partitionNum P x ≤ γ) := by
  rfl

/-- A minimal regulated partition of $\mathbb{R}^n$ is an $(n+1)$-regulated partition
(Definition `gammareg` (2)). -/
def IsMinimalRegulated (P : Set (Box (Fin n))) : Prop :=
  IsGammaRegulated (n + 1) P

lemma isMinimalRegulated_def (P : Set (Box (Fin n))) :
    IsMinimalRegulated P = IsGammaRegulated (n + 1) P := by
  rfl

/-- Two regulated partitions of $\mathbb{R}^n$ are orthogonal if at every point $x \in \mathbb{R}^n$
their sets of boundary vectors are disjoint (Section 4). -/
def IsOrthogonalRegulated (P Q : Set (Box (Fin n))) : Prop :=
  IsRegulatedPartition P ∧ IsRegulatedPartition Q ∧
    ∀ x : Fin n → ℝ, Disjoint (boundaryVecs P x) (boundaryVecs Q x)

lemma isOrthogonalRegulated_def (P Q : Set (Box (Fin n))) :
    IsOrthogonalRegulated P Q =
      (IsRegulatedPartition P ∧ IsRegulatedPartition Q ∧
        ∀ x : Fin n → ℝ, Disjoint (boundaryVecs P x) (boundaryVecs Q x)) := by
  rfl

/-- A locally regulated partition `P` of `R` about `x` is minimal if
$\nu_{\mathcal{P}}(x) = \beta_{\mathcal{P}}(x) + 1$ (Section 3). -/
def IsMinimalAbout (R : Box (Fin n)) (x : Fin n → ℝ) (P : Finset (Box (Fin n))) : Prop :=
  IsLocallyRegulatedPartition R P ∧ IsAbout R x P ∧
    partitionNum (P : Set (Box (Fin n))) x = boundaryRank (P : Set (Box (Fin n))) x + 1

lemma isMinimalAbout_def (R : Box (Fin n)) (x : Fin n → ℝ) (P : Finset (Box (Fin n))) :
    IsMinimalAbout R x P =
      (IsLocallyRegulatedPartition R P ∧ IsAbout R x P ∧
        partitionNum (P : Set (Box (Fin n))) x = boundaryRank (P : Set (Box (Fin n))) x + 1) := by
  rfl

/-- A locally regulated partition `P` of `R` is minimal if
$\nu_{\mathcal{P}}(x) = \beta_{\mathcal{P}}(x) + 1$ for every $x \in \mathrm{int}(R)$
(Section 5). -/
def IsMinimalLocallyRegulated (R : Box (Fin n)) (P : Finset (Box (Fin n))) : Prop :=
  IsLocallyRegulatedPartition R P ∧
    ∀ x ∈ Box.Ioo R,
      partitionNum (P : Set (Box (Fin n))) x = boundaryRank (P : Set (Box (Fin n))) x + 1

lemma isMinimalLocallyRegulated_def (R : Box (Fin n)) (P : Finset (Box (Fin n))) :
    IsMinimalLocallyRegulated R P =
      (IsLocallyRegulatedPartition R P ∧
        ∀ x ∈ Box.Ioo R,
          partitionNum (P : Set (Box (Fin n))) x = boundaryRank (P : Set (Box (Fin n))) x + 1) := by
  rfl

end RegulatedPartitionsRn

/-! ### 3. Integer Rectangles $\mathbb{Z}^n$, Cube Correspondence, and Free Actions -/

section IntegerAndActionPartitions

variable {n : ℕ}

/-- The unit cube $C_x = \prod_i [x_i - 1/2, x_i + 1/2]$ centered at $x \in \mathbb{Z}^n$
(Definition `znrn1` (1)). -/
noncomputable def intPointCube (x : Fin n → ℤ) : Box (Fin n) where
  lower := fun i ↦ (x i : ℝ) - 1 / 2
  upper := fun i ↦ (x i : ℝ) + 1 / 2
  lower_lt_upper := fun _ ↦ by linarith

lemma intPointCube_def (x : Fin n → ℤ) :
    intPointCube x = ⟨fun i ↦ (x i : ℝ) - 1 / 2, fun i ↦ (x i : ℝ) + 1 / 2,
      fun _ ↦ by linarith⟩ := by
  rfl

@[simp] lemma intPointCube_lower (x : Fin n → ℤ) (i : Fin n) :
    (intPointCube x).lower i = (x i : ℝ) - 1 / 2 := by rfl

@[simp] lemma intPointCube_upper (x : Fin n → ℤ) (i : Fin n) :
    (intPointCube x).upper i = (x i : ℝ) + 1 / 2 := by rfl

/-- The real $n$-dimensional rectangle $C_R = \prod_i [R.\mathrm{lower}_i - 1/2, R.\mathrm{upper}_i
+ 1/2]$ associated to an integer rectangle `R : GenIntRect n` (Definition `znrn1` (2)). -/
noncomputable def intRectCube (R : GenIntRect n) : Box (Fin n) where
  lower := fun i ↦ (R.lower i : ℝ) - 1 / 2
  upper := fun i ↦ (R.upper i : ℝ) + 1 / 2
  lower_lt_upper := fun i ↦ by
    have hle : (R.lower i : ℝ) ≤ (R.upper i : ℝ) := Int.cast_le.mpr (R.le i)
    linarith

lemma intRectCube_def (R : GenIntRect n) :
    intRectCube R = ⟨fun i ↦ (R.lower i : ℝ) - 1 / 2, fun i ↦ (R.upper i : ℝ) + 1 / 2,
      fun i ↦ by have hle : (R.lower i : ℝ) ≤ (R.upper i : ℝ) := Int.cast_le.mpr (R.le i)
                 linarith⟩ := by
  rfl

@[simp] lemma intRectCube_lower (R : GenIntRect n) (i : Fin n) :
    (intRectCube R).lower i = (R.lower i : ℝ) - 1 / 2 := by rfl

@[simp] lemma intRectCube_upper (R : GenIntRect n) (i : Fin n) :
    (intRectCube R).upper i = (R.upper i : ℝ) + 1 / 2 := by rfl

/-- `intRectCube` is injective on `GenIntRect n`. -/
theorem intRectCube_injective : Function.Injective (@intRectCube n) := by
  intro R₁ R₂ h
  ext i
  · have hlo := congr_fun (congr_arg Box.lower h) i
    simp only [intRectCube_lower] at hlo
    exact_mod_cast (show (R₁.lower i : ℝ) = (R₂.lower i : ℝ) by linarith)
  · have hup := congr_fun (congr_arg Box.upper h) i
    simp only [intRectCube_upper] at hup
    exact_mod_cast (show (R₁.upper i : ℝ) = (R₂.upper i : ℝ) by linarith)

/-- The closed box `Box.Icc (intRectCube R)` equals the union $C_R = \bigcup_{x \in R} C_x$
(Definition `znrn1` (2)). -/
theorem boxIcc_intRectCube_eq_biUnion (R : GenIntRect n) :
    Box.Icc (intRectCube R) = ⋃ x ∈ R.toSet, Box.Icc (intPointCube x) := by
  ext y
  simp only [mem_boxIcc_iff, intRectCube_lower, intRectCube_upper, Set.mem_iUnion,
    GenIntRect.mem_toSet, intPointCube_lower, intPointCube_upper]
  constructor
  · intro hy
    have hcoord : ∀ i : Fin n, ∃ k : ℤ,
        (R.lower i ≤ k ∧ k ≤ R.upper i) ∧ (k : ℝ) - 1 / 2 ≤ y i ∧ y i ≤ (k : ℝ) + 1 / 2 := by
      intro i
      rcases hy i with ⟨hlo, hup⟩
      let k : ℤ := max (R.lower i) (min (R.upper i) ⌊y i + 1 / 2⌋)
      refine ⟨k, ⟨le_max_left _ _, max_le (R.le i) (min_le_left _ _)⟩, ?_, ?_⟩
      · have h1 : (⌊y i + 1 / 2⌋ : ℝ) ≤ y i + 1 / 2 := Int.floor_le (y i + 1 / 2)
        have h2 : (R.lower i : ℝ) ≤ y i + 1 / 2 := by linarith
        have h3 : (k : ℝ) ≤ y i + 1 / 2 := by
          dsimp [k]
          push_cast
          exact max_le h2 ((min_le_right _ _).trans h1)
        linarith
      · have h1 : y i + 1 / 2 < (⌊y i + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (y i + 1 / 2)
        have h2 : y i - 1 / 2 ≤ (R.upper i : ℝ) := by linarith
        have h3 : y i - 1 / 2 ≤ (k : ℝ) := by
          dsimp [k]
          push_cast
          exact le_max_of_le_right (le_min h2 (by linarith))
        linarith
    choose x hx using hcoord
    exact ⟨x, fun i ↦ (hx i).1, fun i ↦ (hx i).2⟩
  · rintro ⟨x, hxR, hyx⟩ i
    have h1 : (R.lower i : ℝ) ≤ (x i : ℝ) := Int.cast_le.mpr (hxR i).1
    have h2 : (x i : ℝ) ≤ (R.upper i : ℝ) := Int.cast_le.mpr (hxR i).2
    have h3 := hyx i
    constructor <;> linarith

/-- A rectangular partition of $\mathbb{Z}^n$ (Definition `znrn2` (1)). -/
def IsIntRectPartition (P : Set (GenIntRect n)) : Prop :=
  (∀ x : Fin n → ℤ, ∃ R ∈ P, x ∈ R.toSet) ∧ P.PairwiseDisjoint GenIntRect.toSet

lemma isIntRectPartition_def (P : Set (GenIntRect n)) :
    IsIntRectPartition P =
      ((∀ x : Fin n → ℤ, ∃ R ∈ P, x ∈ R.toSet) ∧ P.PairwiseDisjoint GenIntRect.toSet) := by
  rfl

/-- The induced real collection $\mathcal{C}_{\mathcal{P}} = \{C_R \mid R \in \mathcal{P}\}$
(Definition `znrn2` (2)). -/
noncomputable def inducedRealPartition (P : Set (GenIntRect n)) : Set (Box (Fin n)) :=
  intRectCube '' P

lemma inducedRealPartition_def (P : Set (GenIntRect n)) :
    inducedRealPartition P = intRectCube '' P := by
  rfl

/-- If `P` is a rectangular partition of $\mathbb{Z}^n$, then `inducedRealPartition P` is a
regulated partition of $\mathbb{R}^n$ with discreteness constant `1/2` (Section 6). -/
theorem isRegulatedPartition_inducedRealPartition {P : Set (GenIntRect n)}
    (hP : IsIntRectPartition P) :
    IsRegulatedPartition (inducedRealPartition P) := by
  refine ⟨⟨⟨1 / 2, by norm_num, {r : ℝ | ∃ k : ℤ, r = (k : ℝ) - 1 / 2}, ?_, ?_⟩, ?_⟩, ?_⟩
  · rintro r₁ ⟨k₁, rfl⟩ r₂ ⟨k₂, rfl⟩ hne
    have hk : k₁ ≠ k₂ := fun h ↦ hne (by simp [h])
    have habs : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
      have : (1 : ℤ) ≤ |k₁ - k₂| := Int.one_le_abs (sub_ne_zero.mpr hk)
      exact_mod_cast this
    have hdiff : ((k₁ : ℝ) - 1 / 2) - ((k₂ : ℝ) - 1 / 2) = (k₁ : ℝ) - (k₂ : ℝ) := by ring
    rw [hdiff]; linarith
  · rintro _ ⟨R, -, rfl⟩ i
    exact ⟨⟨R.lower i, rfl⟩, ⟨R.upper i + 1, by simp only [intRectCube_upper]; push_cast; ring⟩⟩
  · intro y
    let x : Fin n → ℤ := fun i ↦ ⌊y i + 1 / 2⌋
    obtain ⟨R, hRP, hxR⟩ := hP.1 x
    refine ⟨intRectCube R, ⟨R, hRP, rfl⟩, ?_⟩
    rw [boxIcc_intRectCube_eq_biUnion]
    refine Set.mem_biUnion hxR (mem_boxIcc_iff.mpr fun i ↦ ?_)
    have h1 : (⌊y i + 1 / 2⌋ : ℝ) ≤ y i + 1 / 2 := Int.floor_le _
    have h2 : y i + 1 / 2 < (⌊y i + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    simp only [intPointCube_lower, intPointCube_upper, x]
    constructor <;> linarith
  · rintro _ ⟨R₁, hR₁, rfl⟩ _ ⟨R₂, hR₂, rfl⟩ hne
    have hRne : R₁ ≠ R₂ := fun h ↦ hne (congr_arg intRectCube h)
    change Disjoint (Box.Ioo (intRectCube R₁)) (Box.Ioo (intRectCube R₂))
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    let x : Fin n → ℤ := fun i ↦ ⌊y i + 1 / 2⌋
    have hx_mem : ∀ {R : GenIntRect n}, y ∈ Box.Ioo (intRectCube R) → x ∈ R.toSet := by
      intro R hyR i
      have hbounds := mem_boxIoo_iff.mp hyR i
      simp only [intRectCube_lower, intRectCube_upper] at hbounds
      have h1 : (R.lower i : ℝ) < y i + 1 / 2 := by linarith
      have h2 : y i + 1 / 2 < (R.upper i : ℝ) + 1 := by linarith
      have hlo : R.lower i ≤ ⌊y i + 1 / 2⌋ := Int.le_floor.mpr (le_of_lt h1)
      have hup : ⌊y i + 1 / 2⌋ ≤ R.upper i := by
        have hlt : (⌊y i + 1 / 2⌋ : ℝ) < (R.upper i : ℝ) + 1 := (Int.floor_le _).trans_lt h2
        have hltZ : ⌊y i + 1 / 2⌋ < R.upper i + 1 := by exact_mod_cast hlt
        omega
      exact ⟨hlo, hup⟩
    exact Set.disjoint_left.mp (hP.2 hR₁ hR₂ hRne) (hx_mem hy₁) (hx_mem hy₂)

/-- A $\gamma$-regulated partition of $\mathbb{Z}^n$ (Definition `gammaregfzn`). -/
def IsGammaRegulatedInt (γ : ℕ) (P : Set (GenIntRect n)) : Prop :=
  IsIntRectPartition P ∧ IsGammaRegulated γ (inducedRealPartition P)

lemma isGammaRegulatedInt_def (γ : ℕ) (P : Set (GenIntRect n)) :
    IsGammaRegulatedInt γ P =
      (IsIntRectPartition P ∧ IsGammaRegulated γ (inducedRealPartition P)) := by
  rfl

/-- A minimal regulated partition of $\mathbb{Z}^n$ is an $(n+1)$-regulated partition. -/
def IsMinimalRegulatedInt (P : Set (GenIntRect n)) : Prop :=
  IsGammaRegulatedInt (n + 1) P

lemma isMinimalRegulatedInt_def (P : Set (GenIntRect n)) :
    IsMinimalRegulatedInt P = IsGammaRegulatedInt (n + 1) P := by
  rfl

/-- Orthogonal regulated partitions of $\mathbb{Z}^n$ (Section 6). -/
def IsOrthogonalRegulatedInt (P Q : Set (GenIntRect n)) : Prop :=
  IsIntRectPartition P ∧ IsIntRectPartition Q ∧
    IsOrthogonalRegulated (inducedRealPartition P) (inducedRealPartition Q)

lemma isOrthogonalRegulatedInt_def (P Q : Set (GenIntRect n)) :
    IsOrthogonalRegulatedInt P Q =
      (IsIntRectPartition P ∧ IsIntRectPartition Q ∧
        IsOrthogonalRegulated (inducedRealPartition P) (inducedRealPartition Q)) := by
  rfl

/-- Freeness of an additive $\mathbb{Z}^n$-action on `X`. -/
def IsFreeAddAction (n : ℕ) (X : Type*) [AddAction (Fin n → ℤ) X] : Prop :=
  ∀ (g : Fin n → ℤ) (x : X), g +ᵥ x = x → g = 0

lemma isFreeAddAction_def (n : ℕ) (X : Type*) [AddAction (Fin n → ℤ) X] :
    IsFreeAddAction n X = ∀ (g : Fin n → ℤ) (x : X), g +ᵥ x = x → g = 0 := by
  rfl

/-- Measurability (Borel property) of an additive $\mathbb{Z}^n$-action on `X`. -/
def IsBorelAddAction (n : ℕ) (X : Type*) [MeasurableSpace X] [AddAction (Fin n → ℤ) X] : Prop :=
  ∀ g : Fin n → ℤ, Measurable fun x : X ↦ g +ᵥ x

lemma isBorelAddAction_def (n : ℕ) (X : Type*) [MeasurableSpace X] [AddAction (Fin n → ℤ) X] :
    IsBorelAddAction n X = ∀ g : Fin n → ℤ, Measurable fun x : X ↦ g +ᵥ x := by
  rfl

/-- Continuity of an additive $\mathbb{Z}^n$-action on `X`. -/
def IsContinuousAddAction (n : ℕ) (X : Type*) [TopologicalSpace X]
    [AddAction (Fin n → ℤ) X] : Prop :=
  ∀ g : Fin n → ℤ, Continuous fun x : X ↦ g +ᵥ x

lemma isContinuousAddAction_def (n : ℕ) (X : Type*) [TopologicalSpace X]
    [AddAction (Fin n → ℤ) X] :
    IsContinuousAddAction n X = ∀ g : Fin n → ℤ, Continuous fun x : X ↦ g +ᵥ x := by
  rfl

/-- A regulated partition of a $\mathbb{Z}^n$-action on `X`: a partition of `X` whose pieces are
orbit translates `R +ᵥ x` of $n$-dimensional rectangles `R : GenIntRect n` (Definitions
`def:fzn` and Section 8). -/
def IsActionRegulatedPartition (n : ℕ) {X : Type*} [AddAction (Fin n → ℤ) X]
    (P : Set (Set X)) : Prop :=
  (∀ x : X, ∃ A ∈ P, x ∈ A) ∧
  P.PairwiseDisjoint id ∧
  ∀ A ∈ P, ∃ (x : X) (R : GenIntRect n), A = (fun g : Fin n → ℤ ↦ g +ᵥ x) '' R.toSet

lemma isActionRegulatedPartition_def (n : ℕ) {X : Type*} [AddAction (Fin n → ℤ) X]
    (P : Set (Set X)) :
    IsActionRegulatedPartition n P =
      ((∀ x : X, ∃ A ∈ P, x ∈ A) ∧
       P.PairwiseDisjoint id ∧
       ∀ A ∈ P, ∃ (x : X) (R : GenIntRect n), A = (fun g : Fin n → ℤ ↦ g +ᵥ x) '' R.toSet) := by
  rfl

/-- The rectangular partition of $\mathbb{Z}^n$ induced on the orbit of `x` by a regulated
partition `P` of a $\mathbb{Z}^n$-action on `X`. -/
def orbitIntPartition (n : ℕ) {X : Type*} [AddAction (Fin n → ℤ) X] (x : X)
    (P : Set (Set X)) : Set (GenIntRect n) :=
  {R : GenIntRect n | (fun g : Fin n → ℤ ↦ g +ᵥ x) '' R.toSet ∈ P}

lemma orbitIntPartition_def (n : ℕ) {X : Type*} [AddAction (Fin n → ℤ) X] (x : X)
    (P : Set (Set X)) :
    orbitIntPartition n x P =
      {R : GenIntRect n | (fun g : Fin n → ℤ ↦ g +ᵥ x) '' R.toSet ∈ P} := by
  rfl

@[simp] lemma mem_orbitIntPartition_iff {n : ℕ} {X : Type*} [AddAction (Fin n → ℤ) X] {x : X}
    {P : Set (Set X)} {R : GenIntRect n} :
    R ∈ orbitIntPartition n x P ↔ (fun g : Fin n → ℤ ↦ g +ᵥ x) '' R.toSet ∈ P := by
  rfl

/-- For a free $\mathbb{Z}^n$-action and a regulated partition `P`, `orbitIntPartition n x P` is a
rectangular partition of $\mathbb{Z}^n$ for every $x \in X$. -/
theorem isIntRectPartition_orbitIntPartition {n : ℕ} {X : Type*} [AddAction (Fin n → ℤ) X]
    (hfree : IsFreeAddAction n X) {P : Set (Set X)} (hP : IsActionRegulatedPartition n P) (x : X) :
    IsIntRectPartition (orbitIntPartition n x P) := by
  have hinj : Function.Injective (fun g : Fin n → ℤ ↦ g +ᵥ x) := by
    intro g₁ g₂ h
    have h0 : (-g₂ + g₁) +ᵥ x = x := by
      rw [add_vadd]
      exact neg_vadd_eq_iff.mpr h.symm.symm
    have heq := hfree (-g₂ + g₁) x h0
    have : g₁ = g₂ := by
      have := congr_arg (g₂ + ·) heq
      simpa [add_assoc] using this
    exact this
  constructor
  · intro g
    obtain ⟨A, hAP, hgxA⟩ := hP.1 (g +ᵥ x)
    obtain ⟨y, R, rfl⟩ := hP.2.2 A hAP
    rcases hgxA with ⟨h₀, hh₀R, hgx_eq⟩
    let shift : Fin n → ℤ := g - h₀
    have hy_eq : y = shift +ᵥ x := by
      dsimp [shift]; rw [sub_eq_add_neg, add_comm, add_vadd, neg_vadd_eq_iff.mpr hgx_eq.symm]
    let R' : GenIntRect n :=
      ⟨fun i ↦ R.lower i + shift i, fun i ↦ R.upper i + shift i, fun i ↦ by
        have := R.le i; omega⟩
    have hA_eq : (fun k : Fin n → ℤ ↦ k +ᵥ x) '' R'.toSet =
        (fun k : Fin n → ℤ ↦ k +ᵥ y) '' R.toSet := by
      ext z
      simp only [Set.mem_image, GenIntRect.mem_toSet, R']
      constructor
      · rintro ⟨k, hk, rfl⟩
        refine ⟨k - shift, fun i ↦ by have := hk i; simp; omega, ?_⟩
        rw [hy_eq, ← add_vadd, sub_add_cancel]
      · rintro ⟨k, hk, rfl⟩
        refine ⟨k + shift, fun i ↦ by have := hk i; simp; omega, ?_⟩
        rw [hy_eq, ← add_vadd]
    refine ⟨R', ?_, fun i ↦ ?_⟩
    · rw [mem_orbitIntPartition_iff, hA_eq]; exact hAP
    · have := hh₀R i; dsimp [R', shift]; omega
  · intro R₁ hR₁ R₂ hR₂ hne
    have hAne : (fun g : Fin n → ℤ ↦ g +ᵥ x) '' R₁.toSet ≠
        (fun g : Fin n → ℤ ↦ g +ᵥ x) '' R₂.toSet := fun h ↦
      hne (GenIntRect.toSet_injective n (Set.image_injective.mpr hinj h))
    have hdisj : Disjoint ((fun g : Fin n → ℤ ↦ g +ᵥ x) '' R₁.toSet)
        ((fun g : Fin n → ℤ ↦ g +ᵥ x) '' R₂.toSet) := hP.2.1 hR₁ hR₂ hAne
    change Disjoint R₁.toSet R₂.toSet
    rw [Set.disjoint_left] at hdisj ⊢
    intro g hg₁ hg₂
    exact hdisj ⟨g, hg₁, rfl⟩ ⟨g, hg₂, rfl⟩

/-- A regulated partition `P` of a $\mathbb{Z}^n$-action on a topological space `X` is clopen if
for every $g \in \mathbb{Z}^n$, $\{u \mid u \text{ and } g +ᵥ u \text{ lie in the same piece}\}$
is clopen (Definition `def:fzn`). -/
def IsClopenRegulatedPartition (n : ℕ) {X : Type*} [TopologicalSpace X] [AddAction (Fin n → ℤ) X]
    (P : Set (Set X)) : Prop :=
  IsActionRegulatedPartition n P ∧
    ∀ g : Fin n → ℤ, IsClopen {u : X | ∃ A ∈ P, u ∈ A ∧ g +ᵥ u ∈ A}

lemma isClopenRegulatedPartition_def (n : ℕ) {X : Type*} [TopologicalSpace X]
    [AddAction (Fin n → ℤ) X] (P : Set (Set X)) :
    IsClopenRegulatedPartition n P =
      (IsActionRegulatedPartition n P ∧
        ∀ g : Fin n → ℤ, IsClopen {u : X | ∃ A ∈ P, u ∈ A ∧ g +ᵥ u ∈ A}) := by
  rfl

/-- A regulated partition `P` of a $\mathbb{Z}^n$-action on a measurable space `X` is Borel if
for every $g \in \mathbb{Z}^n$, $\{u \mid u \text{ and } g +ᵥ u \text{ lie in the same piece}\}$
is measurable (Definition `def:fzn`). -/
def IsBorelRegulatedPartition (n : ℕ) {X : Type*} [MeasurableSpace X] [AddAction (Fin n → ℤ) X]
    (P : Set (Set X)) : Prop :=
  IsActionRegulatedPartition n P ∧
    ∀ g : Fin n → ℤ, MeasurableSet {u : X | ∃ A ∈ P, u ∈ A ∧ g +ᵥ u ∈ A}

lemma isBorelRegulatedPartition_def (n : ℕ) {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] (P : Set (Set X)) :
    IsBorelRegulatedPartition n P =
      (IsActionRegulatedPartition n P ∧
        ∀ g : Fin n → ℤ, MeasurableSet {u : X | ∃ A ∈ P, u ∈ A ∧ g +ᵥ u ∈ A}) := by
  rfl

/-- Every clopen regulated partition on a Borel space is a Borel regulated partition. -/
theorem IsClopenRegulatedPartition.isBorel {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [AddAction (Fin n → ℤ) X] {P : Set (Set X)}
    (hP : IsClopenRegulatedPartition n P) :
    IsBorelRegulatedPartition n P :=
  ⟨hP.1, fun g ↦ (hP.2 g).isOpen.measurableSet⟩

/-- A regulated partition `P` of a $\mathbb{Z}^n$-action is nondegenerate if on every orbit and in
every coordinate direction $e_i$, some point $y$ and $e_i +ᵥ y$ belong to the same piece of `P`
(Section 8, Definition (ii)). -/
def IsNondegenerateActionPartition (n : ℕ) {X : Type*} [AddAction (Fin n → ℤ) X]
    (P : Set (Set X)) : Prop :=
  ∀ (x : X) (i : Fin n),
    ∃ g : Fin n → ℤ, ∃ A ∈ P, g +ᵥ x ∈ A ∧ (stdBasisVec n i + g) +ᵥ x ∈ A

lemma isNondegenerateActionPartition_def (n : ℕ) {X : Type*} [AddAction (Fin n → ℤ) X]
    (P : Set (Set X)) :
    IsNondegenerateActionPartition n P =
      (∀ (x : X) (i : Fin n),
        ∃ g : Fin n → ℤ, ∃ A ∈ P, g +ᵥ x ∈ A ∧ (stdBasisVec n i + g) +ᵥ x ∈ A) := by
  rfl

/-- A regulated partition `P` of a $\mathbb{Z}^n$-action on `X` is $\gamma$-regulated if every orbit
slice `orbitIntPartition n x P` is a $\gamma$-regulated partition of $\mathbb{Z}^n$. -/
def IsGammaRegulatedAction (n γ : ℕ) {X : Type*} [AddAction (Fin n → ℤ) X]
    (P : Set (Set X)) : Prop :=
  IsActionRegulatedPartition n P ∧ ∀ x : X, IsGammaRegulatedInt γ (orbitIntPartition n x P)

lemma isGammaRegulatedAction_def (n γ : ℕ) {X : Type*} [AddAction (Fin n → ℤ) X]
    (P : Set (Set X)) :
    IsGammaRegulatedAction n γ P =
      (IsActionRegulatedPartition n P ∧
        ∀ x : X, IsGammaRegulatedInt γ (orbitIntPartition n x P)) := by
  rfl

/-- A minimal regulated partition of a $\mathbb{Z}^n$-action is an $(n+1)$-regulated partition. -/
def IsMinimalActionPartition (n : ℕ) {X : Type*} [AddAction (Fin n → ℤ) X]
    (P : Set (Set X)) : Prop :=
  IsGammaRegulatedAction n (n + 1) P

lemma isMinimalActionPartition_def (n : ℕ) {X : Type*} [AddAction (Fin n → ℤ) X]
    (P : Set (Set X)) :
    IsMinimalActionPartition n P = IsGammaRegulatedAction n (n + 1) P := by
  rfl

/-- The continuous regulation number $\gamma_c(E)$ of a continuous free $\mathbb{Z}^n$-action on
`X` (Section 8). -/
noncomputable def continuousRegNum (n : ℕ) (X : Type*) [TopologicalSpace X]
    [AddAction (Fin n → ℤ) X] : ℕ :=
  sInf {γ : ℕ | ∃ P : Set (Set X),
    IsClopenRegulatedPartition n P ∧ IsNondegenerateActionPartition n P ∧
    IsGammaRegulatedAction n γ P}

lemma continuousRegNum_def (n : ℕ) (X : Type*) [TopologicalSpace X] [AddAction (Fin n → ℤ) X] :
    continuousRegNum n X =
      sInf {γ : ℕ | ∃ P : Set (Set X),
        IsClopenRegulatedPartition n P ∧ IsNondegenerateActionPartition n P ∧
        IsGammaRegulatedAction n γ P} := by
  rfl

/-- The Borel regulation number $\gamma_B(E)$ of a free Borel $\mathbb{Z}^n$-action on `X`
(Section 8). -/
noncomputable def borelRegNum (n : ℕ) (X : Type*) [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] : ℕ :=
  sInf {γ : ℕ | ∃ P : Set (Set X),
    IsBorelRegulatedPartition n P ∧ IsNondegenerateActionPartition n P ∧
    IsGammaRegulatedAction n γ P}

lemma borelRegNum_def (n : ℕ) (X : Type*) [MeasurableSpace X] [AddAction (Fin n → ℤ) X] :
    borelRegNum n X =
      sInf {γ : ℕ | ∃ P : Set (Set X),
        IsBorelRegulatedPartition n P ∧ IsNondegenerateActionPartition n P ∧
        IsGammaRegulatedAction n γ P} := by
  rfl

/-- The continuous regulation number $\gamma_c(n) = \gamma_c(F(2^{\mathbb{Z}^n}))$. -/
noncomputable def gammaC (n : ℕ) : ℕ :=
  continuousRegNum n (Descriptive.addFreePart Bool (Fin n → ℤ))

lemma gammaC_def (n : ℕ) :
    gammaC n = continuousRegNum n (Descriptive.addFreePart Bool (Fin n → ℤ)) := by
  rfl

/-- The Borel regulation number $\gamma_B(n) = \gamma_B(F(2^{\mathbb{Z}^n}))$. -/
noncomputable def gammaB (n : ℕ) : ℕ :=
  borelRegNum n (Descriptive.addFreePart Bool (Fin n → ℤ))

lemma gammaB_def (n : ℕ) :
    gammaB n = borelRegNum n (Descriptive.addFreePart Bool (Fin n → ℤ)) := by
  rfl

/-- Monotonicity: on any Borel space, if a clopen nondegenerate $\gamma$-regulated partition
exists, then $\gamma_B(E) \le \gamma_c(E) \le \gamma$. -/
theorem borelRegNum_le_continuousRegNum {n : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [AddAction (Fin n → ℤ) X]
    (hne : ∃ γ : ℕ, ∃ P : Set (Set X),
      IsClopenRegulatedPartition n P ∧ IsNondegenerateActionPartition n P ∧
      IsGammaRegulatedAction n γ P) :
    borelRegNum n X ≤ continuousRegNum n X :=
  csInf_le_csInf (OrderBot.bddBelow _) hne fun _ ⟨P, hcl, hnd, hγ⟩ ↦ ⟨P, hcl.isBorel, hnd, hγ⟩

/-- The free shift action of $\mathbb{Z}^n$ on $F(2^{\mathbb{Z}^n})$ is free. -/
theorem isFreeAddAction_addFreePart (n : ℕ) :
    IsFreeAddAction n (Descriptive.addFreePart Bool (Fin n → ℤ)) := fun _ _ h ↦
  Descriptive.eq_zero_of_freeShift_eq h

/-- The free shift action of $\mathbb{Z}^n$ on $F(2^{\mathbb{Z}^n})$ is continuous. -/
theorem isContinuousAddAction_addFreePart (n : ℕ) :
    IsContinuousAddAction n (Descriptive.addFreePart Bool (Fin n → ℤ)) := fun g ↦
  Descriptive.continuous_freeShift g

/-- The free shift action of $\mathbb{Z}^n$ on $F(2^{\mathbb{Z}^n})$ is Borel. -/
theorem isBorelAddAction_addFreePart (n : ℕ) :
    IsBorelAddAction n (Descriptive.addFreePart Bool (Fin n → ℤ)) := fun g ↦
  (Descriptive.continuous_freeShift g).measurable

end IntegerAndActionPartitions

end Papers.arxiv_2603_04693

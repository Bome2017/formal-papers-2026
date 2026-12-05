module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Woukeng, "Graph Multivector
   Persistence: A Unified Framework for Dynamic Systems", arXiv:2603.00677,
   https://arxiv.org/abs/2603.00677v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.DiagramSpace

/-!
# Diagonal-Padded Planar $L^\infty$ Bottleneck Metric

This module develops the real-valued diagonal-padded planar $L^\infty$ bottleneck distance $d_B$
between finite persistence diagrams $D_1 : \iota_1 \to \mathbb{R} \times \mathbb{R}$ and
$D_2 : \iota_2 \to \mathbb{R} \times \mathbb{R}$:

1. Partial-matching index and total costs `Papers.arxiv_2603_00677.diagMatchingLeftCost`,
   `Papers.arxiv_2603_00677.diagMatchingRightCost`, and
   `Papers.arxiv_2603_00677.diagMatchingCost`, together with the bottleneck distance
   `Papers.arxiv_2603_00677.diagBottleneckDist`.
2. Exact characterization
   `Papers.arxiv_2603_00677.diagBottleneckDist_le_iff_isDiagBottleneckMatched`
   linking `diagBottleneckDist D₁ D₂ ≤ δ` with `AlgebraicTopology.IsDiagBottleneckMatched`, along
   with nonnegativity, reflexivity, symmetry, the triangle inequality, and the off-diagonal
   multiset vanishing theorem
   `Papers.arxiv_2603_00677.diagBottleneckDist_eq_zero_iff_offDiagMultiset_eq`.
3. Bijective reindexing invariance, diagonal disjoint-union invariance, and off-diagonal subtype
   filtering invariance for `diagBottleneckDist`.
4. Self-indexed and label-preserving fibered bottleneck stability bounds
   `Papers.arxiv_2603_00677.diagBottleneckDist_le_of_self_or_diag`,
   `Papers.arxiv_2603_00677.diagBottleneckDist_fiber_le_of_diag_or_self`, and
   `Papers.arxiv_2603_00677.exists_pequiv_diagMatchingCost_le_and_label_eq_of_diag_or_self`,
   plus a concrete exact separation witness on `Fin 2` and `Fin 3`.

## Main declarations

- `Papers.arxiv_2603_00677.diagMatchingLeftCost`,
  `Papers.arxiv_2603_00677.diagMatchingRightCost`,
  `Papers.arxiv_2603_00677.diagMatchingCost`,
  `Papers.arxiv_2603_00677.diagBottleneckDist`: diagonal-padded planar $L^\infty$
  partial-matching costs and bottleneck distance $d_B$.
- `Papers.arxiv_2603_00677.diagBottleneckDist_le_of_isDiagBottleneckMatched`,
  `Papers.arxiv_2603_00677.isDiagBottleneckMatched_of_diagBottleneckDist_le`,
  `Papers.arxiv_2603_00677.diagBottleneckDist_le_iff_isDiagBottleneckMatched`: exact bridge
  between `diagBottleneckDist` and `AlgebraicTopology.IsDiagBottleneckMatched`.
- `Papers.arxiv_2603_00677.diagBottleneckDist_nonneg`,
  `Papers.arxiv_2603_00677.diagBottleneckDist_self`,
  `Papers.arxiv_2603_00677.diagBottleneckDist_comm`,
  `Papers.arxiv_2603_00677.diagBottleneckDist_triangle`,
  `Papers.arxiv_2603_00677.diagBottleneckDist_eq_zero_iff_offDiagMultiset_eq`: pseudometric
  laws and off-diagonal multiset zero-distance characterization.
- `Papers.arxiv_2603_00677.diagBottleneckDist_comp_equiv`,
  `Papers.arxiv_2603_00677.diagBottleneckDist_sumElim_diagonal_right`,
  `Papers.arxiv_2603_00677.diagBottleneckDist_sumElim_diagonal_left`,
  `Papers.arxiv_2603_00677.diagBottleneckDist_subtype_notMem_diagonal`: reindexing,
  diagonal-union, and off-diagonal subtype filtering invariances.
- `Papers.arxiv_2603_00677.exists_pequiv_diagMatchingCost_le_and_label_eq_of_diag_or_self`,
  `Papers.arxiv_2603_00677.diagBottleneckDist_le_of_self_or_diag`,
  `Papers.arxiv_2603_00677.diagBottleneckDist_fiber_le_of_diag_or_self`,
  `Papers.arxiv_2603_00677.diagBottleneckDist_fin_two_fin_three_eq_half`: self-indexed and
  label-preserving bottleneck stability bounds and nontriviality witness.

## Source correspondence

- Source file: `main.tex` (`arXiv:2603.00677v1`).
- `\label{sec:stability}` (preliminaries and metrics, lines 2023--2037):
  `Papers.arxiv_2603_00677.diagMatchingLeftCost`,
  `Papers.arxiv_2603_00677.diagMatchingRightCost`,
  `Papers.arxiv_2603_00677.diagMatchingCost`,
  `Papers.arxiv_2603_00677.diagBottleneckDist`,
  `Papers.arxiv_2603_00677.diagBottleneckDist_le_iff_isDiagBottleneckMatched`,
  `Papers.arxiv_2603_00677.diagBottleneckDist_nonneg`,
  `Papers.arxiv_2603_00677.diagBottleneckDist_self`,
  `Papers.arxiv_2603_00677.diagBottleneckDist_comm`,
  `Papers.arxiv_2603_00677.diagBottleneckDist_triangle`,
  `Papers.arxiv_2603_00677.diagBottleneckDist_eq_zero_iff_offDiagMultiset_eq`,
  `Papers.arxiv_2603_00677.diagBottleneckDist_comp_equiv`,
  `Papers.arxiv_2603_00677.diagBottleneckDist_subtype_notMem_diagonal`,
  `Papers.arxiv_2603_00677.diagBottleneckDist_fin_two_fin_three_eq_half`.
- `\label{sec:stability-morse}`,
  `\label{cor:conley_stability}` (matching and label-fibered bottleneck bounds, lines
  2174--2298):
  `Papers.arxiv_2603_00677.exists_pequiv_diagMatchingCost_eq`,
  `Papers.arxiv_2603_00677.exists_pequiv_diagMatchingCost_le_and_label_eq_of_diag_or_self`,
  `Papers.arxiv_2603_00677.diagBottleneckDist_le_of_self_or_diag`,
  `Papers.arxiv_2603_00677.diagBottleneckDist_fiber_le_of_diag_or_self`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_00677

open AlgebraicTopology

/-! ### Real-valued diagonal-padded planar $L^\infty$ bottleneck distance $d_B$ -/

section DiagBottleneckDist

variable {ι ι₁ ι₂ ι₃ κ κ₁ κ₂ : Type*}

/-- Left index cost of $i \in \iota_1$ under a partial equivalence $m : \iota_1 \simeq. \iota_2$
in the planar $L^\infty$ metric, equal to $\mathrm{dist}(D_1(i), D_2(j))$ when
$m(i) = \mathrm{some}\,j$ and $\mathrm{dist}(D_1(i), \pi_\Delta(D_1(i)))$ when
$m(i) = \mathrm{none}$. -/
noncomputable def diagMatchingLeftCost (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂)
    (i : ι₁) : ℝ :=
  match m i with
  | some j => dist (D₁ i) (D₂ j)
  | none => dist (D₁ i) (diagonalProj (D₁ i))

/-- Definitional unfolding of `diagMatchingLeftCost`. -/
lemma diagMatchingLeftCost_def (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) (i : ι₁) :
    diagMatchingLeftCost D₁ D₂ m i =
      match m i with
      | some j => dist (D₁ i) (D₂ j)
      | none => dist (D₁ i) (diagonalProj (D₁ i)) := by rfl

/-- Evaluation of `diagMatchingLeftCost` when `m i = some j`. -/
lemma diagMatchingLeftCost_of_eq_some (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂)
    {i : ι₁} {j : ι₂} (h : m i = some j) :
    diagMatchingLeftCost D₁ D₂ m i = dist (D₁ i) (D₂ j) := by
  simp [diagMatchingLeftCost_def, h]

/-- Evaluation of `diagMatchingLeftCost` when `m i = none`. -/
@[simp, grind =]
lemma diagMatchingLeftCost_of_eq_none (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂)
    {i : ι₁} (h : m i = none) :
    diagMatchingLeftCost D₁ D₂ m i = dist (D₁ i) (diagonalProj (D₁ i)) := by
  simp [diagMatchingLeftCost_def, h]

/-- Nonnegativity of `diagMatchingLeftCost`. -/
lemma diagMatchingLeftCost_nonneg (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) (i : ι₁) :
    0 ≤ diagMatchingLeftCost D₁ D₂ m i := by
  rcases h : m i with _ | j
  · rw [diagMatchingLeftCost_of_eq_none _ _ _ h]; exact dist_nonneg
  · rw [diagMatchingLeftCost_of_eq_some _ _ _ h]; exact dist_nonneg

/-- Right index cost of $j \in \iota_2$ under a partial equivalence $m : \iota_1 \simeq. \iota_2$
in the planar $L^\infty$ metric, equal to $\mathrm{dist}(D_1(i), D_2(j))$ when
$m^{-1}(j) = \mathrm{some}\,i$ and $\mathrm{dist}(D_2(j), \pi_\Delta(D_2(j)))$ when
$m^{-1}(j) = \mathrm{none}$. -/
noncomputable def diagMatchingRightCost (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂)
    (j : ι₂) : ℝ :=
  match m.symm j with
  | some i => dist (D₁ i) (D₂ j)
  | none => dist (D₂ j) (diagonalProj (D₂ j))

/-- Definitional unfolding of `diagMatchingRightCost`. -/
lemma diagMatchingRightCost_def (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) (j : ι₂) :
    diagMatchingRightCost D₁ D₂ m j =
      match m.symm j with
      | some i => dist (D₁ i) (D₂ j)
      | none => dist (D₂ j) (diagonalProj (D₂ j)) := by rfl

/-- Evaluation of `diagMatchingRightCost` when `m.symm j = some i`. -/
lemma diagMatchingRightCost_of_symm_eq_some (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂)
    {j : ι₂} {i : ι₁} (h : m.symm j = some i) :
    diagMatchingRightCost D₁ D₂ m j = dist (D₁ i) (D₂ j) := by
  simp [diagMatchingRightCost_def, h]

/-- Evaluation of `diagMatchingRightCost` when `m.symm j = none`. -/
@[simp, grind =]
lemma diagMatchingRightCost_of_symm_eq_none (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂)
    {j : ι₂} (h : m.symm j = none) :
    diagMatchingRightCost D₁ D₂ m j = dist (D₂ j) (diagonalProj (D₂ j)) := by
  simp [diagMatchingRightCost_def, h]

/-- Duality between `diagMatchingRightCost` on `m` and `diagMatchingLeftCost` on `m.symm`. -/
lemma diagMatchingRightCost_eq_leftCost_symm (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (m : ι₁ ≃. ι₂) (j : ι₂) :
    diagMatchingRightCost D₁ D₂ m j = diagMatchingLeftCost D₂ D₁ m.symm j := by
  rcases h : m.symm j with _ | i
  · rw [diagMatchingRightCost_of_symm_eq_none _ _ _ h, diagMatchingLeftCost_of_eq_none _ _ _ h]
  · rw [diagMatchingRightCost_of_symm_eq_some _ _ _ h,
      diagMatchingLeftCost_of_eq_some _ _ _ h, dist_comm]

/-- Nonnegativity of `diagMatchingRightCost`. -/
lemma diagMatchingRightCost_nonneg (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) (j : ι₂) :
    0 ≤ diagMatchingRightCost D₁ D₂ m j := by
  rw [diagMatchingRightCost_eq_leftCost_symm]
  exact diagMatchingLeftCost_nonneg D₂ D₁ m.symm j

/-- Total diagonal-padded planar $L^\infty$ matching cost of $m : \iota_1 \simeq. \iota_2$ between
finite diagrams $D_1 : \iota_1 \to \mathbb{R} \times \mathbb{R}$ and
$D_2 : \iota_2 \to \mathbb{R} \times \mathbb{R}$, taking value $0$ on empty index factors. -/
noncomputable def diagMatchingCost [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) : ℝ :=
  max
    (if h₁ : (Finset.univ : Finset ι₁).Nonempty then
      Finset.univ.sup' h₁ (diagMatchingLeftCost D₁ D₂ m) else 0)
    (if h₂ : (Finset.univ : Finset ι₂).Nonempty then
      Finset.univ.sup' h₂ (diagMatchingRightCost D₁ D₂ m) else 0)

/-- Definitional unfolding of `diagMatchingCost`. -/
lemma diagMatchingCost_def [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    diagMatchingCost D₁ D₂ m =
      max
        (if h₁ : (Finset.univ : Finset ι₁).Nonempty then
          Finset.univ.sup' h₁ (diagMatchingLeftCost D₁ D₂ m) else 0)
        (if h₂ : (Finset.univ : Finset ι₂).Nonempty then
          Finset.univ.sup' h₂ (diagMatchingRightCost D₁ D₂ m) else 0) := by rfl

/-- On empty index types, `diagMatchingCost` vanishes. -/
@[simp, grind =]
lemma diagMatchingCost_of_isEmpty [Fintype ι₁] [Fintype ι₂] [IsEmpty ι₁] [IsEmpty ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    diagMatchingCost D₁ D₂ m = 0 := by
  simp [diagMatchingCost_def]

/-- Every left index cost is bounded above by `diagMatchingCost`. -/
lemma diagMatchingLeftCost_le_diagMatchingCost [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) (i : ι₁) :
    diagMatchingLeftCost D₁ D₂ m i ≤ diagMatchingCost D₁ D₂ m := by
  have hne : (Finset.univ : Finset ι₁).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [diagMatchingCost_def, dite_eq_left hne]
  exact (Finset.le_sup' (diagMatchingLeftCost D₁ D₂ m) (Finset.mem_univ i)).trans
    (le_max_left _ _)

/-- Every right index cost is bounded above by `diagMatchingCost`. -/
lemma diagMatchingRightCost_le_diagMatchingCost [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) (j : ι₂) :
    diagMatchingRightCost D₁ D₂ m j ≤ diagMatchingCost D₁ D₂ m := by
  have hne : (Finset.univ : Finset ι₂).Nonempty := ⟨j, Finset.mem_univ j⟩
  rw [diagMatchingCost_def, dite_eq_left hne]
  exact (Finset.le_sup' (diagMatchingRightCost D₁ D₂ m) (Finset.mem_univ j)).trans
    (le_max_right _ _)

/-- Nonnegativity of `diagMatchingCost`. -/
lemma diagMatchingCost_nonneg [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    0 ≤ diagMatchingCost D₁ D₂ m := by
  rw [diagMatchingCost_def]
  by_cases h₁ : (Finset.univ : Finset ι₁).Nonempty
  · obtain ⟨i, hi⟩ := h₁
    rw [dite_eq_left ⟨i, hi⟩]
    exact ((diagMatchingLeftCost_nonneg D₁ D₂ m i).trans
      (Finset.le_sup' (diagMatchingLeftCost D₁ D₂ m) hi)).trans (le_max_left _ _)
  · rw [dite_eq_right h₁]; exact le_max_left _ _

/-- Exact upper-bound characterization of `diagMatchingCost` across all finite index types. -/
@[grind =]
theorem diagMatchingCost_le_iff [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) (δ : ℝ) :
    diagMatchingCost D₁ D₂ m ≤ δ ↔
      0 ≤ δ ∧ (∀ i : ι₁, diagMatchingLeftCost D₁ D₂ m i ≤ δ) ∧
        (∀ j : ι₂, diagMatchingRightCost D₁ D₂ m j ≤ δ) := by
  constructor
  · intro h
    exact ⟨(diagMatchingCost_nonneg D₁ D₂ m).trans h,
      fun i ↦ (diagMatchingLeftCost_le_diagMatchingCost D₁ D₂ m i).trans h,
      fun j ↦ (diagMatchingRightCost_le_diagMatchingCost D₁ D₂ m j).trans h⟩
  · rintro ⟨hδ, hL, hR⟩
    rw [diagMatchingCost_def, max_le_iff]
    constructor
    · split_ifs with h₁
      · exact (Finset.sup'_le_iff h₁ _).mpr fun i _ ↦ hL i
      · exact hδ
    · split_ifs with h₂
      · exact (Finset.sup'_le_iff h₂ _).mpr fun j _ ↦ hR j
      · exact hδ

/-- Sufficient pointwise bounds for `diagMatchingCost D₁ D₂ m ≤ δ`. -/
lemma diagMatchingCost_le_of_bounds [Fintype ι₁] [Fintype ι₂]
    {D₁ : ι₁ → ℝ × ℝ} {D₂ : ι₂ → ℝ × ℝ} {m : ι₁ ≃. ι₂} {δ : ℝ} (hδ : 0 ≤ δ)
    (hpair : ∀ i j, m i = some j → dist (D₁ i) (D₂ j) ≤ δ)
    (hleft : ∀ i, m i = none → dist (D₁ i) (diagonalProj (D₁ i)) ≤ δ)
    (hright : ∀ j, m.symm j = none → dist (D₂ j) (diagonalProj (D₂ j)) ≤ δ) :
    diagMatchingCost D₁ D₂ m ≤ δ := by
  rw [diagMatchingCost_le_iff]
  refine ⟨hδ, fun i ↦ ?_, fun j ↦ ?_⟩
  · rcases h : m i with _ | j
    · rw [diagMatchingLeftCost_of_eq_none _ _ _ h]; exact hleft i h
    · rw [diagMatchingLeftCost_of_eq_some _ _ _ h]; exact hpair i j h
  · rcases h : m.symm j with _ | i
    · rw [diagMatchingRightCost_of_symm_eq_none _ _ _ h]; exact hright j h
    · rw [diagMatchingRightCost_of_symm_eq_some _ _ _ h]; exact hpair i j ((m.eq_some_iff).mp h)

/-- Symmetry of `diagMatchingCost` under passing to the inverse partial equivalence `m.symm`. -/
lemma diagMatchingCost_symm [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    diagMatchingCost D₂ D₁ m.symm = diagMatchingCost D₁ D₂ m := by
  apply le_antisymm <;> rw [diagMatchingCost_le_iff]
  · refine ⟨diagMatchingCost_nonneg D₁ D₂ m, fun j ↦ ?_, fun i ↦ ?_⟩
    · rw [← diagMatchingRightCost_eq_leftCost_symm]
      exact diagMatchingRightCost_le_diagMatchingCost D₁ D₂ m j
    · rw [diagMatchingRightCost_eq_leftCost_symm, PEquiv.symm_symm]
      exact diagMatchingLeftCost_le_diagMatchingCost D₁ D₂ m i
  · refine ⟨diagMatchingCost_nonneg D₂ D₁ m.symm, fun i ↦ ?_, fun j ↦ ?_⟩
    · have h := diagMatchingRightCost_le_diagMatchingCost D₂ D₁ m.symm i
      rwa [diagMatchingRightCost_eq_leftCost_symm, PEquiv.symm_symm] at h
    · rw [diagMatchingRightCost_eq_leftCost_symm]
      exact diagMatchingLeftCost_le_diagMatchingCost D₂ D₁ m.symm j

/-- Diagonal-padded planar $L^\infty$ bottleneck distance
$d_B(D_1, D_2) = \min_{m : \iota_1 \simeq. \iota_2} \mathrm{diagMatchingCost}(D_1, D_2, m)$. -/
noncomputable def diagBottleneckDist [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (diagMatchingCost D₁ D₂)

/-- Definitional unfolding of `diagBottleneckDist`. -/
lemma diagBottleneckDist_def [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    diagBottleneckDist D₁ D₂ =
      Finset.univ.inf' Finset.univ_nonempty (diagMatchingCost D₁ D₂) := by rfl

/-- Attainment of `diagBottleneckDist` by an optimal partial equivalence
$m : \iota_1 \simeq. \iota_2$. -/
theorem exists_pequiv_diagMatchingCost_eq [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    ∃ m : ι₁ ≃. ι₂, diagMatchingCost D₁ D₂ m = diagBottleneckDist D₁ D₂ := by
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (diagMatchingCost D₁ D₂)
  exact ⟨m, hm.symm⟩

/-- Every partial equivalence has matching cost at least `diagBottleneckDist`. -/
lemma diagBottleneckDist_le_diagMatchingCost [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    diagBottleneckDist D₁ D₂ ≤ diagMatchingCost D₁ D₂ m :=
  Finset.inf'_le (diagMatchingCost D₁ D₂) (Finset.mem_univ m)

/-- Existential upper-bound characterization of `diagBottleneckDist D₁ D₂ ≤ δ`. -/
@[grind =]
lemma diagBottleneckDist_le_iff [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (δ : ℝ) :
    diagBottleneckDist D₁ D₂ ≤ δ ↔ ∃ m : ι₁ ≃. ι₂, diagMatchingCost D₁ D₂ m ≤ δ := by
  rw [diagBottleneckDist_def, Finset.inf'_le_iff]
  exact ⟨fun ⟨m, _, hm⟩ ↦ ⟨m, hm⟩, fun ⟨m, hm⟩ ↦ ⟨m, Finset.mem_univ m, hm⟩⟩

/-- Universal lower-bound characterization of `δ ≤ diagBottleneckDist D₁ D₂`. -/
@[grind =]
lemma le_diagBottleneckDist_iff [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (δ : ℝ) :
    δ ≤ diagBottleneckDist D₁ D₂ ↔ ∀ m : ι₁ ≃. ι₂, δ ≤ diagMatchingCost D₁ D₂ m := by
  rw [diagBottleneckDist_def, Finset.le_inf'_iff]
  exact ⟨fun h m ↦ h m (Finset.mem_univ m), fun h m _ ↦ h m⟩

/-- Infimum characterization of `diagBottleneckDist` over `Set.univ`. -/
theorem diagBottleneckDist_eq_sInf [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    diagBottleneckDist D₁ D₂ = sInf ((diagMatchingCost D₁ D₂) '' Set.univ) := by
  rw [diagBottleneckDist_def, Finset.inf'_eq_csInf_image]
  simp

/-- On empty index types, `diagBottleneckDist` vanishes. -/
@[simp, grind =]
lemma diagBottleneckDist_of_isEmpty [Fintype ι₁] [Fintype ι₂] [IsEmpty ι₁] [IsEmpty ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    diagBottleneckDist D₁ D₂ = 0 := by
  obtain ⟨m, hm⟩ := exists_pequiv_diagMatchingCost_eq D₁ D₂
  rw [← hm, diagMatchingCost_of_isEmpty]

/-- Every diagonal-padded planar $L^\infty$ bottleneck $\delta$-matching bounds
`diagBottleneckDist` above by $\delta$. -/
theorem diagBottleneckDist_le_of_isDiagBottleneckMatched [Fintype ι₁] [Fintype ι₂]
    {D₁ : ι₁ → ℝ × ℝ} {D₂ : ι₂ → ℝ × ℝ} {δ : ℝ} (h : IsDiagBottleneckMatched D₁ D₂ δ) :
    diagBottleneckDist D₁ D₂ ≤ δ := by
  rcases (isDiagBottleneckMatched_iff D₁ D₂ δ).mp h with ⟨hδ, m, hpair, hleft, hright⟩
  exact (diagBottleneckDist_le_diagMatchingCost D₁ D₂ m).trans
    (diagMatchingCost_le_of_bounds hδ hpair hleft hright)

/-- Any upper bound `diagBottleneckDist D₁ D₂ ≤ δ` yields `IsDiagBottleneckMatched D₁ D₂ δ`. -/
theorem isDiagBottleneckMatched_of_diagBottleneckDist_le [Fintype ι₁] [Fintype ι₂]
    {D₁ : ι₁ → ℝ × ℝ} {D₂ : ι₂ → ℝ × ℝ} {δ : ℝ} (h : diagBottleneckDist D₁ D₂ ≤ δ) :
    IsDiagBottleneckMatched D₁ D₂ δ := by
  obtain ⟨m, hm⟩ := (diagBottleneckDist_le_iff D₁ D₂ δ).mp h
  rcases (diagMatchingCost_le_iff D₁ D₂ m δ).mp hm with ⟨hδ, hL, hR⟩
  rw [isDiagBottleneckMatched_iff]
  refine ⟨hδ, m, fun i j hij ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · exact (diagMatchingLeftCost_of_eq_some D₁ D₂ m hij).symm ▸ hL i
  · exact (diagMatchingLeftCost_of_eq_none D₁ D₂ m hi).symm ▸ hL i
  · exact (diagMatchingRightCost_of_symm_eq_none D₁ D₂ m hj).symm ▸ hR j

/-- For any $\delta \ge 0$, `diagBottleneckDist D₁ D₂ ≤ δ` holds if and only if
`IsDiagBottleneckMatched D₁ D₂ δ`. -/
theorem diagBottleneckDist_le_iff_isDiagBottleneckMatched [Fintype ι₁] [Fintype ι₂]
    {D₁ : ι₁ → ℝ × ℝ} {D₂ : ι₂ → ℝ × ℝ} {δ : ℝ} (hδ : 0 ≤ δ) :
    diagBottleneckDist D₁ D₂ ≤ δ ↔ IsDiagBottleneckMatched D₁ D₂ δ := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := (diagBottleneckDist_le_iff D₁ D₂ δ).mp h
    rcases (diagMatchingCost_le_iff D₁ D₂ m δ).mp hm with ⟨-, hL, hR⟩
    exact (isDiagBottleneckMatched_iff D₁ D₂ δ).mpr ⟨hδ, m,
      fun i j hij ↦ (diagMatchingLeftCost_of_eq_some D₁ D₂ m hij).symm ▸ hL i,
      fun i hi ↦ (diagMatchingLeftCost_of_eq_none D₁ D₂ m hi).symm ▸ hL i,
      fun j hj ↦ (diagMatchingRightCost_of_symm_eq_none D₁ D₂ m hj).symm ▸ hR j⟩
  · exact diagBottleneckDist_le_of_isDiagBottleneckMatched

/-- Nonnegativity of `diagBottleneckDist`. -/
theorem diagBottleneckDist_nonneg [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    0 ≤ diagBottleneckDist D₁ D₂ :=
  (le_diagBottleneckDist_iff D₁ D₂ 0).mpr (diagMatchingCost_nonneg D₁ D₂)

/-- Reflexivity of `diagBottleneckDist`: $d_B(D, D) = 0$. -/
@[simp, grind =]
theorem diagBottleneckDist_self [Fintype ι] (D : ι → ℝ × ℝ) :
    diagBottleneckDist D D = 0 :=
  le_antisymm (diagBottleneckDist_le_of_isDiagBottleneckMatched (IsDiagBottleneckMatched.refl D))
    (diagBottleneckDist_nonneg D D)

/-- Symmetry of `diagBottleneckDist` across arbitrary finite index types. -/
theorem diagBottleneckDist_comm [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    diagBottleneckDist D₁ D₂ = diagBottleneckDist D₂ D₁ :=
  le_antisymm
    (diagBottleneckDist_le_of_isDiagBottleneckMatched
      (isDiagBottleneckMatched_of_diagBottleneckDist_le (D₁ := D₂) (D₂ := D₁) le_rfl).symm)
    (diagBottleneckDist_le_of_isDiagBottleneckMatched
      (isDiagBottleneckMatched_of_diagBottleneckDist_le (D₁ := D₁) (D₂ := D₂) le_rfl).symm)

/-- Triangle inequality for `diagBottleneckDist` across finite index types
$\iota_1, \iota_2, \iota_3$. -/
theorem diagBottleneckDist_triangle [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (D₃ : ι₃ → ℝ × ℝ) :
    diagBottleneckDist D₁ D₃ ≤ diagBottleneckDist D₁ D₂ + diagBottleneckDist D₂ D₃ :=
  diagBottleneckDist_le_of_isDiagBottleneckMatched
    ((isDiagBottleneckMatched_of_diagBottleneckDist_le (D₁ := D₁) (D₂ := D₂) le_rfl).trans
      (isDiagBottleneckMatched_of_diagBottleneckDist_le (D₁ := D₂) (D₂ := D₃) le_rfl))

/-- Zero-distance characterization: `diagBottleneckDist D₁ D₂ = 0` holds if and only if $D_1$ and
$D_2$ have the same off-diagonal multiset `offDiagMultiset D₁ = offDiagMultiset D₂`. -/
theorem diagBottleneckDist_eq_zero_iff_offDiagMultiset_eq [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    diagBottleneckDist D₁ D₂ = 0 ↔ offDiagMultiset D₁ = offDiagMultiset D₂ := by
  rw [← planarBottleneckDist_eq_zero_iff_offDiagMultiset_eq]
  constructor
  · intro h
    have hm : IsDiagBottleneckMatched D₁ D₂ 0 :=
      isDiagBottleneckMatched_of_diagBottleneckDist_le h.le
    exact le_antisymm (by simpa using hm.planarBottleneckDist_le_two_mul)
      (planarBottleneckDist_nonneg D₁ D₂)
  · intro h
    have hm : IsDiagBottleneckMatched D₁ D₂ 0 :=
      isDiagBottleneckMatched_of_planarBottleneckDist_le h.le
    exact le_antisymm (diagBottleneckDist_le_of_isDiagBottleneckMatched hm)
      (diagBottleneckDist_nonneg D₁ D₂)

private lemma diagBottleneckDist_congr_of_planar_eq_zero
    [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    {A₁ : ι₁ → ℝ × ℝ} {B₁ : κ₁ → ℝ × ℝ} {A₂ : ι₂ → ℝ × ℝ} {B₂ : κ₂ → ℝ × ℝ}
    (h₁ : planarBottleneckDist A₁ B₁ = 0) (h₂ : planarBottleneckDist A₂ B₂ = 0) :
    diagBottleneckDist A₁ A₂ = diagBottleneckDist B₁ B₂ := by
  have hd₁ : diagBottleneckDist A₁ B₁ = 0 :=
    le_antisymm
      (diagBottleneckDist_le_of_isDiagBottleneckMatched
        (isDiagBottleneckMatched_of_planarBottleneckDist_le h₁.le))
      (diagBottleneckDist_nonneg A₁ B₁)
  have hd₂ : diagBottleneckDist A₂ B₂ = 0 :=
    le_antisymm
      (diagBottleneckDist_le_of_isDiagBottleneckMatched
        (isDiagBottleneckMatched_of_planarBottleneckDist_le h₂.le))
      (diagBottleneckDist_nonneg A₂ B₂)
  refine le_antisymm ?_ ?_
  · linarith [diagBottleneckDist_triangle A₁ B₁ A₂, diagBottleneckDist_triangle B₁ B₂ A₂,
      diagBottleneckDist_comm B₂ A₂]
  · linarith [diagBottleneckDist_triangle B₁ A₁ B₂, diagBottleneckDist_triangle A₁ A₂ B₂,
      diagBottleneckDist_comm B₁ A₁]

/-- Bijective reindexing invariance of `diagBottleneckDist` along $e_1 : \kappa_1 \simeq \iota_1$
and $e_2 : \kappa_2 \simeq \iota_2$. -/
theorem diagBottleneckDist_comp_equiv [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (e₁ : κ₁ ≃ ι₁) (e₂ : κ₂ ≃ ι₂) :
    diagBottleneckDist (D₁ ∘ e₁) (D₂ ∘ e₂) = diagBottleneckDist D₁ D₂ := by
  refine diagBottleneckDist_congr_of_planar_eq_zero ?_ ?_ <;>
    rw [planarBottleneckDist_comp_equiv_left, planarBottleneckDist_self]

/-- Left reindexing invariance of `diagBottleneckDist`. -/
theorem diagBottleneckDist_comp_equiv_left [Fintype ι₁] [Fintype ι₂] [Fintype κ₁]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (e₁ : κ₁ ≃ ι₁) :
    diagBottleneckDist (D₁ ∘ e₁) D₂ = diagBottleneckDist D₁ D₂ :=
  diagBottleneckDist_comp_equiv D₁ D₂ e₁ (Equiv.refl ι₂)

/-- Right reindexing invariance of `diagBottleneckDist`. -/
theorem diagBottleneckDist_comp_equiv_right [Fintype ι₁] [Fintype ι₂] [Fintype κ₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (e₂ : κ₂ ≃ ι₂) :
    diagBottleneckDist D₁ (D₂ ∘ e₂) = diagBottleneckDist D₁ D₂ :=
  diagBottleneckDist_comp_equiv D₁ D₂ (Equiv.refl ι₁) e₂

/-- Right diagonal disjoint-union invariance: $d_B(D_1, D_2 \sqcup \Delta_K) = d_B(D_1, D_2)$
whenever every $\Delta_K(k)$ lies on `Set.diagonal ℝ`. -/
theorem diagBottleneckDist_sumElim_diagonal_right [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) {ΔK : κ → ℝ × ℝ}
    (hΔ : ∀ k : κ, ΔK k ∈ Set.diagonal ℝ) :
    diagBottleneckDist D₁ (Sum.elim D₂ ΔK) = diagBottleneckDist D₁ D₂ := by
  refine diagBottleneckDist_congr_of_planar_eq_zero (planarBottleneckDist_self D₁) ?_
  rw [planarBottleneckDist_comm, planarBottleneckDist_sumElim_diagonal_right D₂ D₂ hΔ,
    planarBottleneckDist_self]

/-- Left diagonal disjoint-union invariance: $d_B(\Delta_K \sqcup D_1, D_2) = d_B(D_1, D_2)$
whenever every $\Delta_K(k)$ lies on `Set.diagonal ℝ`. -/
theorem diagBottleneckDist_sumElim_diagonal_left [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) {ΔK : κ → ℝ × ℝ}
    (hΔ : ∀ k : κ, ΔK k ∈ Set.diagonal ℝ) :
    diagBottleneckDist (Sum.elim ΔK D₁) D₂ = diagBottleneckDist D₁ D₂ := by
  have hswap : Sum.elim ΔK D₁ = Sum.elim D₁ ΔK ∘ Equiv.sumComm κ ι₁ :=
    funext fun x ↦ by rcases x with k | i <;> rfl
  rw [hswap, diagBottleneckDist_comp_equiv_left, diagBottleneckDist_comm,
    diagBottleneckDist_sumElim_diagonal_right D₂ D₁ hΔ, diagBottleneckDist_comm]

/-- Filtering the left diagram to off-diagonal indices `{i : ι₁ // D₁ i ∉ Set.diagonal ℝ}`
preserves `diagBottleneckDist`. -/
theorem diagBottleneckDist_subtype_notMem_diagonal_left [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) [Fintype {i : ι₁ // D₁ i ∉ Set.diagonal ℝ}] :
    diagBottleneckDist (fun x : {i : ι₁ // D₁ i ∉ Set.diagonal ℝ} ↦ D₁ x.1) D₂ =
      diagBottleneckDist D₁ D₂ := by
  let _ : Fintype {i : ι₁ // ¬ D₁ i ∉ Set.diagonal ℝ} := Fintype.ofFinite _
  let e : {i : ι₁ // D₁ i ∉ Set.diagonal ℝ} ⊕ {i : ι₁ // ¬ D₁ i ∉ Set.diagonal ℝ} ≃ ι₁ :=
    @Equiv.sumCompl ι₁ (fun i ↦ D₁ i ∉ Set.diagonal ℝ) (Classical.decPred _)
  have hsum : Sum.elim (fun x : {i : ι₁ // D₁ i ∉ Set.diagonal ℝ} ↦ D₁ x.1)
      (fun y : {i : ι₁ // ¬ D₁ i ∉ Set.diagonal ℝ} ↦ D₁ y.1) = D₁ ∘ e :=
    funext fun s ↦ by rcases s with x | y <;> rfl
  calc diagBottleneckDist (fun x : {i : ι₁ // D₁ i ∉ Set.diagonal ℝ} ↦ D₁ x.1) D₂
      = diagBottleneckDist D₂ (fun x : {i : ι₁ // D₁ i ∉ Set.diagonal ℝ} ↦ D₁ x.1) :=
        diagBottleneckDist_comm _ _
    _ = diagBottleneckDist D₂
          (Sum.elim (fun x : {i : ι₁ // D₁ i ∉ Set.diagonal ℝ} ↦ D₁ x.1)
            (fun y : {i : ι₁ // ¬ D₁ i ∉ Set.diagonal ℝ} ↦ D₁ y.1)) :=
        (diagBottleneckDist_sumElim_diagonal_right _ _ fun y ↦ Classical.not_not.mp y.2).symm
    _ = diagBottleneckDist (D₁ ∘ e) D₂ := by rw [hsum, diagBottleneckDist_comm]
    _ = diagBottleneckDist D₁ D₂ := diagBottleneckDist_comp_equiv_left D₁ D₂ e

/-- Filtering the right diagram to off-diagonal indices `{j : ι₂ // D₂ j ∉ Set.diagonal ℝ}`
preserves `diagBottleneckDist`. -/
theorem diagBottleneckDist_subtype_notMem_diagonal_right [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) [Fintype {j : ι₂ // D₂ j ∉ Set.diagonal ℝ}] :
    diagBottleneckDist D₁ (fun y : {j : ι₂ // D₂ j ∉ Set.diagonal ℝ} ↦ D₂ y.1) =
      diagBottleneckDist D₁ D₂ := by
  rw [diagBottleneckDist_comm, diagBottleneckDist_subtype_notMem_diagonal_left,
    diagBottleneckDist_comm]

/-- Filtering both diagrams to off-diagonal subtypes `{i // D i ∉ Set.diagonal ℝ}` preserves
`diagBottleneckDist`. -/
theorem diagBottleneckDist_subtype_notMem_diagonal [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    [Fintype {i : ι₁ // D₁ i ∉ Set.diagonal ℝ}] [Fintype {j : ι₂ // D₂ j ∉ Set.diagonal ℝ}] :
    diagBottleneckDist (fun x : {i : ι₁ // D₁ i ∉ Set.diagonal ℝ} ↦ D₁ x.1)
      (fun y : {j : ι₂ // D₂ j ∉ Set.diagonal ℝ} ↦ D₂ y.1) =
      diagBottleneckDist D₁ D₂ := by
  rw [diagBottleneckDist_subtype_notMem_diagonal_left,
    diagBottleneckDist_subtype_notMem_diagonal_right]

private def partialRefl (P : ι → Prop) [DecidablePred P] : ι ≃. ι where
  toFun i := if P i then some i else none
  invFun j := if P j then some j else none
  inv i j := by
    split_ifs with hpj hpi hpi' <;> simp only [Option.some.injEq, iff_false, false_iff]
    · exact eq_comm
    · rintro rfl; exact hpi hpj
    · rintro rfl; exact hpj hpi'

/-- Label-preserving partial matching bound: if every index $i \in \iota$ satisfies either the
short-bar diagonal bound for both $D_1(i)$ and $D_2(i)$ or the matched-bar bound
$\mathrm{dist}(D_1(i), D_2(i)) \le \varepsilon$ with equal labels $L_1(i) = L_2(i)$, then there
exists a partial equivalence $m : \iota \simeq. \iota$ achieving `diagMatchingCost D₁ D₂ m ≤ ε`
that preserves labels on every matched pair. -/
theorem exists_pequiv_diagMatchingCost_le_and_label_eq_of_diag_or_self {α : Type*} [Fintype ι]
    {D₁ D₂ : ι → ℝ × ℝ} {L₁ L₂ : ι → α} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i : ι,
      (dist (D₁ i) (diagonalProj (D₁ i)) ≤ ε ∧ dist (D₂ i) (diagonalProj (D₂ i)) ≤ ε) ∨
        (dist (D₁ i) (D₂ i) ≤ ε ∧ L₁ i = L₂ i)) :
    ∃ m : ι ≃. ι, diagMatchingCost D₁ D₂ m ≤ ε ∧ ∀ i j : ι, m i = some j → L₁ i = L₂ j := by
  classical
  let P : ι → Prop := fun i ↦ dist (D₁ i) (D₂ i) ≤ ε ∧ L₁ i = L₂ i
  let m : ι ≃. ι := partialRefl P
  refine ⟨m, diagMatchingCost_le_of_bounds hε (fun i j hij ↦ ?_) (fun i hi ↦ ?_)
    (fun j hj ↦ ?_), fun i j hij ↦ ?_⟩
  · change (if P i then some i else none) = some j at hij
    split_ifs at hij with hpi
    simp only [Option.some.injEq] at hij; exact hij ▸ hpi.1
  · have hnpi : ¬ P i := fun hpi ↦ by simp [m, partialRefl, hpi] at hi
    exact ((h i).resolve_right hnpi).1
  · have hnpj : ¬ P j := fun hpj ↦ by simp [m, partialRefl, PEquiv.symm, hpj] at hj
    exact ((h j).resolve_right hnpj).2
  · change (if P i then some i else none) = some j at hij
    split_ifs at hij with hpi
    simp only [Option.some.injEq] at hij; exact hij ▸ hpi.2

/-- Self-indexed bottleneck stability bound: if for every $i \in \iota$ either
$\mathrm{dist}(D_1(i), D_2(i)) \le \varepsilon$ or both $D_1(i)$ and $D_2(i)$ lie within planar
$L^\infty$ distance $\varepsilon$ of `Set.diagonal ℝ`, then `diagBottleneckDist D₁ D₂ ≤ ε`. -/
theorem diagBottleneckDist_le_of_self_or_diag [Fintype ι]
    {D₁ D₂ : ι → ℝ × ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i : ι, dist (D₁ i) (D₂ i) ≤ ε ∨
      (dist (D₁ i) (diagonalProj (D₁ i)) ≤ ε ∧ dist (D₂ i) (diagonalProj (D₂ i)) ≤ ε)) :
    diagBottleneckDist D₁ D₂ ≤ ε := by
  obtain ⟨m, hm, -⟩ := exists_pequiv_diagMatchingCost_le_and_label_eq_of_diag_or_self
    (L₁ := fun _ : ι ↦ ()) (L₂ := fun _ : ι ↦ ()) hε
    (fun i ↦ (h i).symm.imp id fun hd ↦ ⟨hd, rfl⟩)
  exact (diagBottleneckDist_le_diagMatchingCost D₁ D₂ m).trans hm

/-- Fibered label-preserving bottleneck stability bound: if every index $i \in \iota$ satisfies
either the short-bar diagonal bound for both $D_1(i)$ and $D_2(i)$ or
$\mathrm{dist}(D_1(i), D_2(i)) \le \varepsilon$ with $L_1(i) = L_2(i)$, then for every label value
$a \in \alpha$ the restricted fiber diagrams on `{i // L₁ i = a}` and `{i // L₂ i = a}` have
`diagBottleneckDist ≤ ε`. -/
theorem diagBottleneckDist_fiber_le_of_diag_or_self {α : Type*}
    {D₁ D₂ : ι → ℝ × ℝ} {L₁ L₂ : ι → α} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i : ι,
      (dist (D₁ i) (diagonalProj (D₁ i)) ≤ ε ∧ dist (D₂ i) (diagonalProj (D₂ i)) ≤ ε) ∨
        (dist (D₁ i) (D₂ i) ≤ ε ∧ L₁ i = L₂ i))
    (a : α) [Fintype {i : ι // L₁ i = a}] [Fintype {i : ι // L₂ i = a}] :
    diagBottleneckDist (fun x : {i : ι // L₁ i = a} ↦ D₁ x.1)
      (fun y : {i : ι // L₂ i = a} ↦ D₂ y.1) ≤ ε := by
  classical
  let P : ι → Prop := fun i ↦ dist (D₁ i) (D₂ i) ≤ ε ∧ L₁ i = L₂ i
  let m : {i : ι // L₁ i = a} ≃. {i : ι // L₂ i = a} :=
    { toFun := fun x ↦ if hp : P x.1 then some ⟨x.1, hp.2.symm.trans x.2⟩ else none
      invFun := fun y ↦ if hp : P y.1 then some ⟨y.1, hp.2.trans y.2⟩ else none
      inv := fun x y ↦ by
        split_ifs with hpy hpx hpx' <;>
          simp only [Option.some.injEq, Subtype.ext_iff, iff_false, false_iff]
        · exact eq_comm
        · intro heq; exact hpx (heq ▸ hpy)
        · intro heq; exact hpy (heq ▸ hpx') }
  refine (diagBottleneckDist_le_diagMatchingCost _ _ m).trans ?_
  refine diagMatchingCost_le_of_bounds hε (fun x y hxy ↦ ?_) (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · change (if hp : P x.1 then some ⟨x.1, hp.2.symm.trans x.2⟩ else none) = some y at hxy
    split_ifs at hxy with hpx
    simp only [Option.some.injEq, Subtype.ext_iff] at hxy
    exact hxy ▸ hpx.1
  · have hnpx : ¬ P x.1 := fun hpx ↦ by simp [m, hpx] at hx
    exact ((h x.1).resolve_right hnpx).1
  · have hnpy : ¬ P y.1 := fun hpy ↦ by simp [m, PEquiv.symm, hpy] at hy
    exact ((h y.1).resolve_right hnpy).2

end DiagBottleneckDist

/-! ### Concrete nontriviality and non-degeneracy witness -/

section SanityWitnesses

/-- Concrete exact bottleneck evaluation on nontrivial index types `Fin 2` and `Fin 3`:
$d_B([(4, 0), (9, 5)], [(4, 0), (9, 5), (2, 1)]) = 1/2$, confirming positive matching at
$\delta = 1/2$ and strict separation from $0$ (and failure at $\delta = 1/4$). -/
theorem diagBottleneckDist_fin_two_fin_three_eq_half :
    let D₁ : Fin 2 → ℝ × ℝ := ![(4, 0), (9, 5)]
    let D₂ : Fin 3 → ℝ × ℝ := ![(4, 0), (9, 5), (2, 1)]
    diagBottleneckDist D₁ D₂ = 1 / 2 ∧
      ¬ diagBottleneckDist D₁ D₂ ≤ 1 / 4 := by
  intro D₁ D₂
  have heq : diagBottleneckDist D₁ D₂ = 1 / 2 := by
    apply le_antisymm
    · let m : Fin 2 ≃. Fin 3 :=
        { toFun := fun i ↦ if i = 0 then some 0 else some 1
          invFun := fun j ↦ if j = 0 then some 0 else if j = 1 then some 1 else none
          inv := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp }
      refine (diagBottleneckDist_le_diagMatchingCost D₁ D₂ m).trans ?_
      refine diagMatchingCost_le_of_bounds (by norm_num) (fun i j hij ↦ ?_)
        (fun i hi ↦ ?_) (fun j hj ↦ ?_)
      · fin_cases i <;> fin_cases j <;> simp [m, D₁, D₂] at hij ⊢
      · fin_cases i <;> simp [m] at hi
      · fin_cases j
        · simp [m, PEquiv.symm] at hj
        · simp [m, PEquiv.symm] at hj
        · rw [dist_diagonalProj]; norm_num [D₂]
    · rw [le_diagBottleneckDist_iff]
      intro m
      rcases h0 : m.symm 0 with _ | i₀
      · have hR := diagMatchingRightCost_le_diagMatchingCost D₁ D₂ m 0
        rw [diagMatchingRightCost_of_symm_eq_none _ _ _ h0, dist_diagonalProj] at hR
        norm_num [D₂] at hR; linarith
      · rcases h1 : m.symm 1 with _ | i₁
        · have hR := diagMatchingRightCost_le_diagMatchingCost D₁ D₂ m 1
          rw [diagMatchingRightCost_of_symm_eq_none _ _ _ h1, dist_diagonalProj] at hR
          norm_num [D₂] at hR; linarith
        · rcases h2 : m.symm 2 with _ | i₂
          · have hR := diagMatchingRightCost_le_diagMatchingCost D₁ D₂ m 2
            rw [diagMatchingRightCost_of_symm_eq_none _ _ _ h2, dist_diagonalProj] at hR
            norm_num [D₂] at hR; linarith
          · exfalso
            have hm0 : m i₀ = some 0 := (m.eq_some_iff).mp h0
            have hm1 : m i₁ = some 1 := (m.eq_some_iff).mp h1
            have hm2 : m i₂ = some 2 := (m.eq_some_iff).mp h2
            fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  exact ⟨heq, by linarith⟩

end SanityWitnesses

end Papers.arxiv_2603_00677

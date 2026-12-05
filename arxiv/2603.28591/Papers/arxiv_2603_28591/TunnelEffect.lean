module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kuehn, Sara-Viola Kuntz, Tobias
   Wöhrer, "Universal Approximation Constraints of Narrow ResNets: The Tunnel Effect",
   arXiv:2603.28591 (v1), https://arxiv.org/abs/2603.28591v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28591.Defs

import PaperLib.Geometry.Convex.RadialArea
import PaperLib.Geometry.Convex.StarBody
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Global Topological Restrictions and the Tunnel Effect

Formalizes Section 2.5 of `arXiv:2603.28591v1` under standard Lean axioms, establishing the
non-compactness of sub- and super-level sets for `C^1` maps without critical points and showing
how these topological barriers propagate to continuous maps in a uniform `μ`-tube.

## Main declarations

- `levelSet`, `sublevelSet`, `strictSublevelSet`, `superlevelSet`, `strictSuperlevelSet`:
  level, sub-level, and super-level sets with `_def` and `@[simp, grind =]` `_mem_iff` APIs.
- `exists_strict_levelsets_nonempty_of_no_critical_points`,
  `not_isCompact_sublevelSet_of_no_critical_points`,
  `not_isCompact_superlevelSet_of_no_critical_points`: non-emptiness of strict level sets and
  non-compactness of sub- and super-level sets for `C^1` maps without critical points.
- `BinaryDataset`, `BinaryDataset.classZero`, `BinaryDataset.classOne`,
  `BinaryDataset.SuccessfullyClassifiesAt`, `BinaryDataset.SuccessfullyClassifies`,
  `decisionBoundary`: binary classification problem and decision boundary.
- `strictMonoOn_or_strictAntiOn_of_no_critical_points_1d`,
  `isLocallyMonotone_or_strictMono_1d`, `levelsets_eq_of_strictMonoOn_1d`,
  `levelsets_eq_of_strictAntiOn_1d`: 1D monotonicity and interval-shaped level sets.
- `constraints_1d_real`, `constraints_1d`, `centeredQuadraticDataset1D`,
  `not_successfullyClassifiesAt_of_endpoints_1d`, `not_successfullyClassifiesAt_centered_1d`:
  one-dimensional topological obstruction and centered quadratic classification impossibility.
- `isConnected_frontier_closedBall`, `isConnected_frontier_of_isCompact_convex`: boundary
  connectedness for closed balls and arbitrary nonempty compact convex sets in dimension `≥ 2`.
- `constraints_nd`, `constraints_nd_of_convex`, `tunnel_decisionBoundary_intersects_frontier`,
  `quadraticTarget_levelSet_subset_interior_closedBall`: higher-dimensional tunnel effect forcing
  decision boundaries to intersect `∂K`.

## Source correspondence

- Definition 2.14 (`Section 2.5.1`): `levelSet`, `sublevelSet`, `strictSublevelSet`,
  `superlevelSet`, `strictSuperlevelSet`.
- Lemma 2.15:
  `exists_strict_levelsets_nonempty_of_no_critical_points`,
  `not_isCompact_sublevelSet_of_no_critical_points`,
  `not_isCompact_superlevelSet_of_no_critical_points`.
- Definition 2.16 & `\label{eq:levelsets}`: `BinaryDataset`,
  `BinaryDataset.classZero`, `BinaryDataset.classOne`, `BinaryDataset.SuccessfullyClassifies`,
  `BinaryDataset.SuccessfullyClassifiesAt`, `decisionBoundary`,
  `strictMonoOn_or_strictAntiOn_of_no_critical_points_1d`, `isLocallyMonotone_or_strictMono_1d`,
  `levelsets_eq_of_strictMonoOn_1d`, `levelsets_eq_of_strictAntiOn_1d`.
- Theorem 2.17 & Figure 5 centered
  task: `constraints_1d_real`, `constraints_1d`, `centeredQuadraticDataset1D`,
  `not_successfullyClassifiesAt_of_endpoints_1d`, `not_successfullyClassifiesAt_centered_1d`.
- Theorem 2.18 & nested classification discussion:
  `constraints_nd`, `constraints_nd_of_convex`, `tunnel_decisionBoundary_intersects_frontier`,
  `quadraticTarget_levelSet_subset_interior_closedBall`.
- Remark 2.19 (`Section 2.5.2` boundary connectedness): `isConnected_frontier_closedBall`,
  `isConnected_frontier_of_isCompact_convex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_28591

/-! ### Level, Sub-Level, and Super-Level Sets -/

/-- Level set `S_c(f) = {x ∈ X | f x = c}` of `f : α → ℝ` on domain `X`. -/
def levelSet {α : Type*} (X : Set α) (f : α → ℝ) (c : ℝ) : Set α := {x ∈ X | f x = c}

lemma levelSet_def {α : Type*} (X : Set α) (f : α → ℝ) (c : ℝ) :
    levelSet X f c = {x ∈ X | f x = c} := rfl

@[simp, grind =] lemma levelSet_mem_iff {α : Type*} {X : Set α} {f : α → ℝ} {c : ℝ} {x : α} :
    x ∈ levelSet X f c ↔ x ∈ X ∧ f x = c := Iff.rfl

/-- Sub-level set `S_c^≤(f) = {x ∈ X | f x ≤ c}` of `f : α → ℝ` on domain `X`. -/
def sublevelSet {α : Type*} (X : Set α) (f : α → ℝ) (c : ℝ) : Set α := {x ∈ X | f x ≤ c}

lemma sublevelSet_def {α : Type*} (X : Set α) (f : α → ℝ) (c : ℝ) :
    sublevelSet X f c = {x ∈ X | f x ≤ c} := rfl

@[simp, grind =] lemma sublevelSet_mem_iff {α : Type*} {X : Set α} {f : α → ℝ} {c : ℝ} {x : α} :
    x ∈ sublevelSet X f c ↔ x ∈ X ∧ f x ≤ c := Iff.rfl

/-- Strict sub-level set `S_c^<(f) = {x ∈ X | f x < c}` of `f : α → ℝ` on domain `X`. -/
def strictSublevelSet {α : Type*} (X : Set α) (f : α → ℝ) (c : ℝ) : Set α :=
  {x ∈ X | f x < c}

lemma strictSublevelSet_def {α : Type*} (X : Set α) (f : α → ℝ) (c : ℝ) :
    strictSublevelSet X f c = {x ∈ X | f x < c} := rfl

@[simp, grind =] lemma strictSublevelSet_mem_iff {α : Type*} {X : Set α} {f : α → ℝ} {c : ℝ}
    {x : α} : x ∈ strictSublevelSet X f c ↔ x ∈ X ∧ f x < c := Iff.rfl

/-- Super-level set `S_c^≥(f) = {x ∈ X | c ≤ f x}` of `f : α → ℝ` on domain `X`. -/
def superlevelSet {α : Type*} (X : Set α) (f : α → ℝ) (c : ℝ) : Set α := {x ∈ X | c ≤ f x}

lemma superlevelSet_def {α : Type*} (X : Set α) (f : α → ℝ) (c : ℝ) :
    superlevelSet X f c = {x ∈ X | c ≤ f x} := rfl

@[simp, grind =] lemma superlevelSet_mem_iff {α : Type*} {X : Set α} {f : α → ℝ} {c : ℝ} {x : α} :
    x ∈ superlevelSet X f c ↔ x ∈ X ∧ c ≤ f x := Iff.rfl

/-- Strict super-level set `S_c^>(f) = {x ∈ X | c < f x}` of `f : α → ℝ` on domain `X`. -/
def strictSuperlevelSet {α : Type*} (X : Set α) (f : α → ℝ) (c : ℝ) : Set α :=
  {x ∈ X | c < f x}

lemma strictSuperlevelSet_def {α : Type*} (X : Set α) (f : α → ℝ) (c : ℝ) :
    strictSuperlevelSet X f c = {x ∈ X | c < f x} := rfl

@[simp, grind =] lemma strictSuperlevelSet_mem_iff {α : Type*} {X : Set α} {f : α → ℝ} {c : ℝ}
    {x : α} : x ∈ strictSuperlevelSet X f c ↔ x ∈ X ∧ c < f x := Iff.rfl

private lemma strictSublevelSet_subset_sublevelSet {α : Type*} (X : Set α) (f : α → ℝ) (c : ℝ) :
    strictSublevelSet X f c ⊆ sublevelSet X f c := fun _ hx ↦ ⟨hx.1, hx.2.le⟩

private lemma strictSuperlevelSet_subset_superlevelSet {α : Type*} (X : Set α) (f : α → ℝ)
    (c : ℝ) : strictSuperlevelSet X f c ⊆ superlevelSet X f c := fun _ hx ↦ ⟨hx.1, hx.2.le⟩

private lemma isOpen_strictSublevelSet {α : Type*} [TopologicalSpace α] {X : Set α}
    (hX : IsOpen X) {f : α → ℝ} (hf : ContinuousOn f X) (c : ℝ) :
    IsOpen (strictSublevelSet X f c) := by
  simpa [strictSublevelSet, Set.inter_def] using hf.isOpen_inter_preimage hX isOpen_Iio

private lemma isOpen_strictSuperlevelSet {α : Type*} [TopologicalSpace α] {X : Set α}
    (hX : IsOpen X) {f : α → ℝ} (hf : ContinuousOn f X) (c : ℝ) :
    IsOpen (strictSuperlevelSet X f c) := by
  simpa [strictSuperlevelSet, Set.inter_def] using hf.isOpen_inter_preimage hX isOpen_Ioi

/-! ### Non-Compactness of Sub- and Super-Level Sets -/

private lemma exists_mem_strictSublevelSet_of_biInf_lt {α : Type*} {X : Set α} {f : α → ℝ}
    {c : ℝ} (hinf : (⨅ x ∈ X, (f x : EReal)) < (c : EReal)) :
    (strictSublevelSet X f c).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hle : (c : EReal) ≤ ⨅ x ∈ X, (f x : EReal) := by
    refine le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (not_lt.mp fun hlt ↦ ?_)
    have hmem : x ∈ strictSublevelSet X f c := ⟨hx, hlt⟩
    rw [hne] at hmem
    exact hmem
  exact not_le_of_gt hinf hle

private lemma exists_mem_strictSuperlevelSet_of_lt_biSup {α : Type*} {X : Set α} {f : α → ℝ}
    {c : ℝ} (hsup : (c : EReal) < ⨆ x ∈ X, (f x : EReal)) :
    (strictSuperlevelSet X f c).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hle : (⨆ x ∈ X, (f x : EReal)) ≤ (c : EReal) := by
    refine iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr (not_lt.mp fun hlt ↦ ?_)
    have hmem : x ∈ strictSuperlevelSet X f c := ⟨hx, hlt⟩
    rw [hne] at hmem
    exact hmem
  exact not_le_of_gt hsup hle

/-- On a nonempty open set `X ⊆ ℝ^{n_in}`, a `C^1` map without critical points has a nonempty
strictly open range interval `(⨅_X Φ̄, ⨆_X Φ̄)`, and every threshold strictly between the infimum
and supremum yields nonempty strict sub-level and strict super-level sets. -/
theorem exists_strict_levelsets_nonempty_of_no_critical_points {n_in : ℕ}
    {X : Set (Fin n_in → ℝ)} (hX_open : IsOpen X) (hX_ne : X.Nonempty)
    {Φ_bar : (Fin n_in → ℝ) → ℝ} (hΦ_reg : ContDiffOn ℝ 1 Φ_bar X)
    (hΦ_grad : ∀ x ∈ X, inputGrad Φ_bar x ≠ 0) :
    (⨅ x ∈ X, (Φ_bar x : EReal)) < ⨆ x ∈ X, (Φ_bar x : EReal) ∧
      ∀ c : ℝ, (⨅ x ∈ X, (Φ_bar x : EReal)) < (c : EReal) →
        (c : EReal) < ⨆ x ∈ X, (Φ_bar x : EReal) →
          (strictSublevelSet X Φ_bar c).Nonempty ∧ (strictSuperlevelSet X Φ_bar c).Nonempty := by
  have hlt : (⨅ x ∈ X, (Φ_bar x : EReal)) < ⨆ x ∈ X, (Φ_bar x : EReal) := by
    by_contra hle
    push Not at hle
    obtain ⟨x₀, hx₀⟩ := hX_ne
    have hconst : ∀ x ∈ X, Φ_bar x = Φ_bar x₀ := fun x hx ↦ by
      have h1 : (Φ_bar x : EReal) ≤ (Φ_bar x₀ : EReal) :=
        (le_biSup (fun y ↦ (Φ_bar y : EReal)) hx).trans
          (hle.trans (biInf_le (fun y ↦ (Φ_bar y : EReal)) hx₀))
      have h2 : (Φ_bar x₀ : EReal) ≤ (Φ_bar x : EReal) :=
        (le_biSup (fun y ↦ (Φ_bar y : EReal)) hx₀).trans
          (hle.trans (biInf_le (fun y ↦ (Φ_bar y : EReal)) hx))
      exact le_antisymm (EReal.coe_le_coe_iff.mp h1) (EReal.coe_le_coe_iff.mp h2)
    have hloc : Φ_bar =ᶠ[nhds x₀] fun _ ↦ Φ_bar x₀ :=
      Filter.eventuallyEq_of_mem (hX_open.mem_nhds hx₀) hconst
    have hfderiv : fderiv ℝ Φ_bar x₀ = 0 := by
      have hdiff : DifferentiableAt ℝ Φ_bar x₀ :=
        (hΦ_reg.differentiableOn one_ne_zero).differentiableAt (hX_open.mem_nhds hx₀)
      have hfd := (hasFDerivAt_const (𝕜 := ℝ) (Φ_bar x₀) x₀).congr_of_eventuallyEq hloc
      exact hfd.fderiv
    exact hΦ_grad x₀ hx₀ (inputGrad_eq_zero_iff.mpr hfderiv)
  exact ⟨hlt, fun _ hinf hsup ↦
    ⟨exists_mem_strictSublevelSet_of_biInf_lt hinf,
      exists_mem_strictSuperlevelSet_of_lt_biSup hsup⟩⟩

/-- For a `C^1` map `Φ_bar` without critical points on an open domain `X`, every sub-level set
`S_c^≤(Φ_bar)` with `⨅_X Φ_bar < c` is non-compact. -/
theorem not_isCompact_sublevelSet_of_no_critical_points {n_in : ℕ}
    {X : Set (Fin n_in → ℝ)} (hX_open : IsOpen X) {Φ_bar : (Fin n_in → ℝ) → ℝ}
    (hΦ_reg : ContDiffOn ℝ 1 Φ_bar X) (hΦ_grad : ∀ x ∈ X, inputGrad Φ_bar x ≠ 0) {c : ℝ}
    (hinf : (⨅ x ∈ X, (Φ_bar x : EReal)) < (c : EReal)) :
    ¬ IsCompact (sublevelSet X Φ_bar c) := by
  intro hcomp
  obtain ⟨y, hy⟩ := exists_mem_strictSublevelSet_of_biInf_lt hinf
  have hsub_ne : (sublevelSet X Φ_bar c).Nonempty := ⟨y, hy.1, hy.2.le⟩
  have hcont_sub : ContinuousOn Φ_bar (sublevelSet X Φ_bar c) :=
    hΦ_reg.continuousOn.mono fun _ hx ↦ hx.1
  obtain ⟨x_min, hx_min_sub, hx_min⟩ := hcomp.exists_isMinOn hsub_ne hcont_sub
  have hx_min_lt : Φ_bar x_min < c := (hx_min ⟨hy.1, hy.2.le⟩).trans_lt hy.2
  have hx_min_strict : x_min ∈ strictSublevelSet X Φ_bar c := ⟨hx_min_sub.1, hx_min_lt⟩
  have hopen_strict : IsOpen (strictSublevelSet X Φ_bar c) :=
    isOpen_strictSublevelSet hX_open hΦ_reg.continuousOn c
  have hnhds : sublevelSet X Φ_bar c ∈ nhds x_min :=
    Filter.mem_of_superset (hopen_strict.mem_nhds hx_min_strict)
      (strictSublevelSet_subset_sublevelSet X Φ_bar c)
  have hfderiv : fderiv ℝ Φ_bar x_min = 0 := (hx_min.isLocalMin hnhds).fderiv_eq_zero
  exact hΦ_grad x_min hx_min_sub.1 (inputGrad_eq_zero_iff.mpr hfderiv)

/-- For a `C^1` map `Φ_bar` without critical points on an open domain `X`, every super-level set
`S_c^≥(Φ_bar)` with `c < ⨆_X Φ_bar` is non-compact. -/
theorem not_isCompact_superlevelSet_of_no_critical_points {n_in : ℕ}
    {X : Set (Fin n_in → ℝ)} (hX_open : IsOpen X) {Φ_bar : (Fin n_in → ℝ) → ℝ}
    (hΦ_reg : ContDiffOn ℝ 1 Φ_bar X) (hΦ_grad : ∀ x ∈ X, inputGrad Φ_bar x ≠ 0) {c : ℝ}
    (hsup : (c : EReal) < ⨆ x ∈ X, (Φ_bar x : EReal)) :
    ¬ IsCompact (superlevelSet X Φ_bar c) := by
  intro hcomp
  obtain ⟨y, hy⟩ := exists_mem_strictSuperlevelSet_of_lt_biSup hsup
  have hsup_ne : (superlevelSet X Φ_bar c).Nonempty := ⟨y, hy.1, hy.2.le⟩
  have hcont_sup : ContinuousOn Φ_bar (superlevelSet X Φ_bar c) :=
    hΦ_reg.continuousOn.mono fun _ hx ↦ hx.1
  obtain ⟨x_max, hx_max_sup, hx_max⟩ := hcomp.exists_isMaxOn hsup_ne hcont_sup
  have hx_max_gt : c < Φ_bar x_max := hy.2.trans_le (hx_max ⟨hy.1, hy.2.le⟩)
  have hx_max_strict : x_max ∈ strictSuperlevelSet X Φ_bar c := ⟨hx_max_sup.1, hx_max_gt⟩
  have hopen_strict : IsOpen (strictSuperlevelSet X Φ_bar c) :=
    isOpen_strictSuperlevelSet hX_open hΦ_reg.continuousOn c
  have hnhds : superlevelSet X Φ_bar c ∈ nhds x_max :=
    Filter.mem_of_superset (hopen_strict.mem_nhds hx_max_strict)
      (strictSuperlevelSet_subset_superlevelSet X Φ_bar c)
  have hfderiv : fderiv ℝ Φ_bar x_max = 0 := (hx_max.isLocalMax hnhds).fderiv_eq_zero
  exact hΦ_grad x_max hx_max_sup.1 (inputGrad_eq_zero_iff.mpr hfderiv)

/-! ### Binary Classification, Decision Boundaries, and 1D Level Sets -/

/-- Binary classification dataset `A_{c₀, c₁}` on a nonempty compact domain `K ⊆ ℝ^{n_in}` with
distinct scalar labels `c₀ < c₁`. -/
structure BinaryDataset {n_in : ℕ} (K : Set (Fin n_in → ℝ)) (c₀ c₁ : ℝ) where
  /-- The underlying domain `K` is compact. -/
  isCompact_K : IsCompact K
  /-- The underlying domain `K` is nonempty. -/
  nonempty_K : K.Nonempty
  /-- Ordered class labels `c₀ < c₁`. -/
  hc_lt : c₀ < c₁
  /-- Number of samples `N_data`. -/
  N_data : ℕ
  /-- Sample feature vectors `x_i ∈ K`. -/
  pts : Fin N_data → Fin n_in → ℝ
  /-- Domain membership `x_i ∈ K`. -/
  pts_mem : ∀ i, pts i ∈ K
  /-- Sample labels `y_i ∈ {c₀, c₁}`. -/
  labels : Fin N_data → ℝ
  /-- Label dichotomy `y_i = c₀ ∨ y_i = c₁`. -/
  labels_mem : ∀ i, labels i = c₀ ∨ labels i = c₁

namespace BinaryDataset

/-- Subset `A_{c₀}` of feature points labeled `c₀`. -/
def classZero {n_in : ℕ} {K : Set (Fin n_in → ℝ)} {c₀ c₁ : ℝ}
    (D : BinaryDataset K c₀ c₁) : Set (Fin n_in → ℝ) :=
  D.pts '' {i | D.labels i = c₀}

lemma classZero_def {n_in : ℕ} {K : Set (Fin n_in → ℝ)} {c₀ c₁ : ℝ}
    (D : BinaryDataset K c₀ c₁) : D.classZero = D.pts '' {i | D.labels i = c₀} := rfl

@[simp, grind =] lemma mem_classZero_iff {n_in : ℕ} {K : Set (Fin n_in → ℝ)} {c₀ c₁ : ℝ}
    {D : BinaryDataset K c₀ c₁} {x : Fin n_in → ℝ} :
    x ∈ D.classZero ↔ ∃ i, D.labels i = c₀ ∧ D.pts i = x := Iff.rfl

lemma classZero_subset {n_in : ℕ} {K : Set (Fin n_in → ℝ)} {c₀ c₁ : ℝ}
    (D : BinaryDataset K c₀ c₁) : D.classZero ⊆ K := by
  rintro _ ⟨i, _, rfl⟩
  exact D.pts_mem i

/-- Subset `A_{c₁}` of feature points labeled `c₁`. -/
def classOne {n_in : ℕ} {K : Set (Fin n_in → ℝ)} {c₀ c₁ : ℝ}
    (D : BinaryDataset K c₀ c₁) : Set (Fin n_in → ℝ) :=
  D.pts '' {i | D.labels i = c₁}

lemma classOne_def {n_in : ℕ} {K : Set (Fin n_in → ℝ)} {c₀ c₁ : ℝ}
    (D : BinaryDataset K c₀ c₁) : D.classOne = D.pts '' {i | D.labels i = c₁} := rfl

@[simp, grind =] lemma mem_classOne_iff {n_in : ℕ} {K : Set (Fin n_in → ℝ)} {c₀ c₁ : ℝ}
    {D : BinaryDataset K c₀ c₁} {x : Fin n_in → ℝ} :
    x ∈ D.classOne ↔ ∃ i, D.labels i = c₁ ∧ D.pts i = x := Iff.rfl

lemma classOne_subset {n_in : ℕ} {K : Set (Fin n_in → ℝ)} {c₀ c₁ : ℝ}
    (D : BinaryDataset K c₀ c₁) : D.classOne ⊆ K := by
  rintro _ ⟨i, _, rfl⟩
  exact D.pts_mem i

/-- Continuous classification of `D` by `Φ` at threshold `c* ∈ (c₀, c₁)`. -/
def SuccessfullyClassifiesAt {n_in : ℕ} {K : Set (Fin n_in → ℝ)} {c₀ c₁ : ℝ}
    (D : BinaryDataset K c₀ c₁) (Φ : (Fin n_in → ℝ) → ℝ) (cStar : ℝ) : Prop :=
  ContinuousOn Φ K ∧ cStar ∈ Set.Ioo c₀ c₁ ∧
    D.classZero ⊆ strictSublevelSet K Φ cStar ∧ D.classOne ⊆ strictSuperlevelSet K Φ cStar

lemma successfullyClassifiesAt_def {n_in : ℕ} {K : Set (Fin n_in → ℝ)} {c₀ c₁ : ℝ}
    (D : BinaryDataset K c₀ c₁) (Φ : (Fin n_in → ℝ) → ℝ) (cStar : ℝ) :
    D.SuccessfullyClassifiesAt Φ cStar ↔
      ContinuousOn Φ K ∧ cStar ∈ Set.Ioo c₀ c₁ ∧
        D.classZero ⊆ strictSublevelSet K Φ cStar ∧ D.classOne ⊆ strictSuperlevelSet K Φ cStar :=
  Iff.rfl

/-- `Φ ∈ C^0(K, ℝ)` successfully classifies `D` if there exists `c* ∈ (c₀, c₁)` separating
`A_{c₀}` into `S_{c*}^<(Φ)` and `A_{c₁}` into `S_{c*}^>(Φ)`. -/
def SuccessfullyClassifies {n_in : ℕ} {K : Set (Fin n_in → ℝ)} {c₀ c₁ : ℝ}
    (D : BinaryDataset K c₀ c₁) (Φ : (Fin n_in → ℝ) → ℝ) : Prop :=
  ∃ cStar, D.SuccessfullyClassifiesAt Φ cStar

lemma successfullyClassifies_def {n_in : ℕ} {K : Set (Fin n_in → ℝ)} {c₀ c₁ : ℝ}
    (D : BinaryDataset K c₀ c₁) (Φ : (Fin n_in → ℝ) → ℝ) :
    D.SuccessfullyClassifies Φ ↔ ∃ cStar, D.SuccessfullyClassifiesAt Φ cStar := Iff.rfl

@[simp, grind =] lemma successfullyClassifies_iff {n_in : ℕ} {K : Set (Fin n_in → ℝ)} {c₀ c₁ : ℝ}
    {D : BinaryDataset K c₀ c₁} {Φ : (Fin n_in → ℝ) → ℝ} :
    D.SuccessfullyClassifies Φ ↔ ∃ cStar, D.SuccessfullyClassifiesAt Φ cStar := Iff.rfl

end BinaryDataset

/-- Decision boundary `S_{c*}(Φ) = {x ∈ K | Φ x = c*}` of `Φ` on domain `K`. -/
def decisionBoundary {α : Type*} (K : Set α) (Φ : α → ℝ) (cStar : ℝ) : Set α :=
  levelSet K Φ cStar

lemma decisionBoundary_def {α : Type*} (K : Set α) (Φ : α → ℝ) (cStar : ℝ) :
    decisionBoundary K Φ cStar = levelSet K Φ cStar := rfl

@[simp, grind =] lemma decisionBoundary_eq_levelSet {α : Type*} (K : Set α) (Φ : α → ℝ)
    (cStar : ℝ) : decisionBoundary K Φ cStar = levelSet K Φ cStar := rfl

lemma decisionBoundary_mem_iff {α : Type*} {K : Set α} {Φ : α → ℝ} {cStar : ℝ} {x : α} :
    x ∈ decisionBoundary K Φ cStar ↔ x ∈ K ∧ Φ x = cStar := Iff.rfl

/-- Every 1D `C^1` map without critical points on an open convex interval `X ⊆ ℝ` is either
strictly increasing or strictly decreasing on `X`. -/
theorem strictMonoOn_or_strictAntiOn_of_no_critical_points_1d {X : Set ℝ} (hX_open : IsOpen X)
    (hX_conv : Convex ℝ X) {Φ_bar : ℝ → ℝ} (hΦ_reg : ContDiffOn ℝ 1 Φ_bar X)
    (hΦ_grad : ∀ x ∈ X, deriv Φ_bar x ≠ 0) :
    StrictMonoOn Φ_bar X ∨ StrictAntiOn Φ_bar X := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact Or.inl fun _ hx ↦ hx.elim
  · have hdiff : ∀ x ∈ X, DifferentiableAt ℝ Φ_bar x := fun x hx ↦
      (hΦ_reg.differentiableOn one_ne_zero).differentiableAt (hX_open.mem_nhds hx)
    have hord : Set.OrdConnected (deriv Φ_bar '' X) :=
      hX_conv.ordConnected.image_deriv hdiff
    rcases lt_or_gt_of_ne (hΦ_grad x₀ hx₀) with hneg | hpos
    · refine Or.inr (strictAntiOn_of_deriv_neg hX_conv hΦ_reg.continuousOn fun x hx ↦ ?_)
      have hxX : x ∈ X := interior_subset hx
      refine (lt_or_gt_of_ne (hΦ_grad x hxX)).resolve_right fun hgt ↦ ?_
      obtain ⟨c, hcX, hc0⟩ := hord.out ⟨x₀, hx₀, rfl⟩ ⟨x, hxX, rfl⟩ ⟨hneg.le, hgt.le⟩
      exact hΦ_grad c hcX hc0
    · refine Or.inl (strictMonoOn_of_deriv_pos hX_conv hΦ_reg.continuousOn fun x hx ↦ ?_)
      have hxX : x ∈ X := interior_subset hx
      refine (lt_or_gt_of_ne (hΦ_grad x hxX)).resolve_left fun hlt ↦ ?_
      obtain ⟨c, hcX, hc0⟩ := hord.out ⟨x, hxX, rfl⟩ ⟨x₀, hx₀, rfl⟩ ⟨hlt.le, hpos.le⟩
      exact hΦ_grad c hcX hc0

/-- Every 1D `C^1` map without critical points on an open set `X ⊆ ℝ` is locally strictly
monotone (either strictly increasing or strictly decreasing on a ball around each `x ∈ X`). -/
theorem isLocallyMonotone_or_strictMono_1d {X : Set ℝ} (hX_open : IsOpen X)
    {Φ_bar : ℝ → ℝ} (hΦ_reg : ContDiffOn ℝ 1 Φ_bar X)
    (hΦ_grad : ∀ x ∈ X, deriv Φ_bar x ≠ 0) :
    ∀ x ∈ X, ∃ r > 0, Metric.ball x r ⊆ X ∧
      (StrictMonoOn Φ_bar (Metric.ball x r) ∨ StrictAntiOn Φ_bar (Metric.ball x r)) := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hX_open x hx
  refine ⟨r, hr, hball, strictMonoOn_or_strictAntiOn_of_no_critical_points_1d Metric.isOpen_ball
    (convex_ball x r) (hΦ_reg.mono hball) fun y hy ↦ hΦ_grad y (hball hy)⟩

/-- Strict-level-set and level-set interval characterization for a strictly increasing map
`Φ_bar` on `X ⊆ ℝ`. -/
theorem levelsets_eq_of_strictMonoOn_1d {X : Set ℝ} {Φ_bar : ℝ → ℝ}
    (hmono : StrictMonoOn Φ_bar X) {cStar : ℝ} (hc : cStar ∈ Φ_bar '' X) :
    ∃! xStar ∈ X, Φ_bar xStar = cStar ∧
      strictSublevelSet X Φ_bar cStar = Set.Iio xStar ∩ X ∧
      levelSet X Φ_bar cStar = {xStar} ∧
      strictSuperlevelSet X Φ_bar cStar = Set.Ioi xStar ∩ X := by
  obtain ⟨xStar, hxStar, rfl⟩ := hc
  refine ⟨xStar, ⟨hxStar, rfl, ?_, ?_, ?_⟩, fun y hy ↦ hmono.injOn hy.1 hxStar hy.2.1⟩
  · ext x
    simp only [strictSublevelSet_mem_iff, Set.mem_inter_iff, Set.mem_Iio]
    exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨(hmono.lt_iff_lt hx hxStar).mp hlt, hx⟩,
      fun ⟨hlt, hx⟩ ↦ ⟨hx, hmono hx hxStar hlt⟩⟩
  · ext x
    simp only [levelSet_mem_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, heq⟩ ↦ hmono.injOn hx hxStar heq, by rintro rfl; exact ⟨hxStar, rfl⟩⟩
  · ext x
    simp only [strictSuperlevelSet_mem_iff, Set.mem_inter_iff, Set.mem_Ioi]
    exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨(hmono.lt_iff_lt hxStar hx).mp hlt, hx⟩,
      fun ⟨hlt, hx⟩ ↦ ⟨hx, hmono hxStar hx hlt⟩⟩

/-- Strict-level-set and level-set interval characterization for a strictly decreasing map
`Φ_bar` on `X ⊆ ℝ`. -/
theorem levelsets_eq_of_strictAntiOn_1d {X : Set ℝ} {Φ_bar : ℝ → ℝ}
    (hanti : StrictAntiOn Φ_bar X) {cStar : ℝ} (hc : cStar ∈ Φ_bar '' X) :
    ∃! xStar ∈ X, Φ_bar xStar = cStar ∧
      strictSublevelSet X Φ_bar cStar = Set.Ioi xStar ∩ X ∧
      levelSet X Φ_bar cStar = {xStar} ∧
      strictSuperlevelSet X Φ_bar cStar = Set.Iio xStar ∩ X := by
  obtain ⟨xStar, hxStar, rfl⟩ := hc
  refine ⟨xStar, ⟨hxStar, rfl, ?_, ?_, ?_⟩, fun y hy ↦ hanti.injOn hy.1 hxStar hy.2.1⟩
  · ext x
    simp only [strictSublevelSet_mem_iff, Set.mem_inter_iff, Set.mem_Ioi]
    exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨(hanti.lt_iff_gt hx hxStar).mp hlt, hx⟩,
      fun ⟨hlt, hx⟩ ↦ ⟨hx, hanti hxStar hx hlt⟩⟩
  · ext x
    simp only [levelSet_mem_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, heq⟩ ↦ hanti.injOn hx hxStar heq, by rintro rfl; exact ⟨hxStar, rfl⟩⟩
  · ext x
    simp only [strictSuperlevelSet_mem_iff, Set.mem_inter_iff, Set.mem_Iio]
    exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨(hanti.lt_iff_gt hxStar hx).mp hlt, hx⟩,
      fun ⟨hlt, hx⟩ ↦ ⟨hx, hanti hx hxStar hlt⟩⟩

/-! ### One-Dimensional Topological Restrictions -/

private lemma strictMonoOn_or_strictAntiOn_Icc_of_no_critical_points {X : Set ℝ}
    (hX_open : IsOpen X) {Φ_bar : ℝ → ℝ} (hΦ_reg : ContDiffOn ℝ 1 Φ_bar X)
    (hΦ_grad : ∀ x ∈ X, deriv Φ_bar x ≠ 0) {k₀ k₁ : ℝ} (hk : k₀ ≤ k₁)
    (hKX : Set.Icc k₀ k₁ ⊆ X) :
    StrictMonoOn Φ_bar (Set.Icc k₀ k₁) ∨ StrictAntiOn Φ_bar (Set.Icc k₀ k₁) := by
  have hdiff : ∀ x ∈ Set.Icc k₀ k₁, DifferentiableAt ℝ Φ_bar x := fun x hx ↦
    (hΦ_reg.differentiableOn one_ne_zero).differentiableAt (hX_open.mem_nhds (hKX hx))
  have hord : Set.OrdConnected (deriv Φ_bar '' Set.Icc k₀ k₁) :=
    (convex_Icc k₀ k₁).ordConnected.image_deriv hdiff
  have hk₀_mem : k₀ ∈ Set.Icc k₀ k₁ := ⟨le_rfl, hk⟩
  rcases lt_or_gt_of_ne (hΦ_grad k₀ (hKX hk₀_mem)) with hneg | hpos
  · refine Or.inr (strictAntiOn_of_deriv_neg (convex_Icc k₀ k₁)
      (hΦ_reg.continuousOn.mono hKX) fun x hx ↦ ?_)
    have hxK : x ∈ Set.Icc k₀ k₁ := interior_subset hx
    refine (lt_or_gt_of_ne (hΦ_grad x (hKX hxK))).resolve_right fun hgt ↦ ?_
    obtain ⟨c, hcK, hc0⟩ := hord.out ⟨k₀, hk₀_mem, rfl⟩ ⟨x, hxK, rfl⟩ ⟨hneg.le, hgt.le⟩
    exact hΦ_grad c (hKX hcK) hc0
  · refine Or.inl (strictMonoOn_of_deriv_pos (convex_Icc k₀ k₁)
      (hΦ_reg.continuousOn.mono hKX) fun x hx ↦ ?_)
    have hxK : x ∈ Set.Icc k₀ k₁ := interior_subset hx
    refine (lt_or_gt_of_ne (hΦ_grad x (hKX hxK))).resolve_left fun hlt ↦ ?_
    obtain ⟨c, hcK, hc0⟩ := hord.out ⟨x, hxK, rfl⟩ ⟨k₀, hk₀_mem, rfl⟩ ⟨hlt.le, hpos.le⟩
    exact hΦ_grad c (hKX hcK) hc0

/-- Scalar 1D topological restriction: if `Φ` is `μ`-close to a critical-point-free `C^1` map
`Φ_bar` on `[k₀, k₁] ⊆ X` with `μ < |Φ_bar k₁ - Φ_bar k₀| / 2`, then for every
`c ∈ (min a b + μ, max a b - μ)`, neither `S_c^<(Φ)` nor `S_c^>(Φ)` is contained in `(k₀, k₁)`. -/
theorem constraints_1d_real {X : Set ℝ} (hX_open : IsOpen X) {Φ Φ_bar : ℝ → ℝ}
    (hΦ_bar_reg : ContDiffOn ℝ 1 Φ_bar X)
    (hΦ_bar_grad : ∀ x ∈ X, deriv Φ_bar x ≠ 0) {k₀ k₁ : ℝ} (hk : k₀ ≤ k₁)
    (hKX : Set.Icc k₀ k₁ ⊆ X) {μ : ℝ}
    (hsup : supNormOn (Set.Icc k₀ k₁) (fun x ↦ Φ x - Φ_bar x) ≤ (μ : EReal))
    (hμ : μ < |Φ_bar k₁ - Φ_bar k₀| / 2) :
    ∀ c ∈ Set.Ioo (min (Φ_bar k₀) (Φ_bar k₁) + μ) (max (Φ_bar k₀) (Φ_bar k₁) - μ),
      ¬ (strictSublevelSet (Set.Icc k₀ k₁) Φ c ⊆ interior (Set.Icc k₀ k₁)) ∧
        ¬ (strictSuperlevelSet (Set.Icc k₀ k₁) Φ c ⊆ interior (Set.Icc k₀ k₁)) := by
  have hk_lt : k₀ < k₁ := by
    rcases hk.eq_or_lt with rfl | hlt
    · have hμ_nonneg : 0 ≤ μ := (supNormOn_le_coe_iff.mp hsup).1
      simp only [sub_self, abs_zero, zero_div] at hμ
      linarith
    · exact hlt
  have hpt := (supNormOn_le_coe_iff.mp hsup).2
  have hk₀K : k₀ ∈ Set.Icc k₀ k₁ := ⟨le_rfl, hk⟩
  have hk₁K : k₁ ∈ Set.Icc k₀ k₁ := ⟨hk, le_rfl⟩
  have hk₀_diff : |Φ k₀ - Φ_bar k₀| ≤ μ := by simpa [Real.norm_eq_abs] using hpt k₀ hk₀K
  have hk₁_diff : |Φ k₁ - Φ_bar k₁| ≤ μ := by simpa [Real.norm_eq_abs] using hpt k₁ hk₁K
  have hk₀_not_int : k₀ ∉ interior (Set.Icc k₀ k₁) := by rw [interior_Icc]; simp
  have hk₁_not_int : k₁ ∉ interior (Set.Icc k₀ k₁) := by rw [interior_Icc]; simp
  intro c hc
  rcases strictMonoOn_or_strictAntiOn_Icc_of_no_critical_points hX_open hΦ_bar_reg hΦ_bar_grad
      hk hKX with hmono | hanti
  · have hab : Φ_bar k₀ < Φ_bar k₁ := hmono hk₀K hk₁K hk_lt
    rw [min_eq_left hab.le, max_eq_right hab.le] at hc
    have hΦk₀ : Φ k₀ < c := by linarith [(abs_sub_le_iff.mp hk₀_diff).1, hc.1]
    have hΦk₁ : c < Φ k₁ := by linarith [(abs_sub_le_iff.mp hk₁_diff).2, hc.2]
    exact ⟨fun hsub ↦ hk₀_not_int (hsub ⟨hk₀K, hΦk₀⟩),
      fun hsup' ↦ hk₁_not_int (hsup' ⟨hk₁K, hΦk₁⟩)⟩
  · have hba : Φ_bar k₁ < Φ_bar k₀ := hanti hk₀K hk₁K hk_lt
    rw [min_eq_right hba.le, max_eq_left hba.le] at hc
    have hΦk₁ : Φ k₁ < c := by linarith [(abs_sub_le_iff.mp hk₁_diff).1, hc.1]
    have hΦk₀ : c < Φ k₀ := by linarith [(abs_sub_le_iff.mp hk₀_diff).2, hc.2]
    exact ⟨fun hsub ↦ hk₁_not_int (hsub ⟨hk₁K, hΦk₁⟩),
      fun hsup' ↦ hk₀_not_int (hsup' ⟨hk₀K, hΦk₀⟩)⟩

lemma mem_pi_Icc_fin_one_iff {k₀ k₁ : ℝ} {x : Fin 1 → ℝ} :
    x ∈ Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc k₀ k₁) ↔ x 0 ∈ Set.Icc k₀ k₁ := by
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left]
  exact ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩

private lemma endpoints_strictLevelSets_fin_one {X : Set (Fin 1 → ℝ)} (hX_open : IsOpen X)
    {Φ Φ_bar : (Fin 1 → ℝ) → ℝ} (hΦ_bar_reg : ContDiffOn ℝ 1 Φ_bar X)
    (hΦ_bar_grad : ∀ x ∈ X, inputGrad Φ_bar x ≠ 0) {k₀ k₁ : ℝ} (hk : k₀ ≤ k₁)
    (hKX : Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc k₀ k₁) ⊆ X) {μ : ℝ}
    (hsup : supNormOn (Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc k₀ k₁))
      (fun x ↦ Φ x - Φ_bar x) ≤ (μ : EReal))
    (hμ : μ < |Φ_bar (fun _ ↦ k₁) - Φ_bar (fun _ ↦ k₀)| / 2)
    {c : ℝ} (hc : c ∈ Set.Ioo (min (Φ_bar (fun _ ↦ k₀)) (Φ_bar (fun _ ↦ k₁)) + μ)
      (max (Φ_bar (fun _ ↦ k₀)) (Φ_bar (fun _ ↦ k₁)) - μ)) :
    (Φ (fun _ ↦ k₀) < c ∨ Φ (fun _ ↦ k₁) < c) ∧
      (c < Φ (fun _ ↦ k₀) ∨ c < Φ (fun _ ↦ k₁)) := by
  let L : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  let X₁ : Set ℝ := L ⁻¹' X
  have hX₁_open : IsOpen X₁ := hX_open.preimage L.continuous
  have hK₁X₁ : Set.Icc k₀ k₁ ⊆ X₁ := fun t ht ↦ hKX (mem_pi_Icc_fin_one_iff.mpr ht)
  have hreg₁ : ContDiffOn ℝ 1 (Φ_bar ∘ L) X₁ := hΦ_bar_reg.comp_continuousLinearMap L
  have hgrad₁ : ∀ t ∈ X₁, deriv (Φ_bar ∘ L) t ≠ 0 := by
    intro t ht h0
    apply hΦ_bar_grad (L t) ht
    ext i
    fin_cases i
    change inputGrad Φ_bar (L t) 0 = 0
    rw [inputGrad_fin_one_apply]
    exact h0
  have hk_lt : k₀ < k₁ := by
    rcases hk.eq_or_lt with rfl | hlt
    · have hμ0 : 0 ≤ μ := (supNormOn_le_coe_iff.mp hsup).1
      simp only [sub_self, abs_zero, zero_div] at hμ
      linarith
    · exact hlt
  have hpt := (supNormOn_le_coe_iff.mp hsup).2
  have hk₀_mem : (fun _ : Fin 1 ↦ k₀) ∈ Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc k₀ k₁) :=
    mem_pi_Icc_fin_one_iff.mpr ⟨le_rfl, hk⟩
  have hk₁_mem : (fun _ : Fin 1 ↦ k₁) ∈ Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc k₀ k₁) :=
    mem_pi_Icc_fin_one_iff.mpr ⟨hk, le_rfl⟩
  have hk₀_diff : |Φ (fun _ ↦ k₀) - Φ_bar (fun _ ↦ k₀)| ≤ μ := by
    simpa [Real.norm_eq_abs] using hpt (fun _ ↦ k₀) hk₀_mem
  have hk₁_diff : |Φ (fun _ ↦ k₁) - Φ_bar (fun _ ↦ k₁)| ≤ μ := by
    simpa [Real.norm_eq_abs] using hpt (fun _ ↦ k₁) hk₁_mem
  rcases strictMonoOn_or_strictAntiOn_Icc_of_no_critical_points hX₁_open hreg₁ hgrad₁ hk
      hK₁X₁ with hmono | hanti
  · have hab : Φ_bar (fun _ ↦ k₀) < Φ_bar (fun _ ↦ k₁) :=
      hmono ⟨le_rfl, hk⟩ ⟨hk, le_rfl⟩ hk_lt
    rw [min_eq_left hab.le, max_eq_right hab.le] at hc
    exact ⟨Or.inl (by linarith [(abs_sub_le_iff.mp hk₀_diff).1, hc.1]),
      Or.inr (by linarith [(abs_sub_le_iff.mp hk₁_diff).2, hc.2])⟩
  · have hba : Φ_bar (fun _ ↦ k₁) < Φ_bar (fun _ ↦ k₀) :=
      hanti ⟨le_rfl, hk⟩ ⟨hk, le_rfl⟩ hk_lt
    rw [min_eq_right hba.le, max_eq_left hba.le] at hc
    exact ⟨Or.inr (by linarith [(abs_sub_le_iff.mp hk₁_diff).1, hc.1]),
      Or.inl (by linarith [(abs_sub_le_iff.mp hk₀_diff).2, hc.2])⟩

/-- One-dimensional topological restriction on `Fin 1 → ℝ`: for `K = [k₀, k₁] ⊆ X`, if `Φ` is
`μ`-close to a `C^1` map `Φ_bar` without critical points and `μ < |Φ_bar k₁ - Φ_bar k₀| / 2`,
neither `S_c^<(Φ)` nor `S_c^>(Φ)` can be contained in `interior K`. -/
theorem constraints_1d {X : Set (Fin 1 → ℝ)} (hX_open : IsOpen X)
    {Φ Φ_bar : (Fin 1 → ℝ) → ℝ}
    (hΦ_bar_reg : ContDiffOn ℝ 1 Φ_bar X) (hΦ_bar_grad : ∀ x ∈ X, inputGrad Φ_bar x ≠ 0)
    {k₀ k₁ : ℝ} (hk : k₀ ≤ k₁)
    (hKX : Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc k₀ k₁) ⊆ X) {μ : ℝ}
    (hsup : supNormOn (Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc k₀ k₁))
      (fun x ↦ Φ x - Φ_bar x) ≤ (μ : EReal))
    (hμ : μ < |Φ_bar (fun _ ↦ k₁) - Φ_bar (fun _ ↦ k₀)| / 2) :
    let K : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc k₀ k₁
    ∀ c ∈ Set.Ioo (min (Φ_bar (fun _ ↦ k₀)) (Φ_bar (fun _ ↦ k₁)) + μ)
        (max (Φ_bar (fun _ ↦ k₀)) (Φ_bar (fun _ ↦ k₁)) - μ),
      ¬ (strictSublevelSet K Φ c ⊆ interior K) ∧ ¬ (strictSuperlevelSet K Φ c ⊆ interior K) := by
  intro K c hc
  obtain ⟨hsub_end, hsup_end⟩ := endpoints_strictLevelSets_fin_one hX_open hΦ_bar_reg hΦ_bar_grad
    hk hKX hsup hμ hc
  have hk₀K : (fun _ : Fin 1 ↦ k₀) ∈ K := mem_pi_Icc_fin_one_iff.mpr ⟨le_rfl, hk⟩
  have hk₁K : (fun _ : Fin 1 ↦ k₁) ∈ K := mem_pi_Icc_fin_one_iff.mpr ⟨hk, le_rfl⟩
  have hint_eq : interior K = Set.pi Set.univ fun _ : Fin 1 ↦ Set.Ioo k₀ k₁ := by
    rw [show K = Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc k₀ k₁ from rfl,
      interior_pi_set Set.finite_univ]
    simp only [interior_Icc]
  have hk₀_not_int : (fun _ : Fin 1 ↦ k₀) ∉ interior K := by rw [hint_eq]; simp
  have hk₁_not_int : (fun _ : Fin 1 ↦ k₁) ∉ interior K := by rw [hint_eq]; simp
  refine ⟨fun hsub ↦ ?_, fun hsup' ↦ ?_⟩
  · rcases hsub_end with h0 | h1
    · exact hk₀_not_int (hsub ⟨hk₀K, h0⟩)
    · exact hk₁_not_int (hsub ⟨hk₁K, h1⟩)
  · rcases hsup_end with h0 | h1
    · exact hk₀_not_int (hsup' ⟨hk₀K, h0⟩)
    · exact hk₁_not_int (hsup' ⟨hk₁K, h1⟩)

/-- A map `Φ` `μ`-close to a critical-point-free `C^1` map `Φ_bar` on `[k₀, k₁] ⊆ X` cannot
successfully classify any 1D dataset whose endpoints `(fun _ ↦ k₀)` and `(fun _ ↦ k₁)` both lie
in `classOne` at any threshold `cStar ∈ (min a b + μ, max a b - μ)`. -/
theorem not_successfullyClassifiesAt_of_endpoints_1d {X : Set (Fin 1 → ℝ)} (hX_open : IsOpen X)
    {Φ Φ_bar : (Fin 1 → ℝ) → ℝ} (hΦ_bar_reg : ContDiffOn ℝ 1 Φ_bar X)
    (hΦ_bar_grad : ∀ x ∈ X, inputGrad Φ_bar x ≠ 0) {k₀ k₁ : ℝ} (hk : k₀ ≤ k₁)
    (hKX : Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc k₀ k₁) ⊆ X) {c₀ c₁ : ℝ}
    (D : BinaryDataset (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc k₀ k₁) c₀ c₁)
    (hk₀_one : (fun _ : Fin 1 ↦ k₀) ∈ D.classOne)
    (hk₁_one : (fun _ : Fin 1 ↦ k₁) ∈ D.classOne) {μ : ℝ}
    (hsup : supNormOn (Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc k₀ k₁))
      (fun x ↦ Φ x - Φ_bar x) ≤ (μ : EReal))
    (hμ : μ < |Φ_bar (fun _ ↦ k₁) - Φ_bar (fun _ ↦ k₀)| / 2)
    {cStar : ℝ} (hcStar : cStar ∈ Set.Ioo (min (Φ_bar (fun _ ↦ k₀)) (Φ_bar (fun _ ↦ k₁)) + μ)
      (max (Φ_bar (fun _ ↦ k₀)) (Φ_bar (fun _ ↦ k₁)) - μ)) :
    ¬ D.SuccessfullyClassifiesAt Φ cStar := by
  intro hclass
  obtain ⟨hsub_end, _⟩ := endpoints_strictLevelSets_fin_one hX_open hΦ_bar_reg hΦ_bar_grad
    hk hKX hsup hμ hcStar
  rcases hsub_end with h0 | h1
  · have hgt := (hclass.2.2.2 hk₀_one).2
    linarith
  · have hgt := (hclass.2.2.2 hk₁_one).2
    linarith

/-- Centered 1D quadratic binary dataset generated by the sub- and super-level sets of
`quadraticTarget (fun _ ↦ z)` with `z ∈ (k₀, k₁)` and
`0 < c_q < min ((k₀ - z)^2) ((k₁ - z)^2)`. -/
def centeredQuadraticDataset1D {k₀ k₁ z : ℝ} (hk₀z : k₀ < z) (hzk₁ : z < k₁) {c₀ c₁ : ℝ}
    (hc_lt : c₀ < c₁) :
    BinaryDataset (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc k₀ k₁) c₀ c₁ where
  isCompact_K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  nonempty_K := ⟨fun _ ↦ z, mem_pi_Icc_fin_one_iff.mpr ⟨hk₀z.le, hzk₁.le⟩⟩
  hc_lt := hc_lt
  N_data := 3
  pts := ![fun _ ↦ k₀, fun _ ↦ z, fun _ ↦ k₁]
  pts_mem i := by
    fin_cases i
    · exact mem_pi_Icc_fin_one_iff.mpr ⟨le_rfl, (hk₀z.trans hzk₁).le⟩
    · exact mem_pi_Icc_fin_one_iff.mpr ⟨hk₀z.le, hzk₁.le⟩
    · exact mem_pi_Icc_fin_one_iff.mpr ⟨(hk₀z.trans hzk₁).le, le_rfl⟩
  labels := ![c₁, c₀, c₁]
  labels_mem i := by fin_cases i <;> simp

lemma centeredQuadraticDataset1D_separated_by_quadraticTarget {k₀ k₁ z : ℝ} (hk₀z : k₀ < z)
    (hzk₁ : z < k₁) {c₀ c₁ cQuad : ℝ} (hc_lt : c₀ < c₁) (hcq_pos : 0 < cQuad)
    (hcq_lt : cQuad < min ((k₀ - z) ^ 2) ((k₁ - z) ^ 2)) :
    let K : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc k₀ k₁
    let D := centeredQuadraticDataset1D hk₀z hzk₁ hc_lt
    D.classZero ⊆ strictSublevelSet K (quadraticTarget (fun _ ↦ z)) cQuad ∧
      D.classOne ⊆ strictSuperlevelSet K (quadraticTarget (fun _ ↦ z)) cQuad := by
  intro K D
  constructor
  · rintro x ⟨i, hi, rfl⟩
    fin_cases i
    · change c₁ = c₀ at hi; exact (hc_lt.ne' hi).elim
    · refine ⟨D.pts_mem ⟨1, Nat.succ_lt_succ Nat.zero_lt_two⟩, ?_⟩
      simpa [D, centeredQuadraticDataset1D, quadraticTarget_def] using hcq_pos
    · change c₁ = c₀ at hi; exact (hc_lt.ne' hi).elim
  · rintro x ⟨i, hi, rfl⟩
    fin_cases i
    · refine ⟨D.pts_mem ⟨0, Nat.zero_lt_succ 2⟩, ?_⟩
      simpa [D, centeredQuadraticDataset1D, quadraticTarget_def] using
        lt_of_lt_of_le hcq_lt (min_le_left _ _)
    · change c₀ = c₁ at hi; exact (hc_lt.ne hi).elim
    · refine ⟨D.pts_mem ⟨2, Nat.lt_succ_self 2⟩, ?_⟩
      simpa [D, centeredQuadraticDataset1D, quadraticTarget_def] using
        lt_of_lt_of_le hcq_lt (min_le_right _ _)

/-- A map `Φ` `μ`-close to a critical-point-free `C^1` map `Φ_bar` on `[k₀, k₁] ⊆ X` cannot
classify the centered quadratic dataset `centeredQuadraticDataset1D` at any threshold
`cStar ∈ (min a b + μ, max a b - μ)`. -/
theorem not_successfullyClassifiesAt_centered_1d {X : Set (Fin 1 → ℝ)} (hX_open : IsOpen X)
    {Φ Φ_bar : (Fin 1 → ℝ) → ℝ} (hΦ_bar_reg : ContDiffOn ℝ 1 Φ_bar X)
    (hΦ_bar_grad : ∀ x ∈ X, inputGrad Φ_bar x ≠ 0) {k₀ k₁ z : ℝ} (hk₀z : k₀ < z)
    (hzk₁ : z < k₁) (hKX : Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc k₀ k₁) ⊆ X)
    {c₀ c₁ : ℝ} (hc_lt : c₀ < c₁) {μ : ℝ}
    (hsup : supNormOn (Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc k₀ k₁))
      (fun x ↦ Φ x - Φ_bar x) ≤ (μ : EReal))
    (hμ : μ < |Φ_bar (fun _ ↦ k₁) - Φ_bar (fun _ ↦ k₀)| / 2)
    {cStar : ℝ} (hcStar : cStar ∈ Set.Ioo (min (Φ_bar (fun _ ↦ k₀)) (Φ_bar (fun _ ↦ k₁)) + μ)
      (max (Φ_bar (fun _ ↦ k₀)) (Φ_bar (fun _ ↦ k₁)) - μ)) :
    ¬ (centeredQuadraticDataset1D hk₀z hzk₁ hc_lt).SuccessfullyClassifiesAt Φ cStar :=
  not_successfullyClassifiesAt_of_endpoints_1d hX_open hΦ_bar_reg hΦ_bar_grad
    (hk₀z.trans hzk₁).le hKX (centeredQuadraticDataset1D hk₀z hzk₁ hc_lt)
    ⟨⟨0, Nat.zero_lt_succ 2⟩, rfl, rfl⟩ ⟨⟨2, Nat.lt_succ_self 2⟩, rfl, rfl⟩ hsup hμ hcStar

/-! ### Boundary Connectedness in Higher Dimensions (`n_in ≥ 2`) -/

/-- For `2 ≤ n_in`, `z : Fin n_in → ℝ`, and `0 ≤ r`, the boundary `frontier (closedBall z r)`
is connected. -/
theorem isConnected_frontier_closedBall {n_in : ℕ} (hn : 2 ≤ n_in) (z : Fin n_in → ℝ) {r : ℝ}
    (hr : 0 ≤ r) : IsConnected (frontier (Metric.closedBall z r)) := by
  have hrank : 1 < Module.rank ℝ (Fin n_in → ℝ) := by
    rw [rank_fin_fun]
    exact_mod_cast (by omega : 1 < n_in)
  have : Nonempty (Fin n_in) := ⟨⟨0, by omega⟩⟩
  rw [frontier_closedBall' z r]
  exact isConnected_sphere hrank z hr

/-- For `2 ≤ n_in`, the topological boundary `frontier K` of any nonempty compact convex set
`K ⊆ ℝ^{n_in}` is connected. -/
theorem isConnected_frontier_of_isCompact_convex {n_in : ℕ} (hn : 2 ≤ n_in)
    {K : Set (Fin n_in → ℝ)} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (hK_conv : Convex ℝ K) : IsConnected (frontier K) := by
  by_cases hint : (interior K).Nonempty
  · obtain ⟨z₀, hz₀⟩ := hint
    let T : (Fin n_in → ℝ) ≃ₜ (Fin n_in → ℝ) := Homeomorph.addRight z₀
    let K₀ : Set (Fin n_in → ℝ) := T ⁻¹' K
    have hK₀_comp : IsCompact K₀ := T.isCompact_preimage.mpr hK_comp
    have hK₀_conv : Convex ℝ K₀ := by
      intro x hx y hy a b ha hb hab
      change a • x + b • y + z₀ ∈ K
      have hconv_eq : a • x + b • y + z₀ = a • (x + z₀) + b • (y + z₀) := by
        calc a • x + b • y + z₀
            = a • x + b • y + (a + b) • z₀ := by rw [hab, one_smul]
          _ = a • (x + z₀) + b • (y + z₀) := by rw [add_smul, smul_add, smul_add]; abel
      rw [hconv_eq]
      exact hK_conv hx hy ha hb hab
    have h0_int : (0 : Fin n_in → ℝ) ∈ interior K₀ := by
      rw [← T.preimage_interior K]
      simpa [T] using hz₀
    have hStar : Convex.IsStarBody K₀ :=
      Convex.isStarBody_of_isCompact_convex hK₀_comp hK₀_conv h0_int
    obtain ⟨C, hLip⟩ := Convex.lipschitzWith_radialBoundaryMap hK₀_comp hK₀_conv h0_int
    have hrank : 1 < Module.rank ℝ (Fin n_in → ℝ) := by
      rw [rank_fin_fun]
      exact_mod_cast (by omega : 1 < n_in)
    have hsph_conn : IsConnected (Metric.sphere (0 : Fin n_in → ℝ) 1) :=
      isConnected_sphere hrank 0 zero_le_one
    have : ConnectedSpace (Metric.sphere (0 : Fin n_in → ℝ) 1) :=
      Subtype.connectedSpace hsph_conn
    have hfront₀_conn : IsConnected (frontier K₀) := by
      rw [← Convex.range_radialBoundaryMap_of_isStarBody hStar]
      exact isConnected_range hLip.continuous
    have hfront_eq : T '' frontier K₀ = frontier K := by
      rw [T.image_frontier K₀, show T '' K₀ = K from T.image_preimage K]
    rw [← hfront_eq]
    exact hfront₀_conn.image T T.continuous.continuousOn
  · rw [Set.not_nonempty_iff_eq_empty] at hint
    have hfront_eq : frontier K = K := by
      rw [hK_comp.isClosed.frontier_eq, hint, Set.sdiff_empty]
    rw [hfront_eq]
    exact (hK_conv.isPathConnected hK_ne).isConnected

/-! ### Higher-Dimensional Topological Restrictions and the Tunnel Effect (`n_in ≥ 2`) -/

private lemma constraints_nd_of_continuousOn {n_in : ℕ} {X : Set (Fin n_in → ℝ)}
    (hX_open : IsOpen X) {Φ Φ_bar : (Fin n_in → ℝ) → ℝ}
    {K : Set (Fin n_in → ℝ)} (hK_sub : K ⊆ X) (hK_comp : IsCompact K)
    (hK_conn : IsConnected (frontier K)) (hΦ_cont_K : ContinuousOn Φ K)
    (hΦ_bar_reg : ContDiffOn ℝ 1 Φ_bar X) (hΦ_bar_grad : ∀ x ∈ X, inputGrad Φ_bar x ≠ 0)
    {a b μ : ℝ} (hIcc : Set.Icc a b ⊆ Φ_bar '' K)
    (hsup : supNormOn K (fun x ↦ Φ x - Φ_bar x) ≤ (μ : EReal))
    (hμ : μ < (b - a) / 2) {c : ℝ} (hc : c ∈ Set.Ioo (a + μ) (b - μ)) :
    (levelSet K Φ c ∩ frontier K).Nonempty := by
  have hμ_nonneg : 0 ≤ μ := (supNormOn_le_coe_iff.mp hsup).1
  have hpt := (supNormOn_le_coe_iff.mp hsup).2
  have hab_lt : a < b := by linarith
  let ν : ℝ := min (c - (a + μ)) ((b - μ) - c) / 2
  have hν_pos : 0 < ν := by
    have h1 : 0 < c - (a + μ) := sub_pos.mpr hc.1
    have h2 : 0 < (b - μ) - c := sub_pos.mpr hc.2
    exact half_pos (lt_min h1 h2)
  have hν_left : a + ν + μ < c := by
    have : ν ≤ (c - (a + μ)) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith [hc.1]
  have hν_right : c < b - ν - μ := by
    have : ν ≤ ((b - μ) - c) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith [hc.2]
  have hfront_sub_K : frontier K ⊆ K := hK_comp.isClosed.frontier_subset
  have hsub_front : (sublevelSet X Φ_bar (a + ν) ∩ frontier K).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    obtain ⟨x_a, hx_aK, hx_a_eq⟩ := hIcc ⟨le_rfl, hab_lt.le⟩
    have hSK_ne : (sublevelSet X Φ_bar (a + ν) ∩ K).Nonempty :=
      ⟨x_a, ⟨hK_sub hx_aK, by linarith⟩, hx_aK⟩
    have hSK_eq : sublevelSet X Φ_bar (a + ν) ∩ K = K ∩ Φ_bar ⁻¹' Set.Iic (a + ν) := by
      ext x
      exact ⟨fun ⟨⟨_, hle⟩, hxK⟩ ↦ ⟨hxK, hle⟩, fun ⟨hxK, hle⟩ ↦ ⟨⟨hK_sub hxK, hle⟩, hxK⟩⟩
    have hΦ_bar_cont_K : ContinuousOn Φ_bar K := hΦ_bar_reg.continuousOn.mono hK_sub
    have hSK_closed : IsClosed (sublevelSet X Φ_bar (a + ν) ∩ K) := by
      rw [hSK_eq]
      exact hΦ_bar_cont_K.preimage_isClosed_of_isClosed hK_comp.isClosed isClosed_Iic
    have hSK_comp : IsCompact (sublevelSet X Φ_bar (a + ν) ∩ K) :=
      hK_comp.of_isClosed_subset hSK_closed Set.inter_subset_right
    have hSK_sub_int : sublevelSet X Φ_bar (a + ν) ∩ K ⊆ interior K := by
      intro x hx
      have hx_cl : x ∈ interior K ∪ frontier K := by
        rw [← closure_eq_interior_union_frontier, hK_comp.isClosed.closure_eq]
        exact hx.2
      rcases hx_cl with hint | hfr
      · exact hint
      · have : x ∈ sublevelSet X Φ_bar (a + ν) ∩ frontier K := ⟨hx.1, hfr⟩
        rw [hne] at this
        exact this.elim
    obtain ⟨x_min, hx_min_mem, hx_min⟩ :=
      hSK_comp.exists_isMinOn hSK_ne (hΦ_bar_reg.continuousOn.mono fun _ hx ↦ hx.1.1)
    have hx_min_lt : Φ_bar x_min < a + ν := by
      have hle : Φ_bar x_min ≤ Φ_bar x_a := hx_min ⟨⟨hK_sub hx_aK, by linarith⟩, hx_aK⟩
      linarith [hx_a_eq]
    have hx_min_U : x_min ∈ strictSublevelSet X Φ_bar (a + ν) ∩ interior K :=
      ⟨⟨hx_min_mem.1.1, hx_min_lt⟩, hSK_sub_int hx_min_mem⟩
    have hU_open : IsOpen (strictSublevelSet X Φ_bar (a + ν) ∩ interior K) :=
      (isOpen_strictSublevelSet hX_open hΦ_bar_reg.continuousOn (a + ν)).inter isOpen_interior
    have hU_sub : strictSublevelSet X Φ_bar (a + ν) ∩ interior K ⊆
        sublevelSet X Φ_bar (a + ν) ∩ K := fun _ hx ↦ ⟨⟨hx.1.1, hx.1.2.le⟩, interior_subset hx.2⟩
    have hnhds : sublevelSet X Φ_bar (a + ν) ∩ K ∈ nhds x_min :=
      Filter.mem_of_superset (hU_open.mem_nhds hx_min_U) hU_sub
    exact hΦ_bar_grad x_min hx_min_mem.1.1
      (inputGrad_eq_zero_iff.mpr (hx_min.isLocalMin hnhds).fderiv_eq_zero)
  have hsup_front : (superlevelSet X Φ_bar (b - ν) ∩ frontier K).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    obtain ⟨x_b, hx_bK, hx_b_eq⟩ := hIcc ⟨hab_lt.le, le_rfl⟩
    have hSK_ne : (superlevelSet X Φ_bar (b - ν) ∩ K).Nonempty :=
      ⟨x_b, ⟨hK_sub hx_bK, by linarith⟩, hx_bK⟩
    have hSK_eq : superlevelSet X Φ_bar (b - ν) ∩ K = K ∩ Φ_bar ⁻¹' Set.Ici (b - ν) := by
      ext x
      exact ⟨fun ⟨⟨_, hge⟩, hxK⟩ ↦ ⟨hxK, hge⟩, fun ⟨hxK, hge⟩ ↦ ⟨⟨hK_sub hxK, hge⟩, hxK⟩⟩
    have hΦ_bar_cont_K : ContinuousOn Φ_bar K := hΦ_bar_reg.continuousOn.mono hK_sub
    have hSK_closed : IsClosed (superlevelSet X Φ_bar (b - ν) ∩ K) := by
      rw [hSK_eq]
      exact hΦ_bar_cont_K.preimage_isClosed_of_isClosed hK_comp.isClosed isClosed_Ici
    have hSK_comp : IsCompact (superlevelSet X Φ_bar (b - ν) ∩ K) :=
      hK_comp.of_isClosed_subset hSK_closed Set.inter_subset_right
    have hSK_sub_int : superlevelSet X Φ_bar (b - ν) ∩ K ⊆ interior K := by
      intro x hx
      have hx_cl : x ∈ interior K ∪ frontier K := by
        rw [← closure_eq_interior_union_frontier, hK_comp.isClosed.closure_eq]
        exact hx.2
      rcases hx_cl with hint | hfr
      · exact hint
      · have : x ∈ superlevelSet X Φ_bar (b - ν) ∩ frontier K := ⟨hx.1, hfr⟩
        rw [hne] at this
        exact this.elim
    obtain ⟨x_max, hx_max_mem, hx_max⟩ :=
      hSK_comp.exists_isMaxOn hSK_ne (hΦ_bar_reg.continuousOn.mono fun _ hx ↦ hx.1.1)
    have hx_max_gt : b - ν < Φ_bar x_max := by
      have hle : Φ_bar x_b ≤ Φ_bar x_max := hx_max ⟨⟨hK_sub hx_bK, by linarith⟩, hx_bK⟩
      linarith [hx_b_eq]
    have hx_max_U : x_max ∈ strictSuperlevelSet X Φ_bar (b - ν) ∩ interior K :=
      ⟨⟨hx_max_mem.1.1, hx_max_gt⟩, hSK_sub_int hx_max_mem⟩
    have hU_open : IsOpen (strictSuperlevelSet X Φ_bar (b - ν) ∩ interior K) :=
      (isOpen_strictSuperlevelSet hX_open hΦ_bar_reg.continuousOn (b - ν)).inter isOpen_interior
    have hU_sub : strictSuperlevelSet X Φ_bar (b - ν) ∩ interior K ⊆
        superlevelSet X Φ_bar (b - ν) ∩ K :=
      fun _ hx ↦ ⟨⟨hx.1.1, hx.1.2.le⟩, interior_subset hx.2⟩
    have hnhds : superlevelSet X Φ_bar (b - ν) ∩ K ∈ nhds x_max :=
      Filter.mem_of_superset (hU_open.mem_nhds hx_max_U) hU_sub
    exact hΦ_bar_grad x_max hx_max_mem.1.1
      (inputGrad_eq_zero_iff.mpr (hx_max.isLocalMax hnhds).fderiv_eq_zero)
  obtain ⟨x_a, hx_a_sub, hx_a_fr⟩ := hsub_front
  obtain ⟨x_b, hx_b_sup, hx_b_fr⟩ := hsup_front
  have hx_aK : x_a ∈ K := hfront_sub_K hx_a_fr
  have hx_bK : x_b ∈ K := hfront_sub_K hx_b_fr
  have hdiff_a : |Φ x_a - Φ_bar x_a| ≤ μ := by simpa [Real.norm_eq_abs] using hpt x_a hx_aK
  have hdiff_b : |Φ x_b - Φ_bar x_b| ≤ μ := by simpa [Real.norm_eq_abs] using hpt x_b hx_bK
  have hΦ_a : Φ x_a < c := by linarith [(abs_sub_le_iff.mp hdiff_a).1, hx_a_sub.2]
  have hΦ_b : c < Φ x_b := by linarith [(abs_sub_le_iff.mp hdiff_b).2, hx_b_sup.2]
  have hc_Icc : c ∈ Set.Icc (Φ x_a) (Φ x_b) := ⟨hΦ_a.le, hΦ_b.le⟩
  obtain ⟨x_c, hx_c_fr, hx_c_eq⟩ := hK_conn.isPreconnected.intermediate_value hx_a_fr hx_b_fr
    (hΦ_cont_K.mono hfront_sub_K) hc_Icc
  exact ⟨x_c, ⟨hfront_sub_K hx_c_fr, hx_c_eq⟩, hx_c_fr⟩

/-- Topological restriction (`constraints_nd`): if `Φ ∈ C^0(X, ℝ)` is `μ`-close on a compact
domain `K ⊆ X` with connected boundary `frontier K` to a critical-point-free map
`Φ_bar ∈ C^1(X, ℝ)` with `[a, b] ⊆ Φ_bar '' K` and `μ < (b - a) / 2`, then for every
`c ∈ (a + μ, b - μ)`, the level set `S_c(Φ)` intersects `frontier K`. -/
theorem constraints_nd {n_in : ℕ} {X : Set (Fin n_in → ℝ)} (hX_open : IsOpen X)
    {Φ Φ_bar : (Fin n_in → ℝ) → ℝ} (hΦ_cont : ContinuousOn Φ X)
    (hΦ_bar_reg : ContDiffOn ℝ 1 Φ_bar X) (hΦ_bar_grad : ∀ x ∈ X, inputGrad Φ_bar x ≠ 0)
    {K : Set (Fin n_in → ℝ)} (hK_sub : K ⊆ X) (hK_comp : IsCompact K)
    (hK_conn : IsConnected (frontier K)) {a b μ : ℝ} (hIcc : Set.Icc a b ⊆ Φ_bar '' K)
    (hsup : supNormOn K (fun x ↦ Φ x - Φ_bar x) ≤ (μ : EReal)) (hμ : μ < (b - a) / 2) :
    ∀ c ∈ Set.Ioo (a + μ) (b - μ), (levelSet K Φ c ∩ frontier K).Nonempty :=
  fun _ hc ↦ constraints_nd_of_continuousOn hX_open hK_sub hK_comp hK_conn
    (hΦ_cont.mono hK_sub) hΦ_bar_reg hΦ_bar_grad hIcc hsup hμ hc

/-- Higher-dimensional topological restriction (`n_in ≥ 2`): if `Φ ∈ C^0(X, ℝ)` is `μ`-close
on a nonempty compact convex domain `K ⊆ X` to a critical-point-free map `Φ_bar ∈ C^1(X, ℝ)`
with `[a, b] ⊆ Φ_bar '' K` and `μ < (b - a) / 2`, then for every `c ∈ (a + μ, b - μ)`, the
level set `S_c(Φ)` intersects `frontier K`. -/
theorem constraints_nd_of_convex {n_in : ℕ} (hn : 2 ≤ n_in) {X : Set (Fin n_in → ℝ)}
    (hX_open : IsOpen X) {Φ Φ_bar : (Fin n_in → ℝ) → ℝ} (hΦ_cont : ContinuousOn Φ X)
    (hΦ_bar_reg : ContDiffOn ℝ 1 Φ_bar X) (hΦ_bar_grad : ∀ x ∈ X, inputGrad Φ_bar x ≠ 0)
    {K : Set (Fin n_in → ℝ)} (hK_sub : K ⊆ X) (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (hK_conv : Convex ℝ K) {a b μ : ℝ} (hIcc : Set.Icc a b ⊆ Φ_bar '' K)
    (hsup : supNormOn K (fun x ↦ Φ x - Φ_bar x) ≤ (μ : EReal)) (hμ : μ < (b - a) / 2) :
    ∀ c ∈ Set.Ioo (a + μ) (b - μ), (levelSet K Φ c ∩ frontier K).Nonempty :=
  constraints_nd hX_open hΦ_cont hΦ_bar_reg hΦ_bar_grad hK_sub hK_comp
    (isConnected_frontier_of_isCompact_convex hn hK_comp hK_ne hK_conv) hIcc hsup hμ

/-- Tunnel effect for binary classification on compact convex domains `K ⊆ X` (`n_in ≥ 2`):
if `Φ` classifies `D` at `c* ∈ (a + μ, b - μ)` while lying in a `μ`-tube around a `C^1` map
`Φ_bar` without critical points, the decision boundary `S_{c*}(Φ)` must intersect `frontier K`
and cannot remain contained in `interior K`. -/
theorem tunnel_decisionBoundary_intersects_frontier {n_in : ℕ} (hn : 2 ≤ n_in)
    {X : Set (Fin n_in → ℝ)} (hX_open : IsOpen X) {K : Set (Fin n_in → ℝ)}
    (hK_sub : K ⊆ X) (hK_conv : Convex ℝ K) {c₀ c₁ : ℝ} (D : BinaryDataset K c₀ c₁)
    {Φ Φ_bar : (Fin n_in → ℝ) → ℝ} (hΦ_bar_reg : ContDiffOn ℝ 1 Φ_bar X)
    (hΦ_bar_grad : ∀ x ∈ X, inputGrad Φ_bar x ≠ 0) {a b μ : ℝ}
    (hIcc : Set.Icc a b ⊆ Φ_bar '' K)
    (hsup : supNormOn K (fun x ↦ Φ x - Φ_bar x) ≤ (μ : EReal)) (hμ : μ < (b - a) / 2)
    {cStar : ℝ} (hcStar : cStar ∈ Set.Ioo (a + μ) (b - μ))
    (hclass : D.SuccessfullyClassifiesAt Φ cStar) :
    (decisionBoundary K Φ cStar ∩ frontier K).Nonempty ∧
      ¬ (decisionBoundary K Φ cStar ⊆ interior K) := by
  have hK_conn : IsConnected (frontier K) :=
    isConnected_frontier_of_isCompact_convex hn D.isCompact_K D.nonempty_K hK_conv
  obtain ⟨x, hx_lvl, hx_fr⟩ := constraints_nd_of_continuousOn hX_open hK_sub D.isCompact_K
    hK_conn hclass.1 hΦ_bar_reg hΦ_bar_grad hIcc hsup hμ hcStar
  have hx_not_int : x ∉ interior K := by
    rw [frontier_eq_inter_compl_interior] at hx_fr
    exact hx_fr.1
  exact ⟨⟨x, hx_lvl, hx_fr⟩, fun hsub ↦ hx_not_int (hsub hx_lvl)⟩

/-- Contrast for the nested quadratic target `Ψ_z`: on a closed `ℓ^∞` ball `K = closedBall z r`
with `r > 0` (`n_in ≥ 2`), for every `0 < c_q < r^2`, the decision boundary `S_{c_q}(Ψ_z)` stays
strictly inside `interior K`, separating `z ∈ S_{c_q}^<(Ψ_z)` from `frontier K ⊆ S_{c_q}^>(Ψ_z)`. -/
theorem quadraticTarget_levelSet_subset_interior_closedBall {n_in : ℕ} (hn : 2 ≤ n_in)
    (z : Fin n_in → ℝ) {r cQuad : ℝ} (hr : 0 < r) (hcq : cQuad < r ^ 2) :
    let K : Set (Fin n_in → ℝ) := Metric.closedBall z r
    z ∈ strictSublevelSet K (quadraticTarget z) cQuad →
      frontier K ⊆ strictSuperlevelSet K (quadraticTarget z) cQuad ∧
        levelSet K (quadraticTarget z) cQuad ⊆ interior K := by
  intro K hz_sub
  have hn_pos : 0 < n_in := by omega
  have hne : Nonempty (Fin n_in) := ⟨⟨0, hn_pos⟩⟩
  have hK_comp : IsCompact K := isCompact_closedBall z r
  have hfr_eq : frontier K = Metric.sphere z r := frontier_closedBall z hr.ne'
  have hfr_super : frontier K ⊆ strictSuperlevelSet K (quadraticTarget z) cQuad := by
    intro x hx
    refine ⟨hK_comp.isClosed.frontier_subset hx, ?_⟩
    rw [hfr_eq] at hx
    have hnorm : ‖x - z‖ = r := by simpa [dist_eq_norm] using hx
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j ↦ ‖(x - z) j‖₊)
    have hsup : ‖x - z‖ = |x j₀ - z j₀| := by
      rw [Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty, hj₀]
      simp [Real.norm_eq_abs]
    have hsq : r ^ 2 ≤ quadraticTarget z x := by
      rw [show r ^ 2 = (x j₀ - z j₀) ^ 2 by rw [← hnorm, hsup, sq_abs], quadraticTarget_def]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j - z j)) (Finset.mem_univ j₀)
    exact hcq.trans_le hsq
  refine ⟨hfr_super, fun x hx ↦ ?_⟩
  have hx_cl : x ∈ interior K ∪ frontier K := by
    rw [← closure_eq_interior_union_frontier, hK_comp.isClosed.closure_eq]
    exact hx.1
  rcases hx_cl with hint | hfr
  · exact hint
  · have hlt : cQuad < quadraticTarget z x := (hfr_super hfr).2
    linarith [hx.2]

end Papers.arxiv_2603_28591

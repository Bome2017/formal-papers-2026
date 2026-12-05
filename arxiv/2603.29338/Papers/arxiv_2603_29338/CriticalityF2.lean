module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikram Adhikary, Md Abu Talhamainuddin
   Ansary, "One-parameter Filled Function Method for Non-convex Multi-objective Optimization
   Problems", arXiv:2603.29338, https://arxiv.org/abs/2603.29338. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2603_29338.FilledFunction

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Condition (F2), Admissible Parameter Bounds, and Theorem 3.3

This module formalizes Section 3, Theorem 3.3 (`\label{theorem_f2}`) and Remark 3.3 of
Bikram Adhikary and Md Abu Talhamainuddin Ansary, *"One-parameter Filled Function Method for
Non-convex Multi-objective Optimization Problems"* (`arXiv:2603.29338`, `3rd_paper_OMAS.tex`,
lines 544–830):

- **Index partitions and parameter bounds**: objective comparison sets `idxEq` ($\mathcal{I}_1$),
  `idxGt` ($\mathcal{I}_2$), `idxLt` ($\mathcal{I}_3$), directional sub-partitions
  `idxGtZero`/`idxGtPos`/`idxGtNeg` ($\mathcal{P}_1,\mathcal{P}_2,\mathcal{P}_3$) and
  `idxLtZero`/`idxLtPos`/`idxLtNeg` ($\mathcal{Q}_1,\mathcal{Q}_2,\mathcal{Q}_3$), and pointwise
  thresholds `muLower` ($\mu_L$) and `muUpper` ($\mu_U$).
- **Pointwise descent and Remark 3.3**: casewise descent on `Set.Ioo muLower muUpper`
  (`filledFunc_descent_of_mem_admissible_interval`,
  `filledFunc_not_critical_of_mem_admissible_interval`), and the Remark 3.3 obstruction
  (`exists_nonneg_inner_gradient_of_le_muLower`).
- **Uniform-`μ` repaired Theorem 3.3**: global-on-`U₁⁺` non-criticality on compact `Ω`
  (`filledFunc_no_critical_on_dominatedBasin`) and uniform non-criticality on compact
  `K ⊆ upperBasin Ω Φ yStar` with `Q₂ = ∅` (`filledFunc_no_critical_on_compact_no_Q2`).
- **Counterexamples to unmodified Theorem 3.3**: explicit `ℝ` witnesses
  `counterexample_theorem_f2_biobjective` and `counterexample_theorem_f2_single_point_triobjective`
  satisfying all standing assumptions while admitting interior critical points in `upperBasin` for
  every $\mu > 0$ (and $\mu_U < \mu_L$ at $\bar{y}=3/2$).

## Source correspondence

Anchored to `3rd_paper_OMAS.tex`, lines 544–830 (Theorem 3.3 and Remark 3.3). Unmodified
Theorem 3.3 admits counterexamples because $\mu_L(\bar{y}, s)$ and $\mu_U(\bar{y}, s)$ depend on
$\bar{y}$ and $(\mu_L, \mu_U)$ can be empty at a single point.
-/

public section

namespace Papers.arxiv_2603_29338

open Filter Multiobjective Topology
open scoped RealInnerProductSpace

/-! ### Index partitions and admissible parameter bounds -/

section IndexPartitions

variable {E : Type*}

/-- Objective indices `j : Fin m` with `Φ yBar j = Φ yStar j` (`\mathcal{I}_1(\bar{y})`). -/
noncomputable def idxEq {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar : E) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun j ↦ Φ yBar j = Φ yStar j) (Classical.decPred _) Finset.univ

/-- Definitional equality for `idxEq`. -/
theorem idxEq_def {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar : E) :
    idxEq Φ yStar yBar =
      @Finset.filter (Fin m) (fun j ↦ Φ yBar j = Φ yStar j) (Classical.decPred _)
        Finset.univ := by rfl

/-- Membership characterization for `idxEq`. -/
@[simp, grind =]
theorem mem_idxEq_iff {m : ℕ} {Φ : E → Fin m → ℝ} {yStar yBar : E} {j : Fin m} :
    j ∈ idxEq Φ yStar yBar ↔ Φ yBar j = Φ yStar j := by
  simp only [idxEq_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Objective indices `j : Fin m` with `Φ yStar j < Φ yBar j` (`\mathcal{I}_2(\bar{y})`). -/
noncomputable def idxGt {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar : E) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun j ↦ Φ yStar j < Φ yBar j) (Classical.decPred _) Finset.univ

/-- Definitional equality for `idxGt`. -/
theorem idxGt_def {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar : E) :
    idxGt Φ yStar yBar =
      @Finset.filter (Fin m) (fun j ↦ Φ yStar j < Φ yBar j) (Classical.decPred _)
        Finset.univ := by rfl

/-- Membership characterization for `idxGt`. -/
@[simp, grind =]
theorem mem_idxGt_iff {m : ℕ} {Φ : E → Fin m → ℝ} {yStar yBar : E} {j : Fin m} :
    j ∈ idxGt Φ yStar yBar ↔ Φ yStar j < Φ yBar j := by
  simp only [idxGt_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Objective indices `j : Fin m` with `Φ yBar j < Φ yStar j` (`\mathcal{I}_3(\bar{y})`). -/
noncomputable def idxLt {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar : E) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun j ↦ Φ yBar j < Φ yStar j) (Classical.decPred _) Finset.univ

/-- Definitional equality for `idxLt`. -/
theorem idxLt_def {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar : E) :
    idxLt Φ yStar yBar =
      @Finset.filter (Fin m) (fun j ↦ Φ yBar j < Φ yStar j) (Classical.decPred _)
        Finset.univ := by rfl

/-- Membership characterization for `idxLt`. -/
@[simp, grind =]
theorem mem_idxLt_iff {m : ℕ} {Φ : E → Fin m → ℝ} {yStar yBar : E} {j : Fin m} :
    j ∈ idxLt Φ yStar yBar ↔ Φ yBar j < Φ yStar j := by
  simp only [idxLt_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `idxEq` and `idxGt` are disjoint. -/
theorem disjoint_idxEq_idxGt {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar : E) :
    Disjoint (idxEq Φ yStar yBar) (idxGt Φ yStar yBar) := by
  exact Finset.disjoint_left.mpr fun j h1 h2 ↦
    by linarith [mem_idxEq_iff.mp h1, mem_idxGt_iff.mp h2]

/-- `idxEq` and `idxLt` are disjoint. -/
theorem disjoint_idxEq_idxLt {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar : E) :
    Disjoint (idxEq Φ yStar yBar) (idxLt Φ yStar yBar) := by
  exact Finset.disjoint_left.mpr fun j h1 h2 ↦
    by linarith [mem_idxEq_iff.mp h1, mem_idxLt_iff.mp h2]

/-- `idxGt` and `idxLt` are disjoint. -/
theorem disjoint_idxGt_idxLt {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar : E) :
    Disjoint (idxGt Φ yStar yBar) (idxLt Φ yStar yBar) := by
  exact Finset.disjoint_left.mpr fun j h1 h2 ↦
    by linarith [mem_idxGt_iff.mp h1, mem_idxLt_iff.mp h2]

/-- `idxEq`, `idxGt`, and `idxLt` cover all objective indices `Finset.univ`. -/
theorem idxEq_union_idxGt_union_idxLt {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar : E) :
    idxEq Φ yStar yBar ∪ idxGt Φ yStar yBar ∪ idxLt Φ yStar yBar = Finset.univ := by
  ext j; simp only [Finset.mem_union, mem_idxEq_iff, mem_idxGt_iff, mem_idxLt_iff,
    Finset.mem_univ, iff_true]
  rcases lt_trichotomy (Φ yBar j) (Φ yStar j) with h | h | h <;> simp [h]

section SubPartitions

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Indices in `idxGt` with `⟪s, ∇ Φ_j(yBar)⟫ = 0` (`\mathcal{P}_1`). -/
noncomputable def idxGtZero {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar s : E) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun j ↦ ⟪s, gradient (fun z ↦ Φ z j) yBar⟫ = 0)
    (Classical.decPred _) (idxGt Φ yStar yBar)

/-- Definitional equality for `idxGtZero`. -/
theorem idxGtZero_def {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar s : E) :
    idxGtZero Φ yStar yBar s =
      @Finset.filter (Fin m) (fun j ↦ ⟪s, gradient (fun z ↦ Φ z j) yBar⟫ = 0)
        (Classical.decPred _) (idxGt Φ yStar yBar) := by rfl

/-- Membership characterization for `idxGtZero`. -/
@[simp, grind =]
theorem mem_idxGtZero_iff {m : ℕ} {Φ : E → Fin m → ℝ} {yStar yBar s : E} {j : Fin m} :
    j ∈ idxGtZero Φ yStar yBar s ↔
      Φ yStar j < Φ yBar j ∧ ⟪s, gradient (fun z ↦ Φ z j) yBar⟫ = 0 := by
  simp only [idxGtZero_def, Finset.mem_filter, mem_idxGt_iff]

/-- `idxGtZero` is a subset of `idxGt`. -/
theorem idxGtZero_subset_idxGt {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar s : E) :
    idxGtZero Φ yStar yBar s ⊆ idxGt Φ yStar yBar := by exact Finset.filter_subset _ _

/-- Indices in `idxGt` with `0 < ⟪s, ∇ Φ_j(yBar)⟫` (`\mathcal{P}_2`). -/
noncomputable def idxGtPos {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar s : E) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun j ↦ 0 < ⟪s, gradient (fun z ↦ Φ z j) yBar⟫)
    (Classical.decPred _) (idxGt Φ yStar yBar)

/-- Definitional equality for `idxGtPos`. -/
theorem idxGtPos_def {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar s : E) :
    idxGtPos Φ yStar yBar s =
      @Finset.filter (Fin m) (fun j ↦ 0 < ⟪s, gradient (fun z ↦ Φ z j) yBar⟫)
        (Classical.decPred _) (idxGt Φ yStar yBar) := by rfl

/-- Membership characterization for `idxGtPos`. -/
@[simp, grind =]
theorem mem_idxGtPos_iff {m : ℕ} {Φ : E → Fin m → ℝ} {yStar yBar s : E} {j : Fin m} :
    j ∈ idxGtPos Φ yStar yBar s ↔
      Φ yStar j < Φ yBar j ∧ 0 < ⟪s, gradient (fun z ↦ Φ z j) yBar⟫ := by
  simp only [idxGtPos_def, Finset.mem_filter, mem_idxGt_iff]

/-- `idxGtPos` is a subset of `idxGt`. -/
theorem idxGtPos_subset_idxGt {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar s : E) :
    idxGtPos Φ yStar yBar s ⊆ idxGt Φ yStar yBar := by exact Finset.filter_subset _ _

/-- Indices in `idxGt` with `⟪s, ∇ Φ_j(yBar)⟫ < 0` (`\mathcal{P}_3`). -/
noncomputable def idxGtNeg {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar s : E) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun j ↦ ⟪s, gradient (fun z ↦ Φ z j) yBar⟫ < 0)
    (Classical.decPred _) (idxGt Φ yStar yBar)

/-- Definitional equality for `idxGtNeg`. -/
theorem idxGtNeg_def {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar s : E) :
    idxGtNeg Φ yStar yBar s =
      @Finset.filter (Fin m) (fun j ↦ ⟪s, gradient (fun z ↦ Φ z j) yBar⟫ < 0)
        (Classical.decPred _) (idxGt Φ yStar yBar) := by rfl

/-- Membership characterization for `idxGtNeg`. -/
@[simp, grind =]
theorem mem_idxGtNeg_iff {m : ℕ} {Φ : E → Fin m → ℝ} {yStar yBar s : E} {j : Fin m} :
    j ∈ idxGtNeg Φ yStar yBar s ↔
      Φ yStar j < Φ yBar j ∧ ⟪s, gradient (fun z ↦ Φ z j) yBar⟫ < 0 := by
  simp only [idxGtNeg_def, Finset.mem_filter, mem_idxGt_iff]

/-- `idxGtNeg` is a subset of `idxGt`. -/
theorem idxGtNeg_subset_idxGt {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar s : E) :
    idxGtNeg Φ yStar yBar s ⊆ idxGt Φ yStar yBar := by exact Finset.filter_subset _ _

/-- `idxGtZero`, `idxGtPos`, and `idxGtNeg` partition `idxGt`. -/
theorem idxGtZero_union_idxGtPos_union_idxGtNeg {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar s : E) :
    idxGtZero Φ yStar yBar s ∪ idxGtPos Φ yStar yBar s ∪ idxGtNeg Φ yStar yBar s =
      idxGt Φ yStar yBar := by
  ext j; simp only [Finset.mem_union, mem_idxGtZero_iff, mem_idxGtPos_iff, mem_idxGtNeg_iff,
    mem_idxGt_iff]
  refine ⟨by rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h, fun h ↦ ?_⟩
  rcases lt_trichotomy ⟪s, gradient (fun z ↦ Φ z j) yBar⟫ 0 with hlt | heq | hgt
  · exact Or.inr ⟨h, hlt⟩
  · exact Or.inl (Or.inl ⟨h, heq⟩)
  · exact Or.inl (Or.inr ⟨h, hgt⟩)

/-- Indices in `idxLt` with `⟪s, ∇ Φ_j(yBar)⟫ = 0` (`\mathcal{Q}_1`). -/
noncomputable def idxLtZero {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar s : E) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun j ↦ ⟪s, gradient (fun z ↦ Φ z j) yBar⟫ = 0)
    (Classical.decPred _) (idxLt Φ yStar yBar)

/-- Definitional equality for `idxLtZero`. -/
theorem idxLtZero_def {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar s : E) :
    idxLtZero Φ yStar yBar s =
      @Finset.filter (Fin m) (fun j ↦ ⟪s, gradient (fun z ↦ Φ z j) yBar⟫ = 0)
        (Classical.decPred _) (idxLt Φ yStar yBar) := by rfl

/-- Membership characterization for `idxLtZero`. -/
@[simp, grind =]
theorem mem_idxLtZero_iff {m : ℕ} {Φ : E → Fin m → ℝ} {yStar yBar s : E} {j : Fin m} :
    j ∈ idxLtZero Φ yStar yBar s ↔
      Φ yBar j < Φ yStar j ∧ ⟪s, gradient (fun z ↦ Φ z j) yBar⟫ = 0 := by
  simp only [idxLtZero_def, Finset.mem_filter, mem_idxLt_iff]

/-- `idxLtZero` is a subset of `idxLt`. -/
theorem idxLtZero_subset_idxLt {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar s : E) :
    idxLtZero Φ yStar yBar s ⊆ idxLt Φ yStar yBar := by exact Finset.filter_subset _ _

/-- Indices in `idxLt` with `0 < ⟪s, ∇ Φ_j(yBar)⟫` (`\mathcal{Q}_2`). -/
noncomputable def idxLtPos {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar s : E) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun j ↦ 0 < ⟪s, gradient (fun z ↦ Φ z j) yBar⟫)
    (Classical.decPred _) (idxLt Φ yStar yBar)

/-- Definitional equality for `idxLtPos`. -/
theorem idxLtPos_def {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar s : E) :
    idxLtPos Φ yStar yBar s =
      @Finset.filter (Fin m) (fun j ↦ 0 < ⟪s, gradient (fun z ↦ Φ z j) yBar⟫)
        (Classical.decPred _) (idxLt Φ yStar yBar) := by rfl

/-- Membership characterization for `idxLtPos`. -/
@[simp, grind =]
theorem mem_idxLtPos_iff {m : ℕ} {Φ : E → Fin m → ℝ} {yStar yBar s : E} {j : Fin m} :
    j ∈ idxLtPos Φ yStar yBar s ↔
      Φ yBar j < Φ yStar j ∧ 0 < ⟪s, gradient (fun z ↦ Φ z j) yBar⟫ := by
  simp only [idxLtPos_def, Finset.mem_filter, mem_idxLt_iff]

/-- `idxLtPos` is a subset of `idxLt`. -/
theorem idxLtPos_subset_idxLt {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar s : E) :
    idxLtPos Φ yStar yBar s ⊆ idxLt Φ yStar yBar := by exact Finset.filter_subset _ _

/-- Indices in `idxLt` with `⟪s, ∇ Φ_j(yBar)⟫ < 0` (`\mathcal{Q}_3`). -/
noncomputable def idxLtNeg {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar s : E) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun j ↦ ⟪s, gradient (fun z ↦ Φ z j) yBar⟫ < 0)
    (Classical.decPred _) (idxLt Φ yStar yBar)

/-- Definitional equality for `idxLtNeg`. -/
theorem idxLtNeg_def {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar s : E) :
    idxLtNeg Φ yStar yBar s =
      @Finset.filter (Fin m) (fun j ↦ ⟪s, gradient (fun z ↦ Φ z j) yBar⟫ < 0)
        (Classical.decPred _) (idxLt Φ yStar yBar) := by rfl

/-- Membership characterization for `idxLtNeg`. -/
@[simp, grind =]
theorem mem_idxLtNeg_iff {m : ℕ} {Φ : E → Fin m → ℝ} {yStar yBar s : E} {j : Fin m} :
    j ∈ idxLtNeg Φ yStar yBar s ↔
      Φ yBar j < Φ yStar j ∧ ⟪s, gradient (fun z ↦ Φ z j) yBar⟫ < 0 := by
  simp only [idxLtNeg_def, Finset.mem_filter, mem_idxLt_iff]

/-- `idxLtNeg` is a subset of `idxLt`. -/
theorem idxLtNeg_subset_idxLt {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar s : E) :
    idxLtNeg Φ yStar yBar s ⊆ idxLt Φ yStar yBar := by exact Finset.filter_subset _ _

/-- `idxLtZero`, `idxLtPos`, and `idxLtNeg` partition `idxLt`. -/
theorem idxLtZero_union_idxLtPos_union_idxLtNeg {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar s : E) :
    idxLtZero Φ yStar yBar s ∪ idxLtPos Φ yStar yBar s ∪ idxLtNeg Φ yStar yBar s =
      idxLt Φ yStar yBar := by
  ext j; simp only [Finset.mem_union, mem_idxLtZero_iff, mem_idxLtPos_iff, mem_idxLtNeg_iff,
    mem_idxLt_iff]
  refine ⟨by rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h, fun h ↦ ?_⟩
  rcases lt_trichotomy ⟪s, gradient (fun z ↦ Φ z j) yBar⟫ 0 with hlt | heq | hgt
  · exact Or.inr ⟨h, hlt⟩
  · exact Or.inl (Or.inl ⟨h, heq⟩)
  · exact Or.inl (Or.inr ⟨h, hgt⟩)

/-- Pointwise lower parameter threshold `\mu_L` for descent along `s` at `yBar`. -/
noncomputable def muLower {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar s : E) : ℝ :=
  if hQ2 : (idxLtPos Φ yStar yBar s).Nonempty then
    max 0 (((idxLtPos Φ yStar yBar s).sup' hQ2
      fun i ↦ -(Φ yBar i - Φ yStar i) * ⟪s, gradient (fun z ↦ Φ z i) yBar⟫) /
      ⟪s, yBar - yStar⟫)
  else 0

/-- Definitional equality for `muLower`. -/
theorem muLower_def {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar s : E) :
    muLower Φ yStar yBar s =
      if hQ2 : (idxLtPos Φ yStar yBar s).Nonempty then
        max 0 (((idxLtPos Φ yStar yBar s).sup' hQ2
          fun i ↦ -(Φ yBar i - Φ yStar i) * ⟪s, gradient (fun z ↦ Φ z i) yBar⟫) /
          ⟪s, yBar - yStar⟫)
      else 0 := by rfl

/-- `muLower` is always nonnegative. -/
theorem muLower_nonneg {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar s : E) :
    0 ≤ muLower Φ yStar yBar s := by
  rw [muLower_def]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]

/-- `muLower` vanishes when `idxLtPos` is empty. -/
theorem muLower_eq_zero_of_eq_empty {m : ℕ} {Φ : E → Fin m → ℝ} {yStar yBar s : E}
    (hQ2 : idxLtPos Φ yStar yBar s = ∅) : muLower Φ yStar yBar s = 0 := by
  simp [muLower_def, hQ2]

/-- Evaluation of `muLower` when `idxLtPos` is nonempty. -/
theorem muLower_eq_of_nonempty {m : ℕ} {Φ : E → Fin m → ℝ} {yStar yBar s : E}
    (hQ2 : (idxLtPos Φ yStar yBar s).Nonempty) :
    muLower Φ yStar yBar s =
      max 0 (((idxLtPos Φ yStar yBar s).sup' hQ2
        fun i ↦ -(Φ yBar i - Φ yStar i) * ⟪s, gradient (fun z ↦ Φ z i) yBar⟫) /
        ⟪s, yBar - yStar⟫) := by
  rw [muLower_def]; split_ifs; rfl

/-- Pointwise upper parameter threshold `\mu_U` for descent along `s` at `yBar`. -/
noncomputable def muUpper {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar s : E) : ℝ :=
  if hP3 : (idxGtNeg Φ yStar yBar s).Nonempty then
    min 1 ((2 * ⟪s, yBar - yStar⟫) / ((idxGtNeg Φ yStar yBar s).sup' hP3
      fun i ↦ -3 * (Φ yBar i - Φ yStar i) ^ 2 * ⟪s, gradient (fun z ↦ Φ z i) yBar⟫))
  else 1

/-- Definitional equality for `muUpper`. -/
theorem muUpper_def {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar s : E) :
    muUpper Φ yStar yBar s =
      if hP3 : (idxGtNeg Φ yStar yBar s).Nonempty then
        min 1 ((2 * ⟪s, yBar - yStar⟫) / ((idxGtNeg Φ yStar yBar s).sup' hP3
          fun i ↦ -3 * (Φ yBar i - Φ yStar i) ^ 2 * ⟪s, gradient (fun z ↦ Φ z i) yBar⟫))
      else 1 := by rfl

/-- `muUpper` is always at most `1`. -/
theorem muUpper_le_one {m : ℕ} (Φ : E → Fin m → ℝ) (yStar yBar s : E) :
    muUpper Φ yStar yBar s ≤ 1 := by
  rw [muUpper_def]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]

/-- `muUpper` equals `1` when `idxGtNeg` is empty. -/
theorem muUpper_eq_one_of_eq_empty {m : ℕ} {Φ : E → Fin m → ℝ} {yStar yBar s : E}
    (hP3 : idxGtNeg Φ yStar yBar s = ∅) : muUpper Φ yStar yBar s = 1 := by
  simp [muUpper_def, hP3]

/-- Evaluation of `muUpper` when `idxGtNeg` is nonempty. -/
theorem muUpper_eq_of_nonempty {m : ℕ} {Φ : E → Fin m → ℝ} {yStar yBar s : E}
    (hP3 : (idxGtNeg Φ yStar yBar s).Nonempty) :
    muUpper Φ yStar yBar s =
      min 1 ((2 * ⟪s, yBar - yStar⟫) / ((idxGtNeg Φ yStar yBar s).sup' hP3
        fun i ↦ -3 * (Φ yBar i - Φ yStar i) ^ 2 * ⟪s, gradient (fun z ↦ Φ z i) yBar⟫)) := by
  rw [muUpper_def]; split_ifs; rfl

/-- When `0 < ⟪s, yBar - yStar⟫`, `muUpper Φ yStar yBar s` is strictly positive. -/
theorem muUpper_pos {m : ℕ} {Φ : E → Fin m → ℝ} {yStar yBar s : E}
    (hs : 0 < ⟪s, yBar - yStar⟫) : 0 < muUpper Φ yStar yBar s := by
  rw [muUpper_def]; split_ifs with hP3
  · refine lt_min zero_lt_one (div_pos (by linarith) ?_)
    obtain ⟨i, hi⟩ := hP3
    have hi_mem := mem_idxGtNeg_iff.mp hi
    have hsq : 0 < (Φ yBar i - Φ yStar i) ^ 2 := sq_pos_of_pos (sub_pos.mpr hi_mem.1)
    have hterm : 0 < -3 * (Φ yBar i - Φ yStar i) ^ 2 * ⟪s, gradient (fun z ↦ Φ z i) yBar⟫ := by
      nlinarith [hi_mem.2]
    exact lt_of_lt_of_le hterm (Finset.le_sup'
      (fun k ↦ -3 * (Φ yBar k - Φ yStar k) ^ 2 * ⟪s, gradient (fun z ↦ Φ z k) yBar⟫) hi)
  · exact zero_lt_one

end SubPartitions

end IndexPartitions

/-! ### Pointwise descent analysis (Theorem 3.3 case split and Remark 3.3) -/

section PointwiseCriticality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Case I directional derivative identity for `j ∈ idxEq`:
`⟪s, ∇ F_j(yBar)⟫ = -2 * ⟪s, yBar - yStar⟫`. -/
theorem inner_gradient_filledFunc_of_mem_idxEq {m : ℕ} {Φ : E → Fin m → ℝ} {yStar yBar s : E}
    {μ : ℝ} {j : Fin m} (hdiff : DifferentiableAt ℝ (fun z ↦ Φ z j) yBar)
    (hj : j ∈ idxEq Φ yStar yBar) :
    ⟪s, gradient (fun z ↦ filledFunc Φ yStar μ z j) yBar⟫ = -2 * ⟪s, yBar - yStar⟫ := by
  rw [inner_gradient_filledFunc_component hdiff, mem_idxEq_iff.mp hj, sub_self,
    filledTransformDeriv_zero, zero_mul, add_zero]

/-- Case I directional descent for `j ∈ idxEq`. -/
theorem inner_gradient_filledFunc_neg_of_mem_idxEq {m : ℕ} {Φ : E → Fin m → ℝ} {yStar yBar s : E}
    {μ : ℝ} {j : Fin m} (hs : 0 < ⟪s, yBar - yStar⟫)
    (hdiff : DifferentiableAt ℝ (fun z ↦ Φ z j) yBar) (hj : j ∈ idxEq Φ yStar yBar) :
    ⟪s, gradient (fun z ↦ filledFunc Φ yStar μ z j) yBar⟫ < 0 := by
  rw [inner_gradient_filledFunc_of_mem_idxEq hdiff hj]; linarith

/-- Case IIa directional descent for `j ∈ idxGtZero`. -/
theorem inner_gradient_filledFunc_neg_of_mem_idxGtZero {m : ℕ} {Φ : E → Fin m → ℝ}
    {yStar yBar s : E} {μ : ℝ} {j : Fin m} (hs : 0 < ⟪s, yBar - yStar⟫)
    (hdiff : DifferentiableAt ℝ (fun z ↦ Φ z j) yBar) (hj : j ∈ idxGtZero Φ yStar yBar s) :
    ⟪s, gradient (fun z ↦ filledFunc Φ yStar μ z j) yBar⟫ < 0 := by
  rw [inner_gradient_filledFunc_component hdiff, (mem_idxGtZero_iff.mp hj).2, mul_zero, add_zero]
  linarith

/-- Case IIb directional descent for `j ∈ idxGtPos` whenever `0 < μ`. -/
theorem inner_gradient_filledFunc_neg_of_mem_idxGtPos {m : ℕ} {Φ : E → Fin m → ℝ}
    {yStar yBar s : E} {μ : ℝ} {j : Fin m} (hs : 0 < ⟪s, yBar - yStar⟫) (hμ : 0 < μ)
    (hdiff : DifferentiableAt ℝ (fun z ↦ Φ z j) yBar) (hj : j ∈ idxGtPos Φ yStar yBar s) :
    ⟪s, gradient (fun z ↦ filledFunc Φ yStar μ z j) yBar⟫ < 0 := by
  obtain ⟨hgt, hpos⟩ := mem_idxGtPos_iff.mp hj
  rw [inner_gradient_filledFunc_component hdiff,
    filledTransformDeriv_of_nonneg μ (sub_nonneg.mpr hgt.le)]
  have hprod : 0 ≤ 3 * μ * (Φ yBar j - Φ yStar j) ^ 2 * ⟪s, gradient (fun z ↦ Φ z j) yBar⟫ :=
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hpos.le
  linarith

/-- Case IIc directional descent for `j ∈ idxGtNeg` whenever `0 < μ < muUpper`. -/
theorem inner_gradient_filledFunc_neg_of_mem_idxGtNeg {m : ℕ} {Φ : E → Fin m → ℝ}
    {yStar yBar s : E} {μ : ℝ} {j : Fin m} (hμ_pos : 0 < μ)
    (hμ_lt : μ < muUpper Φ yStar yBar s) (hdiff : DifferentiableAt ℝ (fun z ↦ Φ z j) yBar)
    (hj : j ∈ idxGtNeg Φ yStar yBar s) :
    ⟪s, gradient (fun z ↦ filledFunc Φ yStar μ z j) yBar⟫ < 0 := by
  obtain ⟨hgt, hneg⟩ := mem_idxGtNeg_iff.mp hj
  have hP3 : (idxGtNeg Φ yStar yBar s).Nonempty := ⟨j, hj⟩
  rw [muUpper_eq_of_nonempty hP3] at hμ_lt
  set supTerm : ℝ := (idxGtNeg Φ yStar yBar s).sup' hP3
    fun i ↦ -3 * (Φ yBar i - Φ yStar i) ^ 2 * ⟪s, gradient (fun z ↦ Φ z i) yBar⟫
  have hj_term : -3 * (Φ yBar j - Φ yStar j) ^ 2 * ⟪s, gradient (fun z ↦ Φ z j) yBar⟫ ≤
      supTerm := Finset.le_sup'
    (fun i ↦ -3 * (Φ yBar i - Φ yStar i) ^ 2 * ⟪s, gradient (fun z ↦ Φ z i) yBar⟫) hj
  have hsq : 0 < (Φ yBar j - Φ yStar j) ^ 2 := sq_pos_of_pos (sub_pos.mpr hgt)
  have hsup_pos : 0 < supTerm := lt_of_lt_of_le (by nlinarith) hj_term
  have hμ_mul : μ * supTerm < 2 * ⟪s, yBar - yStar⟫ :=
    (lt_div_iff₀ hsup_pos).mp (lt_of_lt_of_le hμ_lt (min_le_right _ _))
  have hj_mul : μ * (-3 * (Φ yBar j - Φ yStar j) ^ 2 *
      ⟪s, gradient (fun z ↦ Φ z j) yBar⟫) ≤ μ * supTerm :=
    mul_le_mul_of_nonneg_left hj_term hμ_pos.le
  rw [inner_gradient_filledFunc_component hdiff,
    filledTransformDeriv_of_nonneg μ (sub_nonneg.mpr hgt.le)]
  linarith

/-- Case IIIa directional descent for `j ∈ idxLtZero`. -/
theorem inner_gradient_filledFunc_neg_of_mem_idxLtZero {m : ℕ} {Φ : E → Fin m → ℝ}
    {yStar yBar s : E} {μ : ℝ} {j : Fin m} (hs : 0 < ⟪s, yBar - yStar⟫)
    (hdiff : DifferentiableAt ℝ (fun z ↦ Φ z j) yBar) (hj : j ∈ idxLtZero Φ yStar yBar s) :
    ⟪s, gradient (fun z ↦ filledFunc Φ yStar μ z j) yBar⟫ < 0 := by
  rw [inner_gradient_filledFunc_component hdiff, (mem_idxLtZero_iff.mp hj).2, mul_zero, add_zero]
  linarith

/-- Case IIIc directional descent for `j ∈ idxLtNeg` whenever `0 < μ`. -/
theorem inner_gradient_filledFunc_neg_of_mem_idxLtNeg {m : ℕ} {Φ : E → Fin m → ℝ}
    {yStar yBar s : E} {μ : ℝ} {j : Fin m} (hs : 0 < ⟪s, yBar - yStar⟫) (hμ : 0 < μ)
    (hdiff : DifferentiableAt ℝ (fun z ↦ Φ z j) yBar) (hj : j ∈ idxLtNeg Φ yStar yBar s) :
    ⟪s, gradient (fun z ↦ filledFunc Φ yStar μ z j) yBar⟫ < 0 := by
  obtain ⟨hlt, hneg⟩ := mem_idxLtNeg_iff.mp hj
  rw [inner_gradient_filledFunc_component hdiff, filledTransformDeriv_of_neg μ (sub_neg.mpr hlt)]
  have h1 : 0 < -(2 / μ) * (Φ yBar j - Φ yStar j) :=
    mul_pos_of_neg_of_neg (neg_lt_zero.mpr (div_pos two_pos hμ)) (sub_neg.mpr hlt)
  nlinarith

/-- Case IIIb directional descent for `j ∈ idxLtPos` whenever `muLower < μ`. -/
theorem inner_gradient_filledFunc_neg_of_mem_idxLtPos {m : ℕ} {Φ : E → Fin m → ℝ}
    {yStar yBar s : E} {μ : ℝ} {j : Fin m} (hs : 0 < ⟪s, yBar - yStar⟫)
    (hμ_gt : muLower Φ yStar yBar s < μ) (hdiff : DifferentiableAt ℝ (fun z ↦ Φ z j) yBar)
    (hj : j ∈ idxLtPos Φ yStar yBar s) :
    ⟪s, gradient (fun z ↦ filledFunc Φ yStar μ z j) yBar⟫ < 0 := by
  obtain ⟨hlt, hpos⟩ := mem_idxLtPos_iff.mp hj
  have hQ2 : (idxLtPos Φ yStar yBar s).Nonempty := ⟨j, hj⟩
  have hμ_pos : 0 < μ := lt_of_le_of_lt (muLower_nonneg Φ yStar yBar s) hμ_gt
  rw [muLower_eq_of_nonempty hQ2] at hμ_gt
  set supTerm : ℝ := (idxLtPos Φ yStar yBar s).sup' hQ2
    fun i ↦ -(Φ yBar i - Φ yStar i) * ⟪s, gradient (fun z ↦ Φ z i) yBar⟫
  have hj_term : -(Φ yBar j - Φ yStar j) * ⟪s, gradient (fun z ↦ Φ z j) yBar⟫ ≤ supTerm :=
    Finset.le_sup' (fun i ↦ -(Φ yBar i - Φ yStar i) * ⟪s, gradient (fun z ↦ Φ z i) yBar⟫) hj
  have hmul_lt : -(Φ yBar j - Φ yStar j) * ⟪s, gradient (fun z ↦ Φ z j) yBar⟫ <
      μ * ⟪s, yBar - yStar⟫ :=
    (div_lt_iff₀ hs).mp (lt_of_le_of_lt (div_le_div_of_nonneg_right hj_term hs.le)
      (lt_of_le_of_lt (le_max_right _ _) hμ_gt))
  have hscale := mul_lt_mul_of_pos_left hmul_lt (div_pos two_pos hμ_pos)
  rw [show (2 / μ) * (μ * ⟪s, yBar - yStar⟫) = 2 * ⟪s, yBar - yStar⟫ by
    field_simp [hμ_pos.ne']] at hscale
  rw [inner_gradient_filledFunc_component hdiff, filledTransformDeriv_of_neg μ (sub_neg.mpr hlt)]
  linarith

/-- **Pointwise descent on the admissible parameter interval**: if `0 < ⟪s, yBar - yStar⟫`, every
objective component is differentiable at `yBar`, and `μ ∈ Set.Ioo (muLower ...) (muUpper ...)`,
then `s` is a simultaneous descent direction for all components of `filledFunc Φ yStar μ` at
`yBar`. -/
theorem filledFunc_descent_of_mem_admissible_interval {m : ℕ} {Φ : E → Fin m → ℝ}
    {yStar yBar s : E} {μ : ℝ} (hs : 0 < ⟪s, yBar - yStar⟫)
    (hdiff : ∀ j, DifferentiableAt ℝ (fun z ↦ Φ z j) yBar)
    (hμ : μ ∈ Set.Ioo (muLower Φ yStar yBar s) (muUpper Φ yStar yBar s)) :
    ∀ j, ⟪s, gradient (fun z ↦ filledFunc Φ yStar μ z j) yBar⟫ < 0 := by
  have hμ_pos : 0 < μ := lt_of_le_of_lt (muLower_nonneg Φ yStar yBar s) hμ.1
  intro j
  have hj_univ : j ∈ idxEq Φ yStar yBar ∪ idxGt Φ yStar yBar ∪ idxLt Φ yStar yBar := by
    rw [idxEq_union_idxGt_union_idxLt]; exact Finset.mem_univ j
  rcases Finset.mem_union.mp hj_univ with hj12 | hj3
  · rcases Finset.mem_union.mp hj12 with hj1 | hj2
    · exact inner_gradient_filledFunc_neg_of_mem_idxEq hs (hdiff j) hj1
    · rw [← idxGtZero_union_idxGtPos_union_idxGtNeg Φ yStar yBar s] at hj2
      rcases Finset.mem_union.mp hj2 with hj2ab | hj2c
      · rcases Finset.mem_union.mp hj2ab with hj2a | hj2b
        · exact inner_gradient_filledFunc_neg_of_mem_idxGtZero hs (hdiff j) hj2a
        · exact inner_gradient_filledFunc_neg_of_mem_idxGtPos hs hμ_pos (hdiff j) hj2b
      · exact inner_gradient_filledFunc_neg_of_mem_idxGtNeg hμ_pos hμ.2 (hdiff j) hj2c
  · rw [← idxLtZero_union_idxLtPos_union_idxLtNeg Φ yStar yBar s] at hj3
    rcases Finset.mem_union.mp hj3 with hj3ab | hj3c
    · rcases Finset.mem_union.mp hj3ab with hj3a | hj3b
      · exact inner_gradient_filledFunc_neg_of_mem_idxLtZero hs (hdiff j) hj3a
      · exact inner_gradient_filledFunc_neg_of_mem_idxLtPos hs hμ.1 (hdiff j) hj3b
    · exact inner_gradient_filledFunc_neg_of_mem_idxLtNeg hs hμ_pos (hdiff j) hj3c

/-- **Pointwise non-criticality on the admissible parameter interval**: if `0 < ⟪s, yBar - yStar⟫`,
every objective component is differentiable at `yBar`, and
`μ ∈ Set.Ioo (muLower ...) (muUpper ...)`, then `yBar` is not an interior Pareto-critical point of
`filledFunc Φ yStar μ` on `Ω`. -/
theorem filledFunc_not_critical_of_mem_admissible_interval {m : ℕ} {Ω : Set E}
    {Φ : E → Fin m → ℝ} {yStar yBar s : E} {μ : ℝ} (hs : 0 < ⟪s, yBar - yStar⟫)
    (hdiff : ∀ j, DifferentiableAt ℝ (fun z ↦ Φ z j) yBar)
    (hμ : μ ∈ Set.Ioo (muLower Φ yStar yBar s) (muUpper Φ yStar yBar s)) :
    ¬ IsInteriorCriticalPoint Ω (filledFunc Φ yStar μ) yBar :=
  not_isInteriorCriticalPoint_of_forall_inner_gradient_neg
    (filledFunc_descent_of_mem_admissible_interval hs hdiff hμ)

/-- **Obstruction to radial descent below `muLower`**: whenever `idxLtPos Φ yStar yBar s` is
nonempty, `0 < ⟪s, yBar - yStar⟫`, and `0 < μ ≤ muLower Φ yStar yBar s`, some index
`i ∈ idxLtPos Φ yStar yBar s` prevents `s` from being a descent direction of
`filledFunc Φ yStar μ` at `yBar`. -/
theorem exists_nonneg_inner_gradient_of_le_muLower {m : ℕ} {Φ : E → Fin m → ℝ}
    {yStar yBar s : E} {μ : ℝ} (hs : 0 < ⟪s, yBar - yStar⟫)
    (hQ2 : (idxLtPos Φ yStar yBar s).Nonempty)
    (hdiff : ∀ j, DifferentiableAt ℝ (fun z ↦ Φ z j) yBar) (hμ_pos : 0 < μ)
    (hμ_le : μ ≤ muLower Φ yStar yBar s) :
    ∃ i ∈ idxLtPos Φ yStar yBar s,
      0 ≤ ⟪s, gradient (fun z ↦ filledFunc Φ yStar μ z i) yBar⟫ := by
  let g : Fin m → ℝ := fun i ↦ -(Φ yBar i - Φ yStar i) * ⟪s, gradient (fun z ↦ Φ z i) yBar⟫
  obtain ⟨i, hi_mem, hi_eq⟩ := Finset.exists_mem_eq_sup' hQ2 g
  obtain ⟨hlt, hpos⟩ := mem_idxLtPos_iff.mp hi_mem
  have hdiv_pos : 0 < g i / ⟪s, yBar - yStar⟫ :=
    div_pos (mul_pos (neg_pos.mpr (sub_neg.mpr hlt)) hpos) hs
  have hmu_eq : muLower Φ yStar yBar s = g i / ⟪s, yBar - yStar⟫ := by
    rw [muLower_eq_of_nonempty hQ2]
    change max 0 (((idxLtPos Φ yStar yBar s).sup' hQ2 g) / ⟪s, yBar - yStar⟫) = _
    rw [hi_eq, max_eq_right hdiv_pos.le]
  rw [hmu_eq] at hμ_le
  have hscale := mul_le_mul_of_nonneg_left ((le_div_iff₀ hs).mp hμ_le) (div_pos two_pos hμ_pos).le
  rw [show (2 / μ) * (μ * ⟪s, yBar - yStar⟫) = 2 * ⟪s, yBar - yStar⟫ by
    field_simp [hμ_pos.ne']] at hscale
  refine ⟨i, hi_mem, ?_⟩
  rw [inner_gradient_filledFunc_component (hdiff i),
    filledTransformDeriv_of_neg μ (sub_neg.mpr hlt)]
  dsimp [g] at hscale; linarith

end PointwiseCriticality

/-! ### Uniform-`μ` repaired Theorem 3.3 -/

section UniformCriticality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma continuous_gradient_of_contDiff_one {f : E → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (gradient f) := by
  have hgrad : gradient f = (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ f := by
    ext x; apply (InnerProductSpace.toDual ℝ E).injective; simp
  rw [hgrad]
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

omit [CompleteSpace E] in
private lemma exists_abs_sub_le_mul_norm_on_compact {Ω : Set E} (hΩ : IsCompact Ω)
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (yStar : E) :
    ∃ L ≥ 0, ∀ y ∈ Ω, |f y - f yStar| ≤ L * ‖y - yStar‖ := by
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp (hf.differentiable one_ne_zero yStar).isBigO_sub
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hc
  obtain ⟨B, hB⟩ := (hΩ.image (hf.continuous.sub continuous_const).abs).bddAbove
  let L : ℝ := max (max c 0) (max B 0 / r)
  refine ⟨L, le_trans (le_max_right c 0) (le_max_left _ _), fun y hy ↦ ?_⟩
  by_cases hy_ball : y ∈ Metric.ball yStar r
  · have hle : ‖f y - f yStar‖ ≤ c * ‖y - yStar‖ := hr_ball hy_ball
    rw [Real.norm_eq_abs] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right
      ((le_max_left c 0).trans (le_max_left _ _)) (norm_nonneg _))
  · have hr_le : r ≤ ‖y - yStar‖ := by
      have hdist : r ≤ dist y yStar := not_lt.mp (by simpa [Metric.mem_ball] using hy_ball)
      rwa [dist_eq_norm] at hdist
    calc |f y - f yStar| ≤ max B 0 := (hB ⟨y, hy, rfl⟩).trans (le_max_left B 0)
      _ = (max B 0 / r) * r := by field_simp [hr_pos.ne']
      _ ≤ (max B 0 / r) * ‖y - yStar‖ :=
          mul_le_mul_of_nonneg_left hr_le (div_nonneg (le_max_right B 0) hr_pos.le)
      _ ≤ L * ‖y - yStar‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- **Uniform-`μ` non-criticality on the dominated basin `U₁⁺`**: if `Ω` is compact and every
objective component `Φ · j` is `C^1`, then there exists a single threshold `μ₀ > 0` such that for
all `μ ∈ Set.Ioo 0 μ₀` and every `yBar ∈ dominatedBasin Ω Φ yStar`, `yBar - yStar` is a
simultaneous descent direction for `filledFunc Φ yStar μ` at `yBar`, and hence
`filledFunc Φ yStar μ` has no interior critical points in `dominatedBasin Ω Φ yStar`. -/
theorem filledFunc_no_critical_on_dominatedBasin {m : ℕ} {Ω : Set E} {Φ : E → Fin m → ℝ}
    {yStar : E} (hΩ : IsCompact Ω) (hΦ : ∀ j, ContDiff ℝ 1 (fun z ↦ Φ z j)) :
    ∃ μ₀ > 0, ∀ μ ∈ Set.Ioo 0 μ₀, ∀ yBar ∈ dominatedBasin Ω Φ yStar,
      (∀ j, ⟪yBar - yStar, gradient (fun z ↦ filledFunc Φ yStar μ z j) yBar⟫ < 0) ∧
        ¬ IsInteriorCriticalPoint Ω (filledFunc Φ yStar μ) yBar := by
  choose L_fn hL_nn hL_bound using fun j : Fin m ↦
    exists_abs_sub_le_mul_norm_on_compact hΩ (hΦ j) yStar
  let L : ℝ := ∑ j, L_fn j
  have hGrad : ∀ j : Fin m, ∃ M ≥ 0, ∀ y ∈ Ω, ‖gradient (fun z ↦ Φ z j) y‖ ≤ M := fun j ↦ by
    obtain ⟨B, hB⟩ :=
      (hΩ.image (continuous_norm.comp (continuous_gradient_of_contDiff_one (hΦ j)))).bddAbove
    exact ⟨max B 0, le_max_right B 0, fun y hy ↦ (hB ⟨y, hy, rfl⟩).trans (le_max_left B 0)⟩
  choose M_fn hM_nn hM_bound using hGrad
  let M : ℝ := ∑ j, M_fn j
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ hM_nn j
  obtain ⟨BD, hBD⟩ :=
    (hΩ.image (continuous_norm.comp (continuous_id.sub continuous_const))).bddAbove
  let D : ℝ := max BD 0
  have hD_nonneg : 0 ≤ D := le_max_right BD 0
  have hD_bound : ∀ y ∈ Ω, ‖y - yStar‖ ≤ D := fun y hy ↦
    (hBD ⟨y, hy, rfl⟩).trans (le_max_left BD 0)
  let den : ℝ := 3 * L ^ 2 * M * D + 1
  have hden_pos : 0 < den := by dsimp [den]; positivity
  refine ⟨2 / den, div_pos two_pos hden_pos, fun μ hμ yBar hyBar ↦ ?_⟩
  obtain ⟨hyInt, hne, hall⟩ := mem_dominatedBasin_iff.mp hyBar
  have hyΩ : yBar ∈ Ω := interior_subset hyInt
  have hnorm_sq_pos : 0 < ‖yBar - yStar‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hdesc : ∀ j, ⟪yBar - yStar, gradient (fun z ↦ filledFunc Φ yStar μ z j) yBar⟫ < 0 := by
    intro j
    rw [inner_gradient_filledFunc_component ((hΦ j).differentiable one_ne_zero yBar),
      filledTransformDeriv_of_nonneg μ (sub_nonneg.mpr (hall j)), real_inner_self_eq_norm_sq]
    have hdiff_le : |Φ yBar j - Φ yStar j| ≤ L * ‖yBar - yStar‖ :=
      (hL_bound j yBar hyΩ).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun k _ ↦ hL_nn k) (Finset.mem_univ j)) (norm_nonneg _))
    have hsq_le : (Φ yBar j - Φ yStar j) ^ 2 ≤ L ^ 2 * ‖yBar - yStar‖ ^ 2 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2).trans_eq (by ring)
    have hgrad_le : ‖gradient (fun z ↦ Φ z j) yBar‖ ≤ M :=
      (hM_bound j yBar hyΩ).trans (Finset.single_le_sum (fun k _ ↦ hM_nn k) (Finset.mem_univ j))
    have hinner_le : -⟪yBar - yStar, gradient (fun z ↦ Φ z j) yBar⟫ ≤ D * M :=
      ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)).trans
        (mul_le_mul (hD_bound yBar hyΩ) hgrad_le (norm_nonneg _) hD_nonneg)
    have hμ_pos : 0 < μ := hμ.1
    have hbound : (-3 * μ * (Φ yBar j - Φ yStar j) ^ 2) *
        ⟪yBar - yStar, gradient (fun z ↦ Φ z j) yBar⟫ ≤ (3 * μ * L ^ 2 * M * D) *
          ‖yBar - yStar‖ ^ 2 := by
      calc (-3 * μ * (Φ yBar j - Φ yStar j) ^ 2) *
            ⟪yBar - yStar, gradient (fun z ↦ Φ z j) yBar⟫
          = 3 * μ * (Φ yBar j - Φ yStar j) ^ 2 *
              (-⟪yBar - yStar, gradient (fun z ↦ Φ z j) yBar⟫) := by ring
        _ ≤ 3 * μ * (Φ yBar j - Φ yStar j) ^ 2 * (D * M) :=
            mul_le_mul_of_nonneg_left hinner_le (by positivity)
        _ ≤ 3 * μ * (L ^ 2 * ‖yBar - yStar‖ ^ 2) * (D * M) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (by linarith))
              (mul_nonneg hD_nonneg hM_nonneg)
        _ = (3 * μ * L ^ 2 * M * D) * ‖yBar - yStar‖ ^ 2 := by ring
    have hlt_two : 3 * μ * L ^ 2 * M * D < 2 :=
      lt_of_le_of_lt (by dsimp [den]; nlinarith) ((lt_div_iff₀ hden_pos).mp hμ.2)
    have hlt_main : (3 * μ * L ^ 2 * M * D) * ‖yBar - yStar‖ ^ 2 < 2 * ‖yBar - yStar‖ ^ 2 :=
      mul_lt_mul_of_pos_right hlt_two hnorm_sq_pos
    linarith
  exact ⟨hdesc, not_isInteriorCriticalPoint_of_forall_inner_gradient_neg hdesc⟩

/-- **Uniform-`μ` non-criticality on compact subsets with `Q₂ = ∅`**: if
`K ⊆ upperBasin Ω Φ yStar` is compact, every objective component `Φ · j` is `C^1`, and
`idxLtPos Φ yStar yBar (yBar - yStar)` is empty for all `yBar ∈ K`, then there exists `μ₀ > 0`
such that for all `μ ∈ Set.Ioo 0 μ₀` and all `yBar ∈ K`, `yBar - yStar` is a simultaneous descent
direction and `yBar` is not an interior critical point of `filledFunc Φ yStar μ`. -/
theorem filledFunc_no_critical_on_compact_no_Q2 {m : ℕ} {Ω K : Set E} {Φ : E → Fin m → ℝ}
    {yStar : E} (hK : IsCompact K) (hK_sub : K ⊆ upperBasin Ω Φ yStar)
    (hΦ : ∀ j, ContDiff ℝ 1 (fun z ↦ Φ z j))
    (hQ2 : ∀ yBar ∈ K, idxLtPos Φ yStar yBar (yBar - yStar) = ∅) :
    ∃ μ₀ > 0, ∀ μ ∈ Set.Ioo 0 μ₀, ∀ yBar ∈ K,
      (∀ j, ⟪yBar - yStar, gradient (fun z ↦ filledFunc Φ yStar μ z j) yBar⟫ < 0) ∧
        ¬ IsInteriorCriticalPoint Ω (filledFunc Φ yStar μ) yBar := by
  by_cases hKne : K.Nonempty
  · obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := hK.exists_isMinOn hKne
      (((continuous_id.sub continuous_const).norm).pow 2).continuousOn
    let δ : ℝ := ‖y₀ - yStar‖ ^ 2
    have hδ_pos : 0 < δ := sq_pos_of_pos (norm_pos_iff.mpr
      (sub_ne_zero.mpr (mem_upperBasin_iff.mp (hK_sub hy₀_mem)).2.1))
    have hBound : ∀ j : Fin m, ∃ B ≥ 0, ∀ yBar ∈ K,
        3 * (Φ yBar j - Φ yStar j) ^ 2 * ‖yBar - yStar‖ *
          ‖gradient (fun z ↦ Φ z j) yBar‖ ≤ B := fun j ↦ by
      have hcont_j : Continuous fun y : E ↦
          3 * (Φ y j - Φ yStar j) ^ 2 * ‖y - yStar‖ * ‖gradient (fun z ↦ Φ z j) y‖ :=
        ((continuous_const.mul (((hΦ j).continuous.sub continuous_const).pow 2)).mul
          (continuous_norm.comp (continuous_id.sub continuous_const))).mul
          (continuous_norm.comp (continuous_gradient_of_contDiff_one (hΦ j)))
      obtain ⟨Bj, hBj⟩ := (hK.image hcont_j).bddAbove
      exact ⟨max Bj 0, le_max_right Bj 0, fun y hy ↦ (hBj ⟨y, hy, rfl⟩).trans (le_max_left Bj 0)⟩
    choose B_fn hB_nn hB_bound using hBound
    let B : ℝ := ∑ j, B_fn j
    have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ hB_nn j
    have hden_pos : 0 < B + 1 := by linarith
    refine ⟨2 * δ / (B + 1), div_pos (by linarith) hden_pos, fun μ hμ yBar hyBar ↦ ?_⟩
    have hs_pos : 0 < ⟪yBar - yStar, yBar - yStar⟫ := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr
        (sub_ne_zero.mpr (mem_upperBasin_iff.mp (hK_sub hyBar)).2.1))
    have hδ_le : δ ≤ ‖yBar - yStar‖ ^ 2 := hy₀_min hyBar
    have hdesc : ∀ j, ⟪yBar - yStar, gradient (fun z ↦ filledFunc Φ yStar μ z j) yBar⟫ < 0 := by
      intro j
      have hdiff : DifferentiableAt ℝ (fun z ↦ Φ z j) yBar :=
        (hΦ j).differentiable one_ne_zero yBar
      rcases lt_trichotomy (Φ yBar j) (Φ yStar j) with hlt | heq | hgt
      · have hnotpos : ¬ 0 < ⟪yBar - yStar, gradient (fun z ↦ Φ z j) yBar⟫ := fun hpos ↦ by
          have hmem := mem_idxLtPos_iff.mpr ⟨hlt, hpos⟩
          rw [hQ2 yBar hyBar] at hmem; exact Finset.notMem_empty j hmem
        rcases eq_or_lt_of_le (not_lt.mp hnotpos) with hzero | hneg
        · exact inner_gradient_filledFunc_neg_of_mem_idxLtZero hs_pos hdiff
            (mem_idxLtZero_iff.mpr ⟨hlt, hzero⟩)
        · exact inner_gradient_filledFunc_neg_of_mem_idxLtNeg hs_pos hμ.1 hdiff
            (mem_idxLtNeg_iff.mpr ⟨hlt, hneg⟩)
      · exact inner_gradient_filledFunc_neg_of_mem_idxEq hs_pos hdiff (mem_idxEq_iff.mpr heq)
      · rw [inner_gradient_filledFunc_component hdiff,
          filledTransformDeriv_of_nonneg μ (sub_nonneg.mpr hgt.le), real_inner_self_eq_norm_sq]
        have hcs : -⟪yBar - yStar, gradient (fun z ↦ Φ z j) yBar⟫ ≤
            ‖yBar - yStar‖ * ‖gradient (fun z ↦ Φ z j) yBar‖ :=
          (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
        have hBj_le : B_fn j ≤ B := Finset.single_le_sum (fun k _ ↦ hB_nn k) (Finset.mem_univ j)
        have hμ_pos : 0 < μ := hμ.1
        have hprod : (-3 * μ * (Φ yBar j - Φ yStar j) ^ 2) *
            ⟪yBar - yStar, gradient (fun z ↦ Φ z j) yBar⟫ ≤ μ * B := by
          calc (-3 * μ * (Φ yBar j - Φ yStar j) ^ 2) *
                ⟪yBar - yStar, gradient (fun z ↦ Φ z j) yBar⟫
              = (3 * μ * (Φ yBar j - Φ yStar j) ^ 2) *
                  (-⟪yBar - yStar, gradient (fun z ↦ Φ z j) yBar⟫) := by ring
            _ ≤ (3 * μ * (Φ yBar j - Φ yStar j) ^ 2) *
                  (‖yBar - yStar‖ * ‖gradient (fun z ↦ Φ z j) yBar‖) :=
                mul_le_mul_of_nonneg_left hcs (by positivity)
            _ = μ * (3 * (Φ yBar j - Φ yStar j) ^ 2 * ‖yBar - yStar‖ *
                  ‖gradient (fun z ↦ Φ z j) yBar‖) := by ring
            _ ≤ μ * B := mul_le_mul_of_nonneg_left ((hB_bound j yBar hyBar).trans hBj_le) hμ.1.le
        have hμB : μ * B < 2 * δ :=
          lt_of_le_of_lt (by nlinarith) ((lt_div_iff₀ hden_pos).mp hμ.2)
        linarith
    exact ⟨hdesc, not_isInteriorCriticalPoint_of_forall_inner_gradient_neg hdesc⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne
    exact ⟨1, zero_lt_one, fun _ _ yBar hyBar ↦ False.elim (Set.notMem_empty yBar hyBar)⟩

end UniformCriticality

/-! ### Compiling counterexamples for unmodified Theorem 3.3 -/

section Counterexamples

private lemma contDiff_one_biobj_zero :
    ContDiff ℝ 1 (fun y : ℝ ↦ 3 * y ^ 4 - 13 * y ^ 3 + 15 * y ^ 2) :=
  ((contDiff_const.mul (contDiff_id.pow 4)).sub (contDiff_const.mul (contDiff_id.pow 3))).add
    (contDiff_const.mul (contDiff_id.pow 2))

private lemma hasDerivAt_biobj_zero (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ 3 * z ^ 4 - 13 * z ^ 3 + 15 * z ^ 2)
      (3 * y * (4 * y - 5) * (y - 2)) y := by
  convert (((hasDerivAt_pow 4 y).const_mul 3).sub ((hasDerivAt_pow 3 y).const_mul 13)).add
    ((hasDerivAt_pow 2 y).const_mul 15) using 1
  ring

private lemma strictAntiOn_biobj_zero_Iic :
    StrictAntiOn (fun z : ℝ ↦ 3 * z ^ 4 - 13 * z ^ 3 + 15 * z ^ 2) (Set.Iic 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic 0) contDiff_one_biobj_zero.continuous.continuousOn
    fun x hx ↦ ?_
  rw [interior_Iic, Set.mem_Iio] at hx; rw [(hasDerivAt_biobj_zero x).deriv]
  exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)

private lemma strictMonoOn_biobj_zero_Icc1 :
    StrictMonoOn (fun z : ℝ ↦ 3 * z ^ 4 - 13 * z ^ 3 + 15 * z ^ 2) (Set.Icc 0 (5 / 4)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (5 / 4))
    contDiff_one_biobj_zero.continuous.continuousOn fun x hx ↦ ?_
  rw [interior_Icc, Set.mem_Ioo] at hx; rw [(hasDerivAt_biobj_zero x).deriv]
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith [hx.1]) (by linarith [hx.2]))
    (by linarith [hx.2])

private lemma strictAntiOn_biobj_zero_Icc2 :
    StrictAntiOn (fun z : ℝ ↦ 3 * z ^ 4 - 13 * z ^ 3 + 15 * z ^ 2) (Set.Icc (5 / 4) 2) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (5 / 4) 2)
    contDiff_one_biobj_zero.continuous.continuousOn fun x hx ↦ ?_
  rw [interior_Icc, Set.mem_Ioo] at hx; rw [(hasDerivAt_biobj_zero x).deriv]
  exact mul_neg_of_pos_of_neg (mul_pos (by linarith [hx.1]) (by linarith [hx.1]))
    (by linarith [hx.2])

private lemma strictMonoOn_biobj_zero_Ici :
    StrictMonoOn (fun z : ℝ ↦ 3 * z ^ 4 - 13 * z ^ 3 + 15 * z ^ 2) (Set.Ici 2) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 2) contDiff_one_biobj_zero.continuous.continuousOn
    fun x hx ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hx; rw [(hasDerivAt_biobj_zero x).deriv]
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

private lemma grad_biobj_zero_at_three_halves :
    gradient (fun z : ℝ ↦ 3 * z ^ 4 - 13 * z ^ 3 + 15 * z ^ 2) (3 / 2) = -9 / 4 := by
  rw [gradient_eq_deriv', (hasDerivAt_biobj_zero (3 / 2)).deriv]; norm_num

private lemma grad_sq_sub_at (c y : ℝ) :
    gradient (fun z : ℝ ↦ (z - c) ^ 2) y = 2 * (y - c) := by
  rw [gradient_eq_deriv']
  have h : HasDerivAt (fun z : ℝ ↦ (z - c) ^ 2) (2 * (y - c)) y := by
    convert ((hasDerivAt_id' y).sub_const c).fun_pow 2 using 1
    ring
  exact h.deriv

private lemma locWeak_of_ball {Ω : Set ℝ} {Φ : ℝ → Fin 2 → ℝ} {y : ℝ} (hy : y ∈ Ω) (r : ℝ)
    (hr : 0 < r) (h : ∀ z ∈ Ω ∩ Metric.ball y r, ∃ j : Fin 2, Φ y j ≤ Φ z j) :
    IsLocallyWeaklyEfficient Ω Φ y :=
  isLocallyWeaklyEfficient_iff_exists_ball_pos.mpr ⟨hy, r, hr,
    isWeaklyEfficient_iff_exists_le.mpr ⟨⟨hy, Metric.mem_ball_self hr⟩, h⟩⟩

/-- **Bi-objective counterexample (`m = 2`) to uniform non-criticality on `upperBasin`**: on
`Ω = Set.Icc (-1) 3` in `ℝ` with `Φ y = (3 y^4 - 13 y^3 + 15 y^2, (y - 3/2)^2)` and `yStar = 0`,
all standing assumptions hold (`IsCompact`, `IsConnected`, nonempty interior, `C^1`,
`HasFiniteLocalWeakParetoFronts` with two disjoint fronts `[0, 5/4)` and `[3/2, 2]`,
`GlobalEfficientInInterior`, `0 ∈ interior Ω`, `IsLocallyEfficient`,
`IsLocallyWeaklyEfficient`), yet for every `μ > 0`, `filledFunc Φ 0 μ` has an interior
Pareto-critical point in `upperBasin Ω Φ 0` (`yBar = 2` for `μ ≤ 1`, `yBar = 3/2` for `1 < μ`). -/
theorem counterexample_theorem_f2_biobjective :
    let Ω : Set ℝ := Set.Icc (-1 : ℝ) 3
    let Φ : ℝ → Fin 2 → ℝ := fun y j ↦
      if j = 0 then 3 * y ^ 4 - 13 * y ^ 3 + 15 * y ^ 2 else (y - 3 / 2) ^ 2
    IsCompact Ω ∧ IsConnected Ω ∧ (interior Ω).Nonempty ∧
      (∀ j, ContDiff ℝ 1 (fun y ↦ Φ y j)) ∧
      HasFiniteLocalWeakParetoFronts Ω Φ 2 ![Set.Ico (0 : ℝ) (5 / 4), Set.Icc (3 / 2 : ℝ) 2] ∧
      GlobalEfficientInInterior Ω Φ ∧
      (0 : ℝ) ∈ interior Ω ∧ IsLocallyEfficient Ω Φ 0 ∧ IsLocallyWeaklyEfficient Ω Φ 0 ∧
      ∀ μ : ℝ, 0 < μ → ∃ yBar ∈ upperBasin Ω Φ 0,
        IsInteriorCriticalPoint Ω (filledFunc Φ 0 μ) yBar := by
  intro Ω Φ
  have hInt : interior Ω = Set.Ioo (-1 : ℝ) 3 := interior_Icc
  have h0_int : (0 : ℝ) ∈ interior Ω := by rw [hInt]; constructor <;> norm_num
  have hC1 : ∀ j, ContDiff ℝ 1 (fun y ↦ Φ y j) := fun j ↦ by
    fin_cases j
    · simpa [Φ] using contDiff_one_biobj_zero
    · simpa [Φ] using (contDiff_id.sub contDiff_const).pow 2
  have h0_eff : IsEfficient Ω Φ 0 := by
    refine isEfficient_iff_eq_of_le.mpr ⟨by simp [Ω], fun y _ hle ↦ ?_⟩
    have hy0 := hle 0; simp only [Φ, Fin.isValue, ↓reduceIte] at hy0
    have hpoly : 3 * y ^ 4 - 13 * y ^ 3 + 15 * y ^ 2 =
        y ^ 2 * (3 * (y - 13 / 6) ^ 2 + 11 / 12) := by ring
    have hy_zero : y = 0 := by nlinarith [sq_nonneg y, sq_nonneg (y - 13 / 6)]
    subst hy_zero; rfl
  have h0_weak : IsLocallyWeaklyEfficient Ω Φ 0 :=
    h0_eff.isLocallyEfficient.isLocallyWeaklyEfficient
  let P : Fin 2 → Set ℝ := ![Set.Ico (0 : ℝ) (5 / 4), Set.Icc (3 / 2 : ℝ) 2]
  have hFront : HasFiniteLocalWeakParetoFronts Ω Φ 2 P := by
    rw [hasFiniteLocalWeakParetoFronts_iff]
    refine ⟨fun k ↦ ?_, fun a b hab ↦ ?_, ?_⟩
    · fin_cases k <;> intro y hy <;> dsimp [P, Ω] at hy ⊢ <;>
        simp only [Set.mem_Ico, Set.mem_Icc] at hy ⊢ <;> constructor <;> linarith
    · fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · dsimp [Function.onFun, P]
        exact Set.disjoint_left.mpr fun y h1 h2 ↦ by linarith [h1.2, h2.1]
      · dsimp [Function.onFun, P]
        exact Set.disjoint_left.mpr fun y h1 h2 ↦ by linarith [h1.1, h2.2]
      · exact absurd rfl hab
    · ext y; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Fin.exists_fin_two, P,
        Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Ico, Set.mem_Icc]
      constructor
      · intro hloc
        obtain ⟨hyΩ, r, hr, hball⟩ := isLocallyWeaklyEfficient_iff_exists_ball_pos.mp hloc
        rw [Set.mem_Icc] at hyΩ; by_contra hnot; push Not at hnot
        have hnot1 : y < 0 ∨ 5 / 4 ≤ y := by
          by_contra h; push Not at h; exact absurd h.2 (not_lt.mpr (hnot.1 h.1))
        have hnot2 : y < 3 / 2 ∨ 2 < y := by
          by_contra h; push Not at h; exact absurd h.2 (not_le.mpr (hnot.2 h.1))
        rcases hnot1 with hlt0 | hge54
        · let z : ℝ := y + min (r / 2) (-y / 2)
          have hδ : 0 < min (r / 2) (-y / 2) := lt_min (half_pos hr) (by linarith)
          have hz_Ω : z ∈ Ω := ⟨by linarith [hyΩ.1], by linarith [min_le_right (r / 2) (-y / 2)]⟩
          have hz_ball : z ∈ Metric.ball y r := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by dsimp [z]; linarith)]
            linarith [min_le_left (r / 2) (-y / 2)]
          obtain ⟨j, hj⟩ := (isWeaklyEfficient_iff_exists_le.mp hball).2 z ⟨hz_Ω, hz_ball⟩
          have hz_le0 : z ≤ 0 := by dsimp [z]; linarith [min_le_right (r / 2) (-y / 2)]
          have hyz : y < z := by dsimp [z]; linarith
          fin_cases j <;> dsimp [Φ] at hj
          · linarith [strictAntiOn_biobj_zero_Iic hlt0.le hz_le0 hyz]
          · nlinarith
        · rcases hnot2 with hlt32 | hgt2
          · let z : ℝ := y + min (r / 2) ((3 / 2 - y) / 2)
            have hδ : 0 < min (r / 2) ((3 / 2 - y) / 2) := lt_min (half_pos hr) (by linarith)
            have hz_Ω : z ∈ Ω :=
              ⟨by linarith [hyΩ.1], by linarith [min_le_right (r / 2) ((3 / 2 - y) / 2)]⟩
            have hz_ball : z ∈ Metric.ball y r := by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by dsimp [z]; linarith)]
              linarith [min_le_left (r / 2) ((3 / 2 - y) / 2)]
            obtain ⟨j, hj⟩ := (isWeaklyEfficient_iff_exists_le.mp hball).2 z ⟨hz_Ω, hz_ball⟩
            have hyz : y < z := by dsimp [z]; linarith
            have hz_lt32 : z < 3 / 2 := by
              dsimp [z]; linarith [min_le_right (r / 2) ((3 / 2 - y) / 2)]
            fin_cases j <;> dsimp [Φ] at hj
            · linarith [strictAntiOn_biobj_zero_Icc2 ⟨hge54, by linarith⟩
                ⟨by linarith, by linarith⟩ hyz]
            · nlinarith
          · let z : ℝ := y - min (r / 2) ((y - 2) / 2)
            have hδ : 0 < min (r / 2) ((y - 2) / 2) := lt_min (half_pos hr) (by linarith)
            have hz_Ω : z ∈ Ω :=
              ⟨by linarith [hyΩ.1, min_le_right (r / 2) ((y - 2) / 2)], by linarith [hyΩ.2]⟩
            have hz_ball : z ∈ Metric.ball y r := by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by dsimp [z]; linarith)]
              linarith [min_le_left (r / 2) ((y - 2) / 2)]
            obtain ⟨j, hj⟩ := (isWeaklyEfficient_iff_exists_le.mp hball).2 z ⟨hz_Ω, hz_ball⟩
            have hzy : z < y := by dsimp [z]; linarith
            have hz_gt2 : 2 < z := by dsimp [z]; linarith [min_le_right (r / 2) ((y - 2) / 2)]
            fin_cases j <;> dsimp [Φ] at hj
            · linarith [strictMonoOn_biobj_zero_Ici hz_gt2.le (by linarith : 2 ≤ y) hzy]
            · nlinarith
      · rintro (⟨hy0, hy54⟩ | ⟨hy32, hy2⟩)
        · rcases eq_or_lt_of_le hy0 with rfl | hy0'
          · exact h0_weak
          · refine locWeak_of_ball ⟨by linarith, by linarith⟩ (min y (5 / 4 - y))
              (lt_min hy0' (by linarith)) fun z ⟨_, hzB⟩ ↦ ?_
            rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hzB
            by_cases hzy : z < y
            · exact ⟨1, by dsimp [Φ]; nlinarith [hzB.1, min_le_right y (5 / 4 - y)]⟩
            · exact ⟨0, strictMonoOn_biobj_zero_Icc1.monotoneOn ⟨hy0, hy54.le⟩
                ⟨by linarith [hzB.2, min_le_left y (5 / 4 - y)],
                  by linarith [hzB.1, min_le_right y (5 / 4 - y)]⟩ (not_lt.mp hzy)⟩
        · rcases eq_or_lt_of_le hy32 with rfl | hy32'
          · exact IsWeaklyEfficient.isLocallyWeaklyEfficient (isWeaklyEfficient_iff_exists_le.mpr
              ⟨⟨by norm_num, by norm_num⟩,
                fun z _ ↦ ⟨1, by dsimp [Φ]; norm_num; exact sq_nonneg _⟩⟩)
          · rcases eq_or_lt_of_le hy2 with rfl | hy2'
            · refine locWeak_of_ball ⟨by norm_num, by norm_num⟩ (3 / 4) (by norm_num)
                fun z ⟨_, hzB⟩ ↦ ⟨0, ?_⟩
              rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hzB; dsimp [Φ]
              by_cases hz2 : z ≤ 2
              · exact strictAntiOn_biobj_zero_Icc2.antitoneOn ⟨by linarith [hzB.2], hz2⟩
                  ⟨by norm_num, by norm_num⟩ hz2
              · exact strictMonoOn_biobj_zero_Ici.monotoneOn (by norm_num)
                  (not_le.mp hz2).le (not_le.mp hz2).le
            · refine locWeak_of_ball ⟨by linarith, by linarith⟩ (min (y - 3 / 2) (2 - y))
                (lt_min (by linarith) (by linarith)) fun z ⟨_, hzB⟩ ↦ ?_
              rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hzB
              by_cases hzy : z < y
              · exact ⟨0, (strictAntiOn_biobj_zero_Icc2
                  ⟨by linarith [hzB.2, min_le_left (y - 3 / 2) (2 - y)], by linarith⟩
                  ⟨by linarith, hy2⟩ hzy).le⟩
              · exact ⟨1, by dsimp [Φ]; nlinarith [not_lt.mp hzy]⟩
  have hGlob : GlobalEfficientInInterior Ω Φ := by
    rw [globalEfficientInInterior_iff]; intro y hy
    have hset : y ∈ ⋃ k, P k := (hasFiniteLocalWeakParetoFronts_iff.mp hFront).2.2 ▸
      (mem_paretoSet_iff.mp hy).isWeaklyEfficient.isLocallyWeaklyEfficient
    have hmem : y ∈ Set.Ico (0 : ℝ) (5 / 4) ∪ Set.Icc (3 / 2 : ℝ) 2 := by
      simpa [P, Set.mem_iUnion, Fin.exists_fin_two] using hset
    rw [hInt]; rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  refine ⟨isCompact_Icc, isConnected_Icc (by norm_num), ⟨0, h0_int⟩, hC1, hFront, hGlob,
    h0_int, h0_eff.isLocallyEfficient, h0_weak, fun μ hμ ↦ ?_⟩
  by_cases hμ_le : μ ≤ 1
  · refine ⟨2, mem_upperBasin_iff.mpr ⟨by rw [hInt]; constructor <;> norm_num, by norm_num,
      ⟨0, by simp [Φ]; norm_num⟩⟩, ?_⟩
    rw [isInteriorCriticalPoint_iff_exists_nonneg_ne_zero]
    have hg0 : gradient (fun z ↦ filledFunc Φ 0 μ z 0) 2 = -4 := by
      rw [gradient_filledFunc_of_gt ((hC1 0).differentiable one_ne_zero 2) (by simp [Φ]; norm_num)]
      have hd0 : gradient (fun z ↦ Φ z 0) 2 = 0 := by
        dsimp [Φ]; rw [gradient_eq_deriv']
        have h := (hasDerivAt_biobj_zero 2).deriv; norm_num at h; exact h
      rw [hd0]; simp [Φ]; norm_num
    have hg1 : gradient (fun z ↦ filledFunc Φ 0 μ z 1) 2 = -4 + 4 / μ := by
      rw [gradient_filledFunc_of_lt ((hC1 1).differentiable one_ne_zero 2) (by simp [Φ]; norm_num)]
      have hd1 : gradient (fun z ↦ Φ z 1) 2 = 1 := by
        simpa [Φ] using (grad_sq_sub_at (3 / 2) 2).trans (by norm_num)
      rw [hd1]; simp only [Φ, Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_zero, smul_eq_mul]; ring
    have h4μ : 0 ≤ -4 + 4 / μ := by
      have : (4 : ℝ) ≤ 4 / μ := (le_div_iff₀ hμ).mpr (by linarith); linarith
    refine ⟨by rw [hInt]; constructor <;> norm_num, ![-4 + 4 / μ, 4],
      mem_nonnegOrthant_iff.mpr fun k ↦ by fin_cases k <;> simp [h4μ],
      fun h0 ↦ by have := congrFun h0 1; norm_num at this,
      by simp [Fin.sum_univ_two, hg0, hg1]; ring⟩
  · push Not at hμ_le
    refine ⟨3 / 2, mem_upperBasin_iff.mpr ⟨by rw [hInt]; constructor <;> norm_num, by norm_num,
      ⟨0, by simp [Φ]; norm_num⟩⟩, ?_⟩
    rw [isInteriorCriticalPoint_iff_exists_nonneg_ne_zero]
    have hg0 : gradient (fun z ↦ filledFunc Φ 0 μ z 0) (3 / 2) = -3 + (177147 / 1024) * μ := by
      rw [gradient_filledFunc_of_gt ((hC1 0).differentiable one_ne_zero (3 / 2))
        (by simp [Φ]; norm_num)]
      have hd0 : gradient (fun z ↦ Φ z 0) (3 / 2) = -9 / 4 := by
        simpa [Φ] using grad_biobj_zero_at_three_halves
      rw [hd0]; simp only [Φ, Fin.isValue, ↓reduceIte, sub_zero, smul_eq_mul]; ring
    have hg1 : gradient (fun z ↦ filledFunc Φ 0 μ z 1) (3 / 2) = -3 := by
      rw [gradient_filledFunc_of_lt ((hC1 1).differentiable one_ne_zero (3 / 2)) (by simp [Φ])]
      have hd1 : gradient (fun z ↦ Φ z 1) (3 / 2) = 0 := by
        simpa [Φ] using (grad_sq_sub_at (3 / 2) (3 / 2)).trans (by norm_num)
      rw [hd1]; simp [Φ]; norm_num
    have hg0_nn : 0 ≤ -3 + (177147 / 1024 : ℝ) * μ := by linarith
    refine ⟨by rw [hInt]; constructor <;> norm_num, ![3, -3 + (177147 / 1024) * μ],
      mem_nonnegOrthant_iff.mpr fun k ↦ by fin_cases k <;> simp [hg0_nn],
      fun h0 ↦ by have := congrFun h0 0; norm_num at this,
      by simp [Fin.sum_univ_two, hg0, hg1]; ring⟩

/-- **Tri-objective single-point obstruction (`m = 3`) to non-criticality on `upperBasin`**: on
`Ω = Set.Icc (-1) 3` in `ℝ` with `Φ y = (y^2 (y - 3/2)^2, 3 y^4 - 13 y^3 + 15 y^2, (y - 1)^2)` and
`yStar = 0`, all standing assumptions hold (`IsCompact`, `IsConnected`, nonempty interior, `C^1`,
`HasFiniteLocalWeakParetoFronts` with single front `[0, 2]`, `GlobalEfficientInInterior`,
`0 ∈ interior Ω`, `IsLocallyEfficient`, `IsLocallyWeaklyEfficient`), `3 / 2 ∈ upperBasin Ω Φ 0`,
`3 / 2` is an interior Pareto-critical point of `filledFunc Φ 0 μ` for every `μ > 0`, and at
`yBar = 3 / 2, s = 3 / 2` the admissible interval `(muLower, muUpper)` is literally empty
(`muUpper < muLower`). -/
theorem counterexample_theorem_f2_single_point_triobjective :
    let Ω : Set ℝ := Set.Icc (-1 : ℝ) 3
    let Φ : ℝ → Fin 3 → ℝ := fun y j ↦
      if j = 0 then y ^ 2 * (y - 3 / 2) ^ 2
      else if j = 1 then 3 * y ^ 4 - 13 * y ^ 3 + 15 * y ^ 2
      else (y - 1) ^ 2
    IsCompact Ω ∧ IsConnected Ω ∧ (interior Ω).Nonempty ∧
      (∀ j, ContDiff ℝ 1 (fun y ↦ Φ y j)) ∧
      HasFiniteLocalWeakParetoFronts Ω Φ 1 ![Set.Icc (0 : ℝ) 2] ∧
      GlobalEfficientInInterior Ω Φ ∧
      (0 : ℝ) ∈ interior Ω ∧ IsLocallyEfficient Ω Φ 0 ∧ IsLocallyWeaklyEfficient Ω Φ 0 ∧
      (3 / 2 : ℝ) ∈ upperBasin Ω Φ 0 ∧
      (∀ μ : ℝ, 0 < μ → IsInteriorCriticalPoint Ω (filledFunc Φ 0 μ) (3 / 2)) ∧
      muUpper Φ 0 (3 / 2) (3 / 2) < muLower Φ 0 (3 / 2) (3 / 2) := by
  intro Ω Φ
  have hInt : interior Ω = Set.Ioo (-1 : ℝ) 3 := interior_Icc
  have h0_int : (0 : ℝ) ∈ interior Ω := by rw [hInt]; constructor <;> norm_num
  have hC1 : ∀ j, ContDiff ℝ 1 (fun y ↦ Φ y j) := fun j ↦ by
    fin_cases j
    · simpa [Φ] using (contDiff_id.pow 2).mul ((contDiff_id.sub contDiff_const).pow 2)
    · simpa [Φ] using contDiff_one_biobj_zero
    · simpa [Φ] using (contDiff_id.sub contDiff_const).pow 2
  have hGlob : GlobalEfficientInInterior Ω Φ := by
    rw [globalEfficientInInterior_iff]; intro y hy
    obtain ⟨hyΩ, hnotlt⟩ := isEfficient_iff_eq_of_le.mp (mem_paretoSet_iff.mp hy)
    rw [Set.mem_Icc] at hyΩ
    have hne_neg1 : y ≠ -1 := by
      intro heq; subst heq
      have h0eq := congrFun (hnotlt 0 (by simp [Ω])
        (fun j ↦ by fin_cases j <;> simp [Φ] <;> norm_num)) 0
      simp [Φ] at h0eq; norm_num at h0eq
    have hne_3 : y ≠ 3 := by
      intro heq; subst heq
      have h32eq := congrFun (hnotlt (3 / 2) (by simp [Ω]; norm_num)
        (fun j ↦ by fin_cases j <;> simp [Φ] <;> norm_num)) 0
      simp [Φ] at h32eq; norm_num at h32eq
    rw [hInt]; exact ⟨lt_of_le_of_ne hyΩ.1 hne_neg1.symm, lt_of_le_of_ne hyΩ.2 hne_3⟩
  have h0_eff : IsEfficient Ω Φ 0 := by
    refine isEfficient_iff_eq_of_le.mpr ⟨by simp [Ω], fun y _ hle ↦ ?_⟩
    have hy1 := hle 1; simp only [Φ, Fin.isValue, Fin.reduceEq, ↓reduceIte] at hy1
    have hpoly : 3 * y ^ 4 - 13 * y ^ 3 + 15 * y ^ 2 =
        y ^ 2 * (3 * (y - 13 / 6) ^ 2 + 11 / 12) := by ring
    have hy_zero : y = 0 := by nlinarith [sq_nonneg y, sq_nonneg (y - 13 / 6)]
    subst hy_zero; rfl
  have h0_weak : IsLocallyWeaklyEfficient Ω Φ 0 :=
    h0_eff.isLocallyEfficient.isLocallyWeaklyEfficient
  have hFront : HasFiniteLocalWeakParetoFronts Ω Φ 1 ![Set.Icc (0 : ℝ) 2] := by
    rw [hasFiniteLocalWeakParetoFronts_iff]
    refine ⟨fun k ↦ ?_, fun a b hab ↦ ?_, ?_⟩
    · fin_cases k; intro y hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · fin_cases a; fin_cases b; exact (hab rfl).elim
    · ext y
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Fin.exists_fin_one, Matrix.cons_val_zero,
        Set.mem_Icc]
      constructor
      · intro hloc
        obtain ⟨hyΩ, r, hr, hball⟩ := isLocallyWeaklyEfficient_iff_exists_ball_pos.mp hloc
        rw [Set.mem_Icc] at hyΩ
        constructor
        · by_contra hlt0; push Not at hlt0
          let z : ℝ := y + min (r / 2) (-y / 2)
          have hδ : 0 < min (r / 2) (-y / 2) := lt_min (half_pos hr) (by linarith)
          have hz_Ω : z ∈ Ω := ⟨by linarith [hyΩ.1], by linarith [min_le_right (r / 2) (-y / 2)]⟩
          have hz_ball : z ∈ Metric.ball y r := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by dsimp [z]; linarith)]
            linarith [min_le_left (r / 2) (-y / 2)]
          obtain ⟨j, hj⟩ := (isWeaklyEfficient_iff_exists_le.mp hball).2 z ⟨hz_Ω, hz_ball⟩
          have hz_le0 : z ≤ 0 := by dsimp [z]; linarith [min_le_right (r / 2) (-y / 2)]
          have hyz : y < z := by dsimp [z]; linarith
          fin_cases j <;> dsimp [Φ] at hj
          · have hdiff : z ^ 2 * (z - 3 / 2) ^ 2 - y ^ 2 * (y - 3 / 2) ^ 2 =
                (z * (z - 3 / 2) - y * (y - 3 / 2)) *
                  (z * (z - 3 / 2) + y * (y - 3 / 2)) := by ring
            have h1 : z * (z - 3 / 2) - y * (y - 3 / 2) < 0 := by
              have : z * (z - 3 / 2) - y * (y - 3 / 2) = (z - y) * (z + y - 3 / 2) := by ring
              nlinarith
            have h2 : 0 < z * (z - 3 / 2) + y * (y - 3 / 2) := by
              have : 0 ≤ z * (z - 3 / 2) := mul_nonneg_of_nonpos_of_nonpos hz_le0 (by linarith)
              have : 0 < y * (y - 3 / 2) := mul_pos_of_neg_of_neg hlt0 (by linarith)
              linarith
            nlinarith [mul_neg_of_neg_of_pos h1 h2]
          · linarith [strictAntiOn_biobj_zero_Iic hlt0.le hz_le0 hyz]
          · nlinarith
        · by_contra hgt2; push Not at hgt2
          let z : ℝ := y - min (r / 2) ((y - 2) / 2)
          have hδ : 0 < min (r / 2) ((y - 2) / 2) := lt_min (half_pos hr) (by linarith)
          have hz_Ω : z ∈ Ω :=
            ⟨by linarith [hyΩ.1, min_le_right (r / 2) ((y - 2) / 2)], by linarith [hyΩ.2]⟩
          have hz_ball : z ∈ Metric.ball y r := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by dsimp [z]; linarith)]
            linarith [min_le_left (r / 2) ((y - 2) / 2)]
          obtain ⟨j, hj⟩ := (isWeaklyEfficient_iff_exists_le.mp hball).2 z ⟨hz_Ω, hz_ball⟩
          have hzy : z < y := by dsimp [z]; linarith
          have hz_gt2 : 2 < z := by dsimp [z]; linarith [min_le_right (r / 2) ((y - 2) / 2)]
          fin_cases j <;> dsimp [Φ] at hj
          · have hdiff : z ^ 2 * (z - 3 / 2) ^ 2 - y ^ 2 * (y - 3 / 2) ^ 2 =
                (z * (z - 3 / 2) - y * (y - 3 / 2)) *
                  (z * (z - 3 / 2) + y * (y - 3 / 2)) := by ring
            have h1 : z * (z - 3 / 2) - y * (y - 3 / 2) < 0 := by
              have : z * (z - 3 / 2) - y * (y - 3 / 2) = (z - y) * (z + y - 3 / 2) := by ring
              nlinarith
            have h2 : 0 < z * (z - 3 / 2) + y * (y - 3 / 2) := by
              have : 0 < z * (z - 3 / 2) := mul_pos (by linarith) (by linarith)
              have : 0 < y * (y - 3 / 2) := mul_pos (by linarith) (by linarith)
              linarith
            nlinarith [mul_neg_of_neg_of_pos h1 h2]
          · linarith [strictMonoOn_biobj_zero_Ici hz_gt2.le hgt2.le hzy]
          · nlinarith
      · rintro ⟨hy0, hy2⟩
        rcases eq_or_lt_of_le hy0 with rfl | hy0'
        · exact h0_weak
        · by_cases hy1 : y ≤ 1
          · rcases eq_or_lt_of_le hy1 with rfl | hy1'
            · exact IsWeaklyEfficient.isLocallyWeaklyEfficient (isWeaklyEfficient_iff_exists_le.mpr
                ⟨⟨by norm_num, by norm_num⟩,
                  fun z _ ↦ ⟨2, by dsimp [Φ]; norm_num; exact sq_nonneg _⟩⟩)
            · refine isLocallyWeaklyEfficient_iff_exists_ball_pos.mpr
                ⟨⟨by linarith, by linarith⟩, min y (1 - y), lt_min hy0' (by linarith),
                  isWeaklyEfficient_iff_exists_le.mpr
                    ⟨⟨⟨by linarith, by linarith⟩, Metric.mem_ball_self (lt_min hy0' (by linarith))⟩,
                      fun z ⟨_, hzB⟩ ↦ ?_⟩⟩
              rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hzB
              by_cases hzy : z < y
              · exact ⟨2, by dsimp [Φ]; nlinarith [hzB.1, min_le_right y (1 - y)]⟩
              · exact ⟨1, by
                  dsimp [Φ]
                  exact strictMonoOn_biobj_zero_Icc1.monotoneOn ⟨hy0, by linarith⟩
                    ⟨by linarith [hzB.2, min_le_left y (1 - y)],
                      by linarith [hzB.1, min_le_right y (1 - y)]⟩ (not_lt.mp hzy)⟩
          · push Not at hy1
            by_cases hy32 : y < 3 / 2
            · refine isLocallyWeaklyEfficient_iff_exists_ball_pos.mpr
                ⟨⟨by linarith, by linarith⟩, min (y - 1) (3 / 2 - y),
                  lt_min (by linarith) (by linarith), isWeaklyEfficient_iff_exists_le.mpr
                    ⟨⟨⟨by linarith, by linarith⟩,
                        Metric.mem_ball_self (lt_min (by linarith) (by linarith))⟩,
                      fun z ⟨_, hzB⟩ ↦ ?_⟩⟩
              rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hzB
              by_cases hzy : y ≤ z
              · exact ⟨2, by dsimp [Φ]; nlinarith [hzB.2, min_le_left (y - 1) (3 / 2 - y)]⟩
              · push Not at hzy
                refine ⟨0, ?_⟩
                dsimp [Φ]
                have hz_gt1 : 1 < z := by linarith [hzB.2, min_le_left (y - 1) (3 / 2 - y)]
                have hdiff : z ^ 2 * (z - 3 / 2) ^ 2 - y ^ 2 * (y - 3 / 2) ^ 2 =
                    (y - z) * (z + y - 3 / 2) * (z * (3 / 2 - z) + y * (3 / 2 - y)) := by ring
                have h1 : 0 < (y - z) * (z + y - 3 / 2) :=
                  mul_pos (by linarith) (by linarith)
                have h2 : 0 < z * (3 / 2 - z) + y * (3 / 2 - y) := by
                  have : 0 < z * (3 / 2 - z) := mul_pos (by linarith) (by linarith)
                  have : 0 < y * (3 / 2 - y) := mul_pos (by linarith) (by linarith)
                  linarith
                nlinarith [mul_pos h1 h2]
            · push Not at hy32
              rcases eq_or_lt_of_le hy32 with rfl | hy32'
              · exact IsWeaklyEfficient.isLocallyWeaklyEfficient
                  (isWeaklyEfficient_iff_exists_le.mpr ⟨⟨by norm_num, by norm_num⟩,
                    fun z _ ↦ ⟨0, by dsimp [Φ]; norm_num; positivity⟩⟩)
              · rcases eq_or_lt_of_le hy2 with rfl | hy2'
                · refine isLocallyWeaklyEfficient_iff_exists_ball_pos.mpr
                    ⟨⟨by norm_num, by norm_num⟩, 3 / 4, by norm_num,
                      isWeaklyEfficient_iff_exists_le.mpr
                        ⟨⟨⟨by norm_num, by norm_num⟩, Metric.mem_ball_self (by norm_num)⟩,
                          fun z ⟨_, hzB⟩ ↦ ⟨1, ?_⟩⟩⟩
                  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hzB; dsimp [Φ]
                  by_cases hz2 : z ≤ 2
                  · exact strictAntiOn_biobj_zero_Icc2.antitoneOn ⟨by linarith [hzB.2], hz2⟩
                      ⟨by norm_num, by norm_num⟩ hz2
                  · exact strictMonoOn_biobj_zero_Ici.monotoneOn (by norm_num)
                      (not_le.mp hz2).le (not_le.mp hz2).le
                · refine isLocallyWeaklyEfficient_iff_exists_ball_pos.mpr
                    ⟨⟨by linarith, by linarith⟩, min (y - 3 / 2) (2 - y),
                      lt_min (by linarith) (by linarith), isWeaklyEfficient_iff_exists_le.mpr
                        ⟨⟨⟨by linarith, by linarith⟩,
                            Metric.mem_ball_self (lt_min (by linarith) (by linarith))⟩,
                          fun z ⟨_, hzB⟩ ↦ ?_⟩⟩
                  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hzB
                  by_cases hzy : z < y
                  · exact ⟨1, by
                      dsimp [Φ]
                      exact (strictAntiOn_biobj_zero_Icc2
                        ⟨by linarith [hzB.2, min_le_left (y - 3 / 2) (2 - y)], by linarith⟩
                        ⟨by linarith, hy2⟩ hzy).le⟩
                  · exact ⟨2, by dsimp [Φ]; nlinarith [not_lt.mp hzy]⟩
  have h32_basin : (3 / 2 : ℝ) ∈ upperBasin Ω Φ 0 :=
    mem_upperBasin_iff.mpr ⟨by rw [hInt]; constructor <;> norm_num, by norm_num, ⟨0, by simp [Φ]⟩⟩
  have hd1 : gradient (fun z : ℝ ↦ 3 * z ^ 4 - 13 * z ^ 3 + 15 * z ^ 2) (3 / 2) = -9 / 4 :=
    grad_biobj_zero_at_three_halves
  have hd2 : gradient (fun z : ℝ ↦ (z - 1) ^ 2) (3 / 2) = 1 :=
    (grad_sq_sub_at 1 (3 / 2)).trans (by norm_num)
  refine ⟨isCompact_Icc, isConnected_Icc (by norm_num), ⟨0, h0_int⟩, hC1, hFront, hGlob, h0_int,
    h0_eff.isLocallyEfficient, h0_weak, h32_basin, fun μ hμ ↦ ?_, ?_⟩
  · rw [isInteriorCriticalPoint_iff_exists_nonneg_ne_zero]
    have hg0 : gradient (fun z ↦ filledFunc Φ 0 μ z 0) (3 / 2) = -3 := by
      rw [gradient_filledFunc_of_eq ((hC1 0).differentiable one_ne_zero (3 / 2)) (by simp [Φ])]
      norm_num
    have hg1 : gradient (fun z ↦ filledFunc Φ 0 μ z 1) (3 / 2) = -3 + (177147 / 1024) * μ := by
      rw [gradient_filledFunc_of_gt ((hC1 1).differentiable one_ne_zero (3 / 2))
        (by simp [Φ]; norm_num)]
      have hd1' : gradient (fun z ↦ Φ z 1) (3 / 2) = -9 / 4 := by simpa [Φ] using hd1
      rw [hd1']; simp only [Φ, Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_zero, smul_eq_mul]; ring
    have hg2 : gradient (fun z ↦ filledFunc Φ 0 μ z 2) (3 / 2) = -3 + 3 / (2 * μ) := by
      rw [gradient_filledFunc_of_lt ((hC1 2).differentiable one_ne_zero (3 / 2))
        (by simp [Φ]; norm_num)]
      have hd2' : gradient (fun z ↦ Φ z 2) (3 / 2) = 1 := by simpa [Φ] using hd2
      rw [hd2']; simp only [Φ, Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_zero, smul_eq_mul]; ring
    by_cases hμ_le : μ ≤ 1 / 2
    · have hnn : 0 ≤ -3 + 3 / (2 * μ) := by
        have : (3 : ℝ) ≤ 3 / (2 * μ) := (le_div_iff₀ (by linarith)).mpr (by linarith); linarith
      refine ⟨by rw [hInt]; constructor <;> norm_num, ![-3 + 3 / (2 * μ), 0, 3],
        mem_nonnegOrthant_iff.mpr fun k ↦ by fin_cases k <;> simp [hnn],
        fun h0 ↦ by have := congrFun h0 2; norm_num at this,
        by simp [Fin.sum_univ_three, hg0, hg1, hg2]; ring⟩
    · push Not at hμ_le
      have hnn : 0 ≤ -3 + (177147 / 1024 : ℝ) * μ := by linarith
      refine ⟨by rw [hInt]; constructor <;> norm_num, ![-3 + (177147 / 1024) * μ, 3, 0],
        mem_nonnegOrthant_iff.mpr fun k ↦ by fin_cases k <;> simp [hnn],
        fun h0 ↦ by have := congrFun h0 1; norm_num at this,
        by simp [Fin.sum_univ_three, hg0, hg1, hg2]; ring⟩
  · have hd0 : gradient (fun z : ℝ ↦ z ^ 2 * (z - 3 / 2) ^ 2) (3 / 2) = 0 := by
      rw [gradient_eq_deriv']
      simpa using (((hasDerivAt_id (3 / 2 : ℝ)).fun_pow 2).fun_mul
        (((hasDerivAt_id (3 / 2 : ℝ)).sub_const (3 / 2 : ℝ)).fun_pow 2)).deriv
    have hQ2_eq : idxLtPos Φ 0 (3 / 2) (3 / 2) = {2} := by
      ext j; fin_cases j <;> simp [mem_idxLtPos_iff, Φ, hd0, hd1, hd2]; norm_num
    have hP3_eq : idxGtNeg Φ 0 (3 / 2) (3 / 2) = {1} := by
      ext j; fin_cases j <;> simp [mem_idxGtNeg_iff, Φ, hd0, hd1, hd2] <;> norm_num
    have hL : muLower Φ 0 (3 / 2) (3 / 2) = 1 / 2 := by
      rw [muLower_eq_of_nonempty (by rw [hQ2_eq]; exact ⟨2, by simp⟩)]
      have hsup : (idxLtPos Φ 0 (3 / 2) (3 / 2)).sup' (by rw [hQ2_eq]; exact ⟨2, by simp⟩)
          (fun i ↦ -(Φ (3 / 2) i - Φ 0 i) *
            ⟪(3 / 2 : ℝ), gradient (fun z ↦ Φ z i) (3 / 2)⟫) = 9 / 8 := by
        simp [hQ2_eq, Φ, hd2]; norm_num
      rw [hsup, show ⟪(3 / 2 : ℝ), (3 / 2 : ℝ) - 0⟫ = 9 / 4 by simp; norm_num]; norm_num
    have hU : muUpper Φ 0 (3 / 2) (3 / 2) = 1024 / 59049 := by
      rw [muUpper_eq_of_nonempty (by rw [hP3_eq]; exact ⟨1, by simp⟩)]
      have hsup : (idxGtNeg Φ 0 (3 / 2) (3 / 2)).sup' (by rw [hP3_eq]; exact ⟨1, by simp⟩)
          (fun i ↦ -3 * (Φ (3 / 2) i - Φ 0 i) ^ 2 *
            ⟪(3 / 2 : ℝ), gradient (fun z ↦ Φ z i) (3 / 2)⟫) = 531441 / 2048 := by
        simp [hP3_eq, Φ, hd1]; norm_num
      rw [hsup, show ⟪(3 / 2 : ℝ), (3 / 2 : ℝ) - 0⟫ = 9 / 4 by simp; norm_num]; norm_num
    rw [hL, hU]; norm_num

end Counterexamples

end Papers.arxiv_2603_29338

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Townsend, Christopher Wang, "Oblivious
   Subspace Injection Is Not Enough for Relative Error", arXiv:2604.10215 (v2),
   https://arxiv.org/abs/2604.10215. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.Defs
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Definitions for Oblivious Subspace Embeddings and Oblivious Subspace Injections

This module defines the Euclidean and $\ell_p$ oblivious sketching properties studied in
Townsend and Wang (`arXiv:2604.10215v2`), together with measurability lemmas for subspace
distortion events and a bridge to `Matrix.IsObliviousSubspaceEmbedding`:

1. **Euclidean Oblivious Subspace Embedding (`IsOSE`)**: an $(s, \alpha, \beta, \rho)$-OSE
   random matrix $\Omega \in \mathbb{R}^{n \times k}$ preserving squared Euclidean norms on every
   $s$-dimensional subspace $V \subseteq \mathbb{R}^n$ within $[\alpha, \beta]$ with probability at
   least $1 - \rho$, plus its bridge `IsOSE.to_isObliviousSubspaceEmbedding` when
   $(\alpha, \beta) = (1 - \varepsilon, 1 + \varepsilon)$.
2. **Euclidean Oblivious Subspace Injection (`IsOSI`)**: Definition 1.1, requiring isotropy
   $\mathbb{E}[\Omega \Omega^\top] = I_n$ and one-sided lower distortion
   $\|\Omega^\top x\|_2^2 \ge \alpha \|x\|_2^2$ on every fixed $s$-dimensional subspace with
   probability at least $1 - \rho$.
3. **$\ell_p$ Norms and $\ell_p$ Oblivious Subspace Injection (`lpNormPow`, `lpNorm`, `IsOSIp`)**:
   Definition 5.1, requiring $p$-isotropy $\mathbb{E}[\|\Omega^\top z\|_p^p] = \|z\|_p^p$ and
   one-sided $\ell_p$ injectivity on every fixed $s$-dimensional subspace with probability at least
   $1 - \rho$, together with equivalence between `lpNorm p z` and the `PiLp` norm for $1 \le p$.

## Main declarations

- `IsOSE`, `isOSE_def`, `isOSE_iff`, `IsOSE.to_isObliviousSubspaceEmbedding`.
- `IsOSI`, `isOSI_def`, `isOSI_iff`, `IsOSI.prob_subspace_ge_of_finrank_le`,
  `measurableSet_subspaceLowerBound`, `measurableSet_subspaceTwoSidedBound`.
- `lpNormPow`, `lpNormPow_def`, `lpNormPow_nonneg`, `lpNorm`, `lpNorm_def`, `lpNorm_nonneg`,
  `lpNorm_eq_piLp_norm`, `lpNorm_add_le`, `lpNorm_rpow_p`, `lpNormPow_rpow_inv`,
  `IsOSIp`, `isOSIp_def`, `isOSIp_iff`, `IsOSIp.prob_subspace_ge_of_finrank_le`,
  `measurableSet_subspaceLowerBoundLp`.

## Source correspondence

- `OSI.tex` (`arXiv:2604.10215v2`):
  - Section 1 (unnumbered OSE definition): `IsOSE`, `isOSE_def`, `isOSE_iff`,
    `IsOSE.to_isObliviousSubspaceEmbedding`.
  - Section 1, `\label{def:OSI}`: `IsOSI`, `isOSI_def`, `isOSI_iff`.
  - Section 5 (unnumbered $(s, \alpha, \rho)$-OSI$_p$ definition): `lpNormPow`, `lpNorm`,
    `IsOSIp`, `isOSIp_def`, `isOSIp_iff`.
-/

public section

namespace Papers.arxiv_2604_10215

open MeasureTheory
open scoped InnerProductSpace ENNReal

/-! ### 1. Measurability of subspace distortion events -/

section Measurability

variable {X : Type*} [MeasurableSpace X] {n k : ℕ}

private lemma norm_sq_transpose_toEuclideanLin (M : Matrix (Fin n) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖M.transpose.toEuclideanLin x‖ ^ 2 = ∑ j : Fin k, (Matrix.mulVec M.transpose x.ofLp j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  rfl

private lemma measurable_norm_sq_transpose_toEuclideanLin {Ω : X → Matrix (Fin n) (Fin k) ℝ}
    (hΩ : Measurable Ω) (x : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun ω : X ↦ ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2) := by
  simp_rw [norm_sq_transpose_toEuclideanLin]
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  have hentry : Measurable (fun ω : X ↦ Matrix.mulVec (Ω ω).transpose x.ofLp j) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    have hΩij : Measurable (fun ω : X ↦ Ω ω i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hΩ)
    exact hΩij.mul_const (x.ofLp i)
  exact hentry.pow_const 2

private lemma continuous_norm_sq_transpose_toEuclideanLin (M : Matrix (Fin n) (Fin k) ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Continuous (fun y : V ↦ ‖M.transpose.toEuclideanLin (y : EuclideanSpace ℝ (Fin n))‖ ^ 2) := by
  simp_rw [norm_sq_transpose_toEuclideanLin]
  have hentry (j : Fin k) :
      Continuous (fun y : V ↦ Matrix.mulVec M.transpose (y : EuclideanSpace ℝ (Fin n)).ofLp j) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have hterm (i : Fin n) :
        Continuous (fun y : V ↦ M i j * (y : EuclideanSpace ℝ (Fin n)).ofLp i) :=
      continuous_const.mul ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val)
    fun_prop
  fun_prop

private lemma forall_le_of_dense_isClosed {Y : Type*} [TopologicalSpace Y]
    {D : Set Y} (hD : Dense D) {f g : Y → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hsub : ∀ d ∈ D, f d ≤ g d) (y : Y) : f y ≤ g y := by
  have hcl : IsClosed {z : Y | f z ≤ g z} := isClosed_le hf hg
  have hmem : y ∈ closure D := by
    rw [hD.closure_eq]
    exact Set.mem_univ _
  exact hcl.closure_subset_iff.mpr (fun d hd ↦ hsub d hd) hmem

/-- Measurability of the one-sided Euclidean subspace lower-bound event
`{ω | ∀ x ∈ V, α * ‖x‖ ^ 2 ≤ ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2}` for a measurable random
matrix `Ω : X → Matrix (Fin n) (Fin k) ℝ`. -/
theorem measurableSet_subspaceLowerBound {Ω : X → Matrix (Fin n) (Fin k) ℝ}
    (hΩ : Measurable Ω) (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (α : ℝ) :
    MeasurableSet {ω : X | ∀ x ∈ V, α * ‖x‖ ^ 2 ≤ ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2} := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense V
  have heq : {ω : X | ∀ x ∈ V, α * ‖x‖ ^ 2 ≤ ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2} =
      ⋂ d : D, {ω : X | α * ‖(d.1 : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤
        ‖(Ω ω).transpose.toEuclideanLin (d.1 : EuclideanSpace ℝ (Fin n))‖ ^ 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h d ↦ h d.1 d.1.2, fun h x hx ↦ ?_⟩
    have hcont_l : Continuous (fun y : V ↦ α * ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2) :=
      continuous_const.mul ((continuous_norm.comp continuous_subtype_val).pow 2)
    exact forall_le_of_dense_isClosed hD_dense hcont_l
      (continuous_norm_sq_transpose_toEuclideanLin (Ω ω) V)
      (fun d hd ↦ h ⟨d, hd⟩) ⟨x, hx⟩
  rw [heq]
  have : Countable D := hD_count.to_subtype
  refine MeasurableSet.iInter fun d ↦ ?_
  exact measurableSet_le measurable_const
    (measurable_norm_sq_transpose_toEuclideanLin hΩ (d.1 : EuclideanSpace ℝ (Fin n)))

/-- Measurability of the two-sided Euclidean subspace distortion event
`{ω | ∀ x ∈ V, α * ‖x‖ ^ 2 ≤ ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2 ∧`
`‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2 ≤ β * ‖x‖ ^ 2}`. -/
theorem measurableSet_subspaceTwoSidedBound {Ω : X → Matrix (Fin n) (Fin k) ℝ}
    (hΩ : Measurable Ω) (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (α β : ℝ) :
    MeasurableSet {ω : X | ∀ x ∈ V,
      α * ‖x‖ ^ 2 ≤ ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2 ∧
        ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2 ≤ β * ‖x‖ ^ 2} := by
  have heq : {ω : X | ∀ x ∈ V,
      α * ‖x‖ ^ 2 ≤ ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2 ∧
        ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2 ≤ β * ‖x‖ ^ 2} =
      {ω : X | ∀ x ∈ V, α * ‖x‖ ^ 2 ≤ ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2} ∩
        {ω : X | ∀ x ∈ V, ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2 ≤ β * ‖x‖ ^ 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨fun x hx ↦ (h x hx).1, fun x hx ↦ (h x hx).2⟩,
      fun ⟨h1, h2⟩ x hx ↦ ⟨h1 x hx, h2 x hx⟩⟩
  rw [heq]
  refine (measurableSet_subspaceLowerBound hΩ V α).inter ?_
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense V
  have heq2 : {ω : X | ∀ x ∈ V, ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2 ≤ β * ‖x‖ ^ 2} =
      ⋂ d : D, {ω : X | ‖(Ω ω).transpose.toEuclideanLin (d.1 : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤
        β * ‖(d.1 : EuclideanSpace ℝ (Fin n))‖ ^ 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h d ↦ h d.1 d.1.2, fun h x hx ↦ ?_⟩
    have hcont_r : Continuous (fun y : V ↦ β * ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2) :=
      continuous_const.mul ((continuous_norm.comp continuous_subtype_val).pow 2)
    exact forall_le_of_dense_isClosed hD_dense
      (continuous_norm_sq_transpose_toEuclideanLin (Ω ω) V) hcont_r
      (fun d hd ↦ h ⟨d, hd⟩) ⟨x, hx⟩
  rw [heq2]
  have : Countable D := hD_count.to_subtype
  refine MeasurableSet.iInter fun d ↦ ?_
  exact measurableSet_le
    (measurable_norm_sq_transpose_toEuclideanLin hΩ (d.1 : EuclideanSpace ℝ (Fin n)))
    measurable_const

end Measurability

/-! ### 2. Oblivious Subspace Embeddings and Oblivious Subspace Injections -/

section EuclideanOSI

variable {X : Type*} [MeasurableSpace X]

/-- A random matrix `Ω : X → Matrix (Fin n) (Fin k) ℝ` on a probability space `(X, P)` is an
`(s, α, β, ρ)`-*oblivious subspace embedding* (OSE) if `1 ≤ s ≤ n`, `1 ≤ k`, `0 < α ≤ 1 ≤ β`,
`0 ≤ ρ < 1`, `Ω` is measurable, and for every `s`-dimensional subspace
`V : Submodule ℝ (EuclideanSpace ℝ (Fin n))`,
`α * ‖x‖ ^ 2 ≤ ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2 ≤ β * ‖x‖ ^ 2` for all `x ∈ V` holds with
`P`-probability at least `1 - ρ`. -/
def IsOSE {n k : ℕ} (P : Measure X) (Ω : X → Matrix (Fin n) (Fin k) ℝ)
    (s : ℕ) (α β ρ : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ 1 ≤ s ∧ s ≤ n ∧ 1 ≤ k ∧
    0 < α ∧ α ≤ 1 ∧ 1 ≤ β ∧ 0 ≤ ρ ∧ ρ < 1 ∧ Measurable Ω ∧
    ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ V = s →
      1 - ρ ≤ P.real {ω : X | ∀ x ∈ V,
        α * ‖x‖ ^ 2 ≤ ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2 ∧
          ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2 ≤ β * ‖x‖ ^ 2}

/-- Definitional characterization of `IsOSE`. -/
theorem isOSE_def {n k : ℕ} (P : Measure X) (Ω : X → Matrix (Fin n) (Fin k) ℝ)
    (s : ℕ) (α β ρ : ℝ) :
    IsOSE P Ω s α β ρ ↔
      IsProbabilityMeasure P ∧ 1 ≤ s ∧ s ≤ n ∧ 1 ≤ k ∧
        0 < α ∧ α ≤ 1 ∧ 1 ≤ β ∧ 0 ≤ ρ ∧ ρ < 1 ∧ Measurable Ω ∧
        ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ V = s →
          1 - ρ ≤ P.real {ω : X | ∀ x ∈ V,
            α * ‖x‖ ^ 2 ≤ ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2 ∧
              ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2 ≤ β * ‖x‖ ^ 2} :=
  Iff.rfl

/-- Simplification characterization of `IsOSE`. -/
@[simp, grind =]
theorem isOSE_iff {n k : ℕ} {P : Measure X} {Ω : X → Matrix (Fin n) (Fin k) ℝ}
    {s : ℕ} {α β ρ : ℝ} :
    IsOSE P Ω s α β ρ ↔
      IsProbabilityMeasure P ∧ 1 ≤ s ∧ s ≤ n ∧ 1 ≤ k ∧
        0 < α ∧ α ≤ 1 ∧ 1 ≤ β ∧ 0 ≤ ρ ∧ ρ < 1 ∧ Measurable Ω ∧
        ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ V = s →
          1 - ρ ≤ P.real {ω : X | ∀ x ∈ V,
            α * ‖x‖ ^ 2 ≤ ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2 ∧
              ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2 ≤ β * ‖x‖ ^ 2} :=
  Iff.rfl

/-- Bridge from `IsOSE P Ω s (1 - ε) (1 + ε) ρ` (with `0 ≤ ε < 1`) to the canonical
`Matrix.IsObliviousSubspaceEmbedding` on the pushforward law of `(Ω ω).transpose`. -/
theorem IsOSE.to_isObliviousSubspaceEmbedding {n k s : ℕ} {P : Measure X}
    {Ω : X → Matrix (Fin n) (Fin k) ℝ} {ε ρ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hOSE : IsOSE P Ω s (1 - ε) (1 + ε) ρ) :
    Matrix.IsObliviousSubspaceEmbedding (P.map fun ω ↦ (Ω ω).transpose) s ε ρ := by
  obtain ⟨hP, _, _, _, _, _, _, hρ0, hρ1, hΩ, hsub⟩ := hOSE
  have hΩT : Measurable (fun ω ↦ (Ω ω).transpose) := by
    refine measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦ ?_
    exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hΩ)
  have hProbMap : IsProbabilityMeasure (P.map fun ω ↦ (Ω ω).transpose) :=
    (Measure.isProbabilityMeasure_map_iff hΩT.aemeasurable).mpr hP
  refine ⟨hProbMap, hε0, hε1, hρ0, hρ1.le, fun V hV ↦ ?_⟩
  have hmeas_set : MeasurableSet {S : Matrix (Fin k) (Fin n) ℝ | S.IsNormSubspaceEmbedding V ε} :=
    Matrix.measurableSet_setOf_isNormSubspaceEmbedding V ε
  rw [Measure.real, Measure.map_apply hΩT hmeas_set]
  refine (hsub V hV).trans (measureReal_mono fun ω hω ↦ ?_)
  change (Ω ω).transpose.IsNormSubspaceEmbedding V ε
  rw [Matrix.isNormSubspaceEmbedding_iff]
  refine ⟨hε0, hε1, fun x hx ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hω x hx
  have h1m : 0 ≤ 1 - ε := by linarith
  have h1p : 0 ≤ 1 + ε := by linarith
  refine ⟨?_, ?_⟩
  · nlinarith [norm_nonneg x, norm_nonneg ((Ω ω).transpose.toEuclideanLin x), sq_nonneg ε]
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    have hsq : ((1 + ε) * ‖x‖) ^ 2 = (1 + ε) ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ 2
    nlinarith [sq_nonneg ε, sq_nonneg ‖x‖]

/-- **Definition 1.1 (`def:OSI`).** A random matrix `Ω : X → Matrix (Fin n) (Fin k) ℝ` on a
probability space `(X, P)` is an `(s, α, ρ)`-*oblivious subspace injection* (OSI) if
`1 ≤ s ≤ n`, `1 ≤ k`, `0 < α ≤ 1`, `0 ≤ ρ < 1`, `Ω` is measurable, each entry of
`Ω ω * (Ω ω).transpose` is Bochner integrable with expectation
`∫ ω, (Ω ω * (Ω ω).transpose) i j ∂P = (1 : Matrix (Fin n) (Fin n) ℝ) i j`, and for every fixed
`s`-dimensional subspace `V : Submodule ℝ (EuclideanSpace ℝ (Fin n))`,
`1 - ρ ≤ P.real {ω | ∀ x ∈ V, α * ‖x‖ ^ 2 ≤ ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2}`. -/
def IsOSI {n k : ℕ} (P : Measure X) (Ω : X → Matrix (Fin n) (Fin k) ℝ)
    (s : ℕ) (α ρ : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ 1 ≤ s ∧ s ≤ n ∧ 1 ≤ k ∧
    0 < α ∧ α ≤ 1 ∧ 0 ≤ ρ ∧ ρ < 1 ∧ Measurable Ω ∧
    (∀ i j : Fin n,
      Integrable (fun ω ↦ (Ω ω * (Ω ω).transpose) i j) P ∧
        (∫ ω, (Ω ω * (Ω ω).transpose) i j ∂P) = (1 : Matrix (Fin n) (Fin n) ℝ) i j) ∧
    ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ V = s →
      1 - ρ ≤ P.real {ω : X | ∀ x ∈ V, α * ‖x‖ ^ 2 ≤ ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2}

/-- Definitional characterization of `IsOSI`. -/
theorem isOSI_def {n k : ℕ} (P : Measure X) (Ω : X → Matrix (Fin n) (Fin k) ℝ)
    (s : ℕ) (α ρ : ℝ) :
    IsOSI P Ω s α ρ ↔
      IsProbabilityMeasure P ∧ 1 ≤ s ∧ s ≤ n ∧ 1 ≤ k ∧
        0 < α ∧ α ≤ 1 ∧ 0 ≤ ρ ∧ ρ < 1 ∧ Measurable Ω ∧
        (∀ i j : Fin n,
          Integrable (fun ω ↦ (Ω ω * (Ω ω).transpose) i j) P ∧
            (∫ ω, (Ω ω * (Ω ω).transpose) i j ∂P) = (1 : Matrix (Fin n) (Fin n) ℝ) i j) ∧
        ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ V = s →
          1 - ρ ≤ P.real {ω : X | ∀ x ∈ V, α * ‖x‖ ^ 2 ≤ ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2} :=
  Iff.rfl

/-- Simplification characterization of `IsOSI`. -/
@[simp, grind =]
theorem isOSI_iff {n k : ℕ} {P : Measure X} {Ω : X → Matrix (Fin n) (Fin k) ℝ}
    {s : ℕ} {α ρ : ℝ} :
    IsOSI P Ω s α ρ ↔
      IsProbabilityMeasure P ∧ 1 ≤ s ∧ s ≤ n ∧ 1 ≤ k ∧
        0 < α ∧ α ≤ 1 ∧ 0 ≤ ρ ∧ ρ < 1 ∧ Measurable Ω ∧
        (∀ i j : Fin n,
          Integrable (fun ω ↦ (Ω ω * (Ω ω).transpose) i j) P ∧
            (∫ ω, (Ω ω * (Ω ω).transpose) i j ∂P) = (1 : Matrix (Fin n) (Fin n) ℝ) i j) ∧
        ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ V = s →
          1 - ρ ≤ P.real {ω : X | ∀ x ∈ V, α * ‖x‖ ^ 2 ≤ ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2} :=
  Iff.rfl

private lemma exists_le_submodule_finrank_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (W' : Submodule ℝ E) (s : ℕ) (hW' : Module.finrank ℝ W' ≤ s)
    (hs : s ≤ Module.finrank ℝ E) :
    ∃ W : Submodule ℝ E, W' ≤ W ∧ Module.finrank ℝ W = s := by
  have hsum : Module.finrank ℝ W' + Module.finrank ℝ W'ᗮ = Module.finrank ℝ E :=
    Submodule.finrank_add_finrank_orthogonal W'
  have hle : s - Module.finrank ℝ W' ≤ Module.finrank ℝ W'ᗮ := by omega
  let b := Module.finBasis ℝ W'ᗮ
  let v : Fin (s - Module.finrank ℝ W') → E := fun j ↦ (b (Fin.castLE hle j) : E)
  have hv_lin : LinearIndependent ℝ v := by
    have hb := b.linearIndependent.comp (Fin.castLE hle) (Fin.castLE_injective hle)
    exact hb.map' W'ᗮ.subtype W'ᗮ.ker_subtype
  let K : Submodule ℝ E := Submodule.span ℝ (Set.range v)
  have hK_rank : Module.finrank ℝ K = s - Module.finrank ℝ W' := by
    dsimp only [K]
    rw [finrank_span_eq_card hv_lin, Fintype.card_fin]
  have hK_le : K ≤ W'ᗮ := Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ (b _).2)
  have hdisj : W' ⊓ K = ⊥ :=
    eq_bot_iff.mpr fun x ⟨hxW', hxK⟩ ↦ W'.orthogonal_disjoint.le_bot ⟨hxW', hK_le hxK⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W' K
  rw [hK_rank, hdisj, finrank_bot, add_zero] at hsup
  refine ⟨W' ⊔ K, le_sup_left, ?_⟩
  omega

/-- Subspace monotonicity of `(s, α, ρ)`-OSI: injectivity holds with probability at least `1 - ρ`
on any subspace `W` of dimension at most `s`. -/
theorem IsOSI.prob_subspace_ge_of_finrank_le {n k s : ℕ} {P : Measure X}
    {Ω : X → Matrix (Fin n) (Fin k) ℝ} {α ρ : ℝ} (hOSI : IsOSI P Ω s α ρ)
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hW : Module.finrank ℝ W ≤ s) :
    1 - ρ ≤ P.real {ω : X | ∀ x ∈ W, α * ‖x‖ ^ 2 ≤ ‖(Ω ω).transpose.toEuclideanLin x‖ ^ 2} := by
  obtain ⟨hP, _, hsn, _, _, _, _, _, _, _, hsub⟩ := hOSI
  have hs_amb : s ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa [finrank_euclideanSpace] using hsn
  obtain ⟨U, hWU, hU⟩ := exists_le_submodule_finrank_eq W s hW hs_amb
  refine (hsub U hU).trans (measureReal_mono fun ω hω x hx ↦ hω x (hWU hx))

end EuclideanOSI

/-! ### 3. $\ell_p$ Norms and $\ell_p$ Oblivious Subspace Injections -/

section LpOSI

/-- The $p$-th power sum `∑ i : Fin m, |z i| ^ p` of a real coordinate vector `z : Fin m → ℝ`. -/
noncomputable def lpNormPow {m : ℕ} (p : ℝ) (z : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, |z i| ^ p

/-- Definitional expansion of `lpNormPow`. -/
theorem lpNormPow_def {m : ℕ} (p : ℝ) (z : Fin m → ℝ) :
    lpNormPow p z = ∑ i : Fin m, |z i| ^ p := by
  rw [lpNormPow]

/-- `lpNormPow` is unconditionally nonnegative. -/
theorem lpNormPow_nonneg {m : ℕ} (p : ℝ) (z : Fin m → ℝ) : 0 ≤ lpNormPow p z :=
  Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (z i)) p

/-- The $\ell_p$ norm `(∑ i : Fin m, |z i| ^ p) ^ (1 / p)` for `1 ≤ p`. -/
noncomputable def lpNorm {m : ℕ} (p : ℝ) (z : Fin m → ℝ) : ℝ :=
  (lpNormPow p z) ^ (1 / p)

/-- Definitional expansion of `lpNorm`. -/
theorem lpNorm_def {m : ℕ} (p : ℝ) (z : Fin m → ℝ) :
    lpNorm p z = (lpNormPow p z) ^ (1 / p) := by
  rw [lpNorm]

/-- `lpNorm` is unconditionally nonnegative. -/
theorem lpNorm_nonneg {m : ℕ} (p : ℝ) (z : Fin m → ℝ) : 0 ≤ lpNorm p z :=
  Real.rpow_nonneg (lpNormPow_nonneg p z) (1 / p)

/-- Agreement of `lpNorm p z` with the canonical `PiLp` norm on
`PiLp (ENNReal.ofReal p) (fun _ : Fin m ↦ ℝ)` for `1 ≤ p`. -/
theorem lpNorm_eq_piLp_norm {m : ℕ} {p : ℝ} (hp : 1 ≤ p) (z : Fin m → ℝ) :
    lpNorm p z = ‖(WithLp.toLp (ENNReal.ofReal p) z :
      PiLp (ENNReal.ofReal p) (fun _ : Fin m ↦ ℝ))‖ := by
  have hp0 : 0 < p := by linarith
  have hofReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  rw [PiLp.norm_eq_sum (by simp [hofReal, hp0]), lpNorm_def, lpNormPow_def]
  simp [hofReal, Real.norm_eq_abs]

/-- Minkowski's triangle inequality for `lpNorm p` when `1 ≤ p`. -/
theorem lpNorm_add_le {m : ℕ} {p : ℝ} (hp : 1 ≤ p) (u v : Fin m → ℝ) :
    lpNorm p (u + v) ≤ lpNorm p u + lpNorm p v := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  rw [lpNorm_eq_piLp_norm hp, lpNorm_eq_piLp_norm hp, lpNorm_eq_piLp_norm hp]
  exact norm_add_le (WithLp.toLp (ENNReal.ofReal p) u) (WithLp.toLp (ENNReal.ofReal p) v)

/-- Raising `lpNorm p z` to the `p`-th power recovers `lpNormPow p z` when `1 ≤ p`. -/
theorem lpNorm_rpow_p {m : ℕ} {p : ℝ} (hp : 1 ≤ p) (z : Fin m → ℝ) :
    (lpNorm p z) ^ p = lpNormPow p z := by
  have hp0 : p ≠ 0 := by linarith
  rw [lpNorm_def, ← Real.rpow_mul (lpNormPow_nonneg p z), one_div_mul_cancel hp0,
    Real.rpow_one]

/-- Raising `lpNormPow p z` to the `(1 / p)`-th power yields `lpNorm p z`. -/
theorem lpNormPow_rpow_inv {m : ℕ} (p : ℝ) (z : Fin m → ℝ) :
    (lpNormPow p z) ^ (1 / p) = lpNorm p z := by
  rw [lpNorm]

/-- Measurability of the one-sided $\ell_p$ subspace lower-bound event
`{ω | ∀ v ∈ V, α * lpNormPow p v ≤ lpNormPow p (Matrix.mulVec (Ω ω).transpose v)}` for `1 ≤ p`. -/
theorem measurableSet_subspaceLowerBoundLp {X : Type*} [MeasurableSpace X] {n k : ℕ}
    {Ω : X → Matrix (Fin n) (Fin k) ℝ} (hΩ : Measurable Ω)
    (V : Submodule ℝ (Fin n → ℝ)) {p : ℝ} (hp : 1 ≤ p) (α : ℝ) :
    MeasurableSet
      {ω : X | ∀ v ∈ V,
        α * lpNormPow p v ≤ lpNormPow p (Matrix.mulVec (Ω ω).transpose v)} := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense V
  have hp0 : 0 ≤ p := by linarith
  have hcont_lp : Continuous (fun z : Fin n → ℝ ↦ lpNormPow p z) := by
    unfold lpNormPow
    have hterm (i : Fin n) : Continuous (fun z : Fin n → ℝ ↦ |z i| ^ p) :=
      (continuous_abs.comp (continuous_apply i)).rpow_const (fun _ ↦ Or.inr hp0)
    fun_prop
  have heq : {ω : X | ∀ v ∈ V,
      α * lpNormPow p v ≤ lpNormPow p (Matrix.mulVec (Ω ω).transpose v)} =
      ⋂ d : D, {ω : X |
        α * lpNormPow p d.1.1 ≤ lpNormPow p (Matrix.mulVec (Ω ω).transpose d.1.1)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h d ↦ h d.1.1 d.1.2, fun h v hv ↦ ?_⟩
    have hcont_l : Continuous (fun y : V ↦ α * lpNormPow p y.1) :=
      continuous_const.mul (hcont_lp.comp continuous_subtype_val)
    have hcont_r : Continuous (fun y : V ↦ lpNormPow p (Matrix.mulVec (Ω ω).transpose y.1)) := by
      unfold lpNormPow
      have hterm (j : Fin k) :
          Continuous (fun y : V ↦ |Matrix.mulVec (Ω ω).transpose y.1 j| ^ p) := by
        have hlin : Continuous (fun y : V ↦ Matrix.mulVec (Ω ω).transpose y.1 j) := by
          simp only [Matrix.mulVec, dotProduct]
          have hcoord (i : Fin n) :
              Continuous (fun y : V ↦ (Ω ω).transpose j i * y.1 i) :=
            continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)
          fun_prop
        exact (continuous_abs.comp hlin).rpow_const (fun _ ↦ Or.inr hp0)
      fun_prop
    exact forall_le_of_dense_isClosed hD_dense hcont_l hcont_r (fun d hd ↦ h ⟨d, hd⟩) ⟨v, hv⟩
  rw [heq]
  have : Countable D := hD_count.to_subtype
  refine MeasurableSet.iInter fun d ↦ ?_
  have hmeas_lp : Measurable (fun ω : X ↦ lpNormPow p (Matrix.mulVec (Ω ω).transpose d.1.1)) := by
    unfold lpNormPow
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    have hentry : Measurable (fun ω : X ↦ Matrix.mulVec (Ω ω).transpose d.1.1 j) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      refine Finset.measurable_sum _ fun i _ ↦ ?_
      have hΩij : Measurable (fun ω : X ↦ Ω ω i j) :=
        (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hΩ)
      exact hΩij.mul_const (d.1.1 i)
    exact (hentry.norm).pow_const p
  exact measurableSet_le measurable_const hmeas_lp

/-- **Definition 5.1.** Fix `1 ≤ p`, integers `1 ≤ s ≤ n` and `1 ≤ k`, `0 < α ≤ 1`, and
`0 ≤ ρ < 1`. A random matrix `Ω : X → Matrix (Fin n) (Fin k) ℝ` on a probability space `(X, P)`
is an `(s, α, ρ)`-OSI$_p$ sketch if:
1. ($p$-isotropy) `lpNormPow p (Matrix.mulVec (Ω ω).transpose z)` is `P`-integrable and
   `∫ ω, lpNormPow p (Matrix.mulVec (Ω ω).transpose z) ∂P = lpNormPow p z`
   for every `z : Fin n → ℝ`;
2. (Injectivity) for every `s`-dimensional subspace `V : Submodule ℝ (Fin n → ℝ)`,
   `1 - ρ ≤ P.real {ω | ∀ v ∈ V,`
   `α * lpNormPow p v ≤ lpNormPow p (Matrix.mulVec (Ω ω).transpose v)}`.
-/
def IsOSIp {X : Type*} [MeasurableSpace X] {n k : ℕ} (P : Measure X)
    (Ω : X → Matrix (Fin n) (Fin k) ℝ) (p : ℝ) (s : ℕ) (α ρ : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ 1 ≤ p ∧ 1 ≤ s ∧ s ≤ n ∧ 1 ≤ k ∧
    0 < α ∧ α ≤ 1 ∧ 0 ≤ ρ ∧ ρ < 1 ∧ Measurable Ω ∧
    (∀ z : Fin n → ℝ,
      Integrable (fun ω ↦ lpNormPow p (Matrix.mulVec (Ω ω).transpose z)) P ∧
        (∫ ω, lpNormPow p (Matrix.mulVec (Ω ω).transpose z) ∂P) = lpNormPow p z) ∧
    ∀ V : Submodule ℝ (Fin n → ℝ), Module.finrank ℝ V = s →
      1 - ρ ≤ P.real
        {ω : X | ∀ v ∈ V, α * lpNormPow p v ≤ lpNormPow p (Matrix.mulVec (Ω ω).transpose v)}

/-- Definitional characterization of `IsOSIp`. -/
theorem isOSIp_def {X : Type*} [MeasurableSpace X] {n k : ℕ} (P : Measure X)
    (Ω : X → Matrix (Fin n) (Fin k) ℝ) (p : ℝ) (s : ℕ) (α ρ : ℝ) :
    IsOSIp P Ω p s α ρ ↔
      IsProbabilityMeasure P ∧ 1 ≤ p ∧ 1 ≤ s ∧ s ≤ n ∧ 1 ≤ k ∧
        0 < α ∧ α ≤ 1 ∧ 0 ≤ ρ ∧ ρ < 1 ∧ Measurable Ω ∧
        (∀ z : Fin n → ℝ,
          Integrable (fun ω ↦ lpNormPow p (Matrix.mulVec (Ω ω).transpose z)) P ∧
            (∫ ω, lpNormPow p (Matrix.mulVec (Ω ω).transpose z) ∂P) = lpNormPow p z) ∧
        ∀ V : Submodule ℝ (Fin n → ℝ), Module.finrank ℝ V = s →
          1 - ρ ≤ P.real
            {ω : X | ∀ v ∈ V, α * lpNormPow p v ≤ lpNormPow p (Matrix.mulVec (Ω ω).transpose v)} :=
  Iff.rfl

/-- Simplification characterization of `IsOSIp`. -/
@[simp, grind =]
theorem isOSIp_iff {X : Type*} [MeasurableSpace X] {n k : ℕ} {P : Measure X}
    {Ω : X → Matrix (Fin n) (Fin k) ℝ} {p : ℝ} {s : ℕ} {α ρ : ℝ} :
    IsOSIp P Ω p s α ρ ↔
      IsProbabilityMeasure P ∧ 1 ≤ p ∧ 1 ≤ s ∧ s ≤ n ∧ 1 ≤ k ∧
        0 < α ∧ α ≤ 1 ∧ 0 ≤ ρ ∧ ρ < 1 ∧ Measurable Ω ∧
        (∀ z : Fin n → ℝ,
          Integrable (fun ω ↦ lpNormPow p (Matrix.mulVec (Ω ω).transpose z)) P ∧
            (∫ ω, lpNormPow p (Matrix.mulVec (Ω ω).transpose z) ∂P) = lpNormPow p z) ∧
        ∀ V : Submodule ℝ (Fin n → ℝ), Module.finrank ℝ V = s →
          1 - ρ ≤ P.real
            {ω : X | ∀ v ∈ V, α * lpNormPow p v ≤ lpNormPow p (Matrix.mulVec (Ω ω).transpose v)} :=
  Iff.rfl

/-- Subspace monotonicity of `(s, α, ρ)`-OSI$_p$: $\ell_p$ injectivity holds with probability at
least `1 - ρ` on any subspace `W` of dimension at most `s`. -/
theorem IsOSIp.prob_subspace_ge_of_finrank_le {X : Type*} [MeasurableSpace X] {n k s : ℕ}
    {P : Measure X} {Ω : X → Matrix (Fin n) (Fin k) ℝ} {p α ρ : ℝ}
    (hOSIp : IsOSIp P Ω p s α ρ) {W : Submodule ℝ (Fin n → ℝ)} (hW : Module.finrank ℝ W ≤ s) :
    1 - ρ ≤ P.real
      {ω : X | ∀ v ∈ W, α * lpNormPow p v ≤ lpNormPow p (Matrix.mulVec (Ω ω).transpose v)} := by
  obtain ⟨hP, _, _, hsn, _, _, _, _, _, _, _, hsub⟩ := hOSIp
  let e : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let W' : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := W.map e.toLinearMap
  have hW' : Module.finrank ℝ W' = Module.finrank ℝ W := LinearEquiv.finrank_map_eq e W
  have hs_amb : s ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa [finrank_euclideanSpace] using hsn
  obtain ⟨U', hW'U', hU'⟩ := exists_le_submodule_finrank_eq W' s (hW'.symm ▸ hW) hs_amb
  let U : Submodule ℝ (Fin n → ℝ) := U'.map e.symm.toLinearMap
  have hU : Module.finrank ℝ U = s := (LinearEquiv.finrank_map_eq e.symm U').trans hU'
  have hWU : W ≤ U := by
    intro v hv
    refine ⟨e v, hW'U' ⟨v, hv, rfl⟩, e.symm_apply_apply v⟩
  refine (hsub U hU).trans (measureReal_mono fun ω hω v hv ↦ hω v (hWU hv))

end LpOSI

end Papers.arxiv_2604_10215

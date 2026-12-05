module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Berthier, Loucas Pillaud-Vivien,
   "Incremental Learning in Mirror Flows", arXiv:2606.23198, https://arxiv.org/abs/2606.23198.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.Conic.SymmFrobenius
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2606_23198.ConvexPrelims
public import TauCeti.Analysis.Matrix.Entropy
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Matrix.Exponential.Derivative
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Positive Semidefinite Matrix Cone and Von Neumann Entropic Potential

This module formalizes under standard Lean axioms the symmetric matrix space `𝓢^d` and the von
Neumann entropic mirror potential underlying the matrix-cone application of singular-limit mirror
flows. We work on the canonical symmetric Frobenius matrix Hilbert space
`SymmMatrix d := Matrix.SymmFrobenius (Fin d)` with trace inner product `⟪A, B⟫ = Tr(A B)` and the
canonical semidefinite proper cone `ProperCone.psdCone (Fin d)` and its polar
`(ProperCone.psdCone (Fin d)).polar`, define the von Neumann potential `h(X) = Tr(X log X - X)` on
`𝓢_+^d`, establish `h ∈ Γ₀(𝓢^d)`, and compute its Fenchel conjugate `h*(W) = Tr(exp W)` together
with exact gradient and subdifferential formulas via Klein's inequality.

## Main declarations

* `Papers.arxiv_2606_23198.SymmMatrix`, `Papers.arxiv_2606_23198.symmMatrix_inner_eq_trace`,
  `Papers.arxiv_2606_23198.psdCone`, `Papers.arxiv_2606_23198.pdCone`,
  `Papers.arxiv_2606_23198.nsdCone`, `Papers.arxiv_2606_23198.ndCone`,
  `Papers.arxiv_2606_23198.symmIdentity`, `Papers.arxiv_2606_23198.norm_symmIdentity`,
  `Papers.arxiv_2606_23198.isOpen_pdCone`, `Papers.arxiv_2606_23198.isOpen_ndCone`:
  canonical real symmetric matrix Hilbert space `Matrix.SymmFrobenius (Fin d)`, positive/negative
  (semi)definite cones on `ProperCone.psdCone (Fin d)`, openness of strict cones, and `I_d`.
* `Papers.arxiv_2606_23198.symmExp`, `Papers.arxiv_2606_23198.symmLog`,
  `Papers.arxiv_2606_23198.vonNeumannPotential`,
  `Papers.arxiv_2606_23198.effDom_vonNeumannPotential`,
  `Papers.arxiv_2606_23198.isGammaZero_vonNeumannPotential`,
  `Papers.arxiv_2606_23198.fenchelConj_vonNeumannPotential`,
  `Papers.arxiv_2606_23198.effDom_fenchelConj_vonNeumannPotential`,
  `Papers.arxiv_2606_23198.traceExp`, `Papers.arxiv_2606_23198.hasGradientAt_traceExp`,
  `Papers.arxiv_2606_23198.subdiff_fenchelConj_vonNeumannPotential`,
  `Papers.arxiv_2606_23198.hasGradientAt_vonNeumannPotential_toReal`,
  `Papers.arxiv_2606_23198.subdiff_vonNeumannPotential_of_mem_pdCone`:
  von Neumann entropic potential, `Γ₀` membership, Fenchel conjugate `Tr(exp W)`, and exact
  dual/primal gradient and subdifferential formulas.

## Source correspondence

Read against `mirror-flows.tex` (`arXiv:2606.23198`):

* `\label{subsec:matrix}` (Section 4.2.1, lines 485–496): `SymmMatrix`, `psdCone`, `pdCone`,
  `nsdCone`, `ndCone`, `symmExp`, `symmLog`, `vonNeumannPotential`,
  `isGammaZero_vonNeumannPotential`, `fenchelConj_vonNeumannPotential`, `hasGradientAt_traceExp`,
  `subdiff_fenchelConj_vonNeumannPotential`, `subdiff_vonNeumannPotential_of_mem_pdCone`, and
  `hasGradientAt_vonNeumannPotential_toReal`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function Matrix MeasureTheory Metric NormedSpace Set Topology
open scoped ENNReal Gradient InnerProductSpace MatrixOrder NNReal Pointwise

namespace Papers.arxiv_2606_23198

/-! ### Section 1: Real symmetric matrix space `𝓢^d` and semidefinite cones -/

section SymmMatrixSpace

/-- The finite-dimensional real Hilbert space `𝓢^d` of `d × d` real symmetric matrices equipped
with the Frobenius trace inner product `⟪A, B⟫_ℝ = (A.toMatrix * B.toMatrix).trace`, canonically
realized as `Matrix.SymmFrobenius (Fin d)`. -/
abbrev SymmMatrix (d : ℕ) : Type := Matrix.SymmFrobenius (Fin d)

/-- Extensionality for elements of `SymmMatrix d` by equality of their underlying matrices. -/
theorem symmMatrix_ext {d : ℕ} {A B : SymmMatrix d} (h : A.toMatrix = B.toMatrix) : A = B :=
  Matrix.SymmFrobenius.toMatrix_injective h

/-- The underlying matrix of `A : SymmMatrix d` is symmetric. -/
theorem symmMatrix_isSymm {d : ℕ} (A : SymmMatrix d) : A.toMatrix.IsSymm :=
  A.isSymm_toMatrix

/-- The underlying matrix of `A : SymmMatrix d` is Hermitian. -/
theorem symmMatrix_isHermitian {d : ℕ} (A : SymmMatrix d) : A.toMatrix.IsHermitian :=
  A.isHermitian_toMatrix

/-- On `SymmMatrix d`, the Frobenius inner product equals `(A.toMatrix * B.toMatrix).trace`. -/
theorem symmMatrix_inner_eq_trace {d : ℕ} (A B : SymmMatrix d) :
    ⟪A, B⟫_ℝ = (A.toMatrix * B.toMatrix).trace :=
  Matrix.SymmFrobenius.inner_eq_trace_mul A B

/-- The `d × d` identity matrix `I_d` viewed as an element of `SymmMatrix d`. -/
def symmIdentity (d : ℕ) : SymmMatrix d :=
  Matrix.SymmFrobenius.ofIsSymm (1 : Matrix (Fin d) (Fin d) ℝ) Matrix.isSymm_one

/-- Definitional formula of `symmIdentity`. -/
theorem symmIdentity_def (d : ℕ) :
    symmIdentity d =
      Matrix.SymmFrobenius.ofIsSymm (1 : Matrix (Fin d) (Fin d) ℝ) Matrix.isSymm_one := (rfl)

/-- Underlying matrix of `symmIdentity d`. -/
@[simp, grind =] theorem toMatrix_symmIdentity (d : ℕ) :
    (symmIdentity d).toMatrix = (1 : Matrix (Fin d) (Fin d) ℝ) := (rfl)

/-- The trace inner product with `symmIdentity d` is the matrix trace. -/
theorem inner_symmIdentity_left {d : ℕ} (A : SymmMatrix d) :
    ⟪symmIdentity d, A⟫_ℝ = A.toMatrix.trace := by
  rw [symmMatrix_inner_eq_trace, toMatrix_symmIdentity, one_mul]

/-- The Frobenius norm of the `d × d` identity matrix is `√d`. -/
theorem norm_symmIdentity (d : ℕ) : ‖symmIdentity d‖ = Real.sqrt (d : ℝ) := by
  rw [Matrix.SymmFrobenius.norm_eq_sqrt_trace_sq, toMatrix_symmIdentity, mul_one,
    Matrix.trace_one, Fintype.card_fin]

/-- The cone `𝓢_+^d` of `d × d` real symmetric positive semidefinite matrices, canonically the
carrier of `ProperCone.psdCone (Fin d)`. -/
abbrev psdCone (d : ℕ) : Set (SymmMatrix d) :=
  (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d)))

/-- Pointwise membership in `psdCone d` is positive semidefiniteness of `X.toMatrix`. -/
theorem mem_psdCone_iff {d : ℕ} {X : SymmMatrix d} :
    X ∈ psdCone d ↔ X.toMatrix.PosSemidef :=
  ProperCone.mem_psdCone_iff

/-- The open cone `𝓢_{++}^d = int(𝓢_+^d)` of `d × d` real symmetric positive definite matrices. -/
abbrev pdCone (d : ℕ) : Set (SymmMatrix d) :=
  interior (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d)))

/-- Pointwise membership in `pdCone d` is positive definiteness of `X.toMatrix`. -/
theorem mem_pdCone_iff {d : ℕ} {X : SymmMatrix d} :
    X ∈ pdCone d ↔ X.toMatrix.PosDef :=
  ProperCone.mem_interior_psdCone_iff

/-- The polar cone `𝓢_-^d = (𝓢_+^d)^∘` of `d × d` real symmetric negative semidefinite matrices,
canonically the carrier of `(ProperCone.psdCone (Fin d)).polar`. -/
abbrev nsdCone (d : ℕ) : Set (SymmMatrix d) :=
  ((ProperCone.psdCone (Fin d)).polar : Set (Matrix.SymmFrobenius (Fin d)))

/-- Pointwise membership in `nsdCone d` is positive semidefiniteness of `-W.toMatrix`. -/
theorem mem_nsdCone_iff {d : ℕ} {W : SymmMatrix d} :
    W ∈ nsdCone d ↔ (-W.toMatrix).PosSemidef := by
  change W ∈ (ProperCone.psdCone (Fin d)).polar ↔ (-W.toMatrix).PosSemidef
  rw [ProperCone.mem_polar_psdCone_iff, ProperCone.mem_psdCone_iff, map_neg]

/-- The open cone `𝓢_{--}^d = int(𝓢_-^d)` of `d × d` real symmetric negative definite matrices. -/
abbrev ndCone (d : ℕ) : Set (SymmMatrix d) :=
  interior ((ProperCone.psdCone (Fin d)).polar : Set (Matrix.SymmFrobenius (Fin d)))

/-- Pointwise membership in `ndCone d` is positive definiteness of `-W.toMatrix`. -/
theorem mem_ndCone_iff {d : ℕ} {W : SymmMatrix d} :
    W ∈ ndCone d ↔ (-W.toMatrix).PosDef := by
  have hpre : ((ProperCone.psdCone (Fin d)).polar : Set (SymmMatrix d)) =
      (Homeomorph.neg (SymmMatrix d)) ⁻¹' (ProperCone.psdCone (Fin d) : Set (SymmMatrix d)) := by
    ext Y; exact ProperCone.mem_polar_psdCone_iff
  change W ∈ interior ((ProperCone.psdCone (Fin d)).polar : Set (SymmMatrix d)) ↔ _
  rw [hpre, ← (Homeomorph.neg (SymmMatrix d)).preimage_interior, Set.mem_preimage]
  change -W ∈ interior (ProperCone.psdCone (Fin d) : Set (SymmMatrix d)) ↔ _
  rw [ProperCone.mem_interior_psdCone_iff, map_neg]

/-- `0` lies in `psdCone d`. -/
theorem zero_mem_psdCone (d : ℕ) : (0 : SymmMatrix d) ∈ psdCone d :=
  (ProperCone.psdCone (Fin d)).zero_mem

/-- `0` lies in `nsdCone d`. -/
theorem zero_mem_nsdCone (d : ℕ) : (0 : SymmMatrix d) ∈ nsdCone d :=
  (ProperCone.psdCone (Fin d)).polar.zero_mem

/-- `symmIdentity d` lies in `pdCone d`. -/
theorem symmIdentity_mem_pdCone (d : ℕ) : symmIdentity d ∈ pdCone d :=
  mem_pdCone_iff.2 Matrix.PosDef.one

/-- `-symmIdentity d` lies in `ndCone d`. -/
theorem neg_symmIdentity_mem_ndCone (d : ℕ) : -symmIdentity d ∈ ndCone d := by
  rw [mem_ndCone_iff, map_neg, neg_neg, toMatrix_symmIdentity]
  exact Matrix.PosDef.one

/-- `pdCone d ⊆ psdCone d`. -/
theorem pdCone_subset_psdCone (d : ℕ) : pdCone d ⊆ psdCone d := interior_subset

/-- `ndCone d ⊆ nsdCone d`. -/
theorem ndCone_subset_nsdCone (d : ℕ) : ndCone d ⊆ nsdCone d := interior_subset

/-- `psdCone d` is convex. -/
theorem convex_psdCone (d : ℕ) : Convex ℝ (psdCone d) :=
  (ProperCone.psdCone (Fin d)).convex

/-- `nsdCone d` is convex. -/
theorem convex_nsdCone (d : ℕ) : Convex ℝ (nsdCone d) :=
  (ProperCone.psdCone (Fin d)).polar.convex

/-- `psdCone d` is closed in `SymmMatrix d`. -/
theorem isClosed_psdCone (d : ℕ) : IsClosed (psdCone d) :=
  (ProperCone.psdCone (Fin d)).isClosed

/-- `nsdCone d` is closed in `SymmMatrix d`. -/
theorem isClosed_nsdCone (d : ℕ) : IsClosed (nsdCone d) :=
  (ProperCone.psdCone (Fin d)).polar.isClosed

/-- `pdCone d` is open in `SymmMatrix d`. -/
theorem isOpen_pdCone (d : ℕ) : IsOpen (pdCone d) := isOpen_interior

/-- `ndCone d` is open in `SymmMatrix d`. -/
theorem isOpen_ndCone (d : ℕ) : IsOpen (ndCone d) := isOpen_interior

end SymmMatrixSpace

/-! ### Section 2: Von Neumann entropic mirror potential, Fenchel conjugate, and gradients -/

section VonNeumannPotential

/-- Matrix exponential viewed as a map `SymmMatrix d → SymmMatrix d`. -/
noncomputable def symmExp {d : ℕ} (W : SymmMatrix d) : SymmMatrix d :=
  Matrix.SymmFrobenius.ofIsSymm (NormedSpace.exp W.toMatrix) (by
    change (NormedSpace.exp W.toMatrix)ᵀ = NormedSpace.exp W.toMatrix
    rw [← Matrix.exp_transpose, W.transpose_toMatrix])

/-- Definitional formula for `symmExp`. -/
theorem symmExp_def {d : ℕ} (W : SymmMatrix d) :
    (symmExp W).toMatrix = NormedSpace.exp W.toMatrix := (rfl)

/-- Underlying matrix of `symmExp W`. -/
@[simp, grind =] theorem toMatrix_symmExp {d : ℕ} (W : SymmMatrix d) :
    (symmExp W).toMatrix = NormedSpace.exp W.toMatrix := (rfl)

/-- For every `W : SymmMatrix d`, `symmExp W` lies in the positive definite cone `pdCone d`. -/
theorem symmExp_mem_pdCone {d : ℕ} (W : SymmMatrix d) : symmExp W ∈ pdCone d :=
  mem_pdCone_iff.2 (by rw [toMatrix_symmExp]; exact W.isHermitian_toMatrix.posDef_exp)

/-- For every `W : SymmMatrix d`, `symmExp W` lies in `psdCone d`. -/
theorem symmExp_mem_psdCone {d : ℕ} (W : SymmMatrix d) : symmExp W ∈ psdCone d :=
  pdCone_subset_psdCone d (symmExp_mem_pdCone W)

/-- Spectral matrix logarithm `cfc Real.log` viewed as a map `SymmMatrix d → SymmMatrix d`. -/
noncomputable def symmLog {d : ℕ} (X : SymmMatrix d) : SymmMatrix d :=
  Matrix.SymmFrobenius.ofIsSymm (cfc Real.log X.toMatrix)
    (Matrix.isHermitian_iff_isSymm.1 (Matrix.isHermitian_iff_isSelfAdjoint.2 IsSelfAdjoint.cfc))

/-- Definitional formula for `symmLog`. -/
theorem symmLog_def {d : ℕ} (X : SymmMatrix d) :
    (symmLog X).toMatrix = cfc Real.log X.toMatrix := (rfl)

/-- Underlying matrix of `symmLog X`. -/
@[simp, grind =] theorem toMatrix_symmLog {d : ℕ} (X : SymmMatrix d) :
    (symmLog X).toMatrix = cfc Real.log X.toMatrix := (rfl)

/-- `symmLog (symmExp W) = W` for every real symmetric matrix `W`. -/
@[simp] theorem symmLog_symmExp {d : ℕ} (W : SymmMatrix d) : symmLog (symmExp W) = W :=
  symmMatrix_ext (by simp [W.isHermitian_toMatrix.cfc_log_exp])

/-- `symmExp (symmLog X) = X` for every positive definite symmetric matrix `X ∈ pdCone d`. -/
@[simp] theorem symmExp_symmLog {d : ℕ} {X : SymmMatrix d} (hX : X ∈ pdCone d) :
    symmExp (symmLog X) = X :=
  symmMatrix_ext (by simp [Matrix.PosDef.exp_cfc_log (mem_pdCone_iff.1 hX)])

/-- The von Neumann entropic mirror potential on `SymmMatrix d`:
`h(X) = Tr(X log X - X) = -S(X) - Tr(X)` for `X ∈ psdCone d`, and `⊤` otherwise. -/
noncomputable def vonNeumannPotential (d : ℕ) (X : SymmMatrix d) : EReal :=
  by classical exact if X ∈ psdCone d then
    ((-X.toMatrix.vonNeumannEntropy - X.toMatrix.trace : ℝ) : EReal) else ⊤

/-- Definitional formula of `vonNeumannPotential`. -/
theorem vonNeumannPotential_def (d : ℕ) (X : SymmMatrix d) :
    vonNeumannPotential d X =
      by classical exact if X ∈ psdCone d then
        ((-X.toMatrix.vonNeumannEntropy - X.toMatrix.trace : ℝ) : EReal) else ⊤ := (rfl)

/-- On `psdCone d`, `vonNeumannPotential d X` equals
`((-X.toMatrix.vonNeumannEntropy - X.toMatrix.trace : ℝ) : EReal)`. -/
@[simp, grind =] theorem vonNeumannPotential_of_mem {d : ℕ} {X : SymmMatrix d}
    (hX : X ∈ psdCone d) :
    vonNeumannPotential d X = ((-X.toMatrix.vonNeumannEntropy - X.toMatrix.trace : ℝ) : EReal) := by
  classical simp [vonNeumannPotential, mem_psdCone_iff.1 hX]

/-- Outside `psdCone d`, `vonNeumannPotential d X = ⊤`. -/
@[simp, grind =] theorem vonNeumannPotential_of_notMem {d : ℕ} {X : SymmMatrix d}
    (hX : X ∉ psdCone d) : vonNeumannPotential d X = ⊤ := by
  classical
  have hnp : ¬ X.toMatrix.PosSemidef := fun hp ↦ hX (mem_psdCone_iff.2 hp)
  simp [vonNeumannPotential, hnp]

/-- Explicit trace formula `Tr(X log X - X)` for `vonNeumannPotential` on `psdCone d`. -/
theorem vonNeumannPotential_eq_trace_mul_log_sub {d : ℕ} {X : SymmMatrix d} (hX : X ∈ psdCone d) :
    vonNeumannPotential d X =
      (((X.toMatrix * cfc Real.log X.toMatrix - X.toMatrix).trace : ℝ) : EReal) := by
  rw [vonNeumannPotential_of_mem hX,
    X.isHermitian_toMatrix.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]
  simp [Matrix.trace_sub]

/-- Real value of `vonNeumannPotential d` on `psdCone d` is
`(X.toMatrix * cfc Real.log X.toMatrix - X.toMatrix).trace`. -/
theorem vonNeumannPotential_toReal_of_mem {d : ℕ} {X : SymmMatrix d} (hX : X ∈ psdCone d) :
    (vonNeumannPotential d X).toReal =
      (X.toMatrix * cfc Real.log X.toMatrix - X.toMatrix).trace := by
  rw [vonNeumannPotential_eq_trace_mul_log_sub hX, EReal.toReal_coe]

/-- The effective domain of `vonNeumannPotential d` is `psdCone d`. -/
@[simp] theorem effDom_vonNeumannPotential (d : ℕ) :
    effDom (vonNeumannPotential d) = psdCone d := by
  ext X
  by_cases hX : X ∈ psdCone d
  · rw [mem_effDom_iff, vonNeumannPotential_of_mem hX]
    exact iff_of_true (EReal.coe_ne_top _) hX
  · rw [mem_effDom_iff, vonNeumannPotential_of_notMem hX]
    exact iff_of_false (by simp) hX

/-- Continuity of the real representative `X ↦ -X.toMatrix.vonNeumannEntropy - X.toMatrix.trace` on
`SymmMatrix d`. -/
theorem continuous_neg_vonNeumannEntropy_sub_trace (d : ℕ) :
    Continuous (fun X : SymmMatrix d ↦ -X.toMatrix.vonNeumannEntropy - X.toMatrix.trace) := by
  have hcfc : Continuous (fun X : SymmMatrix d ↦ cfc Real.negMulLog X.toMatrix) :=
    (TauCeti.continuousOn_matrix_cfc Real.continuous_negMulLog).comp_continuous
      Matrix.SymmFrobenius.continuous_toMatrix (fun X ↦ X.isHermitian_toMatrix)
  have htr : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A.trace) :=
    (Matrix.traceLinearMap (Fin d) ℝ ℝ).continuous_of_finiteDimensional
  have hent : Continuous (fun X : SymmMatrix d ↦ X.toMatrix.vonNeumannEntropy) := by
    refine (htr.comp hcfc).congr fun X ↦ ?_
    simp [Matrix.vonNeumannEntropy_def]
  exact hent.neg.sub (htr.comp Matrix.SymmFrobenius.continuous_toMatrix)

/-- The von Neumann entropic mirror potential `vonNeumannPotential d` belongs to
`Γ₀(SymmMatrix d)`. -/
theorem isGammaZero_vonNeumannPotential (d : ℕ) : IsGammaZero (vonNeumannPotential d) := by
  classical
  let g : SymmMatrix d → ℝ := fun X ↦ -X.toMatrix.vonNeumannEntropy - X.toMatrix.trace
  have hfg : vonNeumannPotential d = fun X ↦ if X ∈ psdCone d then (g X : EReal) else ⊤ := by
    ext X
    split_ifs with hX
    · exact vonNeumannPotential_of_mem hX
    · exact vonNeumannPotential_of_notMem hX
  rw [isGammaZero_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine TauCeti.isProper_iff.2 ⟨fun X ↦ ?_, ⟨0, ?_⟩⟩
    · rw [hfg]; exact TauCeti.ite_ne_bot X
    · rw [vonNeumannPotential_of_mem (zero_mem_psdCone d)]
      exact EReal.coe_ne_top _
  · rw [hfg, ← TauCeti.convexOn_iff_convex_epigraph_ite]
    refine ⟨convex_psdCone d, fun X hX Y hY a b ha hb hab ↦ ?_⟩
    have hconc := Matrix.concaveOn_vonNeumannEntropy (𝕜 := ℝ) (n := Fin d)
      |>.2 (mem_psdCone_iff.1 hX) (mem_psdCone_iff.1 hY) ha hb hab
    have hlin : (a • X + b • Y).toMatrix.trace = a * X.toMatrix.trace + b * Y.toMatrix.trace := by
      simp [Matrix.trace_add, Matrix.trace_smul]
    simp only [g, smul_eq_mul] at hconc ⊢
    rw [hlin]
    have hmap : (a • X + b • Y).toMatrix = a • X.toMatrix + b • Y.toMatrix := by simp
    rw [hmap]
    linarith
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    induction y with
    | bot =>
      have hemp : vonNeumannPotential d ⁻¹' Iic ⊥ = ∅ := by
        ext X; simp only [mem_preimage, mem_Iic, le_bot_iff, mem_empty_iff_false, iff_false]
        rw [hfg]; exact TauCeti.ite_ne_bot X
      rw [hemp]; exact isClosed_empty
    | top =>
      have huniv : vonNeumannPotential d ⁻¹' Iic ⊤ = Set.univ := by ext X; simp
      rw [huniv]; exact isClosed_univ
    | coe r =>
      have hset : vonNeumannPotential d ⁻¹' Iic (r : EReal) = psdCone d ∩ {X | g X ≤ r} := by
        ext X
        simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_ofPred_eq]
        rw [hfg]; dsimp only
        split_ifs with hX
        · rw [EReal.coe_le_coe_iff]
          exact ⟨fun h ↦ ⟨hX, h⟩, fun h ↦ h.2⟩
        · exact ⟨fun h ↦ absurd h (not_le_of_gt (EReal.coe_lt_top r)), fun h ↦ absurd h.1 hX⟩
      rw [hset]
      exact (isClosed_psdCone d).inter
        (isClosed_le (continuous_neg_vonNeumannEntropy_sub_trace d) continuous_const)

/-- **Fenchel conjugate of the von Neumann entropic potential:**
`(vonNeumannPotential d)^*(W) = Tr(exp W)` for every `W : SymmMatrix d`. -/
theorem fenchelConj_vonNeumannPotential {d : ℕ} (W : SymmMatrix d) :
    fenchelConj (vonNeumannPotential d) W =
      (((NormedSpace.exp W.toMatrix).trace : ℝ) : EReal) := by
  have hσ_pd : (NormedSpace.exp W.toMatrix).PosDef := W.isHermitian_toMatrix.posDef_exp
  have hlog : cfc Real.log (NormedSpace.exp W.toMatrix) = W.toMatrix :=
    W.isHermitian_toMatrix.cfc_log_exp
  rw [fenchelConj_apply]
  refine le_antisymm (iSup_le fun X ↦ ?_) ?_
  · by_cases hX : X ∈ psdCone d
    · rw [vonNeumannPotential_of_mem hX, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hklein := (mem_psdCone_iff.1 hX).re_trace_sub_trace_le_relativeEntropy hσ_pd.posSemidef
      have hrel := Matrix.relativeEntropy_of_posDef (ρ := X.toMatrix) hσ_pd
      rw [hrel, hlog, mul_sub, Matrix.trace_sub, RCLike.re_to_real, RCLike.re_to_real] at hklein
      rw [EReal.coe_le_coe_iff] at hklein
      have hS := X.isHermitian_toMatrix.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log
      rw [RCLike.re_to_real] at hS
      have hin : ⟪W, X⟫_ℝ = (X.toMatrix * W.toMatrix).trace := by
        rw [symmMatrix_inner_eq_trace, Matrix.trace_mul_comm]
      rw [hin, hS]
      linarith
    · rw [vonNeumannPotential_of_notMem hX, EReal.sub_top]; exact bot_le
  · refine le_iSup_of_le (symmExp W) ?_
    rw [vonNeumannPotential_eq_trace_mul_log_sub (symmExp_mem_psdCone W), toMatrix_symmExp, hlog,
      symmMatrix_inner_eq_trace, toMatrix_symmExp, Matrix.trace_mul_comm W.toMatrix _,
      Matrix.trace_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith

/-- The conjugate effective domain of `vonNeumannPotential d` is all of `SymmMatrix d`. -/
@[simp] theorem effDom_fenchelConj_vonNeumannPotential (d : ℕ) :
    effDom (fenchelConj (vonNeumannPotential d)) = Set.univ := by
  ext W; simp [fenchelConj_vonNeumannPotential]

/-- The real trace-exponential functional `W ↦ Tr(exp W)` on `SymmMatrix d`. -/
noncomputable def traceExp (d : ℕ) (W : SymmMatrix d) : ℝ := (NormedSpace.exp W.toMatrix).trace

/-- Definitional formula for `traceExp`. -/
theorem traceExp_def (d : ℕ) (W : SymmMatrix d) :
    traceExp d W = (NormedSpace.exp W.toMatrix).trace := (rfl)

/-- Pointwise evaluation of `traceExp`. -/
@[simp, grind =] theorem traceExp_apply (d : ℕ) (W : SymmMatrix d) :
    traceExp d W = (NormedSpace.exp W.toMatrix).trace := (rfl)

/-- The trace-exponential functional `traceExp d` is convex on `SymmMatrix d`. -/
theorem convexOn_traceExp (d : ℕ) : ConvexOn ℝ Set.univ (traceExp d) := by
  have hconj := (isGammaZero_vonNeumannPotential d).fenchelConj.convexOn_toReal
  have heq : (fun W : SymmMatrix d ↦ (fenchelConj (vonNeumannPotential d) W).toReal) =
      traceExp d := by
    ext W; simp [fenchelConj_vonNeumannPotential]
  simpa only [effDom_fenchelConj_vonNeumannPotential, heq] using hconj

section TraceExpGradientAux

open scoped Matrix.Norms.L2Operator

private lemma hasFDerivAt_trace_exp_eval {d : ℕ} (W H : SymmMatrix d) :
    let _ : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.l2OpNormedAlgebraReal
    let _ : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℝ) := TauCeti.normedAlgebraRatOfReal
    (TauCeti.expFDeriv ℝ W.toMatrix H.toMatrix).trace =
      (NormedSpace.exp W.toMatrix * H.toMatrix).trace := by
  dsimp only
  let _ : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℝ) := TauCeti.normedAlgebraRatOfReal
  rw [TauCeti.expFDeriv_apply_eq_integral W.toMatrix H.toMatrix]
  have hi : IntervalIntegrable (fun t : ℝ ↦
      NormedSpace.exp ((1 - t) • W.toMatrix) * H.toMatrix * NormedSpace.exp (t • W.toMatrix))
      volume 0 1 :=
    TauCeti.intervalIntegrable_exp_smul_mul_mul_exp_smul W.toMatrix H.toMatrix W.toMatrix
  let trL : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    (Matrix.traceLinearMap (Fin d) ℝ ℝ).toContinuousLinearMap
  have hcomm := trL.intervalIntegral_comp_comm hi
  change trL (∫ t in (0 : ℝ)..1, _) = _
  rw [← hcomm]
  have hconst : ∀ t : ℝ, trL (NormedSpace.exp ((1 - t) • W.toMatrix) * H.toMatrix *
      NormedSpace.exp (t • W.toMatrix)) = (NormedSpace.exp W.toMatrix * H.toMatrix).trace :=
    fun t ↦ by
      simp only [trL, LinearMap.coe_toContinuousLinearMap', Matrix.traceLinearMap_apply]
      rw [Matrix.trace_mul_cycle, ← NormedSpace.exp_add_smul W.toMatrix t (1 - t), add_sub_cancel,
        one_smul]
  simp_rw [hconst]
  simp [intervalIntegral.integral_const]

private lemma hasGradientAt_traceExp_aux {d : ℕ} (W : SymmMatrix d) :
    HasGradientAt (traceExp d) (symmExp W) W := by
  let _ : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℝ) := TauCeti.normedAlgebraRatOfReal
  rw [hasGradientAt_iff_hasFDerivAt]
  let inc : SymmMatrix d →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    Matrix.SymmFrobenius.toMatrix.toContinuousLinearMap
  let trL : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    (Matrix.traceLinearMap (Fin d) ℝ ℝ).toContinuousLinearMap
  have hexp_fderiv : HasFDerivAt (NormedSpace.exp : Matrix (Fin d) (Fin d) ℝ → _)
      (TauCeti.expFDeriv ℝ W.toMatrix) W.toMatrix :=
    TauCeti.hasFDerivAt_exp (𝕂 := ℝ) W.toMatrix
  have hcomp : HasFDerivAt (traceExp d)
      ((trL.comp (TauCeti.expFDeriv ℝ W.toMatrix)).comp inc) W :=
    (trL.hasFDerivAt.comp W.toMatrix hexp_fderiv).comp W inc.hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext H
  have hL : ((trL.comp (TauCeti.expFDeriv ℝ W.toMatrix)).comp inc) H =
      (TauCeti.expFDeriv ℝ W.toMatrix H.toMatrix).trace := rfl
  have hR : (InnerProductSpace.toDual ℝ (SymmMatrix d) (symmExp W)) H =
      (NormedSpace.exp W.toMatrix * H.toMatrix).trace := by
    rw [InnerProductSpace.toDual_apply_apply, symmMatrix_inner_eq_trace, toMatrix_symmExp]
  rw [hL, hR]
  exact hasFDerivAt_trace_exp_eval W H

private lemma continuousOn_cfc_log_matrix (d : ℕ) :
    ContinuousOn (cfc Real.log : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
      {P | P.PosDef} :=
  (Matrix.contDiffOn_cfc_log (n := Fin d) (𝕜 := ℝ) (k := 1)).continuousOn

end TraceExpGradientAux

/-- **Gradient of `Tr(exp W)` on `SymmMatrix d`:** `∇ (W ↦ Tr(exp W)) W = exp W`. -/
theorem hasGradientAt_traceExp {d : ℕ} (W : SymmMatrix d) :
    HasGradientAt (traceExp d) (symmExp W) W :=
  hasGradientAt_traceExp_aux W

/-- Exact subdifferential of the conjugate of `vonNeumannPotential d`:
`∂h^*(W) = {exp W}` for every `W : SymmMatrix d`. -/
@[simp] theorem subdiff_fenchelConj_vonNeumannPotential {d : ℕ} (W : SymmMatrix d) :
    subdiff (fenchelConj (vonNeumannPotential d)) W = {symmExp W} := by
  have heq : fenchelConj (vonNeumannPotential d) = fun V ↦ (traceExp d V : EReal) := by
    ext V; exact fenchelConj_vonNeumannPotential V
  rw [heq]
  exact subdiff_coe_eq_singleton_of_hasGradientAt (convexOn_traceExp d) (hasGradientAt_traceExp W)

/-- Exact subdifferential of `vonNeumannPotential d` on `pdCone d`:
`∂h(X) = {log X}` for every `X ∈ pdCone d`. -/
theorem subdiff_vonNeumannPotential_of_mem_pdCone {d : ℕ} {X : SymmMatrix d} (hX : X ∈ pdCone d) :
    subdiff (vonNeumannPotential d) X = {symmLog X} := by
  ext W
  rw [(isGammaZero_vonNeumannPotential d).mem_subdiff_iff_mem_subdiff_fenchelConj,
    subdiff_fenchelConj_vonNeumannPotential, mem_singleton_iff, mem_singleton_iff]
  constructor
  · intro hXW
    rw [hXW, symmLog_symmExp]
  · rintro rfl
    exact (symmExp_symmLog hX).symm

private def symmetrizeLinear (d : ℕ) : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] SymmMatrix d where
  toFun A := Matrix.SymmFrobenius.ofIsSymm ((1 / 2 : ℝ) • (A + Aᵀ)) (by
    change ((1 / 2 : ℝ) • (A + Aᵀ))ᵀ = (1 / 2 : ℝ) • (A + Aᵀ)
    rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm])
  map_add' A B := symmMatrix_ext (Matrix.ext fun i j ↦ by
    simp [Matrix.add_apply, Matrix.smul_apply]; ring)
  map_smul' r A := symmMatrix_ext (Matrix.ext fun i j ↦ by
    simp [Matrix.add_apply, Matrix.smul_apply]; ring)

private lemma symmetrizeLinear_of_isSymm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    symmetrizeLinear d A = Matrix.SymmFrobenius.ofIsSymm A hA :=
  symmMatrix_ext (by
    change (1 / 2 : ℝ) • (A + Aᵀ) = A
    rw [hA.eq, ← two_smul ℝ A, smul_smul]; norm_num)

/-- Continuity of `symmLog` on the open positive definite cone `pdCone d`. -/
theorem continuousOn_symmLog (d : ℕ) : ContinuousOn (symmLog (d := d)) (pdCone d) := by
  have hcont_symm : Continuous (symmetrizeLinear d) :=
    (symmetrizeLinear d).continuous_of_finiteDimensional
  have hcomp : ContinuousOn (fun X : SymmMatrix d ↦ symmetrizeLinear d (cfc Real.log X.toMatrix))
      (pdCone d) :=
    hcont_symm.comp_continuousOn ((continuousOn_cfc_log_matrix d).comp
      Matrix.SymmFrobenius.continuous_toMatrix.continuousOn (fun _ hX ↦ mem_pdCone_iff.1 hX))
  refine hcomp.congr fun X _ ↦ ?_
  exact (symmetrizeLinear_of_isSymm _).symm

/-- **Gradient of the von Neumann entropic mirror potential on `pdCone d`:**
for every `X ∈ pdCone d`,
`HasGradientAt (fun Y ↦ (vonNeumannPotential d Y).toReal) (symmLog X) X`. -/
theorem hasGradientAt_vonNeumannPotential_toReal {d : ℕ} {X : SymmMatrix d} (hX : X ∈ pdCone d) :
    HasGradientAt (fun Y : SymmMatrix d ↦ (vonNeumannPotential d Y).toReal) (symmLog X) X := by
  have hcont : ContinuousAt (symmLog (d := d)) X :=
    (continuousOn_symmLog d).continuousAt ((isOpen_pdCone d).mem_nhds hX)
  have hmem : ∀ᶠ Y in 𝓝 X,
      symmLog Y ∈ TauCeti.subdifferential (innerₗ (SymmMatrix d)) (vonNeumannPotential d) Y := by
    filter_upwards [(isOpen_pdCone d).mem_nhds hX] with Y hY
    rw [← subdiff_def, subdiff_vonNeumannPotential_of_mem_pdCone hY]
    exact mem_singleton _
  exact TauCeti.hasGradientAt_toReal_of_continuousAt_subgradient hcont hmem

end VonNeumannPotential

end Papers.arxiv_2606_23198
end
end

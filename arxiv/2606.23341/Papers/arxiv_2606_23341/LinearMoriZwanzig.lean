module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Wang, Peter Benner, Jan Heiland,
   "Partial Observation of Linear Systems with the Mori-Zwanzig Formalism", arXiv:2606.23341,
   https://arxiv.org/abs/2606.23341, DOI: https://doi.org/10.1002/pamm.70222. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Dynamics.Semigroup.Koopman
public import Papers.arxiv_2606_23341.DysonMoriZwanzig
public import TauCeti.Analysis.Matrix.Normed

import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.Inhomogeneous

/-!
# The Mori–Zwanzig Equation for Partitioned Linear Systems

This module formalizes Section 3 of Wang, Benner, and Heiland, *Partial Observation of Linear
Systems with the Mori-Zwanzig Formalism* (`arXiv:2606.23341`, `sections/linear_mz.tex`), deriving
the exact closed-form Mori–Zwanzig (MZ) equation for partitioned affine-linear systems and
finite-dimensional matrix-block systems from the general operator-theoretic formalism in
`Papers.arxiv_2606_23341.DysonMoriZwanzig`:

1. **Partitioned linear systems, coordinate Liouville action, and Zwanzig projections**:
   block-partitioned bounded linear operators `Papers.arxiv_2606_23341.blockLinearCLM`, the
   resolved state-space projection `Papers.arxiv_2606_23341.resolvedProjCLM`, the function-space
   Zwanzig projection `Papers.arxiv_2606_23341.zwanzigProj` (`(P f)(x₁, x₂) = f(x₁, 0)`) and its
   complement `Papers.arxiv_2606_23341.zwanzigOrthProj`, together with `liouvilleOp` evaluations
   on the identity observable and projected coordinate components.
2. **Operator-theoretic MZ derivation on continuous affine observables**: on the Banach space
   `((E₁ × E₂) →L[ℝ] F) × F` of continuous affine observables `ξ ↦ T ξ + c`, the Liouville operator
   `Papers.arxiv_2606_23341.affineLiouvilleCLM` and Zwanzig projection
   `Papers.arxiv_2606_23341.affineProjCLM` plug directly into
   `Papers.arxiv_2606_23341.mzMarkovianOp`, `Papers.arxiv_2606_23341.mzNoiseOp`,
   `Papers.arxiv_2606_23341.mzMemoryKernelOp`, `Papers.arxiv_2606_23341.mzMemoryOp`, and
   `Papers.arxiv_2606_23341.hasDerivAt_eval_exp_smul_gle`. Exact semigroup propagation and
   power-series closure of `(1 - P) * L` yield the closed-form Markovian, orthogonal noise, memory
   kernel `Papers.arxiv_2606_23341.linearMemoryKernel`, and memory terms of the reduced linear MZ
   equation.
3. **Variation of constants, time-dependent forcing, and matrix-block systems**: variation-of-
   constants derivation for the unresolved state (covering continuous time-varying forcing
   `b : ℝ → E₁ × E₂`), continuous linear equivalence `Papers.arxiv_2606_23341.sumFunEquivProd`
   between `ι₁ ⊕ ι₂ → ℝ` and `(ι₁ → ℝ) × (ι₂ → ℝ)`, finite-dimensional block-matrix specializations
   with `Papers.arxiv_2606_23341.linearMemoryKernelMatrix`, global ODE existence/uniqueness, and a
   concrete non-diagonal nonzero `Fin 2 ⊕ Fin 1` witness.

## Main declarations

* `Papers.arxiv_2606_23341.blockLinearCLM`, `Papers.arxiv_2606_23341.resolvedProjCLM`,
  `Papers.arxiv_2606_23341.zwanzigProj`, `Papers.arxiv_2606_23341.zwanzigOrthProj`: partitioned
  linear generator, state-space projection, and Zwanzig coordinate projections with their
  `_def`/`_apply` and idempotence/orthogonality APIs.
* `Papers.arxiv_2606_23341.liouvilleOp_id_affine`,
  `Papers.arxiv_2606_23341.liouvilleOp_id_block`,
  `Papers.arxiv_2606_23341.liouvilleOp_euclidean_coord_affine`,
  `Papers.arxiv_2606_23341.zwanzigProj_liouvilleOp_id_block`,
  `Papers.arxiv_2606_23341.zwanzigOrthProj_liouvilleOp_id_block`: Liouville operator actions on
  affine-linear systems.
* `Papers.arxiv_2606_23341.affineObsFun`, `Papers.arxiv_2606_23341.affineEvalCLM`,
  `Papers.arxiv_2606_23341.affineLiouvilleCLM`, `Papers.arxiv_2606_23341.affineProjCLM`,
  `Papers.arxiv_2606_23341.resolvedCoordObs`: continuous affine observable Banach framework
  linking Section 2 operators to partitioned linear dynamics.
* `Papers.arxiv_2606_23341.affineEvalCLM_exp_smul_affineLiouvilleCLM`,
  `Papers.arxiv_2606_23341.affineEvalCLM_mzMarkovianOp_resolved`,
  `Papers.arxiv_2606_23341.exp_smul_orthLiouville_unresolved`,
  `Papers.arxiv_2606_23341.affineEvalCLM_mzNoiseOp_resolved`,
  `Papers.arxiv_2606_23341.linearMemoryKernel`,
  `Papers.arxiv_2606_23341.affineEvalCLM_mzMemoryOp_resolved`,
  `Papers.arxiv_2606_23341.affineEvalCLM_mzMemoryOp_resolved_split`,
  `Papers.arxiv_2606_23341.hasDerivAt_resolved_linearMZ`,
  `Papers.arxiv_2606_23341.hasDerivAt_resolved_linearMZ_split`: exact Markovian, noise, memory
  kernel, and closed-form MZ equation derived from
  `Papers.arxiv_2606_23341.hasDerivAt_eval_exp_smul_gle`.
* `Papers.arxiv_2606_23341.unresolved_variationOfConstants_timeDep`,
  `Papers.arxiv_2606_23341.hasDerivAt_resolved_linearMZ_timeDep`,
  `Papers.arxiv_2606_23341.existsUnique_affineLinearODE_prod`,
  `Papers.arxiv_2606_23341.existsUnique_timeDepLinearODE_prod`: variation-of-constants derivation,
  time-dependent forcing extension, and existence/uniqueness on product Banach spaces.
* `Papers.arxiv_2606_23341.sumFunEquivProd`, `Papers.arxiv_2606_23341.linearMemoryKernelMatrix`,
  `Papers.arxiv_2606_23341.existsUnique_affineLinearODE_matrix`,
  `Papers.arxiv_2606_23341.existsUnique_timeDepLinearODE_matrix`,
  `Papers.arxiv_2606_23341.hasDerivAt_resolved_matrixMZ`,
  `Papers.arxiv_2606_23341.hasDerivAt_resolved_matrixMZ_split`,
  `Papers.arxiv_2606_23341.hasDerivAt_resolved_matrixMZ_timeDep`: matrix-block specializations
  over finite sum index types `ι₁ ⊕ ι₂`.
* `Papers.arxiv_2606_23341.witnessBlockMatrix`, `Papers.arxiv_2606_23341.witnessBlockForcing`,
  `Papers.arxiv_2606_23341.hasDerivAt_witnessBlockMatrix_resolved`: non-degenerate witness with
  all four blocks and both forcing blocks nonzero.

## Source correspondence

- Specification file: `sections/linear_mz.tex`.
- Partitioned linear system `\label{eq:linear_full}`, `\label{eq:linear_block_system}`
  (`sections/linear_mz.tex:8-20`): `Papers.arxiv_2606_23341.blockLinearCLM`,
  `Papers.arxiv_2606_23341.existsUnique_affineLinearODE_prod`,
  `Papers.arxiv_2606_23341.existsUnique_affineLinearODE_matrix`.
- Liouville action `\label{eq:Lid_linear}` and coordinate formula
  (`sections/linear_mz.tex:33-44, 68-73`): `Papers.arxiv_2606_23341.liouvilleOp_id_affine`,
  `Papers.arxiv_2606_23341.liouvilleOp_id_block`,
  `Papers.arxiv_2606_23341.liouvilleOp_euclidean_coord_affine`.
- Zwanzig coordinate projection `\label{eq:linear_projection}` and projected generators
  (`sections/linear_mz.tex:53-56, 78-112`): `Papers.arxiv_2606_23341.zwanzigProj`,
  `Papers.arxiv_2606_23341.zwanzigOrthProj`,
  `Papers.arxiv_2606_23341.zwanzigProj_liouvilleOp_id_block`,
  `Papers.arxiv_2606_23341.zwanzigOrthProj_liouvilleOp_id_block`.
- `\label{eq:MZ_General}` Markovian, noise, and memory derivations
  (`sections/linear_mz.tex:58-63, 135-382`):
  `Papers.arxiv_2606_23341.affineEvalCLM_mzMarkovianOp_resolved`,
  `Papers.arxiv_2606_23341.one_sub_affineProj_mul_affineLiouville_resolved`,
  `Papers.arxiv_2606_23341.pow_orthLiouville_unresolved`,
  `Papers.arxiv_2606_23341.exp_smul_orthLiouville_unresolved`,
  `Papers.arxiv_2606_23341.affineEvalCLM_mzNoiseOp_resolved`,
  `Papers.arxiv_2606_23341.fderiv_noiseObs_resolved`,
  `Papers.arxiv_2606_23341.liouvilleOp_noiseObs_resolved`,
  `Papers.arxiv_2606_23341.zwanzigProj_liouvilleOp_noiseObs_resolved`,
  `Papers.arxiv_2606_23341.affineEvalCLM_mzMemoryOp_resolved`,
  `Papers.arxiv_2606_23341.affineEvalCLM_mzMemoryOp_resolved_split`.
- `\label{eq:linear_MZ_final}`, and `\label{eq:linear_memory_kernel}`
  (`sections/linear_mz.tex:387-426`): `Papers.arxiv_2606_23341.linearMemoryKernel`,
  `Papers.arxiv_2606_23341.hasDerivAt_resolved_linearMZ`,
  `Papers.arxiv_2606_23341.hasDerivAt_resolved_linearMZ_split`,
  `Papers.arxiv_2606_23341.linearMemoryKernelMatrix`,
  `Papers.arxiv_2606_23341.hasDerivAt_resolved_matrixMZ`,
  `Papers.arxiv_2606_23341.hasDerivAt_resolved_matrixMZ_split`.
- Variation-of-constants remark (`sections/linear_mz.tex:430-436`):
  `Papers.arxiv_2606_23341.unresolved_variationOfConstants_timeDep`,
  `Papers.arxiv_2606_23341.hasDerivAt_resolved_linearMZ_timeDep`,
  `Papers.arxiv_2606_23341.hasDerivAt_resolved_matrixMZ_timeDep`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_23341

open Filter MeasureTheory Set intervalIntegral
open scoped Matrix Topology

/-! ### 1. Block Linear Operators, Liouville Actions, and Zwanzig Projections -/

section BlockOperators

/-- Canonical state-space projection `(x₁, x₂) ↦ (x₁, 0)` onto the resolved component in
`E₁ × E₂`. -/
def resolvedProjCLM (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] : (E₁ × E₂) →L[ℝ] (E₁ × E₂) :=
  (ContinuousLinearMap.inl ℝ E₁ E₂).comp (ContinuousLinearMap.fst ℝ E₁ E₂)

section

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- Continuous block linear operator `[[A₁₁, A₁₂], [A₂₁, A₂₂]]` on `E₁ × E₂`. -/
def blockLinearCLM (A₁₁ : E₁ →L[ℝ] E₁) (A₁₂ : E₂ →L[ℝ] E₁)
    (A₂₁ : E₁ →L[ℝ] E₂) (A₂₂ : E₂ →L[ℝ] E₂) : (E₁ × E₂) →L[ℝ] (E₁ × E₂) :=
  ContinuousLinearMap.prod
    (A₁₁.comp (ContinuousLinearMap.fst ℝ E₁ E₂) + A₁₂.comp (ContinuousLinearMap.snd ℝ E₁ E₂))
    (A₂₁.comp (ContinuousLinearMap.fst ℝ E₁ E₂) + A₂₂.comp (ContinuousLinearMap.snd ℝ E₁ E₂))

/-- Function-level definitional equality for `Papers.arxiv_2606_23341.blockLinearCLM`. -/
theorem blockLinearCLM_def (A₁₁ : E₁ →L[ℝ] E₁) (A₁₂ : E₂ →L[ℝ] E₁)
    (A₂₁ : E₁ →L[ℝ] E₂) (A₂₂ : E₂ →L[ℝ] E₂) :
    blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂ =
      ContinuousLinearMap.prod
        (A₁₁.comp (ContinuousLinearMap.fst ℝ E₁ E₂) + A₁₂.comp (ContinuousLinearMap.snd ℝ E₁ E₂))
        (A₂₁.comp (ContinuousLinearMap.fst ℝ E₁ E₂) + A₂₂.comp (ContinuousLinearMap.snd ℝ E₁ E₂)) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_23341.blockLinearCLM` on `(x₁, x₂) : E₁ × E₂`. -/
@[simp, grind =]
theorem blockLinearCLM_apply (A₁₁ : E₁ →L[ℝ] E₁) (A₁₂ : E₂ →L[ℝ] E₁)
    (A₂₁ : E₁ →L[ℝ] E₂) (A₂₂ : E₂ →L[ℝ] E₂) (x : E₁ × E₂) :
    blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂ x = (A₁₁ x.1 + A₁₂ x.2, A₂₁ x.1 + A₂₂ x.2) :=
  rfl

/-- First block component of `Papers.arxiv_2606_23341.blockLinearCLM`. -/
theorem blockLinearCLM_fst (A₁₁ : E₁ →L[ℝ] E₁) (A₁₂ : E₂ →L[ℝ] E₁)
    (A₂₁ : E₁ →L[ℝ] E₂) (A₂₂ : E₂ →L[ℝ] E₂) :
    (ContinuousLinearMap.fst ℝ E₁ E₂).comp (blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂) =
      A₁₁.comp (ContinuousLinearMap.fst ℝ E₁ E₂) + A₁₂.comp (ContinuousLinearMap.snd ℝ E₁ E₂) := by
  ext x <;> rfl

/-- Second block component of `Papers.arxiv_2606_23341.blockLinearCLM`. -/
theorem blockLinearCLM_snd (A₁₁ : E₁ →L[ℝ] E₁) (A₁₂ : E₂ →L[ℝ] E₁)
    (A₂₁ : E₁ →L[ℝ] E₂) (A₂₂ : E₂ →L[ℝ] E₂) :
    (ContinuousLinearMap.snd ℝ E₁ E₂).comp (blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂) =
      A₂₁.comp (ContinuousLinearMap.fst ℝ E₁ E₂) + A₂₂.comp (ContinuousLinearMap.snd ℝ E₁ E₂) := by
  ext x <;> rfl

/-- Definitional equality for `Papers.arxiv_2606_23341.resolvedProjCLM`. -/
theorem resolvedProjCLM_def :
    resolvedProjCLM E₁ E₂ =
      (ContinuousLinearMap.inl ℝ E₁ E₂).comp (ContinuousLinearMap.fst ℝ E₁ E₂) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_23341.resolvedProjCLM`:
`resolvedProjCLM E₁ E₂ x = (x.1, 0)`. -/
@[simp, grind =]
theorem resolvedProjCLM_apply (x : E₁ × E₂) :
    resolvedProjCLM E₁ E₂ x = (x.1, 0) :=
  rfl

/-- `Papers.arxiv_2606_23341.resolvedProjCLM E₁ E₂` is idempotent. -/
theorem isIdempotentElem_resolvedProjCLM : IsIdempotentElem (resolvedProjCLM E₁ E₂) := by
  ext x <;> rfl

/-- Action of the complementary projection `1 - resolvedProjCLM E₁ E₂` on `(x₁, x₂)`. -/
theorem one_sub_resolvedProjCLM_apply (x : E₁ × E₂) :
    (1 - resolvedProjCLM E₁ E₂) x = (0, x.2) := by
  ext <;> simp

end

section ZwanzigProj

variable {E₁ E₂ F : Type*} [Zero E₂]

/-- Zwanzig projection operator `(P f)(x₁, x₂) = f(x₁, 0)` on observables `f : E₁ × E₂ → F`. -/
def zwanzigProj (f : E₁ × E₂ → F) (x : E₁ × E₂) : F :=
  f (x.1, 0)

/-- Function-level definitional equality for `Papers.arxiv_2606_23341.zwanzigProj`. -/
theorem zwanzigProj_def (f : E₁ × E₂ → F) :
    zwanzigProj f = fun x ↦ f (x.1, 0) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_23341.zwanzigProj`. -/
@[simp, grind =]
theorem zwanzigProj_apply (f : E₁ × E₂ → F) (x : E₁ × E₂) :
    zwanzigProj f x = f (x.1, 0) :=
  rfl

/-- Idempotence of `Papers.arxiv_2606_23341.zwanzigProj`: `P (P f) = P f`. -/
theorem zwanzigProj_idem (f : E₁ × E₂ → F) :
    zwanzigProj (zwanzigProj f) = zwanzigProj f :=
  rfl

/-- Complementary Zwanzig projection `(Q f)(x₁, x₂) = f(x₁, x₂) - f(x₁, 0)`. -/
def zwanzigOrthProj [Sub F] (f : E₁ × E₂ → F) (x : E₁ × E₂) : F :=
  f x - f (x.1, 0)

variable [AddCommGroup F]

/-- Function-level definitional equality for `Papers.arxiv_2606_23341.zwanzigOrthProj`. -/
theorem zwanzigOrthProj_def (f : E₁ × E₂ → F) :
    zwanzigOrthProj f = fun x ↦ f x - f (x.1, 0) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_23341.zwanzigOrthProj`. -/
@[simp, grind =]
theorem zwanzigOrthProj_apply (f : E₁ × E₂ → F) (x : E₁ × E₂) :
    zwanzigOrthProj f x = f x - f (x.1, 0) :=
  rfl

/-- Idempotence of `Papers.arxiv_2606_23341.zwanzigOrthProj`: `Q (Q f) = Q f`. -/
theorem zwanzigOrthProj_idem (f : E₁ × E₂ → F) :
    zwanzigOrthProj (zwanzigOrthProj f) = zwanzigOrthProj f := by
  ext x
  simp [zwanzigOrthProj_apply]

/-- Orthogonality `P (Q f) = 0`. -/
theorem zwanzigProj_zwanzigOrthProj (f : E₁ × E₂ → F) :
    zwanzigProj (zwanzigOrthProj f) = 0 := by
  ext x
  simp [zwanzigProj_apply, zwanzigOrthProj_apply]

/-- Orthogonality `Q (P f) = 0`. -/
theorem zwanzigOrthProj_zwanzigProj (f : E₁ × E₂ → F) :
    zwanzigOrthProj (zwanzigProj f) = 0 := by
  ext x
  simp [zwanzigProj_apply, zwanzigOrthProj_apply]

/-- Partition of unity `P f + Q f = f`. -/
theorem zwanzigProj_add_zwanzigOrthProj (f : E₁ × E₂ → F) :
    zwanzigProj f + zwanzigOrthProj f = f := by
  ext x
  simp [zwanzigProj_apply, zwanzigOrthProj_apply]

end ZwanzigProj

/-- **Action of the affine-linear Liouville operator on the identity observable.**
`L (id)(ξ) = A ξ + b`. -/
theorem liouvilleOp_id_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (b ξ : E) :
    liouvilleOp (fun y ↦ A y + b) id ξ = A ξ + b := by
  have hid : (id : E → E) = ContinuousLinearMap.id ℝ E := rfl
  rw [liouvilleOp_apply, hid, (ContinuousLinearMap.id ℝ E).hasFDerivAt.fderiv,
    ContinuousLinearMap.id_apply]

section BlockLiouville

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- **Block form of `L (id)`** on `(x₁, x₂) : E₁ × E₂`. -/
theorem liouvilleOp_id_block (A₁₁ : E₁ →L[ℝ] E₁) (A₁₂ : E₂ →L[ℝ] E₁)
    (A₂₁ : E₁ →L[ℝ] E₂) (A₂₂ : E₂ →L[ℝ] E₂) (b₁ : E₁) (b₂ : E₂) (x : E₁ × E₂) :
    liouvilleOp (fun y ↦ blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂ y + (b₁, b₂)) id x =
      (A₁₁ x.1 + A₁₂ x.2 + b₁, A₂₁ x.1 + A₂₂ x.2 + b₂) := by
  rw [liouvilleOp_id_affine, blockLinearCLM_apply]
  rfl

/-- **Projected Liouville action on `id`**: `P L (id)(x₁, x₂) = (A₁₁ x₁ + b₁, A₂₁ x₁ + b₂)`. -/
theorem zwanzigProj_liouvilleOp_id_block (A₁₁ : E₁ →L[ℝ] E₁) (A₁₂ : E₂ →L[ℝ] E₁)
    (A₂₁ : E₁ →L[ℝ] E₂) (A₂₂ : E₂ →L[ℝ] E₂) (b₁ : E₁) (b₂ : E₂) (x : E₁ × E₂) :
    zwanzigProj (liouvilleOp (fun y ↦ blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂ y + (b₁, b₂)) id) x =
      (A₁₁ x.1 + b₁, A₂₁ x.1 + b₂) := by
  rw [zwanzigProj_apply, liouvilleOp_id_block]
  simp

/-- **Orthogonally projected Liouville action on `id`**:
`Q L (id)(x₁, x₂) = (A₁₂ x₂, A₂₂ x₂)`. -/
theorem zwanzigOrthProj_liouvilleOp_id_block (A₁₁ : E₁ →L[ℝ] E₁) (A₁₂ : E₂ →L[ℝ] E₁)
    (A₂₁ : E₁ →L[ℝ] E₂) (A₂₂ : E₂ →L[ℝ] E₂) (b₁ : E₁) (b₂ : E₂) (x : E₁ × E₂) :
    zwanzigOrthProj (liouvilleOp (fun y ↦ blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂ y + (b₁, b₂)) id) x =
      (A₁₂ x.2, A₂₂ x.2) := by
  rw [zwanzigOrthProj_apply, liouvilleOp_id_block, liouvilleOp_id_block]
  ext <;> simp

end BlockLiouville

/-- **Euclidean coordinate-derivative formula for affine-linear systems**: for the `i`-th
coordinate observable `ψᵢ(ξ) = ξ i` on `ℝⁿ`, `L ψᵢ(x) = (A *ᵥ x + b) i`. -/
theorem liouvilleOp_euclidean_coord_affine {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    liouvilleOp
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (WithLp.equiv 2 (Fin n → ℝ)).symm (A *ᵥ ξ.ofLp + b))
      (fun ξ ↦ ξ i) x = (A *ᵥ x.ofLp + b) i := by
  let p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  have heq : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ξ i) = p := rfl
  have hproj : DifferentiableAt ℝ (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ξ i) x := by
    rw [heq]
    exact p.differentiableAt
  rw [liouvilleOp_euclidean_eq_sum hproj]
  have hfderiv : ∀ k : Fin n,
      fderiv ℝ (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ξ i) x (EuclideanSpace.single k 1) =
        if k = i then 1 else 0 := fun k ↦ by
    rw [heq, p.hasFDerivAt.fderiv]
    dsimp only [p]
    simp only [EuclideanSpace.coe_proj, PiLp.single_apply]
    by_cases h : i = k <;> simp [h, eq_comm]
  simp_rw [hfderiv]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

end BlockOperators

/-! ### 2. Continuous Affine Observable Framework and Mori–Zwanzig Derivation -/

section AffineObservables

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Observable function `ξ ↦ T ξ + c` represented by an element `(T, c) : (E →L[ℝ] F) × F`. -/
def affineObsFun (g : (E →L[ℝ] F) × F) (ξ : E) : F :=
  g.1 ξ + g.2

/-- Function-level definitional equality for `Papers.arxiv_2606_23341.affineObsFun`. -/
theorem affineObsFun_def (g : (E →L[ℝ] F) × F) :
    affineObsFun g = fun ξ ↦ g.1 ξ + g.2 :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_23341.affineObsFun`. -/
@[simp, grind =]
theorem affineObsFun_apply (g : (E →L[ℝ] F) × F) (ξ : E) :
    affineObsFun g ξ = g.1 ξ + g.2 :=
  rfl

/-- Continuous linear evaluation functional `(T, c) ↦ T ξ + c` on continuous affine observables. -/
def affineEvalCLM (ξ : E) : ((E →L[ℝ] F) × F) →L[ℝ] F :=
  (ContinuousLinearMap.apply ℝ F ξ).comp (ContinuousLinearMap.fst ℝ (E →L[ℝ] F) F) +
    ContinuousLinearMap.snd ℝ (E →L[ℝ] F) F

/-- Function-level definitional equality for `Papers.arxiv_2606_23341.affineEvalCLM`. -/
theorem affineEvalCLM_def (ξ : E) :
    affineEvalCLM (F := F) ξ =
      (ContinuousLinearMap.apply ℝ F ξ).comp (ContinuousLinearMap.fst ℝ (E →L[ℝ] F) F) +
        ContinuousLinearMap.snd ℝ (E →L[ℝ] F) F :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_23341.affineEvalCLM`:
`affineEvalCLM ξ g = g.1 ξ + g.2`. -/
@[simp, grind =]
theorem affineEvalCLM_apply (ξ : E) (g : (E →L[ℝ] F) × F) :
    affineEvalCLM ξ g = g.1 ξ + g.2 :=
  rfl

/-- Bounded linear Liouville operator acting on continuous affine observables `(T, c)`:
`L (T, c) = (T ∘ A, T b)`. -/
def affineLiouvilleCLM (A : E →L[ℝ] E) (b : E) :
    ((E →L[ℝ] F) × F) →L[ℝ] ((E →L[ℝ] F) × F) :=
  ContinuousLinearMap.prod
    (((ContinuousLinearMap.compL ℝ E E F).flip A).comp
      (ContinuousLinearMap.fst ℝ (E →L[ℝ] F) F))
    ((ContinuousLinearMap.apply ℝ F b).comp (ContinuousLinearMap.fst ℝ (E →L[ℝ] F) F))

/-- Definitional equality for `Papers.arxiv_2606_23341.affineLiouvilleCLM`. -/
theorem affineLiouvilleCLM_def (A : E →L[ℝ] E) (b : E) :
    affineLiouvilleCLM (F := F) A b =
      ContinuousLinearMap.prod
        (((ContinuousLinearMap.compL ℝ E E F).flip A).comp
          (ContinuousLinearMap.fst ℝ (E →L[ℝ] F) F))
        ((ContinuousLinearMap.apply ℝ F b).comp (ContinuousLinearMap.fst ℝ (E →L[ℝ] F) F)) :=
  rfl

/-- Pointwise action of `Papers.arxiv_2606_23341.affineLiouvilleCLM`:
`affineLiouvilleCLM A b (T, c) = (T.comp A, T b)`. -/
@[simp, grind =]
theorem affineLiouvilleCLM_apply (A : E →L[ℝ] E) (b : E) (g : (E →L[ℝ] F) × F) :
    affineLiouvilleCLM A b g = (g.1.comp A, g.1 b) :=
  rfl

/-- `Papers.arxiv_2606_23341.affineLiouvilleCLM` coincides pointwise with the geometric
`Papers.arxiv_2606_23341.liouvilleOp` of the affine vector field `y ↦ A y + b`. -/
theorem affineEvalCLM_affineLiouvilleCLM (A : E →L[ℝ] E) (b : E) (g : (E →L[ℝ] F) × F)
    (ξ : E) :
    affineEvalCLM ξ (affineLiouvilleCLM A b g) =
      liouvilleOp (fun y ↦ A y + b) (affineObsFun g) ξ := by
  have hfderiv : HasFDerivAt (affineObsFun g) g.1 ξ := by
    simpa only [affineObsFun_def] using g.1.hasFDerivAt.add_const g.2
  rw [affineEvalCLM_apply, affineLiouvilleCLM_apply, liouvilleOp_apply, hfderiv.fderiv,
    ContinuousLinearMap.comp_apply, map_add]

/-- Bounded projection operator `(T, c) ↦ (T ∘ π, c)` on continuous affine observables. -/
def affineProjCLM (π : E →L[ℝ] E) : ((E →L[ℝ] F) × F) →L[ℝ] ((E →L[ℝ] F) × F) :=
  ContinuousLinearMap.prod
    (((ContinuousLinearMap.compL ℝ E E F).flip π).comp
      (ContinuousLinearMap.fst ℝ (E →L[ℝ] F) F))
    (ContinuousLinearMap.snd ℝ (E →L[ℝ] F) F)

/-- Definitional equality for `Papers.arxiv_2606_23341.affineProjCLM`. -/
theorem affineProjCLM_def (π : E →L[ℝ] E) :
    affineProjCLM (F := F) π =
      ContinuousLinearMap.prod
        (((ContinuousLinearMap.compL ℝ E E F).flip π).comp
          (ContinuousLinearMap.fst ℝ (E →L[ℝ] F) F))
        (ContinuousLinearMap.snd ℝ (E →L[ℝ] F) F) :=
  rfl

/-- Pointwise action of `Papers.arxiv_2606_23341.affineProjCLM`:
`affineProjCLM π (T, c) = (T.comp π, c)`. -/
@[simp, grind =]
theorem affineProjCLM_apply (π : E →L[ℝ] E) (g : (E →L[ℝ] F) × F) :
    affineProjCLM π g = (g.1.comp π, g.2) :=
  rfl

/-- Action of `1 - affineProjCLM π`: `((1 - affineProjCLM π) (T, c)) = (T - T.comp π, 0)`. -/
theorem one_sub_affineProjCLM_apply (π : E →L[ℝ] E) (g : (E →L[ℝ] F) × F) :
    ((1 - affineProjCLM π : ((E →L[ℝ] F) × F) →L[ℝ] ((E →L[ℝ] F) × F)) g) =
      (g.1 - g.1.comp π, 0) := by
  ext <;> simp

/-- `Papers.arxiv_2606_23341.affineProjCLM π` is idempotent whenever `π` is idempotent. -/
theorem isIdempotentElem_affineProjCLM {π : E →L[ℝ] E} (hπ : IsIdempotentElem π) :
    IsIdempotentElem (affineProjCLM (F := F) π) := by
  rw [IsIdempotentElem]
  exact ContinuousLinearMap.ext fun g ↦ by
    have hπ' : π.comp π = π := hπ
    simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc, hπ']

/-- **Exact Koopman propagation on continuous affine observables.** If `x : ℝ → E` solves
`x'(τ) = A (x τ) + b` with `x 0 = x₀`, then for every `t : ℝ` and continuous affine observable
`g = (T, c)`, `(exp (t • affineLiouvilleCLM A b) g)(x₀) = T (x t) + c`. -/
theorem affineEvalCLM_exp_smul_affineLiouvilleCLM [CompleteSpace F] {A : E →L[ℝ] E} {b x₀ : E}
    {x : ℝ → E} (hx0 : x 0 = x₀) (hx : ∀ τ, HasDerivAt x (A (x τ) + b) τ)
    (g : (E →L[ℝ] F) × F) (t : ℝ) :
    affineEvalCLM x₀ (NormedSpace.exp (t • affineLiouvilleCLM A b) g) =
      affineObsFun g (x t) := by
  let L : ((E →L[ℝ] F) × F) →L[ℝ] ((E →L[ℝ] F) × F) := affineLiouvilleCLM A b
  let Eop : ℝ → ((E →L[ℝ] F) × F) := fun s ↦ NormedSpace.exp ((t - s) • L) g
  let φ₁ : ℝ → F := fun s ↦ (Eop s).1 (x s)
  let φ₂ : ℝ → F := fun s ↦ (Eop s).2
  have hEop : ∀ s : ℝ, HasDerivAt Eop (-L (Eop s)) s := fun s ↦ by
    have hcomp := (hasDerivAt_exp_smul_const' L (t - s)).scomp s
      ((hasDerivAt_const s t).sub (hasDerivAt_id s))
    have hcomp' : HasDerivAt (fun τ ↦ NormedSpace.exp ((t - τ) • L))
        (-(L * NormedSpace.exp ((t - s) • L))) s := by
      change HasDerivAt (fun τ ↦ NormedSpace.exp ((t - τ) • L))
        ((0 - 1 : ℝ) • (L * NormedSpace.exp ((t - s) • L))) s at hcomp
      exact hcomp.congr_deriv (by simp)
    have hclm : HasDerivAt Eop (-L (Eop s)) s :=
      (hcomp'.clm_apply (hasDerivAt_const s g)).congr_deriv (by
        simp [L, Eop, ContinuousLinearMap.mul_def])
    exact hclm
  have hφ₁ : ∀ s : ℝ, HasDerivAt φ₁ ((-(L (Eop s))).1 (x s) + (Eop s).1 (A (x s) + b)) s :=
    fun s ↦ by
      have h1 : HasDerivAt (fun τ ↦ (Eop τ).1) (-(L (Eop s))).1 s :=
        (ContinuousLinearMap.fst ℝ (E →L[ℝ] F) F).hasFDerivAt.comp_hasDerivAt s (hEop s)
      exact h1.clm_apply (hx s)
  have hφ₂ : ∀ s : ℝ, HasDerivAt φ₂ (-(L (Eop s))).2 s := fun s ↦
    (ContinuousLinearMap.snd ℝ (E →L[ℝ] F) F).hasFDerivAt.comp_hasDerivAt s (hEop s)
  have hzero : ∀ s : ℝ, HasDerivAt (fun τ ↦ φ₁ τ + φ₂ τ) 0 s := fun s ↦ by
    refine ((hφ₁ s).add (hφ₂ s)).congr_deriv ?_
    simp only [L, affineLiouvilleCLM_apply, Prod.fst_neg, Prod.snd_neg, neg_apply,
      ContinuousLinearMap.comp_apply, map_add]
    abel
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hzero s).differentiableAt) (fun s ↦ (hzero s).deriv) t 0
  have hval0 : φ₁ 0 + φ₂ 0 = affineEvalCLM x₀ (NormedSpace.exp (t • L) g) := by
    simp [φ₁, φ₂, Eop, hx0, L]
  have hvalt : φ₁ t + φ₂ t = affineObsFun g (x t) := by
    simp [φ₁, φ₂, Eop]
  exact (hval0.symm.trans hconst.symm).trans hvalt

end

section ResolvedObs

variable {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise identification between
`Papers.arxiv_2606_23341.affineProjCLM (resolvedProjCLM E₁ E₂)` and
`Papers.arxiv_2606_23341.zwanzigProj`. -/
theorem affineEvalCLM_affineProjCLM_resolved (g : ((E₁ × E₂) →L[ℝ] F) × F) (x : E₁ × E₂) :
    affineEvalCLM x (affineProjCLM (resolvedProjCLM E₁ E₂) g) =
      zwanzigProj (affineObsFun g) x := by
  simp [affineEvalCLM_apply, affineProjCLM_apply, zwanzigProj_apply, resolvedProjCLM_apply,
    affineObsFun_apply]

/-- Pointwise identification between `1 - affineProjCLM (resolvedProjCLM E₁ E₂)` and
`Papers.arxiv_2606_23341.zwanzigOrthProj`. -/
theorem affineEvalCLM_one_sub_affineProjCLM_resolved (g : ((E₁ × E₂) →L[ℝ] F) × F)
    (x : E₁ × E₂) :
    affineEvalCLM x
        ((1 - affineProjCLM (resolvedProjCLM E₁ E₂) :
          (((E₁ × E₂) →L[ℝ] F) × F) →L[ℝ] (((E₁ × E₂) →L[ℝ] F) × F)) g) =
      zwanzigOrthProj (affineObsFun g) x := by
  rw [affineEvalCLM_apply, one_sub_affineProjCLM_apply]
  simp [zwanzigOrthProj_apply]

end ResolvedObs

/-- Canonical resolved coordinate observable `ψ₀(ξ₁, ξ₂) = ξ₁` inside
`((E₁ × E₂) →L[ℝ] E₁) × E₁`. -/
def resolvedCoordObs (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] : ((E₁ × E₂) →L[ℝ] E₁) × E₁ :=
  (ContinuousLinearMap.fst ℝ E₁ E₂, 0)

section ResolvedCoord

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- Definitional equality for `Papers.arxiv_2606_23341.resolvedCoordObs`. -/
theorem resolvedCoordObs_def :
    resolvedCoordObs E₁ E₂ = (ContinuousLinearMap.fst ℝ E₁ E₂, (0 : E₁)) :=
  rfl

/-- Evaluation of `Papers.arxiv_2606_23341.resolvedCoordObs` at `x : E₁ × E₂` equals `x.1`. -/
theorem affineEvalCLM_resolvedCoordObs (x : E₁ × E₂) :
    affineEvalCLM x (resolvedCoordObs E₁ E₂) = x.1 := by
  simp [resolvedCoordObs_def]

/-- Function realization: `affineObsFun (resolvedCoordObs E₁ E₂) x = x.1`. -/
theorem affineObsFun_resolvedCoordObs (x : E₁ × E₂) :
    affineObsFun (resolvedCoordObs E₁ E₂) x = x.1 := by
  simp [resolvedCoordObs_def]

end ResolvedCoord

end AffineObservables

/-! ### 3. Derivation of Markovian, Noise, Memory Kernel, and Resolved Linear MZ Equations -/

section LinearMZDerivation

section AlgebraicParts

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  (A₁₁ : E₁ →L[ℝ] E₁) (A₁₂ : E₂ →L[ℝ] E₁)
  (A₂₁ : E₁ →L[ℝ] E₂) (A₂₂ : E₂ →L[ℝ] E₂) (b₁ : E₁) (b₂ : E₂)

/-- Projected generator applied to the resolved coordinate observable:
`(P * L) ψ₀ = (A₁₁ ∘ fst, b₁)`, i.e., `m₁(x) = A₁₁ x₁ + b₁`. -/
theorem affineProj_mul_affineLiouville_resolved :
    (affineProjCLM (F := E₁) (resolvedProjCLM E₁ E₂) *
      affineLiouvilleCLM (F := E₁) (blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂) (b₁, b₂))
      (resolvedCoordObs E₁ E₂) =
      (A₁₁.comp (ContinuousLinearMap.fst ℝ E₁ E₂), b₁) := by
  ext x <;> simp [ContinuousLinearMap.mul_def, resolvedCoordObs_def]

/-- Orthogonal projection times generator on the resolved coordinate observable:
`((1 - P) * L) ψ₀ = (A₁₂ ∘ snd, 0)`. Notice the forcing term `b₁` cancels exactly. -/
theorem one_sub_affineProj_mul_affineLiouville_resolved :
    ((1 - affineProjCLM (F := E₁) (resolvedProjCLM E₁ E₂) :
        (((E₁ × E₂) →L[ℝ] E₁) × E₁) →L[ℝ] (((E₁ × E₂) →L[ℝ] E₁) × E₁)) *
      affineLiouvilleCLM (F := E₁) (blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂) (b₁, b₂))
      (resolvedCoordObs E₁ E₂) =
      (A₁₂.comp (ContinuousLinearMap.snd ℝ E₁ E₂), 0) := by
  ext x <;> simp [ContinuousLinearMap.mul_def, resolvedCoordObs_def]

/-- Action of `(1 - P) * L` on an arbitrary linear observable `x ↦ B x₂` depending only on the
unresolved coordinate: `((1 - P) * L) (B ∘ snd, 0) = ((B ∘ A₂₂) ∘ snd, 0)`. -/
theorem one_sub_affineProj_mul_affineLiouville_unresolved {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (B : E₂ →L[ℝ] F) :
    ((1 - affineProjCLM (F := F) (resolvedProjCLM E₁ E₂) :
        (((E₁ × E₂) →L[ℝ] F) × F) →L[ℝ] (((E₁ × E₂) →L[ℝ] F) × F)) *
      affineLiouvilleCLM (F := F) (blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂) (b₁, b₂))
      (B.comp (ContinuousLinearMap.snd ℝ E₁ E₂), 0) =
      ((B.comp A₂₂).comp (ContinuousLinearMap.snd ℝ E₁ E₂), 0) := by
  ext x <;> simp [ContinuousLinearMap.mul_def]

/-- Iterated action of `Q L = (1 - P) * L` on `g(x) = B x₂`:
`(Q L)ⁿ (B ∘ snd, 0) = ((B ∘ A₂₂ⁿ) ∘ snd, 0)`. -/
theorem pow_orthLiouville_unresolved {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E₂ →L[ℝ] F) (n : ℕ) :
    (((1 - affineProjCLM (F := F) (resolvedProjCLM E₁ E₂) :
          (((E₁ × E₂) →L[ℝ] F) × F) →L[ℝ] (((E₁ × E₂) →L[ℝ] F) × F)) *
        affineLiouvilleCLM (F := F) (blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂) (b₁, b₂)) ^ n)
      (B.comp (ContinuousLinearMap.snd ℝ E₁ E₂), 0) =
      ((B.comp (A₂₂ ^ n)).comp (ContinuousLinearMap.snd ℝ E₁ E₂), 0) := by
  induction n generalizing B with
  | zero =>
    rw [pow_zero, pow_zero, one_apply_eq_self, ContinuousLinearMap.one_def,
      ContinuousLinearMap.comp_id]
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
      one_sub_affineProj_mul_affineLiouville_unresolved]
    rfl

end AlgebraicParts

section MemoryKernel

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- **Memory kernel operator** `K(s) = A₁₂ ∘ exp (s • A₂₂) ∘ A₂₁ : E₁ →L[ℝ] E₁`. -/
def linearMemoryKernel (A₁₂ : E₂ →L[ℝ] E₁) (A₂₁ : E₁ →L[ℝ] E₂) (A₂₂ : E₂ →L[ℝ] E₂)
    (s : ℝ) : E₁ →L[ℝ] E₁ :=
  A₁₂.comp ((NormedSpace.exp (s • A₂₂)).comp A₂₁)

/-- Definitional equality for `Papers.arxiv_2606_23341.linearMemoryKernel`. -/
theorem linearMemoryKernel_def (A₁₂ : E₂ →L[ℝ] E₁) (A₂₁ : E₁ →L[ℝ] E₂) (A₂₂ : E₂ →L[ℝ] E₂) :
    linearMemoryKernel A₁₂ A₂₁ A₂₂ =
      fun s ↦ A₁₂.comp ((NormedSpace.exp (s • A₂₂)).comp A₂₁) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_23341.linearMemoryKernel`:
`linearMemoryKernel A₁₂ A₂₁ A₂₂ s v = A₁₂ (exp (s • A₂₂) (A₂₁ v))`. -/
@[simp, grind =]
theorem linearMemoryKernel_apply (A₁₂ : E₂ →L[ℝ] E₁) (A₂₁ : E₁ →L[ℝ] E₂) (A₂₂ : E₂ →L[ℝ] E₂)
    (s : ℝ) (v : E₁) :
    linearMemoryKernel A₁₂ A₂₁ A₂₂ s v = A₁₂ (NormedSpace.exp (s • A₂₂) (A₂₁ v)) :=
  rfl

/-- Continuity of `s ↦ linearMemoryKernel A₁₂ A₂₁ A₂₂ s v`. -/
theorem continuous_linearMemoryKernel_apply [CompleteSpace E₂] (A₁₂ : E₂ →L[ℝ] E₁)
    (A₂₁ : E₁ →L[ℝ] E₂) (A₂₂ : E₂ →L[ℝ] E₂) (v : E₁) :
    Continuous (fun s ↦ linearMemoryKernel A₁₂ A₂₁ A₂₂ s v) := by
  have hexp : Continuous (fun s : ℝ ↦ NormedSpace.exp (s • A₂₂) (A₂₁ v)) :=
    (differentiable_exp_smul_const ℝ A₂₂).continuous.clm_apply continuous_const
  exact A₁₂.continuous.comp hexp

/-- Fréchet derivative of the lag-`s` noise observable `F₁(s)(x) = A₁₂ (exp (s • A₂₂) x.2)`:
`∇ₓ F₁(s) = [0, A₁₂ ∘ exp (s • A₂₂)]`. -/
theorem fderiv_noiseObs_resolved (A₁₂ : E₂ →L[ℝ] E₁) (A₂₂ : E₂ →L[ℝ] E₂) (s : ℝ) (x : E₁ × E₂) :
    fderiv ℝ (fun y : E₁ × E₂ ↦ A₁₂ (NormedSpace.exp (s • A₂₂) y.2)) x =
      (A₁₂.comp (NormedSpace.exp (s • A₂₂))).comp (ContinuousLinearMap.snd ℝ E₁ E₂) :=
  ((A₁₂.comp (NormedSpace.exp (s • A₂₂))).comp
    (ContinuousLinearMap.snd ℝ E₁ E₂)).hasFDerivAt.fderiv

/-- Action of the Liouville operator on `F₁(s)`:
`L (F₁ s)(x) = A₁₂ (exp (s • A₂₂) (A₂₁ x₁ + A₂₂ x₂ + b₂))`. -/
theorem liouvilleOp_noiseObs_resolved (A₁₁ : E₁ →L[ℝ] E₁) (A₁₂ : E₂ →L[ℝ] E₁)
    (A₂₁ : E₁ →L[ℝ] E₂) (A₂₂ : E₂ →L[ℝ] E₂) (b₁ : E₁) (b₂ : E₂) (s : ℝ) (x : E₁ × E₂) :
    liouvilleOp (fun y ↦ blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂ y + (b₁, b₂))
      (fun y : E₁ × E₂ ↦ A₁₂ (NormedSpace.exp (s • A₂₂) y.2)) x =
      A₁₂ (NormedSpace.exp (s • A₂₂) (A₂₁ x.1 + A₂₂ x.2 + b₂)) := by
  rw [liouvilleOp_apply, fderiv_noiseObs_resolved]
  simp [blockLinearCLM_apply]

/-- Action of `P L` on `F₁(s)`:
`(P L F₁(s))(x) = A₁₂ (exp (s • A₂₂) (A₂₁ x₁ + b₂))`. -/
theorem zwanzigProj_liouvilleOp_noiseObs_resolved (A₁₁ : E₁ →L[ℝ] E₁) (A₁₂ : E₂ →L[ℝ] E₁)
    (A₂₁ : E₁ →L[ℝ] E₂) (A₂₂ : E₂ →L[ℝ] E₂) (b₁ : E₁) (b₂ : E₂) (s : ℝ) (x : E₁ × E₂) :
    zwanzigProj (liouvilleOp (fun y ↦ blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂ y + (b₁, b₂))
      (fun y : E₁ × E₂ ↦ A₁₂ (NormedSpace.exp (s • A₂₂) y.2))) x =
      A₁₂ (NormedSpace.exp (s • A₂₂) (A₂₁ x.1 + b₂)) := by
  rw [zwanzigProj_apply, liouvilleOp_noiseObs_resolved]
  simp

end MemoryKernel

section SemigroupEvaluations

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  (A₁₁ : E₁ →L[ℝ] E₁) (A₁₂ : E₂ →L[ℝ] E₁)
  (A₂₁ : E₁ →L[ℝ] E₂) (A₂₂ : E₂ →L[ℝ] E₂) (b₁ : E₁) (b₂ : E₂)

/-- **Closed form of the orthogonal semigroup on unresolved linear observables.**
For `B : E₂ →L[ℝ] F` and any `t : ℝ`,
`exp (t • ((1 - P) * L)) (B ∘ snd, 0) = ((B ∘ exp (t • A₂₂)) ∘ snd, 0)`. -/
theorem exp_smul_orthLiouville_unresolved {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace E₂] [CompleteSpace F] (B : E₂ →L[ℝ] F) (t : ℝ) :
    NormedSpace.exp
        (t • ((1 - affineProjCLM (F := F) (resolvedProjCLM E₁ E₂) :
            (((E₁ × E₂) →L[ℝ] F) × F) →L[ℝ] (((E₁ × E₂) →L[ℝ] F) × F)) *
          affineLiouvilleCLM (F := F) (blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂) (b₁, b₂)))
        (B.comp (ContinuousLinearMap.snd ℝ E₁ E₂), 0) =
      ((B.comp (NormedSpace.exp (t • A₂₂))).comp (ContinuousLinearMap.snd ℝ E₁ E₂), 0) := by
  let X := ((E₁ × E₂) →L[ℝ] F) × F
  let QL : X →L[ℝ] X :=
    (1 - affineProjCLM (F := F) (resolvedProjCLM E₁ E₂) : X →L[ℝ] X) *
      affineLiouvilleCLM (F := F) (blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂) (b₁, b₂)
  let Φ : (E₂ →L[ℝ] E₂) →L[ℝ] X := ContinuousLinearMap.prod
    (((ContinuousLinearMap.compL ℝ (E₁ × E₂) E₂ F).flip (ContinuousLinearMap.snd ℝ E₁ E₂)).comp
      ((ContinuousLinearMap.compL ℝ E₂ E₂ F) B)) 0
  have hpow : ∀ n : ℕ, (QL ^ n) (B.comp (ContinuousLinearMap.snd ℝ E₁ E₂), 0) = Φ (A₂₂ ^ n) :=
    fun n ↦ pow_orthLiouville_unresolved A₁₁ A₁₂ A₂₁ A₂₂ b₁ b₂ B n
  let ev : (X →L[ℝ] X) →L[ℝ] X :=
    ContinuousLinearMap.apply ℝ X (B.comp (ContinuousLinearMap.snd ℝ E₁ E₂), 0)
  have hsumL : HasSum
      (fun n : ℕ ↦ (Nat.factorial n : ℝ)⁻¹ •
        ((t • QL) ^ n) (B.comp (ContinuousLinearMap.snd ℝ E₁ E₂), 0))
      (NormedSpace.exp (t • QL) (B.comp (ContinuousLinearMap.snd ℝ E₁ E₂), 0)) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • QL)).map ev ev.continuous
  have hsumR : HasSum (fun n : ℕ ↦ Φ ((Nat.factorial n : ℝ)⁻¹ • (t • A₂₂) ^ n))
      (Φ (NormedSpace.exp (t • A₂₂))) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A₂₂)).map Φ Φ.continuous
  have heq : (fun n : ℕ ↦ (Nat.factorial n : ℝ)⁻¹ •
        ((t • QL) ^ n) (B.comp (ContinuousLinearMap.snd ℝ E₁ E₂), 0)) =
      (fun n : ℕ ↦ Φ ((Nat.factorial n : ℝ)⁻¹ • (t • A₂₂) ^ n)) := by
    funext n
    rw [smul_pow, smul_apply, smul_pow, hpow n, map_smul, map_smul]
  rw [heq] at hsumL
  exact hsumL.unique hsumR

variable [CompleteSpace E₁]

/-- **Markovian term at state trajectory `x t`:**
`affineEvalCLM x₀ (mzMarkovianOp L P t ψ₀) = A₁₁ (x t).1 + b₁`. -/
theorem affineEvalCLM_mzMarkovianOp_resolved {x₀ : E₁ × E₂} {x : ℝ → E₁ × E₂}
    (hx0 : x 0 = x₀)
    (hx : ∀ τ, HasDerivAt x (blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂ (x τ) + (b₁, b₂)) τ) (t : ℝ) :
    affineEvalCLM x₀ (mzMarkovianOp
        (affineLiouvilleCLM (F := E₁) (blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂) (b₁, b₂))
        (affineProjCLM (F := E₁) (resolvedProjCLM E₁ E₂)) t (resolvedCoordObs E₁ E₂)) =
      A₁₁ (x t).1 + b₁ := by
  rw [mzMarkovianOp_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    affineProj_mul_affineLiouville_resolved,
    affineEvalCLM_exp_smul_affineLiouvilleCLM hx0 hx]
  rfl

variable [CompleteSpace E₂]

/-- **Closed form of `Papers.arxiv_2606_23341.mzNoiseOp` for resolved linear observables:**
`mzNoiseOp L P t ψ₀ = ((A₁₂ ∘ exp (t • A₂₂)) ∘ snd, 0)`. -/
theorem mzNoiseOp_linear_resolved (t : ℝ) :
    mzNoiseOp
        (affineLiouvilleCLM (F := E₁) (blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂) (b₁, b₂))
        (affineProjCLM (F := E₁) (resolvedProjCLM E₁ E₂)) t (resolvedCoordObs E₁ E₂) =
      ((A₁₂.comp (NormedSpace.exp (t • A₂₂))).comp (ContinuousLinearMap.snd ℝ E₁ E₂), 0) := by
  rw [mzNoiseOp_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    one_sub_affineProj_mul_affineLiouville_resolved]
  exact exp_smul_orthLiouville_unresolved A₁₁ A₁₂ A₂₁ A₂₂ b₁ b₂ A₁₂ t

/-- **Evaluation of `Papers.arxiv_2606_23341.mzNoiseOp` at initial state `x₀`:**
`affineEvalCLM x₀ (mzNoiseOp L P t ψ₀) = A₁₂ (exp (t • A₂₂) x₀.2)`. -/
theorem affineEvalCLM_mzNoiseOp_resolved (x₀ : E₁ × E₂) (t : ℝ) :
    affineEvalCLM x₀ (mzNoiseOp
        (affineLiouvilleCLM (F := E₁) (blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂) (b₁, b₂))
        (affineProjCLM (F := E₁) (resolvedProjCLM E₁ E₂)) t (resolvedCoordObs E₁ E₂)) =
      A₁₂ (NormedSpace.exp (t • A₂₂) x₀.2) := by
  rw [mzNoiseOp_linear_resolved]
  simp

/-- Closed form of `Papers.arxiv_2606_23341.mzMemoryKernelOp` for the resolved coordinate
observable:
`mzMemoryKernelOp L P s ψ₀ = ((linearMemoryKernel A₁₂ A₂₁ A₂₂ s) ∘ fst, A₁₂ (exp (s • A₂₂) b₂))`. -/
theorem mzMemoryKernelOp_linear_resolved (s : ℝ) :
    mzMemoryKernelOp
        (affineLiouvilleCLM (F := E₁) (blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂) (b₁, b₂))
        (affineProjCLM (F := E₁) (resolvedProjCLM E₁ E₂)) s (resolvedCoordObs E₁ E₂) =
      ((linearMemoryKernel A₁₂ A₂₁ A₂₂ s).comp (ContinuousLinearMap.fst ℝ E₁ E₂),
        A₁₂ (NormedSpace.exp (s • A₂₂) b₂)) := by
  let L := affineLiouvilleCLM (F := E₁) (blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂) (b₁, b₂)
  let P := affineProjCLM (F := E₁) (resolvedProjCLM E₁ E₂)
  have h1 : mzMemoryKernelOp L P s (resolvedCoordObs E₁ E₂) =
      (P * L) (mzNoiseOp L P s (resolvedCoordObs E₁ E₂)) := by
    rw [mzMemoryKernelOp_apply, mzNoiseOp_apply]
    simp [ContinuousLinearMap.mul_def]
  rw [h1, mzNoiseOp_linear_resolved]
  ext x <;>
    simp [L, P, ContinuousLinearMap.mul_def, linearMemoryKernel_def,
      ContinuousLinearMap.comp_assoc]

/-- Evaluation of the MZ memory integrand along trajectory `x`:
`eval x₀ ((exp ((t - s) • L) * P L * exp (s • Q L) * Q L) ψ₀) =`
`A₁₂ (exp (s • A₂₂) (A₂₁ (x (t - s)).1 + b₂))`. -/
theorem affineEvalCLM_mzMemoryIntegrand_resolved {x₀ : E₁ × E₂} {x : ℝ → E₁ × E₂}
    (hx0 : x 0 = x₀)
    (hx : ∀ τ, HasDerivAt x (blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂ (x τ) + (b₁, b₂)) τ) (t s : ℝ) :
    affineEvalCLM x₀
      ((NormedSpace.exp ((t - s) •
          affineLiouvilleCLM (F := E₁) (blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂) (b₁, b₂)) *
        (affineProjCLM (F := E₁) (resolvedProjCLM E₁ E₂) *
          affineLiouvilleCLM (F := E₁) (blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂) (b₁, b₂)) *
        NormedSpace.exp (s •
          ((1 - affineProjCLM (F := E₁) (resolvedProjCLM E₁ E₂)) *
            affineLiouvilleCLM (F := E₁) (blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂) (b₁, b₂))) *
        ((1 - affineProjCLM (F := E₁) (resolvedProjCLM E₁ E₂)) *
          affineLiouvilleCLM (F := E₁) (blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂) (b₁, b₂)))
        (resolvedCoordObs E₁ E₂)) =
      A₁₂ (NormedSpace.exp (s • A₂₂) (A₂₁ (x (t - s)).1 + b₂)) := by
  let L := affineLiouvilleCLM (F := E₁) (blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂) (b₁, b₂)
  let P := affineProjCLM (F := E₁) (resolvedProjCLM E₁ E₂)
  have hmul : (NormedSpace.exp ((t - s) • L) * (P * L) *
      NormedSpace.exp (s • ((1 - P) * L)) * ((1 - P) * L)) (resolvedCoordObs E₁ E₂) =
      NormedSpace.exp ((t - s) • L) (mzMemoryKernelOp L P s (resolvedCoordObs E₁ E₂)) := by
    rw [mzMemoryKernelOp_apply]
    simp [ContinuousLinearMap.mul_def]
  rw [hmul, affineEvalCLM_exp_smul_affineLiouvilleCLM hx0 hx, mzMemoryKernelOp_linear_resolved]
  simp [affineObsFun_apply, linearMemoryKernel_apply, map_add]

/-- **Evaluation of `Papers.arxiv_2606_23341.mzMemoryOp` along trajectory `x`:**
`affineEvalCLM x₀` applied to `mzMemoryOp L P t ψ₀` equals
`∫ s in 0..t, A₁₂ (exp (s • A₂₂) (A₂₁ (x (t - s)).1 + b₂))`. -/
theorem affineEvalCLM_mzMemoryOp_resolved {x₀ : E₁ × E₂} {x : ℝ → E₁ × E₂}
    (hx0 : x 0 = x₀)
    (hx : ∀ τ, HasDerivAt x (blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂ (x τ) + (b₁, b₂)) τ) (t : ℝ) :
    affineEvalCLM x₀ (mzMemoryOp
        (affineLiouvilleCLM (F := E₁) (blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂) (b₁, b₂))
        (affineProjCLM (F := E₁) (resolvedProjCLM E₁ E₂)) t (resolvedCoordObs E₁ E₂)) =
      ∫ s in (0 : ℝ)..t, A₁₂ (NormedSpace.exp (s • A₂₂) (A₂₁ (x (t - s)).1 + b₂)) := by
  rw [eval_mzMemoryOp_eq_integral]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  exact affineEvalCLM_mzMemoryIntegrand_resolved A₁₁ A₁₂ A₂₁ A₂₂ b₁ b₂ hx0 hx t s

/-- **Splitting of `Papers.arxiv_2606_23341.mzMemoryOp` into history kernel integral and hidden
forcing:** `(Memory)₁ = ∫ s in 0..t, K(s) x₁(t - s) + ∫ s in 0..t, A₁₂ exp(s A₂₂) b₂`. -/
theorem affineEvalCLM_mzMemoryOp_resolved_split {x₀ : E₁ × E₂} {x : ℝ → E₁ × E₂}
    (hx0 : x 0 = x₀)
    (hx : ∀ τ, HasDerivAt x (blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂ (x τ) + (b₁, b₂)) τ) (t : ℝ) :
    affineEvalCLM x₀ (mzMemoryOp
        (affineLiouvilleCLM (F := E₁) (blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂) (b₁, b₂))
        (affineProjCLM (F := E₁) (resolvedProjCLM E₁ E₂)) t (resolvedCoordObs E₁ E₂)) =
      (∫ s in (0 : ℝ)..t, linearMemoryKernel A₁₂ A₂₁ A₂₂ s (x (t - s)).1) +
        ∫ s in (0 : ℝ)..t, A₁₂ (NormedSpace.exp (s • A₂₂) b₂) := by
  rw [affineEvalCLM_mzMemoryOp_resolved A₁₁ A₁₂ A₂₁ A₂₂ b₁ b₂ hx0 hx t]
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun τ ↦ (hx τ).continuousAt
  have hexp : Continuous fun s : ℝ ↦ NormedSpace.exp (s • A₂₂) :=
    (differentiable_exp_smul_const ℝ A₂₂).continuous
  have h1 : Continuous fun s : ℝ ↦ linearMemoryKernel A₁₂ A₂₁ A₂₂ s (x (t - s)).1 :=
    A₁₂.continuous.comp (hexp.clm_apply
      (A₂₁.continuous.comp
        (continuous_fst.comp (hx_cont.comp (continuous_const.sub continuous_id)))))
  have h2 : Continuous fun s : ℝ ↦ A₁₂ (NormedSpace.exp (s • A₂₂) b₂) :=
    A₁₂.continuous.comp (hexp.clm_apply continuous_const)
  have hsum :
      (fun s : ℝ ↦ A₁₂ (NormedSpace.exp (s • A₂₂) (A₂₁ (x (t - s)).1 + b₂))) =
        fun s : ℝ ↦ linearMemoryKernel A₁₂ A₂₁ A₂₂ s (x (t - s)).1 +
          A₁₂ (NormedSpace.exp (s • A₂₂) b₂) := by
    funext s
    simp [linearMemoryKernel_apply, map_add]
  rw [hsum]
  exact intervalIntegral.integral_add (h1.intervalIntegrable 0 t) (h2.intervalIntegrable 0 t)

/-- **Exact Mori–Zwanzig equation for partitioned affine-linear systems (operator-derived form):**
derived directly from `Papers.arxiv_2606_23341.hasDerivAt_eval_exp_smul_gle`, proving that
`τ ↦ (x τ).1` has derivative given by the Markovian, orthogonal-noise, and memory terms. -/
theorem hasDerivAt_resolved_linearMZ {x₀ : E₁ × E₂} {x : ℝ → E₁ × E₂}
    (hx0 : x 0 = x₀)
    (hx : ∀ τ, HasDerivAt x (blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂ (x τ) + (b₁, b₂)) τ) (t : ℝ) :
    HasDerivAt (fun τ ↦ (x τ).1)
      (A₁₁ (x t).1 + b₁ + A₁₂ (NormedSpace.exp (t • A₂₂) x₀.2) +
        ∫ s in (0 : ℝ)..t, A₁₂ (NormedSpace.exp (s • A₂₂) (A₂₁ (x (t - s)).1 + b₂))) t := by
  let L := affineLiouvilleCLM (F := E₁) (blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂) (b₁, b₂)
  let P := affineProjCLM (F := E₁) (resolvedProjCLM E₁ E₂)
  have hgle := hasDerivAt_eval_exp_smul_gle L P (affineEvalCLM x₀) (resolvedCoordObs E₁ E₂) t
  have hcurve :
      (fun τ ↦ affineEvalCLM x₀ (NormedSpace.exp (τ • L) (resolvedCoordObs E₁ E₂))) =
        fun τ ↦ (x τ).1 := by
    funext τ
    rw [affineEvalCLM_exp_smul_affineLiouvilleCLM hx0 hx]
    exact affineObsFun_resolvedCoordObs (x τ)
  have hM : affineEvalCLM x₀ (mzMarkovianOp L P t (resolvedCoordObs E₁ E₂)) = A₁₁ (x t).1 + b₁ :=
    affineEvalCLM_mzMarkovianOp_resolved A₁₁ A₁₂ A₂₁ A₂₂ b₁ b₂ hx0 hx t
  have hN : affineEvalCLM x₀ (mzNoiseOp L P t (resolvedCoordObs E₁ E₂)) =
      A₁₂ (NormedSpace.exp (t • A₂₂) x₀.2) :=
    affineEvalCLM_mzNoiseOp_resolved A₁₁ A₁₂ A₂₁ A₂₂ b₁ b₂ x₀ t
  have hG :
      (∫ s in (0 : ℝ)..t,
          affineEvalCLM x₀ ((NormedSpace.exp ((t - s) • L) * (P * L) *
            NormedSpace.exp (s • ((1 - P) * L)) * ((1 - P) * L)) (resolvedCoordObs E₁ E₂))) =
        ∫ s in (0 : ℝ)..t, A₁₂ (NormedSpace.exp (s • A₂₂) (A₂₁ (x (t - s)).1 + b₂)) :=
    intervalIntegral.integral_congr fun s _ ↦
      affineEvalCLM_mzMemoryIntegrand_resolved A₁₁ A₁₂ A₂₁ A₂₂ b₁ b₂ hx0 hx t s
  rw [hcurve, hM, hN, hG] at hgle
  refine hgle.congr_deriv ?_
  abel

/-- **Exact Mori–Zwanzig equation for partitioned affine-linear systems (memory-kernel split):**
`x₁'(t) = A₁₁ x₁(t) + b₁ + A₁₂ e^{t A₂₂} x₂(0) + ∫₀ᵗ K(s) x₁(t - s) ds + ∫₀ᵗ A₁₂ e^{s A₂₂} b₂ ds`.
-/
theorem hasDerivAt_resolved_linearMZ_split {x₀ : E₁ × E₂} {x : ℝ → E₁ × E₂}
    (hx0 : x 0 = x₀)
    (hx : ∀ τ, HasDerivAt x (blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂ (x τ) + (b₁, b₂)) τ) (t : ℝ) :
    HasDerivAt (fun τ ↦ (x τ).1)
      (A₁₁ (x t).1 + b₁ + A₁₂ (NormedSpace.exp (t • A₂₂) x₀.2) +
        ((∫ s in (0 : ℝ)..t, linearMemoryKernel A₁₂ A₂₁ A₂₂ s (x (t - s)).1) +
          ∫ s in (0 : ℝ)..t, A₁₂ (NormedSpace.exp (s • A₂₂) b₂))) t := by
  have hmz := hasDerivAt_resolved_linearMZ A₁₁ A₁₂ A₂₁ A₂₂ b₁ b₂ hx0 hx t
  have hsplit := affineEvalCLM_mzMemoryOp_resolved_split A₁₁ A₁₂ A₂₁ A₂₂ b₁ b₂ hx0 hx t
  rw [affineEvalCLM_mzMemoryOp_resolved A₁₁ A₁₂ A₂₁ A₂₂ b₁ b₂ hx0 hx t] at hsplit
  exact hmz.congr_deriv (by rw [hsplit])

end SemigroupEvaluations

end LinearMZDerivation

/-! ### 4. Variation of Constants, Time-Dependent Forcing, and Existence/Uniqueness -/

section VariationOfConstants

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]

/-- **Variation-of-constants formula for the unresolved state** (with continuous time-dependent
forcing `b₂ : ℝ → E₂`):
`x₂(t) = exp (t • A₂₂) (x₂ 0) + ∫ s in 0..t, exp (s • A₂₂) (A₂₁ (x₁ (t - s)) + b₂ (t - s))`. -/
theorem unresolved_variationOfConstants_timeDep {A₂₁ : E₁ →L[ℝ] E₂} {A₂₂ : E₂ →L[ℝ] E₂}
    {b₂ : ℝ → E₂} (hb₂ : Continuous b₂) {x₁ : ℝ → E₁} {x₂ : ℝ → E₂}
    (hx₁ : Continuous x₁)
    (hx₂ : ∀ τ, HasDerivAt x₂ (A₂₁ (x₁ τ) + A₂₂ (x₂ τ) + b₂ τ) τ) (t : ℝ) :
    x₂ t = NormedSpace.exp (t • A₂₂) (x₂ 0) +
      ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • A₂₂) (A₂₁ (x₁ (t - s)) + b₂ (t - s)) := by
  let g : ℝ → E₂ := fun u ↦ NormedSpace.exp ((-u) • A₂₂) (x₂ u)
  let r : ℝ → E₂ := fun u ↦ NormedSpace.exp ((-u) • A₂₂) (A₂₁ (x₁ u) + b₂ u)
  have hexp_inv : ∀ u : ℝ, ∀ z : E₂,
      NormedSpace.exp (u • A₂₂) (NormedSpace.exp ((-u) • A₂₂) z) = z := fun u z ↦ by
    rw [← ContinuousLinearMap.exp_add_smul_apply]
    simp
  have hg : ∀ u : ℝ, HasDerivAt g (r u) u := fun u ↦ by
    have hexp_d : HasDerivAt (fun τ ↦ NormedSpace.exp ((-τ) • A₂₂))
        (-(NormedSpace.exp ((-u) • A₂₂) * A₂₂)) u := by
      have hc := (hasDerivAt_exp_smul_const A₂₂ (-u)).scomp u (hasDerivAt_neg u)
      change HasDerivAt (fun τ ↦ NormedSpace.exp ((-τ) • A₂₂))
        ((-1 : ℝ) • (NormedSpace.exp ((-u) • A₂₂) * A₂₂)) u at hc
      exact hc.congr_deriv (by simp)
    have hclm := hexp_d.clm_apply (hx₂ u)
    refine hclm.congr_deriv ?_
    have hm : (-(NormedSpace.exp ((-u) • A₂₂) * A₂₂)) (x₂ u) =
        -NormedSpace.exp ((-u) • A₂₂) (A₂₂ (x₂ u)) := rfl
    rw [hm, map_add, map_add]
    simp only [r, map_add]
    abel
  have hr_cont : Continuous r :=
    ((differentiable_exp_smul_const ℝ A₂₂).continuous.comp continuous_neg).clm_apply
      ((A₂₁.continuous.comp hx₁).add hb₂)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hg u) (hr_cont.intervalIntegrable 0 t)
  have hg0 : g 0 = x₂ 0 := by simp [g]
  have hgt : g t = x₂ 0 + ∫ u in (0 : ℝ)..t, r u := by
    have hsub := hint.symm
    rw [hg0] at hsub
    exact (eq_add_of_sub_eq hsub).trans (add_comm _ _)
  have hpush : NormedSpace.exp (t • A₂₂) (∫ u in (0 : ℝ)..t, r u) =
      ∫ u in (0 : ℝ)..t, NormedSpace.exp ((t - u) • A₂₂) (A₂₁ (x₁ u) + b₂ u) := by
    have hcomm_int := (NormedSpace.exp (t • A₂₂)).intervalIntegral_comp_comm
      (hr_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
    rw [← hcomm_int]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [r, ← ContinuousLinearMap.exp_add_smul_apply, sub_eq_add_neg]
  have hsub_var :
      (∫ s in (0 : ℝ)..t, NormedSpace.exp (s • A₂₂) (A₂₁ (x₁ (t - s)) + b₂ (t - s))) =
        ∫ u in (0 : ℝ)..t, NormedSpace.exp ((t - u) • A₂₂) (A₂₁ (x₁ u) + b₂ u) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ NormedSpace.exp ((t - u) • A₂₂) (A₂₁ (x₁ u) + b₂ u)) t (a := (0 : ℝ)) (b := t)
    simpa only [sub_sub_cancel, sub_self, sub_zero] using hcomp
  calc x₂ t
      = NormedSpace.exp (t • A₂₂) (g t) := (hexp_inv t (x₂ t)).symm
    _ = NormedSpace.exp (t • A₂₂) (x₂ 0 + ∫ u in (0 : ℝ)..t, r u) := by rw [hgt]
    _ = NormedSpace.exp (t • A₂₂) (x₂ 0) + NormedSpace.exp (t • A₂₂) (∫ u in (0 : ℝ)..t, r u) :=
        map_add _ _ _
    _ = NormedSpace.exp (t • A₂₂) (x₂ 0) +
          ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • A₂₂) (A₂₁ (x₁ (t - s)) + b₂ (t - s)) := by
        rw [hpush, hsub_var]

variable [CompleteSpace E₁]

/-- **Time-dependent Mori–Zwanzig equation on product Banach spaces** (derived via variation of
constants for the unresolved state): for continuous forcing `(b₁, b₂) : ℝ → E₁ × E₂`,
`x₁'(t) = A₁₁ x₁(t) + b₁(t) + A₁₂ e^{t A₂₂} x₂(0) +`
`∫₀ᵗ A₁₂ e^{s A₂₂} (A₂₁ x₁(t - s) + b₂(t - s)) ds`. -/
theorem hasDerivAt_resolved_linearMZ_timeDep {A₁₁ : E₁ →L[ℝ] E₁} {A₁₂ : E₂ →L[ℝ] E₁}
    {A₂₁ : E₁ →L[ℝ] E₂} {A₂₂ : E₂ →L[ℝ] E₂} {b₁ : ℝ → E₁} {b₂ : ℝ → E₂}
    (hb₂ : Continuous b₂) {x₀ : E₁ × E₂} {x : ℝ → E₁ × E₂} (hx0 : x 0 = x₀)
    (hx : ∀ τ, HasDerivAt x (blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂ (x τ) + (b₁ τ, b₂ τ)) τ)
    (t : ℝ) :
    HasDerivAt (fun τ ↦ (x τ).1)
      (A₁₁ (x t).1 + b₁ t + A₁₂ (NormedSpace.exp (t • A₂₂) x₀.2) +
        ∫ s in (0 : ℝ)..t,
          A₁₂ (NormedSpace.exp (s • A₂₂) (A₂₁ (x (t - s)).1 + b₂ (t - s)))) t := by
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun τ ↦ (hx τ).continuousAt
  have hx₁ : ∀ τ, HasDerivAt (fun s ↦ (x s).1) (A₁₁ (x τ).1 + A₁₂ (x τ).2 + b₁ τ) τ :=
    fun τ ↦ (ContinuousLinearMap.fst ℝ E₁ E₂).hasFDerivAt.comp_hasDerivAt τ (hx τ)
  have hx₂ : ∀ τ, HasDerivAt (fun s ↦ (x s).2) (A₂₁ (x τ).1 + A₂₂ (x τ).2 + b₂ τ) τ :=
    fun τ ↦ (ContinuousLinearMap.snd ℝ E₁ E₂).hasFDerivAt.comp_hasDerivAt τ (hx τ)
  have hx₁_cont : Continuous fun s ↦ (x s).1 := continuous_fst.comp hx_cont
  have hvoc := unresolved_variationOfConstants_timeDep hb₂ hx₁_cont hx₂ t
  have hzero : (x 0).2 = x₀.2 := congrArg Prod.snd hx0
  have hint_cont : Continuous fun s : ℝ ↦
      NormedSpace.exp (s • A₂₂) (A₂₁ (x (t - s)).1 + b₂ (t - s)) :=
    (differentiable_exp_smul_const ℝ A₂₂).continuous.clm_apply
      ((A₂₁.continuous.comp
          (continuous_fst.comp (hx_cont.comp (continuous_const.sub continuous_id)))).add
        (hb₂.comp (continuous_const.sub continuous_id)))
  have hpush := A₁₂.intervalIntegral_comp_comm
    (hint_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
  refine (hx₁ t).congr_deriv ?_
  rw [hvoc, hzero, map_add, hpush]
  abel

/-- Global existence and uniqueness for time-dependent forced linear ODEs on `E₁ × E₂`. -/
theorem existsUnique_timeDepLinearODE_prod
    (A₁₁ : E₁ →L[ℝ] E₁) (A₁₂ : E₂ →L[ℝ] E₁) (A₂₁ : E₁ →L[ℝ] E₂) (A₂₂ : E₂ →L[ℝ] E₂)
    {b : ℝ → E₁ × E₂} (hb : Continuous b) (x₀ : E₁ × E₂) :
    ∃! x : ℝ → E₁ × E₂, x 0 = x₀ ∧
      ∀ t, HasDerivAt x (blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂ (x t) + b t) t :=
  (blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂).existsUnique_hasDerivAt_add hb x₀ 0

/-- Global existence and uniqueness for affine-linear ODEs on `E₁ × E₂`. -/
theorem existsUnique_affineLinearODE_prod
    (A₁₁ : E₁ →L[ℝ] E₁) (A₁₂ : E₂ →L[ℝ] E₁) (A₂₁ : E₁ →L[ℝ] E₂) (A₂₂ : E₂ →L[ℝ] E₂)
    (b : E₁ × E₂) (x₀ : E₁ × E₂) :
    ∃! x : ℝ → E₁ × E₂, x 0 = x₀ ∧
      ∀ t, HasDerivAt x (blockLinearCLM A₁₁ A₁₂ A₂₁ A₂₂ (x t) + b) t :=
  existsUnique_timeDepLinearODE_prod A₁₁ A₁₂ A₂₁ A₂₂ continuous_const x₀

end VariationOfConstants

/-! ### 5. Finite-Dimensional Matrix-Block Specializations -/

section MatrixBlock

/-- Canonical continuous linear equivalence `(ι₁ ⊕ ι₂ → ℝ) ≃L[ℝ] (ι₁ → ℝ) × (ι₂ → ℝ)` splitting
state vectors into resolved and unresolved coordinates. -/
def sumFunEquivProd (ι₁ ι₂ : Type*) : (ι₁ ⊕ ι₂ → ℝ) ≃L[ℝ] (ι₁ → ℝ) × (ι₂ → ℝ) where
  toFun v := (v ∘ Sum.inl, v ∘ Sum.inr)
  invFun p := Sum.elim p.1 p.2
  left_inv v := by ext (i | j) <;> rfl
  right_inv p := by ext <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun :=
    (continuous_pi fun i ↦ continuous_apply (Sum.inl i)).prodMk
      (continuous_pi fun j ↦ continuous_apply (Sum.inr j))
  continuous_invFun := continuous_pi fun x ↦ by
    rcases x with i | j
    · exact (continuous_apply i).comp continuous_fst
    · exact (continuous_apply j).comp continuous_snd

/-- Definitional unfolding of `Papers.arxiv_2606_23341.sumFunEquivProd`. -/
theorem sumFunEquivProd_def (ι₁ ι₂ : Type*) :
    sumFunEquivProd ι₁ ι₂ =
      { toFun := fun v ↦ (v ∘ Sum.inl, v ∘ Sum.inr)
        invFun := fun p ↦ Sum.elim p.1 p.2
        left_inv := fun v ↦ by ext (i | j) <;> rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        continuous_toFun :=
          (continuous_pi fun i ↦ continuous_apply (Sum.inl i)).prodMk
            (continuous_pi fun j ↦ continuous_apply (Sum.inr j))
        continuous_invFun := continuous_pi fun x ↦ by
          rcases x with i | j
          · exact (continuous_apply i).comp continuous_fst
          · exact (continuous_apply j).comp continuous_snd } :=
  rfl

/-- Forward application formula for `Papers.arxiv_2606_23341.sumFunEquivProd`. -/
@[simp, grind =]
theorem sumFunEquivProd_apply {ι₁ ι₂ : Type*} (v : ι₁ ⊕ ι₂ → ℝ) :
    sumFunEquivProd ι₁ ι₂ v = (v ∘ Sum.inl, v ∘ Sum.inr) :=
  rfl

/-- Inverse application formula for `Papers.arxiv_2606_23341.sumFunEquivProd`. -/
@[simp, grind =]
theorem sumFunEquivProd_symm_apply {ι₁ ι₂ : Type*} (p : (ι₁ → ℝ) × (ι₂ → ℝ)) :
    (sumFunEquivProd ι₁ ι₂).symm p = Sum.elim p.1 p.2 :=
  rfl

/-- Matrix-block memory kernel `K(s) = A₁₂ * exp (s • A₂₂) * A₂₁` for a partitioned square matrix
`A : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ`. -/
def linearMemoryKernelMatrix {ι₁ ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂]
    (A : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) (s : ℝ) : Matrix ι₁ ι₁ ℝ :=
  A.toBlocks₁₂ * NormedSpace.exp (s • A.toBlocks₂₂) * A.toBlocks₂₁

/-- Definitional unfolding of `Papers.arxiv_2606_23341.linearMemoryKernelMatrix`. -/
theorem linearMemoryKernelMatrix_def {ι₁ ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂]
    (A : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) :
    linearMemoryKernelMatrix A =
      fun s ↦ A.toBlocks₁₂ * NormedSpace.exp (s • A.toBlocks₂₂) * A.toBlocks₂₁ :=
  rfl

/-- Matrix-vector action of `Papers.arxiv_2606_23341.linearMemoryKernelMatrix`:
`K(s) *ᵥ v = A₁₂ *ᵥ (exp (s • A₂₂) *ᵥ (A₂₁ *ᵥ v))`. -/
@[simp, grind =]
theorem linearMemoryKernelMatrix_mulVec {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (A : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) (s : ℝ) (v : ι₁ → ℝ) :
    linearMemoryKernelMatrix A s *ᵥ v =
      A.toBlocks₁₂ *ᵥ (NormedSpace.exp (s • A.toBlocks₂₂) *ᵥ (A.toBlocks₂₁ *ᵥ v)) := by
  simp only [linearMemoryKernelMatrix_def, ← Matrix.mulVec_mulVec]

/-- Liouville action on the identity observable for a finite-dimensional affine matrix system. -/
theorem liouvilleOp_id_matrix {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (b ξ : ι → ℝ) :
    liouvilleOp (fun y ↦ A *ᵥ y + b) id ξ = A *ᵥ ξ + b :=
  liouvilleOp_id_affine (Matrix.mulVecLin A).toContinuousLinearMap b ξ

/-- Global existence and uniqueness for time-dependent forced linear matrix ODEs
`x'(t) = A *ᵥ x t + b t`, `x 0 = x₀`. -/
theorem existsUnique_timeDepLinearODE_matrix {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) {b : ℝ → (ι → ℝ)} (hb : Continuous b) (x₀ : ι → ℝ) :
    ∃! x : ℝ → (ι → ℝ), x 0 = x₀ ∧ ∀ t, HasDerivAt x (A *ᵥ x t + b t) t :=
  (Matrix.mulVecLin A).toContinuousLinearMap.existsUnique_hasDerivAt_add hb x₀ 0

/-- Global existence and uniqueness for affine linear matrix ODEs
`x'(t) = A *ᵥ x t + b`, `x 0 = x₀`. -/
theorem existsUnique_affineLinearODE_matrix {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (b x₀ : ι → ℝ) :
    ∃! x : ℝ → (ι → ℝ), x 0 = x₀ ∧ ∀ t, HasDerivAt x (A *ᵥ x t + b) t :=
  existsUnique_timeDepLinearODE_matrix A continuous_const x₀

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

private theorem sumFunEquivProd_block_mulVec (A : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ)
    (v : ι₁ ⊕ ι₂ → ℝ) :
    sumFunEquivProd ι₁ ι₂ (A *ᵥ v) =
      blockLinearCLM
        (Matrix.mulVecLin A.toBlocks₁₁).toContinuousLinearMap
        (Matrix.mulVecLin A.toBlocks₁₂).toContinuousLinearMap
        (Matrix.mulVecLin A.toBlocks₂₁).toContinuousLinearMap
        (Matrix.mulVecLin A.toBlocks₂₂).toContinuousLinearMap
        (sumFunEquivProd ι₁ ι₂ v) := by
  classical
  have hfb : A = Matrix.fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks A).symm
  conv_lhs => rw [hfb, Matrix.fromBlocks_mulVec]
  ext <;> simp [blockLinearCLM_apply]

variable [DecidableEq ι₂]

/-- **Exact Mori–Zwanzig equation for partitioned affine matrix-block systems**, derived directly
from `Papers.arxiv_2606_23341.hasDerivAt_resolved_linearMZ` and identifying the operator
exponential with the matrix exponential via `Dynamics.Semigroup.exp_smul_mulVecLin_eq_exp_mulVec`.
-/
theorem hasDerivAt_resolved_matrixMZ (A : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ)
    (b x₀ : ι₁ ⊕ ι₂ → ℝ) {x : ℝ → (ι₁ ⊕ ι₂ → ℝ)} (hx0 : x 0 = x₀)
    (hx : ∀ τ, HasDerivAt x (A *ᵥ x τ + b) τ) (t : ℝ) :
    HasDerivAt (fun τ ↦ x τ ∘ Sum.inl)
      (A.toBlocks₁₁ *ᵥ (x t ∘ Sum.inl) + (b ∘ Sum.inl) +
        A.toBlocks₁₂ *ᵥ (NormedSpace.exp (t • A.toBlocks₂₂) *ᵥ (x₀ ∘ Sum.inr)) +
        ∫ s in (0 : ℝ)..t,
          A.toBlocks₁₂ *ᵥ (NormedSpace.exp (s • A.toBlocks₂₂) *ᵥ
            (A.toBlocks₂₁ *ᵥ (x (t - s) ∘ Sum.inl) + (b ∘ Sum.inr)))) t := by
  let e := sumFunEquivProd ι₁ ι₂
  let y : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) := fun τ ↦ e (x τ)
  have hy0 : y 0 = e x₀ := congrArg e hx0
  have hy : ∀ τ, HasDerivAt y
      (blockLinearCLM
        (Matrix.mulVecLin A.toBlocks₁₁).toContinuousLinearMap
        (Matrix.mulVecLin A.toBlocks₁₂).toContinuousLinearMap
        (Matrix.mulVecLin A.toBlocks₂₁).toContinuousLinearMap
        (Matrix.mulVecLin A.toBlocks₂₂).toContinuousLinearMap (y τ) +
        (b ∘ Sum.inl, b ∘ Sum.inr)) τ := fun τ ↦ by
    have hd := e.hasFDerivAt.comp_hasDerivAt τ (hx τ)
    refine hd.congr_deriv ?_
    change e (A *ᵥ x τ + b) = _
    rw [e.map_add, sumFunEquivProd_block_mulVec A (x τ)]
    rfl
  have hmz := hasDerivAt_resolved_linearMZ
    (Matrix.mulVecLin A.toBlocks₁₁).toContinuousLinearMap
    (Matrix.mulVecLin A.toBlocks₁₂).toContinuousLinearMap
    (Matrix.mulVecLin A.toBlocks₂₁).toContinuousLinearMap
    (Matrix.mulVecLin A.toBlocks₂₂).toContinuousLinearMap
    (b ∘ Sum.inl) (b ∘ Sum.inr) hy0 hy t
  have hcurve : (fun τ ↦ (y τ).1) = fun τ ↦ x τ ∘ Sum.inl := rfl
  rw [hcurve] at hmz
  refine hmz.congr_deriv ?_
  simp_rw [Dynamics.Semigroup.exp_smul_mulVecLin_eq_exp_mulVec]
  rfl

/-- **Exact Mori–Zwanzig equation for partitioned affine matrix-block systems (memory-kernel split
form)**: separates `∫₀ᵗ K(s) x₁(t - s) ds` (`K = linearMemoryKernelMatrix A`) from the hidden
forcing contribution `∫₀ᵗ A₁₂ exp(s A₂₂) b₂ ds`. -/
theorem hasDerivAt_resolved_matrixMZ_split (A : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ)
    (b x₀ : ι₁ ⊕ ι₂ → ℝ) {x : ℝ → (ι₁ ⊕ ι₂ → ℝ)} (hx0 : x 0 = x₀)
    (hx : ∀ τ, HasDerivAt x (A *ᵥ x τ + b) τ) (t : ℝ) :
    HasDerivAt (fun τ ↦ x τ ∘ Sum.inl)
      (A.toBlocks₁₁ *ᵥ (x t ∘ Sum.inl) + (b ∘ Sum.inl) +
        A.toBlocks₁₂ *ᵥ (NormedSpace.exp (t • A.toBlocks₂₂) *ᵥ (x₀ ∘ Sum.inr)) +
        ((∫ s in (0 : ℝ)..t, linearMemoryKernelMatrix A s *ᵥ (x (t - s) ∘ Sum.inl)) +
          ∫ s in (0 : ℝ)..t,
            A.toBlocks₁₂ *ᵥ (NormedSpace.exp (s • A.toBlocks₂₂) *ᵥ (b ∘ Sum.inr)))) t := by
  have hmz := hasDerivAt_resolved_matrixMZ A b x₀ hx0 hx t
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun τ ↦ (hx τ).continuousAt
  have hexp : Continuous fun s : ℝ ↦
      NormedSpace.exp (s • (Matrix.mulVecLin A.toBlocks₂₂).toContinuousLinearMap) :=
    (differentiable_exp_smul_const ℝ
      (Matrix.mulVecLin A.toBlocks₂₂).toContinuousLinearMap).continuous
  have h1 : Continuous fun s : ℝ ↦ linearMemoryKernelMatrix A s *ᵥ (x (t - s) ∘ Sum.inl) := by
    have heq : (fun s : ℝ ↦ linearMemoryKernelMatrix A s *ᵥ (x (t - s) ∘ Sum.inl)) =
        fun s : ℝ ↦ (Matrix.mulVecLin A.toBlocks₁₂).toContinuousLinearMap
          ((NormedSpace.exp (s • (Matrix.mulVecLin A.toBlocks₂₂).toContinuousLinearMap))
            ((Matrix.mulVecLin A.toBlocks₂₁).toContinuousLinearMap (x (t - s) ∘ Sum.inl))) := by
      funext s
      rw [linearMemoryKernelMatrix_mulVec, Dynamics.Semigroup.exp_smul_mulVecLin_eq_exp_mulVec]
      rfl
    rw [heq]
    have hcomp : Continuous fun s : ℝ ↦ x (t - s) ∘ Sum.inl :=
      (sumFunEquivProd ι₁ ι₂).continuous.fst.comp
        (hx_cont.comp (continuous_const.sub continuous_id))
    exact (Matrix.mulVecLin A.toBlocks₁₂).toContinuousLinearMap.continuous.comp
      (hexp.clm_apply ((Matrix.mulVecLin A.toBlocks₂₁).toContinuousLinearMap.continuous.comp hcomp))
  have h2 : Continuous fun s : ℝ ↦
      A.toBlocks₁₂ *ᵥ (NormedSpace.exp (s • A.toBlocks₂₂) *ᵥ (b ∘ Sum.inr)) := by
    have heq : (fun s : ℝ ↦
          A.toBlocks₁₂ *ᵥ (NormedSpace.exp (s • A.toBlocks₂₂) *ᵥ (b ∘ Sum.inr))) =
        fun s : ℝ ↦ (Matrix.mulVecLin A.toBlocks₁₂).toContinuousLinearMap
          ((NormedSpace.exp (s • (Matrix.mulVecLin A.toBlocks₂₂).toContinuousLinearMap))
            (b ∘ Sum.inr)) := by
      funext s
      rw [Dynamics.Semigroup.exp_smul_mulVecLin_eq_exp_mulVec]
      rfl
    rw [heq]
    exact (Matrix.mulVecLin A.toBlocks₁₂).toContinuousLinearMap.continuous.comp
      (hexp.clm_apply continuous_const)
  have hsum :
      (fun s : ℝ ↦ A.toBlocks₁₂ *ᵥ (NormedSpace.exp (s • A.toBlocks₂₂) *ᵥ
        (A.toBlocks₂₁ *ᵥ (x (t - s) ∘ Sum.inl) + (b ∘ Sum.inr)))) =
      fun s : ℝ ↦ linearMemoryKernelMatrix A s *ᵥ (x (t - s) ∘ Sum.inl) +
        A.toBlocks₁₂ *ᵥ (NormedSpace.exp (s • A.toBlocks₂₂) *ᵥ (b ∘ Sum.inr)) := by
    funext s
    rw [linearMemoryKernelMatrix_mulVec, Matrix.mulVec_add, Matrix.mulVec_add]
  refine hmz.congr_deriv ?_
  rw [hsum, intervalIntegral.integral_add (h1.intervalIntegrable 0 t) (h2.intervalIntegrable 0 t)]

/-- **Exact Mori–Zwanzig equation for partitioned matrix-block systems with continuous
time-dependent forcing `b : ℝ → (ι₁ ⊕ ι₂ → ℝ)`**:
`x₁'(t) = A₁₁ x₁(t) + b₁(t) + A₁₂ e^{t A₂₂} x₂(0) +`
`∫₀ᵗ A₁₂ e^{s A₂₂} (A₂₁ x₁(t - s) + b₂(t - s)) ds`. -/
theorem hasDerivAt_resolved_matrixMZ_timeDep (A : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ)
    {b : ℝ → (ι₁ ⊕ ι₂ → ℝ)} (hb : Continuous b) (x₀ : ι₁ ⊕ ι₂ → ℝ)
    {x : ℝ → (ι₁ ⊕ ι₂ → ℝ)} (hx0 : x 0 = x₀)
    (hx : ∀ τ, HasDerivAt x (A *ᵥ x τ + b τ) τ) (t : ℝ) :
    HasDerivAt (fun τ ↦ x τ ∘ Sum.inl)
      (A.toBlocks₁₁ *ᵥ (x t ∘ Sum.inl) + (b t ∘ Sum.inl) +
        A.toBlocks₁₂ *ᵥ (NormedSpace.exp (t • A.toBlocks₂₂) *ᵥ (x₀ ∘ Sum.inr)) +
        ∫ s in (0 : ℝ)..t,
          A.toBlocks₁₂ *ᵥ (NormedSpace.exp (s • A.toBlocks₂₂) *ᵥ
            (A.toBlocks₂₁ *ᵥ (x (t - s) ∘ Sum.inl) + (b (t - s) ∘ Sum.inr)))) t := by
  let e := sumFunEquivProd ι₁ ι₂
  let y : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) := fun τ ↦ e (x τ)
  have hb₁ : Continuous (fun τ ↦ b τ ∘ Sum.inl) := e.continuous.fst.comp hb
  have hb₂ : Continuous (fun τ ↦ b τ ∘ Sum.inr) := e.continuous.snd.comp hb
  have hy0 : y 0 = e x₀ := congrArg e hx0
  have hy : ∀ τ, HasDerivAt y
      (blockLinearCLM
        (Matrix.mulVecLin A.toBlocks₁₁).toContinuousLinearMap
        (Matrix.mulVecLin A.toBlocks₁₂).toContinuousLinearMap
        (Matrix.mulVecLin A.toBlocks₂₁).toContinuousLinearMap
        (Matrix.mulVecLin A.toBlocks₂₂).toContinuousLinearMap (y τ) +
        (b τ ∘ Sum.inl, b τ ∘ Sum.inr)) τ := fun τ ↦ by
    have hd := e.hasFDerivAt.comp_hasDerivAt τ (hx τ)
    refine hd.congr_deriv ?_
    change e (A *ᵥ x τ + b τ) = _
    rw [e.map_add, sumFunEquivProd_block_mulVec A (x τ)]
    rfl
  have hmz := hasDerivAt_resolved_linearMZ_timeDep hb₂ hy0 hy t
  have hcurve : (fun τ ↦ (y τ).1) = fun τ ↦ x τ ∘ Sum.inl := rfl
  rw [hcurve] at hmz
  refine hmz.congr_deriv ?_
  simp_rw [Dynamics.Semigroup.exp_smul_mulVecLin_eq_exp_mulVec]
  rfl

end MatrixBlock

/-! ### 6. Concrete Non-Degenerate Block-Matrix Witness -/

section Witness

/-- Non-degenerate partitioned matrix on `Fin 2 ⊕ Fin 1` whose diagonal and off-diagonal blocks
(`A₁₁`, `A₁₂`, `A₂₁`, `A₂₂`) are all nonzero and non-commuting. -/
def witnessBlockMatrix : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (-1 : ℝ) else 1 / 2)
    (Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then (1 : ℝ) else -1)
    (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (2 : ℝ) else 1)
    (Matrix.of fun (_ _ : Fin 1) ↦ (-3 : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2606_23341.witnessBlockMatrix`. -/
theorem witnessBlockMatrix_def :
    witnessBlockMatrix =
      Matrix.fromBlocks
        (Matrix.of fun i j : Fin 2 ↦ if i = j then (-1 : ℝ) else 1 / 2)
        (Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then (1 : ℝ) else -1)
        (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (2 : ℝ) else 1)
        (Matrix.of fun (_ _ : Fin 1) ↦ (-3 : ℝ)) :=
  rfl

/-- Concrete nonzero affine forcing vector on `Fin 2 ⊕ Fin 1`. -/
def witnessBlockForcing : Fin 2 ⊕ Fin 1 → ℝ :=
  Sum.elim (fun i ↦ if i = 0 then 1 else -2) (fun _ ↦ 3)

/-- Concrete initial state on `Fin 2 ⊕ Fin 1` with nonzero resolved and unresolved entries. -/
def witnessBlockInit : Fin 2 ⊕ Fin 1 → ℝ :=
  Sum.elim (fun i ↦ if i = 0 then 2 else 1) (fun _ ↦ 4)

/-- Non-degeneracy check: every block of `Papers.arxiv_2606_23341.witnessBlockMatrix` is nonzero.
-/
theorem witnessBlockMatrix_blocks_ne_zero :
    witnessBlockMatrix.toBlocks₁₁ ≠ 0 ∧ witnessBlockMatrix.toBlocks₁₂ ≠ 0 ∧
      witnessBlockMatrix.toBlocks₂₁ ≠ 0 ∧ witnessBlockMatrix.toBlocks₂₂ ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h0 : witnessBlockMatrix.toBlocks₁₁ 0 0 = 0 := congrArg (fun M ↦ M 0 0) h
    simp [witnessBlockMatrix_def] at h0
  · intro h
    have h0 : witnessBlockMatrix.toBlocks₁₂ 0 0 = 0 := congrArg (fun M ↦ M 0 0) h
    simp [witnessBlockMatrix_def] at h0
  · intro h
    have h0 : witnessBlockMatrix.toBlocks₂₁ 0 0 = 0 := congrArg (fun M ↦ M 0 0) h
    simp [witnessBlockMatrix_def] at h0
  · intro h
    have h0 : witnessBlockMatrix.toBlocks₂₂ 0 0 = 0 := congrArg (fun M ↦ M 0 0) h
    simp [witnessBlockMatrix_def] at h0

/-- Existence and exact split Mori–Zwanzig evolution of the unique solution to the non-degenerate
`Fin 2 ⊕ Fin 1` affine linear system. -/
theorem hasDerivAt_witnessBlockMatrix_resolved :
    ∃! x : ℝ → (Fin 2 ⊕ Fin 1 → ℝ),
      x 0 = witnessBlockInit ∧
      (∀ t, HasDerivAt x (witnessBlockMatrix *ᵥ x t + witnessBlockForcing) t) ∧
      (∀ t, HasDerivAt (fun τ ↦ x τ ∘ Sum.inl)
        (witnessBlockMatrix.toBlocks₁₁ *ᵥ (x t ∘ Sum.inl) + (witnessBlockForcing ∘ Sum.inl) +
          witnessBlockMatrix.toBlocks₁₂ *ᵥ
            (NormedSpace.exp (t • witnessBlockMatrix.toBlocks₂₂) *ᵥ
              (witnessBlockInit ∘ Sum.inr)) +
          ((∫ s in (0 : ℝ)..t,
              linearMemoryKernelMatrix witnessBlockMatrix s *ᵥ (x (t - s) ∘ Sum.inl)) +
            ∫ s in (0 : ℝ)..t,
              witnessBlockMatrix.toBlocks₁₂ *ᵥ
                (NormedSpace.exp (s • witnessBlockMatrix.toBlocks₂₂) *ᵥ
                  (witnessBlockForcing ∘ Sum.inr)))) t) := by
  obtain ⟨x, hx, huniq⟩ :=
    existsUnique_affineLinearODE_matrix witnessBlockMatrix witnessBlockForcing witnessBlockInit
  refine ⟨x, ⟨hx.1, hx.2, fun t ↦ ?_⟩, fun y ⟨hy0, hy, _⟩ ↦ huniq y ⟨hy0, hy⟩⟩
  exact hasDerivAt_resolved_matrixMZ_split witnessBlockMatrix witnessBlockForcing
    witnessBlockInit hx.1 hx.2 t

end Witness

end Papers.arxiv_2606_23341

end

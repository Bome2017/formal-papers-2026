module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Facundo Franchino, Eloi Moliner, Vesa
   Välimäki, "Exact Factorisation and Fast Computation of Invertible Constant-Q Transforms",
   arXiv:2609.29119 (v1), https://arxiv.org/abs/2609.29119v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2609_29119.Adjoints
import Mathlib.Tactic

/-!
# Hilbert-Space Adjoints on `EuclideanSpace` and `PiLp 2` for Packed CQT Operators

This module bridges the explicit real inner products, real adjoints, and round-trip Fréchet
derivative from `Papers.arxiv_2609_29119.Adjoints` directly to Mathlib's canonical real inner
product spaces `EuclideanSpace ℝ (Fin n)`, `EuclideanSpace ℂ (Fin n)` (with `InnerProductSpace ℝ`
induced by `RCLike.toInnerProductSpaceReal`),
`PiLp 2 (fun l : Λ ↦ EuclideanSpace ℂ (Fin (fb.bandLen l)))`, and `ContinuousLinearMap.adjoint`
(`†`), corresponding to Sections 3.2 and 5.2 of Franchino, Moliner, and Välimäki
(arXiv:2609.29119v1) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_29119.realInner_euclidean_eq_realVecInner`,
  `Papers.arxiv_2609_29119.realInner_euclideanComplex_eq_complexRealInner`,
  `Papers.arxiv_2609_29119.realInner_bandFamily_eq_bandFamilyRealInner`: exact identification of
  Mathlib's real inner products on `EuclideanSpace ℝ`, `EuclideanSpace ℂ`, and `PiLp 2` with
  `realVecInner`, `complexRealInner`, and `bandFamilyRealInner`.
* `Papers.arxiv_2609_29119.packEuclideanCLM`,
  `Papers.arxiv_2609_29119.bandRouterEuclideanCLM`,
  `Papers.arxiv_2609_29119.dualRouterEuclideanCLM`,
  `Papers.arxiv_2609_29119.bandAnalysisEuclideanCLM`,
  `Papers.arxiv_2609_29119.bandPackedSynthesisEuclideanCLM`,
  `Papers.arxiv_2609_29119.cqtAnalysisEuclideanCLM`,
  `Papers.arxiv_2609_29119.packedSynthesisEuclideanCLM`: real `ContinuousLinearMap` wrappers for
  packing, routers, band analysis/synthesis, and full multi-band CQT analysis and synthesis.
* `Papers.arxiv_2609_29119.adjoint_packEuclideanCLM`,
  `Papers.arxiv_2609_29119.adjoint_bandRouterEuclideanCLM`,
  `Papers.arxiv_2609_29119.adjoint_dualRouterEuclideanCLM`,
  `Papers.arxiv_2609_29119.adjoint_bandAnalysisEuclideanCLM`,
  `Papers.arxiv_2609_29119.adjoint_bandPackedSynthesisEuclideanCLM`,
  `Papers.arxiv_2609_29119.adjoint_cqtAnalysisEuclideanCLM`,
  `Papers.arxiv_2609_29119.adjoint_packedSynthesisEuclideanCLM`: proofs that Mathlib's
  `ContinuousLinearMap.adjoint` (`†`) coincides with the explicit factored adjoints from
  `Adjoints.lean`.
* `Papers.arxiv_2609_29119.roundTripSquaredLossEuclidean`,
  `Papers.arxiv_2609_29119.roundTripBackpropGradEuclidean`,
  `Papers.arxiv_2609_29119.roundTripBackpropGradEuclideanCLM`,
  `Papers.arxiv_2609_29119.hasFDerivAt_roundTripSquaredLossEuclidean`: Fréchet derivative of the
  Euclidean round-trip squared-error loss via `T† ∘ S†`, matching `roundTripBackpropGradCLM`.

## Source correspondence

* Section 3.2 (Equations 13–14, lines 421–439) ↔ `packEuclideanCLM`, `bandRouterEuclideanCLM`,
  `dualRouterEuclideanCLM`, `bandAnalysisEuclideanCLM`, `bandPackedSynthesisEuclideanCLM`,
  `cqtAnalysisEuclideanCLM`, `packedSynthesisEuclideanCLM`, and their `adjoint_*` theorems.
* Section 5.2 (lines 582–587) ↔ `roundTripSquaredLossEuclidean`, `roundTripBackpropGradEuclidean`,
  `roundTripBackpropGradEuclideanCLM`, `hasFDerivAt_roundTripSquaredLossEuclidean`.

## Formalization notes

None.
-/

public section

open scoped InnerProductSpace RealInnerProductSpace ComplexConjugate

namespace Papers.arxiv_2609_29119

/-! ### 1. Inner-Product Identifications on `EuclideanSpace` and `PiLp 2` -/

/-- Mathlib's real inner product on `EuclideanSpace ℝ (Fin n)` equals `realVecInner`. -/
theorem realInner_euclidean_eq_realVecInner {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, y⟫_ℝ = realVecInner x.ofLp y.ofLp := by
  rw [PiLp.inner_apply, realVecInner_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

/-- Squared Euclidean norm on `EuclideanSpace ℝ (Fin n)` equals `signalSqNorm`. -/
theorem norm_sq_euclidean_eq_signalSqNorm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = signalSqNorm x.ofLp := by
  rw [(real_inner_self_eq_norm_sq x).symm, realInner_euclidean_eq_realVecInner, signalSqNorm_def]

/-- Mathlib's real inner product on `EuclideanSpace ℂ (Fin n)` (induced by
`RCLike.toInnerProductSpaceReal`) equals `complexRealInner`. -/
theorem realInner_euclideanComplex_eq_complexRealInner {n : ℕ}
    (u v : EuclideanSpace ℂ (Fin n)) :
    ⟪u, v⟫_ℝ = complexRealInner u.ofLp v.ofLp := by
  rw [PiLp.inner_apply, complexRealInner_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (v.ofLp j * star (u.ofLp j)).re = (star (u.ofLp j) * v.ofLp j).re
  rw [mul_comm]

/-- Mathlib's real inner product on `PiLp 2 (fun l : Λ ↦ EuclideanSpace ℂ (Fin (fb.bandLen l)))`
equals `bandFamilyRealInner`. -/
theorem realInner_bandFamily_eq_bandFamilyRealInner {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ)
    (c d : PiLp 2 (fun l : Λ ↦ EuclideanSpace ℂ (Fin (fb.bandLen l)))) :
    ⟪c, d⟫_ℝ = bandFamilyRealInner fb (fun l ↦ (c.ofLp l).ofLp) (fun l ↦ (d.ofLp l).ofLp) := by
  rw [PiLp.inner_apply, bandFamilyRealInner_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact realInner_euclideanComplex_eq_complexRealInner (c.ofLp l) (d.ofLp l)

/-- Unwrap a `PiLp 2` multi-band CQT coefficient vector into a raw dependent function. -/
@[expose] def bandFamilyOfLp {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ)
    (c : PiLp 2 (fun l : Λ ↦ EuclideanSpace ℂ (Fin (fb.bandLen l))))
    (l : Λ) : Fin (fb.bandLen l) → ℂ :=
  (c.ofLp l).ofLp

/-- Wrap a raw dependent multi-band CQT coefficient family into `PiLp 2`. -/
@[expose] def bandFamilyToLp {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ)
    (c : (l : Λ) → Fin (fb.bandLen l) → ℂ) :
    PiLp 2 (fun l : Λ ↦ EuclideanSpace ℂ (Fin (fb.bandLen l))) :=
  WithLp.toLp 2 fun l ↦ WithLp.toLp 2 (c l)

@[simp]
theorem bandFamilyOfLp_toLp {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ)
    (c : (l : Λ) → Fin (fb.bandLen l) → ℂ) :
    bandFamilyOfLp fb (bandFamilyToLp fb c) = c := by
  rfl

@[simp]
theorem bandFamilyToLp_ofLp {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ)
    (c : PiLp 2 (fun l : Λ ↦ EuclideanSpace ℂ (Fin (fb.bandLen l)))) :
    bandFamilyToLp fb (bandFamilyOfLp fb c) = c := by
  rfl

private lemma bandAnalysisAdjoint_add {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ) (u₁ u₂ : Fin (fb.bandLen l) → ℂ) :
    bandAnalysisAdjoint fb l (u₁ + u₂) =
      bandAnalysisAdjoint fb l u₁ + bandAnalysisAdjoint fb l u₂ := by
  simp only [bandAnalysisAdjoint_def, Matrix.mulVec_add, bandRouterAdjoint_def,
    conjLinearAdjoint_add, unpackSignal_add, smul_add]

private lemma bandAnalysisAdjoint_smul {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ) (a : ℝ) (u : Fin (fb.bandLen l) → ℂ) :
    bandAnalysisAdjoint fb l (a • u) = a • bandAnalysisAdjoint fb l u := by
  have hmul : ∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (v : Fin n → ℂ),
      M.mulVec (a • v) = a • M.mulVec v := fun M v ↦ Matrix.mulVec_smul M (a : ℂ) v
  rw [bandAnalysisAdjoint_def, bandAnalysisAdjoint_def, hmul, bandRouterAdjoint_def,
    bandRouterAdjoint_def, conjLinearAdjoint_smul, hmul, unpackSignal_smul, smul_comm]

private lemma bandSynthesisAdjoint_add {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (y₁ y₂ : Fin (2 * L) → ℝ) :
    bandSynthesisAdjoint fb l (y₁ + y₂) =
      bandSynthesisAdjoint fb l y₁ + bandSynthesisAdjoint fb l y₂ := by
  simp only [bandSynthesisAdjoint_def, packSignal_add, Matrix.mulVec_add, dualRouterAdjoint_def,
    conjLinearAdjoint_add, smul_add]

private lemma bandSynthesisAdjoint_smul {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (a : ℝ) (y : Fin (2 * L) → ℝ) :
    bandSynthesisAdjoint fb l (a • y) = a • bandSynthesisAdjoint fb l y := by
  have hmul : ∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (v : Fin n → ℂ),
      M.mulVec (a • v) = a • M.mulVec v := fun M v ↦ Matrix.mulVec_smul M (a : ℂ) v
  simp only [bandSynthesisAdjoint_def, packSignal_smul, hmul, dualRouterAdjoint_def,
    conjLinearAdjoint_smul]
  ext m
  simp [Complex.real_smul]
  ring

private lemma bandPackedSynthesis_smul {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (a : ℝ) (c : Fin (fb.bandLen l) → ℂ) :
    bandPackedSynthesis fb l (a • c) = a • bandPackedSynthesis fb l c := by
  have hmul : ∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (v : Fin n → ℂ),
      M.mulVec (a • v) = a • M.mulVec v := fun M v ↦ Matrix.mulVec_smul M (a : ℂ) v
  simp only [bandPackedSynthesis_def, hmul, dualRouter_eq_conjLinearOp, conjLinearOp_smul,
    unpackSignal_smul]

private lemma packedSynthesis_smul' {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (a : ℝ) (c : (l : Λ) → Fin (fb.bandLen l) → ℂ) :
    packedSynthesis fb (a • c) = a • packedSynthesis fb c := by
  have hmul : ∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (v : Fin n → ℂ),
      M.mulVec (a • v) = a • M.mulVec v := fun M v ↦ Matrix.mulVec_smul M (a : ℂ) v
  rw [packedSynthesis_def, packedSynthesis_def]
  have hsum : (∑ l : Λ, dualRouter fb l ((dftMatrix (fb.bandLen l)).mulVec ((a • c) l))) =
      a • ∑ l : Λ, dualRouter fb l ((dftMatrix (fb.bandLen l)).mulVec (c l)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Pi.smul_apply, hmul, dualRouter_eq_conjLinearOp, dualRouter_eq_conjLinearOp,
      conjLinearOp_smul]
  rw [hsum, hmul, unpackSignal_smul]

/-! ### 2. Continuous Real-Linear Wrappers and Mathlib Hilbert Adjoints (`†`) -/

/-- Sample packing `P : EuclideanSpace ℝ (Fin (2 * L)) →L[ℝ] EuclideanSpace ℂ (Fin L)`. -/
noncomputable def packEuclideanCLM (L : ℕ) :
    EuclideanSpace ℝ (Fin (2 * L)) →L[ℝ] EuclideanSpace ℂ (Fin L) :=
  ({ toFun := fun x ↦ WithLp.toLp 2 (packSignal x.ofLp)
     map_add' := fun x y ↦ by ext j; exact congrFun (packSignal_add x.ofLp y.ofLp) j
     map_smul' := fun a x ↦ by
       ext j; simpa using congrFun (packSignal_smul a x.ofLp) j } :
    EuclideanSpace ℝ (Fin (2 * L)) →ₗ[ℝ] EuclideanSpace ℂ (Fin L)).toContinuousLinearMap

/-- Sample unpacking `P⁻¹ : EuclideanSpace ℂ (Fin L) →L[ℝ] EuclideanSpace ℝ (Fin (2 * L))`. -/
noncomputable def unpackEuclideanCLM (L : ℕ) :
    EuclideanSpace ℂ (Fin L) →L[ℝ] EuclideanSpace ℝ (Fin (2 * L)) :=
  ({ toFun := fun z ↦ WithLp.toLp 2 (unpackSignal z.ofLp)
     map_add' := fun z w ↦ by ext j; exact congrFun (unpackSignal_add z.ofLp w.ofLp) j
     map_smul' := fun a z ↦ by
       ext j; simp [unpackSignal_smul] } :
    EuclideanSpace ℂ (Fin L) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * L))).toContinuousLinearMap

@[simp] theorem packEuclideanCLM_apply (L : ℕ) (x : EuclideanSpace ℝ (Fin (2 * L))) :
    (packEuclideanCLM L x).ofLp = packSignal x.ofLp := by
  rfl

@[simp] theorem unpackEuclideanCLM_apply (L : ℕ) (z : EuclideanSpace ℂ (Fin L)) :
    (unpackEuclideanCLM L z).ofLp = unpackSignal z.ofLp := by
  rfl

/-- Mathlib Hilbert adjoint of `packEuclideanCLM` equals `unpackEuclideanCLM` (`P† = P⁻¹`). -/
theorem adjoint_packEuclideanCLM (L : ℕ) :
    ContinuousLinearMap.adjoint (packEuclideanCLM L) = unpackEuclideanCLM L := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro z x
  rw [real_inner_comm, real_inner_comm _ z, realInner_euclidean_eq_realVecInner,
    realInner_euclideanComplex_eq_complexRealInner, packEuclideanCLM_apply,
    unpackEuclideanCLM_apply, packSignal_realAdjoint]

/-- Mathlib Hilbert adjoint of `unpackEuclideanCLM` equals `packEuclideanCLM` (`(P⁻¹)† = P`). -/
theorem adjoint_unpackEuclideanCLM (L : ℕ) :
    ContinuousLinearMap.adjoint (unpackEuclideanCLM L) = packEuclideanCLM L := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x z
  rw [real_inner_comm, real_inner_comm _ x, realInner_euclideanComplex_eq_complexRealInner,
    realInner_euclidean_eq_realVecInner, unpackEuclideanCLM_apply, packEuclideanCLM_apply,
    unpackSignal_realAdjoint]

/-- Packed band router `R_λ : EuclideanSpace ℂ (Fin L) →L[ℝ] EuclideanSpace ℂ (Fin M_λ)`. -/
noncomputable def bandRouterEuclideanCLM {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ) :
    EuclideanSpace ℂ (Fin L) →L[ℝ] EuclideanSpace ℂ (Fin (fb.bandLen l)) :=
  ({ toFun := fun Z ↦ WithLp.toLp 2 (bandRouter fb l Z.ofLp)
     map_add' := fun Z₁ Z₂ ↦ by
       ext m; simp [bandRouter_eq_conjLinearOp, conjLinearOp_add]
     map_smul' := fun a Z ↦ by
       ext m; simp [bandRouter_eq_conjLinearOp, conjLinearOp_smul] } :
    EuclideanSpace ℂ (Fin L) →ₗ[ℝ] EuclideanSpace ℂ (Fin (fb.bandLen l))).toContinuousLinearMap

/-- Explicit real adjoint `R_λ† : EuclideanSpace ℂ (Fin M_λ) →L[ℝ] EuclideanSpace ℂ (Fin L)`. -/
noncomputable def bandRouterAdjointEuclideanCLM {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ) :
    EuclideanSpace ℂ (Fin (fb.bandLen l)) →L[ℝ] EuclideanSpace ℂ (Fin L) :=
  ({ toFun := fun u ↦ WithLp.toLp 2 (bandRouterAdjoint fb l u.ofLp)
     map_add' := fun u₁ u₂ ↦ by
       ext q; simp [bandRouterAdjoint_def, conjLinearAdjoint_add]
     map_smul' := fun a u ↦ by
       ext q; simp [bandRouterAdjoint_def, conjLinearAdjoint_smul] } :
    EuclideanSpace ℂ (Fin (fb.bandLen l)) →ₗ[ℝ] EuclideanSpace ℂ (Fin L)).toContinuousLinearMap

@[simp] theorem bandRouterEuclideanCLM_apply {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ) (Z : EuclideanSpace ℂ (Fin L)) :
    (bandRouterEuclideanCLM fb l Z).ofLp = bandRouter fb l Z.ofLp := by
  rfl

@[simp] theorem bandRouterAdjointEuclideanCLM_apply {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ) (u : EuclideanSpace ℂ (Fin (fb.bandLen l))) :
    (bandRouterAdjointEuclideanCLM fb l u).ofLp = bandRouterAdjoint fb l u.ofLp := by
  rfl

/-- Mathlib Hilbert adjoint of `bandRouterEuclideanCLM` equals `bandRouterAdjointEuclideanCLM`. -/
theorem adjoint_bandRouterEuclideanCLM {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ) :
    ContinuousLinearMap.adjoint (bandRouterEuclideanCLM fb l) =
      bandRouterAdjointEuclideanCLM fb l := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u Z
  rw [real_inner_comm, real_inner_comm _ u, realInner_euclideanComplex_eq_complexRealInner,
    realInner_euclideanComplex_eq_complexRealInner,
    bandRouterEuclideanCLM_apply, bandRouterAdjointEuclideanCLM_apply, complexRealInner_bandRouter]

/-- Dual router `R̃_λ : EuclideanSpace ℂ (Fin M_λ) →L[ℝ] EuclideanSpace ℂ (Fin L)`. -/
noncomputable def dualRouterEuclideanCLM {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) :
    EuclideanSpace ℂ (Fin (fb.bandLen l)) →L[ℝ] EuclideanSpace ℂ (Fin L) :=
  ({ toFun := fun u ↦ WithLp.toLp 2 (dualRouter fb l u.ofLp)
     map_add' := fun u₁ u₂ ↦ by
       ext q; simp [dualRouter_eq_conjLinearOp, conjLinearOp_add]
     map_smul' := fun a u ↦ by
       ext q; simp [dualRouter_eq_conjLinearOp, conjLinearOp_smul] } :
    EuclideanSpace ℂ (Fin (fb.bandLen l)) →ₗ[ℝ] EuclideanSpace ℂ (Fin L)).toContinuousLinearMap

/-- Explicit real adjoint `R̃_λ† : EuclideanSpace ℂ (Fin L) →L[ℝ] EuclideanSpace ℂ (Fin M_λ)`. -/
noncomputable def dualRouterAdjointEuclideanCLM {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) :
    EuclideanSpace ℂ (Fin L) →L[ℝ] EuclideanSpace ℂ (Fin (fb.bandLen l)) :=
  ({ toFun := fun Z ↦ WithLp.toLp 2 (dualRouterAdjoint fb l Z.ofLp)
     map_add' := fun Z₁ Z₂ ↦ by
       ext m; simp [dualRouterAdjoint_def, conjLinearAdjoint_add]
     map_smul' := fun a Z ↦ by
       ext m; simp [dualRouterAdjoint_def, conjLinearAdjoint_smul] } :
    EuclideanSpace ℂ (Fin L) →ₗ[ℝ] EuclideanSpace ℂ (Fin (fb.bandLen l))).toContinuousLinearMap

@[simp] theorem dualRouterEuclideanCLM_apply {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (u : EuclideanSpace ℂ (Fin (fb.bandLen l))) :
    (dualRouterEuclideanCLM fb l u).ofLp = dualRouter fb l u.ofLp := by
  rfl

@[simp] theorem dualRouterAdjointEuclideanCLM_apply {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (Z : EuclideanSpace ℂ (Fin L)) :
    (dualRouterAdjointEuclideanCLM fb l Z).ofLp = dualRouterAdjoint fb l Z.ofLp := by
  rfl

/-- Mathlib Hilbert adjoint of `dualRouterEuclideanCLM` equals `dualRouterAdjointEuclideanCLM`. -/
theorem adjoint_dualRouterEuclideanCLM {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) :
    ContinuousLinearMap.adjoint (dualRouterEuclideanCLM fb l) =
      dualRouterAdjointEuclideanCLM fb l := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro Z u
  rw [real_inner_comm, real_inner_comm _ Z, realInner_euclideanComplex_eq_complexRealInner,
    realInner_euclideanComplex_eq_complexRealInner,
    dualRouterEuclideanCLM_apply, dualRouterAdjointEuclideanCLM_apply, complexRealInner_dualRouter]

/-- Single-band CQT analysis
`T_λ : EuclideanSpace ℝ (Fin (2 * L)) →L[ℝ] EuclideanSpace ℂ (Fin M_λ)`. -/
noncomputable def bandAnalysisEuclideanCLM {L : ℕ} {Λ : Type*}
    (fb : CQTFilterbank L Λ) (l : Λ) :
    EuclideanSpace ℝ (Fin (2 * L)) →L[ℝ] EuclideanSpace ℂ (Fin (fb.bandLen l)) :=
  ({ toFun := fun x ↦ WithLp.toLp 2 (bandAnalysis fb l x.ofLp)
     map_add' := fun x₁ x₂ ↦ by ext m; exact congrFun (bandAnalysis_add fb l x₁.ofLp x₂.ofLp) m
     map_smul' := fun a x ↦ by
       ext m; simpa using congrFun (bandAnalysis_smul fb l a x.ofLp) m } :
    EuclideanSpace ℝ (Fin (2 * L)) →ₗ[ℝ]
      EuclideanSpace ℂ (Fin (fb.bandLen l))).toContinuousLinearMap

/-- Single-band CQT analysis real adjoint `T_λ†`. -/
noncomputable def bandAnalysisAdjointEuclideanCLM {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ) :
    EuclideanSpace ℂ (Fin (fb.bandLen l)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * L)) :=
  ({ toFun := fun c_l ↦ WithLp.toLp 2 (bandAnalysisAdjoint fb l c_l.ofLp)
     map_add' := fun u₁ u₂ ↦ by
       ext j; exact congrFun (bandAnalysisAdjoint_add fb l u₁.ofLp u₂.ofLp) j
     map_smul' := fun a u ↦ by
       ext j; simpa using congrFun (bandAnalysisAdjoint_smul fb l a u.ofLp) j } :
    EuclideanSpace ℂ (Fin (fb.bandLen l)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (2 * L))).toContinuousLinearMap

@[simp] theorem bandAnalysisEuclideanCLM_apply {L : ℕ} {Λ : Type*}
    (fb : CQTFilterbank L Λ) (l : Λ) (x : EuclideanSpace ℝ (Fin (2 * L))) :
    (bandAnalysisEuclideanCLM fb l x).ofLp = bandAnalysis fb l x.ofLp := by
  rfl

@[simp] theorem bandAnalysisAdjointEuclideanCLM_apply {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ) (c_l : EuclideanSpace ℂ (Fin (fb.bandLen l))) :
    (bandAnalysisAdjointEuclideanCLM fb l c_l).ofLp = bandAnalysisAdjoint fb l c_l.ofLp := by
  rfl

/-- Mathlib Hilbert adjoint of `bandAnalysisEuclideanCLM` equals
`bandAnalysisAdjointEuclideanCLM`. -/
theorem adjoint_bandAnalysisEuclideanCLM {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ) (hM : 0 < fb.bandLen l) :
    ContinuousLinearMap.adjoint (bandAnalysisEuclideanCLM fb l) =
      bandAnalysisAdjointEuclideanCLM fb l := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro c_l x
  rw [real_inner_comm, real_inner_comm _ c_l, realInner_euclidean_eq_realVecInner,
    realInner_euclideanComplex_eq_complexRealInner, bandAnalysisEuclideanCLM_apply,
    bandAnalysisAdjointEuclideanCLM_apply, bandAnalysis_realAdjoint fb l hM]

/-- Single-band packed synthesis
`S_λ : EuclideanSpace ℂ (Fin M_λ) →L[ℝ] EuclideanSpace ℝ (Fin (2 * L))`. -/
noncomputable def bandPackedSynthesisEuclideanCLM {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) :
    EuclideanSpace ℂ (Fin (fb.bandLen l)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * L)) :=
  ({ toFun := fun c_l ↦ WithLp.toLp 2 (bandPackedSynthesis fb l c_l.ofLp)
     map_add' := fun c₁ c₂ ↦ by
       ext j; exact congrFun (bandPackedSynthesis_add fb l c₁.ofLp c₂.ofLp) j
     map_smul' := fun a c ↦ by
       ext j; simpa using congrFun (bandPackedSynthesis_smul fb l a c.ofLp) j } :
    EuclideanSpace ℂ (Fin (fb.bandLen l)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (2 * L))).toContinuousLinearMap

/-- Single-band packed synthesis real adjoint `S_λ†`. -/
noncomputable def bandSynthesisAdjointEuclideanCLM {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) :
    EuclideanSpace ℝ (Fin (2 * L)) →L[ℝ] EuclideanSpace ℂ (Fin (fb.bandLen l)) :=
  ({ toFun := fun y ↦ WithLp.toLp 2 (bandSynthesisAdjoint fb l y.ofLp)
     map_add' := fun y₁ y₂ ↦ by
       ext m; exact congrFun (bandSynthesisAdjoint_add fb l y₁.ofLp y₂.ofLp) m
     map_smul' := fun a y ↦ by
       ext m; simpa using congrFun (bandSynthesisAdjoint_smul fb l a y.ofLp) m } :
    EuclideanSpace ℝ (Fin (2 * L)) →ₗ[ℝ]
      EuclideanSpace ℂ (Fin (fb.bandLen l))).toContinuousLinearMap

@[simp] theorem bandPackedSynthesisEuclideanCLM_apply {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (c_l : EuclideanSpace ℂ (Fin (fb.bandLen l))) :
    (bandPackedSynthesisEuclideanCLM fb l c_l).ofLp = bandPackedSynthesis fb l c_l.ofLp := by
  rfl

@[simp] theorem bandSynthesisAdjointEuclideanCLM_apply {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (y : EuclideanSpace ℝ (Fin (2 * L))) :
    (bandSynthesisAdjointEuclideanCLM fb l y).ofLp = bandSynthesisAdjoint fb l y.ofLp := by
  rfl

/-- Mathlib Hilbert adjoint of `bandPackedSynthesisEuclideanCLM` equals
`bandSynthesisAdjointEuclideanCLM`. -/
theorem adjoint_bandPackedSynthesisEuclideanCLM {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (hM : 0 < fb.bandLen l) :
    ContinuousLinearMap.adjoint (bandPackedSynthesisEuclideanCLM fb l) =
      bandSynthesisAdjointEuclideanCLM fb l := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro y c_l
  rw [real_inner_comm, real_inner_comm _ y, realInner_euclideanComplex_eq_complexRealInner,
    realInner_euclidean_eq_realVecInner, bandPackedSynthesisEuclideanCLM_apply,
    bandSynthesisAdjointEuclideanCLM_apply, bandPackedSynthesis_realAdjoint fb l hM]

/-- Multi-band CQT analysis operator `T` as a real `ContinuousLinearMap` into `PiLp 2`. -/
noncomputable def cqtAnalysisEuclideanCLM {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) :
    EuclideanSpace ℝ (Fin (2 * L)) →L[ℝ]
      PiLp 2 (fun l : Λ ↦ EuclideanSpace ℂ (Fin (fb.bandLen l))) :=
  ({ toFun := fun x ↦ bandFamilyToLp fb (cqtAnalysis fb x.ofLp)
     map_add' := fun x₁ x₂ ↦ by
       ext l m
       dsimp only [bandFamilyToLp]
       exact congrFun (congrFun (cqtAnalysis_add fb x₁.ofLp x₂.ofLp) l) m
     map_smul' := fun a x ↦ by
       ext l m
       dsimp only [bandFamilyToLp]
       simpa using congrFun (congrFun (cqtAnalysis_smul fb a x.ofLp) l) m } :
    EuclideanSpace ℝ (Fin (2 * L)) →ₗ[ℝ]
      PiLp 2 (fun l : Λ ↦ EuclideanSpace ℂ (Fin (fb.bandLen l)))).toContinuousLinearMap

/-- Multi-band CQT analysis real adjoint `T†` as a real `ContinuousLinearMap` from `PiLp 2`. -/
noncomputable def cqtAnalysisAdjointEuclideanCLM {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) :
    PiLp 2 (fun l : Λ ↦ EuclideanSpace ℂ (Fin (fb.bandLen l))) →L[ℝ]
      EuclideanSpace ℝ (Fin (2 * L)) :=
  ({ toFun := fun c ↦ WithLp.toLp 2 (cqtAnalysisAdjoint fb (bandFamilyOfLp fb c))
     map_add' := fun c₁ c₂ ↦ by
       ext j
       simp only [WithLp.ofLp_add, Pi.add_apply, cqtAnalysisAdjoint_def, Finset.sum_apply,
         ← Finset.sum_add_distrib]
       refine Finset.sum_congr rfl fun l _ ↦ ?_
       exact congrFun (bandAnalysisAdjoint_add fb l (bandFamilyOfLp fb c₁ l)
         (bandFamilyOfLp fb c₂ l)) j
     map_smul' := fun a c ↦ by
       ext j
       simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
         cqtAnalysisAdjoint_def, Finset.sum_apply, Finset.mul_sum]
       refine Finset.sum_congr rfl fun l _ ↦ ?_
       dsimp only [bandFamilyOfLp]
       simpa using congrFun (bandAnalysisAdjoint_smul fb l a (c.ofLp l).ofLp) j } :
    PiLp 2 (fun l : Λ ↦ EuclideanSpace ℂ (Fin (fb.bandLen l))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (2 * L))).toContinuousLinearMap

@[simp] theorem cqtAnalysisEuclideanCLM_apply {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (x : EuclideanSpace ℝ (Fin (2 * L))) :
    bandFamilyOfLp fb (cqtAnalysisEuclideanCLM fb x) = cqtAnalysis fb x.ofLp := by
  rfl

@[simp] theorem cqtAnalysisAdjointEuclideanCLM_apply {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ)
    (c : PiLp 2 (fun l : Λ ↦ EuclideanSpace ℂ (Fin (fb.bandLen l)))) :
    (cqtAnalysisAdjointEuclideanCLM fb c).ofLp =
      cqtAnalysisAdjoint fb (bandFamilyOfLp fb c) := by
  rfl

/-- Mathlib Hilbert adjoint of `cqtAnalysisEuclideanCLM` equals
`cqtAnalysisAdjointEuclideanCLM`. -/
theorem adjoint_cqtAnalysisEuclideanCLM {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (hM : ∀ l : Λ, 0 < fb.bandLen l) :
    ContinuousLinearMap.adjoint (cqtAnalysisEuclideanCLM fb) =
      cqtAnalysisAdjointEuclideanCLM fb := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro c x
  rw [real_inner_comm, real_inner_comm _ c, realInner_euclidean_eq_realVecInner,
    realInner_bandFamily_eq_bandFamilyRealInner]
  exact (cqtAnalysis_realAdjoint fb hM x.ofLp (bandFamilyOfLp fb c)).symm

/-- Multi-band packed CQT synthesis operator `S` as a real `ContinuousLinearMap` from `PiLp 2`. -/
noncomputable def packedSynthesisEuclideanCLM {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) :
    PiLp 2 (fun l : Λ ↦ EuclideanSpace ℂ (Fin (fb.bandLen l))) →L[ℝ]
      EuclideanSpace ℝ (Fin (2 * L)) :=
  ({ toFun := fun c ↦ WithLp.toLp 2 (packedSynthesis fb (bandFamilyOfLp fb c))
     map_add' := fun c₁ c₂ ↦ by
       ext j
       exact congrFun (packedSynthesis_add fb (bandFamilyOfLp fb c₁) (bandFamilyOfLp fb c₂)) j
     map_smul' := fun a c ↦ by
       ext j
       have hsmul : bandFamilyOfLp fb (a • c) = a • bandFamilyOfLp fb c := rfl
       rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, hsmul]
       simpa using congrFun (packedSynthesis_smul' fb a (bandFamilyOfLp fb c)) j } :
    PiLp 2 (fun l : Λ ↦ EuclideanSpace ℂ (Fin (fb.bandLen l))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (2 * L))).toContinuousLinearMap

/-- Multi-band packed CQT synthesis real adjoint `S†` as a real `ContinuousLinearMap` into
`PiLp 2`. -/
noncomputable def packedSynthesisAdjointEuclideanCLM {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) :
    EuclideanSpace ℝ (Fin (2 * L)) →L[ℝ]
      PiLp 2 (fun l : Λ ↦ EuclideanSpace ℂ (Fin (fb.bandLen l))) :=
  ({ toFun := fun y ↦ bandFamilyToLp fb (packedSynthesisAdjoint fb y.ofLp)
     map_add' := fun y₁ y₂ ↦ by
       ext l m
       dsimp only [bandFamilyToLp]
       simp only [WithLp.ofLp_add, Pi.add_apply, packedSynthesisAdjoint_def]
       exact congrFun (bandSynthesisAdjoint_add fb l y₁.ofLp y₂.ofLp) m
     map_smul' := fun a y ↦ by
       ext l m
       dsimp only [bandFamilyToLp]
       simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, packedSynthesisAdjoint_def]
       simpa using congrFun (bandSynthesisAdjoint_smul fb l a y.ofLp) m } :
    EuclideanSpace ℝ (Fin (2 * L)) →ₗ[ℝ]
      PiLp 2 (fun l : Λ ↦ EuclideanSpace ℂ (Fin (fb.bandLen l)))).toContinuousLinearMap

@[simp] theorem packedSynthesisEuclideanCLM_apply {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ)
    (c : PiLp 2 (fun l : Λ ↦ EuclideanSpace ℂ (Fin (fb.bandLen l)))) :
    (packedSynthesisEuclideanCLM fb c).ofLp = packedSynthesis fb (bandFamilyOfLp fb c) := by
  rfl

@[simp] theorem packedSynthesisAdjointEuclideanCLM_apply {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (y : EuclideanSpace ℝ (Fin (2 * L))) :
    bandFamilyOfLp fb (packedSynthesisAdjointEuclideanCLM fb y) =
      packedSynthesisAdjoint fb y.ofLp := by
  rfl

/-- Mathlib Hilbert adjoint of `packedSynthesisEuclideanCLM` equals
`packedSynthesisAdjointEuclideanCLM`. -/
theorem adjoint_packedSynthesisEuclideanCLM {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (hM : ∀ l : Λ, 0 < fb.bandLen l) :
    ContinuousLinearMap.adjoint (packedSynthesisEuclideanCLM fb) =
      packedSynthesisAdjointEuclideanCLM fb := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro y c
  rw [real_inner_comm, real_inner_comm _ y, realInner_bandFamily_eq_bandFamilyRealInner,
    realInner_euclidean_eq_realVecInner]
  exact (packedSynthesis_realAdjoint fb hM (bandFamilyOfLp fb c) y.ofLp).symm

/-! ### 3. Round-Trip Squared Loss and Fréchet Derivative on `EuclideanSpace ℝ` -/

/-- The round-trip squared-error loss `(1 / 2) ‖S(T x) - y‖^2` on
`EuclideanSpace ℝ (Fin (2 * L))`. -/
noncomputable def roundTripSquaredLossEuclidean {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (y x : EuclideanSpace ℝ (Fin (2 * L))) : ℝ :=
  (2 : ℝ)⁻¹ * ‖packedSynthesisEuclideanCLM fb (cqtAnalysisEuclideanCLM fb x) - y‖ ^ 2

theorem roundTripSquaredLossEuclidean_eq {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (y x : EuclideanSpace ℝ (Fin (2 * L))) :
    roundTripSquaredLossEuclidean fb y x = roundTripSquaredLoss fb y.ofLp x.ofLp := by
  rw [roundTripSquaredLossEuclidean, norm_sq_euclidean_eq_signalSqNorm, roundTripSquaredLoss_def]
  rfl

/-- The round-trip backpropagation gradient `T†(S†(S(T x) - y))` on
`EuclideanSpace ℝ (Fin (2 * L))`, formed directly from Mathlib's `ContinuousLinearMap.adjoint`. -/
noncomputable def roundTripBackpropGradEuclidean {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (y x : EuclideanSpace ℝ (Fin (2 * L))) :
    EuclideanSpace ℝ (Fin (2 * L)) :=
  ContinuousLinearMap.adjoint (cqtAnalysisEuclideanCLM fb)
    (ContinuousLinearMap.adjoint (packedSynthesisEuclideanCLM fb)
      (packedSynthesisEuclideanCLM fb (cqtAnalysisEuclideanCLM fb x) - y))

theorem roundTripBackpropGradEuclidean_eq {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (hM : ∀ l : Λ, 0 < fb.bandLen l)
    (y x : EuclideanSpace ℝ (Fin (2 * L))) :
    (roundTripBackpropGradEuclidean fb y x).ofLp =
      roundTripBackpropGrad fb y.ofLp x.ofLp := by
  rw [roundTripBackpropGradEuclidean, adjoint_cqtAnalysisEuclideanCLM fb hM,
    adjoint_packedSynthesisEuclideanCLM fb hM, roundTripBackpropGrad_def]
  rfl

/-- The continuous linear functional `δ ↦ ⟪T†(S†(S(T x) - y)), δ⟫_ℝ` on
`EuclideanSpace ℝ (Fin (2 * L))`. -/
noncomputable def roundTripBackpropGradEuclideanCLM {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (y x : EuclideanSpace ℝ (Fin (2 * L))) :
    EuclideanSpace ℝ (Fin (2 * L)) →L[ℝ] ℝ :=
  innerSL ℝ (roundTripBackpropGradEuclidean fb y x)

@[simp] theorem roundTripBackpropGradEuclideanCLM_apply {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (y x δ : EuclideanSpace ℝ (Fin (2 * L))) :
    roundTripBackpropGradEuclideanCLM fb y x δ =
      ⟪roundTripBackpropGradEuclidean fb y x, δ⟫_ℝ := by
  rfl

theorem roundTripBackpropGradEuclideanCLM_eq_roundTripBackpropGradCLM
    {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (hM : ∀ l : Λ, 0 < fb.bandLen l)
    (y x δ : EuclideanSpace ℝ (Fin (2 * L))) :
    roundTripBackpropGradEuclideanCLM fb y x δ =
      roundTripBackpropGradCLM fb y.ofLp x.ofLp δ.ofLp := by
  rw [roundTripBackpropGradEuclideanCLM_apply, realInner_euclidean_eq_realVecInner,
    roundTripBackpropGradEuclidean_eq fb hM, roundTripBackpropGradCLM_apply]

/-- Fréchet differentiability of `roundTripSquaredLossEuclidean fb y` on
`EuclideanSpace ℝ (Fin (2 * L))`, with derivative `roundTripBackpropGradEuclideanCLM fb y x`
given by `T† ∘ S†` and matching `roundTripBackpropGradCLM`. -/
theorem hasFDerivAt_roundTripSquaredLossEuclidean {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (hM : ∀ l : Λ, 0 < fb.bandLen l)
    (y x : EuclideanSpace ℝ (Fin (2 * L))) :
    HasFDerivAt (roundTripSquaredLossEuclidean fb y)
      (roundTripBackpropGradEuclideanCLM fb y x) x := by
  let ofLpCLM : EuclideanSpace ℝ (Fin (2 * L)) →L[ℝ] (Fin (2 * L) → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin (2 * L) → ℝ)).toLinearMap.toContinuousLinearMap
  have hfun : roundTripSquaredLossEuclidean fb y =
      roundTripSquaredLoss fb y.ofLp ∘ ofLpCLM :=
    funext fun v ↦ roundTripSquaredLossEuclidean_eq fb y v
  have hderiv : roundTripBackpropGradEuclideanCLM fb y x =
      (roundTripBackpropGradCLM fb y.ofLp x.ofLp).comp ofLpCLM := by
    ext δ
    exact roundTripBackpropGradEuclideanCLM_eq_roundTripBackpropGradCLM fb hM y x δ
  rw [hfun, hderiv]
  exact (hasFDerivAt_roundTripSquaredLoss fb hM y.ofLp x.ofLp).comp x ofLpCLM.hasFDerivAt

end Papers.arxiv_2609_29119

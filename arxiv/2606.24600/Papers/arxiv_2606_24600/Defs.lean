module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Xia, Min Tao, "Bridging
   Identification and Second-Order Acceleration: A Fast Alternating Minimization Framework for
   Composite Optimization", arXiv:2606.24600 (v1), https://arxiv.org/abs/2606.24600v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Definitions, Assumptions, and Algorithms for SCN-PG and ASCN-PG

Core definitions for the Subspace Cubic Newton–Proximal Gradient (SCN-PG) and Adaptive
Subspace Cubic Newton–Proximal Gradient (ASCN-PG) composite optimization framework on
`EuclideanSpace ℝ (Fin n)`.

## Main declarations

* `Papers.arxiv_2606_24600.supportSet`, `supportCard`, `supportManifold`,
  `supportProj`, `supportEmbed`: coordinate support, active manifold, and subspace maps.
* `Papers.arxiv_2606_24600.IsTwiceDiffAlongSupport`, `restrictedGrad`, `restrictedHess`:
  restricted first and second derivatives along a coordinate subspace `S`.
* `Papers.arxiv_2606_24600.strictLipModRel`, `IsStrictlyContinuousAtRel`: relative strict
  continuity and Lipschitz modulus.
* `Papers.arxiv_2606_24600.HasPaperKLAt`, `HasPaperKLExponentAt`, `IsPaperKLFun`:
  Kurdyka–Łojasiewicz property and exponent.
* `Papers.arxiv_2606_24600.SatisfiesAssump1`, `SatisfiesAssump2`, `SatisfiesAssump3`:
  standing assumptions.
* `Papers.arxiv_2606_24600.ScnPgRun`, `AscnPgRun`, `IsApproxSecondOrderStationary`:
  Algorithm 1, Algorithm 2, and approximate second-order
  stationarity.

## Source correspondence

Read against `cubic20260620updater.tex` (`arXiv:2606.24600v1`):

* `\eqref{Problem}`, `\label{Ass1}`: `SatisfiesAssump1`.
* `\label{def:KL}`: `HasPaperKLAt`, `hasPaperKLAt_iff_hasLocalSubdiffKLAt`.
* `\label{def:KL_exponent}`: `HasPaperKLExponentAt`,
  `hasPaperKLExponentAt_iff_hasSubdiffLojasiewiczAt`.
* `\label{def:Lipschitz}`: `strictLipModRel`, `IsStrictlyContinuousAtRel`.
* `\label{alg:apgcn}`: `ScnPgRun`.
* `\label{Ass2}`: `SatisfiesAssump2`.
* `\label{ass:partial_Hessian_continuous}`: `SatisfiesAssump3`.
* `\label{Ag2}`: `AscnPgRun`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2606_24600

/-! ### Coordinate Support, Active Manifolds, and Subspace Maps -/

section Support

variable {n : ℕ}

/-- Coordinate support `supp(x) = {i : Fin n | x i ≠ 0}` of a Euclidean vector. -/
def supportSet (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ x.ofLp i ≠ 0

/-- Defining formula for `supportSet`. -/
theorem supportSet_def (x : EuclideanSpace ℝ (Fin n)) :
    supportSet x = Finset.univ.filter fun i ↦ x.ofLp i ≠ 0 := rfl

/-- Membership characterization for `supportSet`. -/
@[simp, grind =]
theorem mem_supportSet_iff {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ supportSet x ↔ x.ofLp i ≠ 0 := by
  simp [supportSet_def]

/-- Cardinality `‖x‖₀ = #(supp(x))` of the support of `x`. -/
def supportCard (x : EuclideanSpace ℝ (Fin n)) : ℕ :=
  (supportSet x).card

/-- Defining formula for `supportCard`. -/
theorem supportCard_def (x : EuclideanSpace ℝ (Fin n)) :
    supportCard x = (supportSet x).card := rfl

/-- Active support manifold `M(x) = {z ∈ ℝⁿ | supp(z) = supp(x)}`. -/
def supportManifold (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | supportSet z = supportSet x}

/-- Defining formula for `supportManifold`. -/
theorem supportManifold_def (x : EuclideanSpace ℝ (Fin n)) :
    supportManifold x = {z | supportSet z = supportSet x} := rfl

/-- Membership characterization for `supportManifold`. -/
@[simp, grind =]
theorem mem_supportManifold_iff {x z : EuclideanSpace ℝ (Fin n)} :
    z ∈ supportManifold x ↔ supportSet z = supportSet x := Iff.rfl

/-- Every point belongs to its own support manifold. -/
theorem self_mem_supportManifold (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ supportManifold x := rfl

/-- Coordinate restriction `x ↦ x_S` from `ℝⁿ` to `ℝ^S`. -/
def supportProj (S : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ S where
  toFun x := WithLp.toLp 2 fun i : S ↦ x.ofLp i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate value of `supportProj S x`. -/
@[simp]
theorem supportProj_apply (S : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (i : S) :
    (supportProj S x).ofLp i = x.ofLp i.1 := rfl

/-- Zero-padded coordinate embedding `u ↦ u_ext` from `ℝ^S` into `ℝⁿ`. -/
def supportEmbed (S : Finset (Fin n)) :
    EuclideanSpace ℝ S →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun u := WithLp.toLp 2 fun i : Fin n ↦
    @dite ℝ (i ∈ S) (Classical.propDecidable _) (fun hi ↦ u.ofLp ⟨i, hi⟩) (fun _ ↦ 0)
  map_add' u v := by
    ext i
    by_cases hi : i ∈ S <;> simp [hi]
  map_smul' c u := by
    ext i
    by_cases hi : i ∈ S <;> simp [hi]

/-- Coordinate value of `supportEmbed S u` on `i ∈ S`. -/
@[simp]
theorem supportEmbed_apply_mem {S : Finset (Fin n)} (u : EuclideanSpace ℝ S)
    {i : Fin n} (hi : i ∈ S) :
    (supportEmbed S u).ofLp i = u.ofLp ⟨i, hi⟩ := by
  simp [supportEmbed, hi]

/-- Coordinate value of `supportEmbed S u` off `S`. -/
@[simp]
theorem supportEmbed_apply_notMem {S : Finset (Fin n)} (u : EuclideanSpace ℝ S)
    {i : Fin n} (hi : i ∉ S) :
    (supportEmbed S u).ofLp i = 0 := by
  simp [supportEmbed, hi]

/-- Projecting an embedded vector back onto `S` recovers the original vector. -/
@[simp]
theorem supportProj_supportEmbed (S : Finset (Fin n)) (u : EuclideanSpace ℝ S) :
    supportProj S (supportEmbed S u) = u := by
  ext ⟨i, hi⟩
  simp [hi]

/-- The support of `supportEmbed S u` is contained in `S`. -/
theorem supportSet_supportEmbed_subset (S : Finset (Fin n)) (u : EuclideanSpace ℝ S) :
    supportSet (supportEmbed S u) ⊆ S := by
  intro i hi
  by_contra hnot
  rw [mem_supportSet_iff, supportEmbed_apply_notMem u hnot] at hi
  exact hi rfl

/-- Embedding preserves the Euclidean norm: `‖supportEmbed S u‖ = ‖u‖`. -/
@[simp]
theorem norm_supportEmbed (S : Finset (Fin n)) (u : EuclideanSpace ℝ S) :
    ‖supportEmbed S u‖ = ‖u‖ := by
  have hsq : ‖supportEmbed S u‖ ^ 2 = ‖u‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine (Finset.sum_bij (fun (i : S) _ ↦ i.1) (fun i _ ↦ i.2)
        (fun i _ j _ h ↦ Subtype.ext h)
        (fun b hb ↦ ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ ↦ by simp)).symm
    · intro i _ hi
      simp [hi]
  nlinarith [norm_nonneg (supportEmbed S u), norm_nonneg u]

/-- Adjoint identity between `supportEmbed` and `supportProj`. -/
theorem inner_supportEmbed_left (S : Finset (Fin n))
    (u : EuclideanSpace ℝ S) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪supportEmbed S u, x⟫_ℝ = ⟪u, supportProj S x⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · refine (Finset.sum_bij (fun (i : S) _ ↦ i.1) (fun i _ ↦ i.2)
      (fun i _ j _ h ↦ Subtype.ext h)
      (fun b hb ↦ ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ ↦ by simp [mul_comm])).symm
  · intro i _ hi
    simp [hi]

/-- Right-hand adjoint identity between `supportProj` and `supportEmbed`. -/
theorem inner_supportEmbed_right (S : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ S) :
    ⟪x, supportEmbed S u⟫_ℝ = ⟪supportProj S x, u⟫_ℝ := by
  rw [real_inner_comm, inner_supportEmbed_left, real_inner_comm]

/-- If `supp(d) ⊆ S`, then `supportEmbed S (supportProj S d) = d`. -/
theorem supportEmbed_supportProj_eq_self {S : Finset (Fin n)}
    {d : EuclideanSpace ℝ (Fin n)} (hd : supportSet d ⊆ S) :
    supportEmbed S (supportProj S d) = d := by
  ext i
  by_cases hi : i ∈ S
  · simp [hi]
  · have h0 : d.ofLp i = 0 := by
      by_contra hne
      exact hi (hd (mem_supportSet_iff.2 hne))
    simp [hi, h0]

/-- Orthogonal coordinate projection `d ↦ d_S` as a vector in `ℝⁿ`. -/
def supportZeroOutside (S : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  supportEmbed S (supportProj S x)

/-- Defining formula for `supportZeroOutside`. -/
theorem supportZeroOutside_def (S : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    supportZeroOutside S x = supportEmbed S (supportProj S x) := rfl

end Support

/-! ### Restricted Gradient and Restricted Hessian along a Coordinate Subspace -/

section RestrictedDerivatives

variable {n : ℕ}

/-- Real-valued coordinate slice `u ↦ (F (x + supportEmbed S u)).toReal` along `ℝ^S`. -/
def restrictedSlice (F : EuclideanSpace ℝ (Fin n) → EReal) (S : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ S) : ℝ :=
  (F (x + supportEmbed S u)).toReal

/-- Defining formula for `restrictedSlice`. -/
theorem restrictedSlice_def (F : EuclideanSpace ℝ (Fin n) → EReal) (S : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ S) :
    restrictedSlice F S x u = (F (x + supportEmbed S u)).toReal := rfl

/-- `F` is finite at `x` and twice continuously differentiable along the coordinate subspace
indexed by `S` at `x`. -/
def IsTwiceDiffAlongSupport (F : EuclideanSpace ℝ (Fin n) → EReal) (S : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  F x ≠ ⊥ ∧ F x ≠ ⊤ ∧ ContDiffAt ℝ 2 (restrictedSlice F S x) 0

/-- Defining formula for `IsTwiceDiffAlongSupport`. -/
theorem isTwiceDiffAlongSupport_def (F : EuclideanSpace ℝ (Fin n) → EReal) (S : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsTwiceDiffAlongSupport F S x =
      (F x ≠ ⊥ ∧ F x ≠ ⊤ ∧ ContDiffAt ℝ 2 (restrictedSlice F S x) 0) := rfl

/-- Restricted gradient `∇_S F(x) ∈ ℝ^S` along the coordinate subspace `S`. -/
def restrictedGrad (F : EuclideanSpace ℝ (Fin n) → EReal) (S : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ S :=
  gradient (restrictedSlice F S x) 0

/-- Defining formula for `restrictedGrad`. -/
theorem restrictedGrad_def (F : EuclideanSpace ℝ (Fin n) → EReal) (S : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    restrictedGrad F S x = gradient (restrictedSlice F S x) 0 := rfl

/-- Restricted Hessian `∇²_S F(x) : ℝ^S →L[ℝ] ℝ^S` along the coordinate subspace `S`. -/
def restrictedHess (F : EuclideanSpace ℝ (Fin n) → EReal) (S : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ S →L[ℝ] EuclideanSpace ℝ S :=
  fderiv ℝ (gradient (restrictedSlice F S x)) 0

/-- Defining formula for `restrictedHess`. -/
theorem restrictedHess_def (F : EuclideanSpace ℝ (Fin n) → EReal) (S : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    restrictedHess F S x = fderiv ℝ (gradient (restrictedSlice F S x)) 0 := rfl

/-- Shifting `x` by `supportEmbed S u` shifts the argument of `restrictedSlice F S x` by `u`. -/
theorem restrictedSlice_add_supportEmbed (F : EuclideanSpace ℝ (Fin n) → EReal)
    (S : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (u v : EuclideanSpace ℝ S) :
    restrictedSlice F S (x + supportEmbed S u) v = restrictedSlice F S x (u + v) := by
  simp [restrictedSlice_def, map_add, add_assoc]

/-- `restrictedGrad F S (x + supportEmbed S u)` equals `gradient (restrictedSlice F S x) u`. -/
theorem restrictedGrad_add_supportEmbed (F : EuclideanSpace ℝ (Fin n) → EReal)
    (S : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ S) :
    restrictedGrad F S (x + supportEmbed S u) = gradient (restrictedSlice F S x) u := by
  have hfun : restrictedSlice F S (x + supportEmbed S u) =
      fun v ↦ restrictedSlice F S x (u + v) := by
    ext v
    exact restrictedSlice_add_supportEmbed F S x u v
  rw [restrictedGrad_def, hfun, gradient]
  have hfd : fderiv ℝ (fun v ↦ restrictedSlice F S x (u + v)) 0 =
      fderiv ℝ (restrictedSlice F S x) u := by
    by_cases hd : DifferentiableAt ℝ (restrictedSlice F S x) u
    · have hadd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ S ↦ u + y) 0 :=
        differentiableAt_id.const_add u
      have hd0 : DifferentiableAt ℝ (restrictedSlice F S x) (u + 0) := by simpa using hd
      change fderiv ℝ ((restrictedSlice F S x) ∘ fun y ↦ u + y) 0 = _
      rw [fderiv_comp (0 : EuclideanSpace ℝ S) hd0 hadd,
        fderiv_const_add, fderiv_fun_id, ContinuousLinearMap.comp_id]
      simp
    · have hnd : ¬ DifferentiableAt ℝ (fun v ↦ restrictedSlice F S x (u + v)) 0 := by
        intro h
        have h' : DifferentiableAt ℝ
            (fun v : EuclideanSpace ℝ S ↦ restrictedSlice F S x (u + v)) (-u + u) := by
          simpa using h
        have hcomp : DifferentiableAt ℝ
            ((fun v : EuclideanSpace ℝ S ↦ restrictedSlice F S x (u + v)) ∘
              fun w ↦ -u + w) u :=
          h'.comp u (differentiableAt_id.const_add (-u))
        have heq : ((fun v : EuclideanSpace ℝ S ↦ restrictedSlice F S x (u + v)) ∘
              fun w ↦ -u + w) = restrictedSlice F S x := by
          ext w; simp
        rw [heq] at hcomp
        exact hd hcomp
      rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]
  rw [hfd]
  rfl

/-- For a `C²` slice at `x`, `restrictedHess F S x` is self-adjoint (`Symmetric`). -/
theorem isSelfAdjoint_restrictedHess {F : EuclideanSpace ℝ (Fin n) → EReal}
    {S : Finset (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hdiff : IsTwiceDiffAlongSupport F S x) :
    LinearMap.IsSymmetric (restrictedHess F S x).toLinearMap := by
  intro u v
  have h2 : ContDiffAt ℝ 2 (restrictedSlice F S x) 0 := hdiff.2.2
  have hsymm := h2.isSymmSndFDerivAt (by simp)
  have hgrad : gradient (restrictedSlice F S x) =
      fun w ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S)).symm
        (fderiv ℝ (restrictedSlice F S x) w) := rfl
  have hf1 : DifferentiableAt ℝ (fderiv ℝ (restrictedSlice F S x)) 0 :=
    (h2.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hfgrad : HasFDerivAt (gradient (restrictedSlice F S x))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S)).symm.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ (restrictedSlice F S x)) 0)) 0 := by
    rw [hgrad]
    exact ((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ S)).symm.toContinuousLinearMap.hasFDerivAt).comp 0 hf1.hasFDerivAt
  have hhess : restrictedHess F S x =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S)).symm.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ (restrictedSlice F S x)) 0) := by
    rw [restrictedHess_def, hfgrad.fderiv]
  rw [hhess]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  rw [show ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S)).symm.toContinuousLinearMap :
      (EuclideanSpace ℝ S →L[ℝ] ℝ) → EuclideanSpace ℝ S) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S)).symm from rfl]
  rw [InnerProductSpace.toDual_symm_apply, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  exact hsymm.eq u v

end RestrictedDerivatives

/-! ### Relative Strict Continuity (Definition 3) -/

section StrictContinuity

variable {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]

/-- Set of valid local Lipschitz constants for `f : α → β` relative to `X` around `xBar`. -/
def relLipConstSet (f : α → β) (X : Set α) (xBar : α) : Set ℝ :=
  {M : ℝ | 0 ≤ M ∧ ∃ δ > 0,
    ∀ x₁ ∈ Metric.closedBall xBar δ ∩ X, ∀ x₂ ∈ Metric.closedBall xBar δ ∩ X,
      dist (f x₁) (f x₂) ≤ M * dist x₁ x₂}

/-- Relative strict Lipschitz modulus `lip_X f(xBar)`, defined as the
infimum of nonnegative local Lipschitz constants on `closedBall xBar δ ∩ X` (and `0` when
`f` is not strictly continuous relative to `X` at `xBar`). -/
def strictLipModRel (f : α → β) (X : Set α) (xBar : α) : ℝ :=
  sInf (relLipConstSet f X xBar)

/-- Defining formula for `strictLipModRel`. -/
theorem strictLipModRel_def (f : α → β) (X : Set α) (xBar : α) :
    strictLipModRel f X xBar = sInf (relLipConstSet f X xBar) := rfl

/-- `f` is *strictly continuous at `xBar` relative to `X`* if
`xBar ∈ X` and `f` is Lipschitz on `closedBall xBar δ ∩ X` for some `δ > 0`. -/
def IsStrictlyContinuousAtRel (f : α → β) (X : Set α) (xBar : α) : Prop :=
  xBar ∈ X ∧ (relLipConstSet f X xBar).Nonempty

/-- Defining formula for `IsStrictlyContinuousAtRel`. -/
theorem isStrictlyContinuousAtRel_def (f : α → β) (X : Set α) (xBar : α) :
    IsStrictlyContinuousAtRel f X xBar =
      (xBar ∈ X ∧ (relLipConstSet f X xBar).Nonempty) := rfl

/-- `strictLipModRel f X xBar` is always nonnegative. -/
theorem strictLipModRel_nonneg (f : α → β) (X : Set α) (xBar : α) :
    0 ≤ strictLipModRel f X xBar :=
  Real.sInf_nonneg fun _ hM ↦ hM.1

/-- For any `M > strictLipModRel f X xBar` under `IsStrictlyContinuousAtRel f X xBar`, there
exists `δ > 0` such that `f` is `M`-Lipschitz on `closedBall xBar δ ∩ X`. -/
theorem exists_ball_lipschitz_of_gt_strictLipModRel {f : α → β} {X : Set α} {xBar : α}
    (hsc : IsStrictlyContinuousAtRel f X xBar) {M : ℝ} (hM : strictLipModRel f X xBar < M) :
    ∃ δ > 0, ∀ x₁ ∈ Metric.closedBall xBar δ ∩ X, ∀ x₂ ∈ Metric.closedBall xBar δ ∩ X,
      dist (f x₁) (f x₂) ≤ M * dist x₁ x₂ := by
  have hbdd : BddBelow (relLipConstSet f X xBar) := ⟨0, fun _ hm ↦ hm.1⟩
  obtain ⟨M₀, hM₀, hlt⟩ := exists_lt_of_csInf_lt hsc.2 hM
  obtain ⟨_, δ, hδ, hlip⟩ := hM₀
  refine ⟨δ, hδ, fun x₁ hx₁ x₂ hx₂ ↦ (hlip x₁ hx₁ x₂ hx₂).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hlt.le dist_nonneg

/-- If `f` is `M`-Lipschitz on `closedBall xBar δ ∩ X` (`M ≥ 0`, `δ > 0`), then
`strictLipModRel f X xBar ≤ M`. -/
theorem strictLipModRel_le_of_ball_lipschitz {f : α → β} {X : Set α} {xBar : α}
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ)
    (hlip : ∀ x₁ ∈ Metric.closedBall xBar δ ∩ X, ∀ x₂ ∈ Metric.closedBall xBar δ ∩ X,
      dist (f x₁) (f x₂) ≤ M * dist x₁ x₂) :
    strictLipModRel f X xBar ≤ M :=
  csInf_le ⟨0, fun _ hm ↦ hm.1⟩ ⟨hM, δ, hδ, hlip⟩

end StrictContinuity

/-! ### Kurdyka–Łojasiewicz Property and Exponent (Definitions 1 & 2) -/

section KLDefinitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Definition 1**: `φ : E → EReal` satisfies the Kurdyka–Łojasiewicz
property at `xHat` if `(VariationalAnalysis.limitingSubdiff φ xHat).Nonempty` and there exist
`η > 0`, an open neighborhood `U` of `xHat`, and a concave desingularizing function `ψ` on
`[0, η)` such that `ψ'((φ x).toReal - (φ xHat).toReal) * ‖ξ‖ ≥ 1` for every
`ξ ∈ ∂φ(x)` whenever `x ∈ U` and `(φ xHat).toReal < (φ x).toReal < (φ xHat).toReal + η`. -/
def HasPaperKLAt (φ : E → EReal) (xHat : E) : Prop :=
  (VariationalAnalysis.limitingSubdiff φ xHat).Nonempty ∧
    ∃ (η : ℝ) (U : Set E) (ψ : ℝ → ℝ),
      IsOpen U ∧ xHat ∈ U ∧ TauCeti.IsDesingularizingOn η ψ ∧
        ∀ x ∈ U, φ x ≠ ⊥ → φ x ≠ ⊤ →
          (φ x).toReal ∈ Set.Ioo (φ xHat).toReal ((φ xHat).toReal + η) →
          ∀ ξ ∈ VariationalAnalysis.limitingSubdiff φ x,
            1 ≤ deriv ψ ((φ x).toReal - (φ xHat).toReal) * ‖ξ‖

/-- Defining formula for `HasPaperKLAt`. -/
theorem hasPaperKLAt_def (φ : E → EReal) (xHat : E) :
    HasPaperKLAt φ xHat =
      ((VariationalAnalysis.limitingSubdiff φ xHat).Nonempty ∧
        ∃ (η : ℝ) (U : Set E) (ψ : ℝ → ℝ),
          IsOpen U ∧ xHat ∈ U ∧ TauCeti.IsDesingularizingOn η ψ ∧
            ∀ x ∈ U, φ x ≠ ⊥ → φ x ≠ ⊤ →
              (φ x).toReal ∈ Set.Ioo (φ xHat).toReal ((φ xHat).toReal + η) →
              ∀ ξ ∈ VariationalAnalysis.limitingSubdiff φ x,
                1 ≤ deriv ψ ((φ x).toReal - (φ xHat).toReal) * ‖ξ‖) := rfl

/-- Equivalence between `HasPaperKLAt` and
`VariationalAnalysis.HasLocalSubdiffKLAt` at points of `dom(∂φ)`. -/
theorem hasPaperKLAt_iff_hasLocalSubdiffKLAt {φ : E → EReal} {xHat : E}
    (hdom : (VariationalAnalysis.limitingSubdiff φ xHat).Nonempty) :
    HasPaperKLAt φ xHat ↔ VariationalAnalysis.HasLocalSubdiffKLAt φ xHat := by
  constructor
  · rintro ⟨_, η, U, ψ, hUopen, hxU, hdes, hkl⟩
    obtain ⟨ξ₀, hξ₀⟩ := hdom
    exact ⟨hξ₀.1, hξ₀.2.1, U, hUopen.mem_nhds hxU, η, ψ, hdes, hkl⟩
  · rintro ⟨_, _, U, hU, η, ψ, hdes, hkl⟩
    obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.1 hU
    exact ⟨hdom, η, V, ψ, hVopen, hxV, hdes,
      fun x hx hbot htop hval ↦ hkl x (hVU hx) hbot htop hval⟩

/-- `φ` satisfies the KL property at every point of `dom(∂φ)` (Theorem 3 hypothesis). -/
def IsPaperKLFun (φ : E → EReal) : Prop :=
  ∀ x, (VariationalAnalysis.limitingSubdiff φ x).Nonempty → HasPaperKLAt φ x

/-- Equivalence between `IsPaperKLFun` and `VariationalAnalysis.IsSubdiffKLFun`. -/
theorem isPaperKLFun_iff_isSubdiffKLFun (φ : E → EReal) :
    IsPaperKLFun φ ↔ VariationalAnalysis.IsSubdiffKLFun φ := by
  constructor
  · intro h x hne
    exact (hasPaperKLAt_iff_hasLocalSubdiffKLAt hne).1 (h x hne)
  · intro h x hne
    exact (hasPaperKLAt_iff_hasLocalSubdiffKLAt hne).2 (h x hne)

/-- **Definition 2**: `φ : E → EReal` satisfies the KL property at
`xBar` with exponent `θ ∈ [0, 1)` if `0 ∈ ∂φ(xBar)` and there exist `η > 0`, `ε > 0`, `μ > 0`
such that `‖ξ‖ ≥ μ * ((φ x).toReal - (φ xBar).toReal) ^ θ` for all `ξ ∈ ∂φ(x)` whenever
`‖x - xBar‖ < ε` and `0 < (φ x).toReal - (φ xBar).toReal < η`. -/
def HasPaperKLExponentAt (φ : E → EReal) (xBar : E) (θ : ℝ) : Prop :=
  θ ∈ Set.Ico 0 1 ∧ (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ xBar ∧
    ∃ (η ε μ : ℝ), 0 < η ∧ 0 < ε ∧ 0 < μ ∧
      ∀ x, ‖x - xBar‖ < ε → φ x ≠ ⊥ → φ x ≠ ⊤ →
        (φ x).toReal ∈ Set.Ioo (φ xBar).toReal ((φ xBar).toReal + η) →
        ∀ ξ ∈ VariationalAnalysis.limitingSubdiff φ x,
          μ * ((φ x).toReal - (φ xBar).toReal) ^ θ ≤ ‖ξ‖

/-- Defining formula for `HasPaperKLExponentAt`. -/
theorem hasPaperKLExponentAt_def (φ : E → EReal) (xBar : E) (θ : ℝ) :
    HasPaperKLExponentAt φ xBar θ =
      (θ ∈ Set.Ico 0 1 ∧ (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ xBar ∧
        ∃ (η ε μ : ℝ), 0 < η ∧ 0 < ε ∧ 0 < μ ∧
          ∀ x, ‖x - xBar‖ < ε → φ x ≠ ⊥ → φ x ≠ ⊤ →
            (φ x).toReal ∈ Set.Ioo (φ xBar).toReal ((φ xBar).toReal + η) →
            ∀ ξ ∈ VariationalAnalysis.limitingSubdiff φ x,
              μ * ((φ x).toReal - (φ xBar).toReal) ^ θ ≤ ‖ξ‖) := rfl

/-- For `θ ∈ (0, 1)` and `0 ∈ ∂φ(xBar)`, `HasPaperKLExponentAt φ xBar θ` is equivalent to
`VariationalAnalysis.HasSubdiffLojasiewiczAt φ xBar θ`. -/
theorem hasPaperKLExponentAt_iff_hasSubdiffLojasiewiczAt {φ : E → EReal} {xBar : E} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1)
    (hcrit : (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ xBar) :
    HasPaperKLExponentAt φ xBar θ ↔ VariationalAnalysis.HasSubdiffLojasiewiczAt φ xBar θ := by
  rw [hasPaperKLExponentAt_def, VariationalAnalysis.hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, η, ε, μ, hη, hε, hμ, hkl⟩
    exact ⟨hθ, hcrit.1, hcrit.2.1, Metric.ball xBar ε, Metric.ball_mem_nhds xBar hε,
      η, hη, μ, hμ, fun y hy ↦ hkl y (by simpa [dist_eq_norm] using hy)⟩
  · rintro ⟨_, _, _, U, hU, η, hη, μ, hμ, hkl⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
    exact ⟨⟨hθ.1.le, hθ.2⟩, hcrit, η, ε, μ, hη, hε, hμ,
      fun y hy ↦ hkl y (hball (by simpa [dist_eq_norm] using hy))⟩

end KLDefinitions

/-! ### Standing Assumptions -/

section Assumptions

variable {n : ℕ}

/-- Smoothness and `L`-Lipschitz gradient condition on `h : ℝⁿ → ℝ` (`L ≥ 0`). -/
def IsSmoothGradLip (h : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ ContDiff ℝ 2 h ∧ ∀ x y, ‖gradient h x - gradient h y‖ ≤ L * ‖x - y‖

/-- **Assumption 1**: `g` is proper and lower semicontinuous, `h` is `C²` with
`L`-Lipschitz gradient, (i) for every `x ∈ dom(F)` and `S ⊆ supp(x)`, `F = g + h` is twice
differentiable along `S` and `∇²_S F` is strictly continuous at `x` relative to `M(x)`, and
(ii) `F` is bounded below on `ℝⁿ`. -/
def SatisfiesAssump1 (g : EuclideanSpace ℝ (Fin n) → EReal)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ) : Prop :=
  TauCeti.IsProper g ∧ LowerSemicontinuous g ∧ IsSmoothGradLip h L ∧
    (∀ x : EuclideanSpace ℝ (Fin n), TauCeti.erealCompositeObj h g x ≠ ⊤ →
      ∀ S : Finset (Fin n), S ⊆ supportSet x →
        IsTwiceDiffAlongSupport (TauCeti.erealCompositeObj h g) S x ∧
        IsStrictlyContinuousAtRel
          (fun z ↦ restrictedHess (TauCeti.erealCompositeObj h g) S z)
          (supportManifold x) x) ∧
    ∃ F_low : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      (F_low : EReal) ≤ TauCeti.erealCompositeObj h g x

/-- **Assumption 2**: Coercivity of `F`, i.e., `F(x) → +∞` as `‖x‖ → +∞`. -/
def SatisfiesAssump2 (F : EuclideanSpace ℝ (Fin n) → EReal) : Prop :=
  ∀ M : ℝ, ∃ R > 0, ∀ x : EuclideanSpace ℝ (Fin n), R ≤ ‖x‖ → (M : EReal) ≤ F x

/-- **Assumption 3**: For each `x ∈ dom(∂F)` with
`S = supp(x)`, (i) `∇²_S F(z)` exists and is continuous on a closed ball `B(x, δ_x)`, and
(ii) the relative Lipschitz modulus `z ↦ lip_{M(z)} ∇²_S F(z)` is lower semicontinuous at `x`
within `{z | S ⊆ supp(z)}`. -/
def SatisfiesAssump3 (F : EuclideanSpace ℝ (Fin n) → EReal) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin n),
    (VariationalAnalysis.limitingSubdiff F x).Nonempty →
      let S := supportSet x
      (∃ δ > 0,
        (∀ z ∈ Metric.closedBall x δ, IsTwiceDiffAlongSupport F S z) ∧
        ContinuousOn (fun z ↦ restrictedHess F S z) (Metric.closedBall x δ)) ∧
      LowerSemicontinuousWithinAt
        (fun z ↦ strictLipModRel (fun w ↦ restrictedHess F S w) (supportManifold z) z)
        {z | S ⊆ supportSet z} x

end Assumptions

/-! ### Algorithms 1 & 2 and Second-Order Stationarity -/

section Algorithms

variable {n : ℕ}

/-- Proximal-gradient subproblem optimality `x ∈ Prox_{α g}(y - α ∇h(y))`. -/
def IsProxGradMin (g : EuclideanSpace ℝ (Fin n) → EReal)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ)
    (y x : EuclideanSpace ℝ (Fin n)) : Prop :=
  g x ≠ ⊥ ∧ g x ≠ ⊤ ∧
    ∀ z : EuclideanSpace ℝ (Fin n),
      g x + ((‖x - (y - α • gradient h y)‖ ^ 2 / (2 * α) : ℝ) : EReal) ≤
        g z + ((‖z - (y - α • gradient h y)‖ ^ 2 / (2 * α) : ℝ) : EReal)

/-- `ε`-active coordinate index set `S^k = {i : Fin n | ε ≤ |x_i|}`. -/
def activeSubspace (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ ε ≤ |x.ofLp i|

/-- Membership characterization for `activeSubspace`. -/
@[simp, grind =]
theorem mem_activeSubspace_iff {x : EuclideanSpace ℝ (Fin n)} {ε : ℝ} {i : Fin n} :
    i ∈ activeSubspace x ε ↔ ε ≤ |x.ofLp i| := by
  simp [activeSubspace]

/-- When `ε > 0`, `activeSubspace x ε ⊆ supportSet x`. -/
theorem activeSubspace_subset_supportSet {x : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hε : 0 < ε) :
    activeSubspace x ε ⊆ supportSet x := by
  intro i hi
  rw [mem_supportSet_iff]
  have hle : ε ≤ |x.ofLp i| := mem_activeSubspace_iff.1 hi
  intro h0
  rw [h0, abs_zero] at hle
  linarith

/-- Cubic-regularized Newton subproblem objective
`m(d) = ⟪gVec, d⟫ + (1/2) ⟪H d, d⟫ + (σ/6) ‖d‖³` on a real inner product space `V`. -/
def cubicSubproblemObj {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (gVec : V) (H : V →L[ℝ] V) (σ : ℝ) (d : V) : ℝ :=
  ⟪gVec, d⟫_ℝ + (1 / 2 : ℝ) * ⟪H d, d⟫_ℝ + (σ / 6 : ℝ) * ‖d‖ ^ 3

/-- Defining formula for `cubicSubproblemObj`. -/
theorem cubicSubproblemObj_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (gVec : V) (H : V →L[ℝ] V) (σ : ℝ) (d : V) :
    cubicSubproblemObj gVec H σ d =
      ⟪gVec, d⟫_ℝ + (1 / 2 : ℝ) * ⟪H d, d⟫_ℝ + (σ / 6 : ℝ) * ‖d‖ ^ 3 := rfl

/-- Global optimality `d* ∈ argmin_d cubicSubproblemObj gVec H σ d` on `V`. -/
def IsCubicSubproblemMin {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (gVec : V) (H : V →L[ℝ] V) (σ : ℝ) (dStar : V) : Prop :=
  ∀ d : V, cubicSubproblemObj gVec H σ dStar ≤ cubicSubproblemObj gVec H σ d

/-- Trial point `y(β) = x + supportEmbed S (β • d)` along subspace `S`. -/
def subspaceTrialPoint (S : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ S) (β : ℝ) : EuclideanSpace ℝ (Fin n) :=
  x + supportEmbed S (β • d)

/-- Defining formula for `subspaceTrialPoint`. -/
theorem subspaceTrialPoint_def (S : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ S) (β : ℝ) :
    subspaceTrialPoint S x d β = x + supportEmbed S (β • d) := rfl

/-- Sufficient decrease acceptance condition for backtracking step `β` (`\label{alg:apgcn}`
Line 12): `F(y) ≤ F(x) - (η/4) ‖y - x‖² - (c/6) ‖y - x‖³`. -/
def AcceptsCubicBacktracking (F : EuclideanSpace ℝ (Fin n) → EReal)
    (x y : EuclideanSpace ℝ (Fin n)) (η c : ℝ) : Prop :=
  F y ≤ F x - (((η / 4 : ℝ) * ‖y - x‖ ^ 2 + (c / 6 : ℝ) * ‖y - x‖ ^ 3 : ℝ) : EReal)

/-- Backtracking line search (`\label{alg:apgcn}` Lines 9–16): `j_k` is the least natural number
`j` such that `β = q ^ j` satisfies `AcceptsCubicBacktracking` for
`y = subspaceTrialPoint S x d β`. -/
def IsBacktrackingResult (F : EuclideanSpace ℝ (Fin n) → EReal) (S : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (d : EuclideanSpace ℝ S)
    (η c q β : ℝ) (y : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ j : ℕ, β = q ^ j ∧ y = subspaceTrialPoint S x d β ∧
    AcceptsCubicBacktracking F x y η c ∧
    ∀ i < j, ¬ AcceptsCubicBacktracking F x (subspaceTrialPoint S x d (q ^ i)) η c

/-- Complete trajectory of **Algorithm 1 (`\label{alg:apgcn}`, SCN-PG)** with constant stepsize
`α ∈ (0, 1/L)`, parameters `c > 0`, `η > 0`, `q ∈ (0, 1)`, `ω_k ≥ ω_bar > 1`, `ε_k > 0`, and
initial point `x⁰ = y⁰`. -/
structure ScnPgRun (g : EuclideanSpace ℝ (Fin n) → EReal)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) where
  /-- Proximal-gradient step size `α`. -/
  α : ℝ
  /-- Cubic sufficient-decrease parameter `c`. -/
  c : ℝ
  /-- Quadratic regularization parameter `η`. -/
  η : ℝ
  /-- Backtracking shrinkage factor `q`. -/
  q : ℝ
  /-- Lower bound `ω_bar > 1` on local Lipschitz safety multipliers. -/
  ωBar : ℝ
  /-- Safety multiplier sequence `ω_k ≥ ω_bar`. -/
  ω : ℕ → ℝ
  /-- Subspace selection threshold sequence `ε_k > 0`. -/
  ε : ℕ → ℝ
  /-- Local Hessian Lipschitz bound sequence `M(x^k)`. -/
  Mval : ℕ → ℝ
  /-- Cubic regularization parameter sequence `σ_k`. -/
  σ : ℕ → ℝ
  /-- Proximal-gradient iterate sequence `{x^k}`. -/
  x : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Subspace cubic-Newton iterate sequence `{y^k}`. -/
  y : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Subspace cubic-Newton step sequence `{d^k}`. -/
  d : ∀ k : ℕ, EuclideanSpace ℝ (activeSubspace (x k) (ε k))
  /-- Backtracking step size sequence `{β_k}`. -/
  β : ℕ → ℝ
  /-- Positivity `0 < α`. -/
  hα_pos : 0 < α
  /-- Positivity `0 < c`. -/
  hc_pos : 0 < c
  /-- Positivity `0 < η`. -/
  hη_pos : 0 < η
  /-- Shrinkage range `0 < q < 1`. -/
  hq_mem : q ∈ Set.Ioo 0 1
  /-- Safety bound `1 < ω_bar`. -/
  hωBar_gt : 1 < ωBar
  /-- `ω_k ≥ ω_bar` for all `k`. -/
  hω : ∀ k, ωBar ≤ ω k
  /-- `ε_k > 0` for all `k`. -/
  hε : ∀ k, 0 < ε k
  /-- `x⁰ = y⁰`. -/
  hx₀ : x 0 = y 0
  /-- Proximal-gradient update at every step `k ≥ 1`. -/
  hprox : ∀ k ≥ 1, IsProxGradMin g h α (y (k - 1)) (x k)
  /-- Subspace cubic-Newton and backtracking update at every step `k ≥ 1`. -/
  hsub : ∀ k ≥ 1,
    let F := TauCeti.erealCompositeObj h g
    let S := activeSubspace (x k) (ε k)
    if S.Nonempty then
      ω k * strictLipModRel (fun z ↦ restrictedHess F S z) (supportManifold (x k)) (x k) ≤
        Mval k ∧
      2 * (Mval k + c) / 3 ≤ σ k ∧
      IsCubicSubproblemMin (restrictedGrad F S (x k))
        (restrictedHess F S (x k) + η • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ S))
        (σ k) (d k) ∧
      IsBacktrackingResult F S (x k) (d k) η c q (β k) (y k)
    else
      y k = x k ∧ d k = 0 ∧ β k = 0

/-- Complete trajectory of **Algorithm 2 (`\label{Ag2}`, ASCN-PG)** with adaptive cubic
regularization parameter updates `σ_{k+1} ∈ [σ_min, σ_max]`. -/
structure AscnPgRun (g : EuclideanSpace ℝ (Fin n) → EReal)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) where
  /-- Proximal-gradient step size `α`. -/
  α : ℝ
  /-- Cubic sufficient-decrease parameter `c`. -/
  c : ℝ
  /-- Quadratic regularization parameter `η`. -/
  η : ℝ
  /-- Backtracking shrinkage factor `q`. -/
  q : ℝ
  /-- Acceptance ratio thresholds `0 < η₁ < η₂ < 1`. -/
  η₁ : ℝ
  /-- Upper acceptance ratio threshold `η₂`. -/
  η₂ : ℝ
  /-- Regularization adjustment multipliers `0 < γ₁ < 1 < γ₂`. -/
  γ₁ : ℝ
  /-- Upper regularization adjustment multiplier `γ₂`. -/
  γ₂ : ℝ
  /-- Safeguarding bounds `0 < σ_min < σ_max`. -/
  σMin : ℝ
  /-- Upper safeguarding bound `σ_max`. -/
  σMax : ℝ
  /-- Subspace selection threshold sequence `ε_k > 0`. -/
  ε : ℕ → ℝ
  /-- Adaptive cubic regularization parameter sequence `σ_k`. -/
  σ : ℕ → ℝ
  /-- Proximal-gradient iterate sequence `{x^k}`. -/
  x : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Subspace cubic-Newton iterate sequence `{y^k}`. -/
  y : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Subspace cubic-Newton step sequence `{d^k}`. -/
  d : ∀ k : ℕ, EuclideanSpace ℝ (activeSubspace (x k) (ε k))
  /-- Backtracking step size sequence `{β_k}`. -/
  β : ℕ → ℝ
  /-- Parameter conditions. -/
  hα_pos : 0 < α
  hc_pos : 0 < c
  hη_pos : 0 < η
  hq_mem : q ∈ Set.Ioo 0 1
  hη₁_pos : 0 < η₁
  hη₁₂ : η₁ < η₂
  hη₂_lt : η₂ < 1
  hγ₁_pos : 0 < γ₁
  hγ₁_lt : γ₁ < 1
  hγ₂_gt : 1 < γ₂
  hσMin_pos : 0 < σMin
  hσMinMax : σMin < σMax
  hσ₁_pos : 0 < σ 1
  hε : ∀ k, 0 < ε k
  hx₀ : x 0 = y 0
  hprox : ∀ k ≥ 1, IsProxGradMin g h α (y (k - 1)) (x k)
  hsub : ∀ k ≥ 1,
    let F := TauCeti.erealCompositeObj h g
    let S := activeSubspace (x k) (ε k)
    if S.Nonempty then
      0 < σ k ∧
      IsCubicSubproblemMin (restrictedGrad F S (x k))
        (restrictedHess F S (x k) + η • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ S))
        (σ k) (d k) ∧
      IsBacktrackingResult F S (x k) (d k) η c q (β k) (y k) ∧
      let denom := -(cubicSubproblemObj (restrictedGrad F S (x k))
        (restrictedHess F S (x k) + η • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ S))
        (σ k) (β k • d k))
      let ρ := ((F (x k)).toReal - (F (y k)).toReal) / denom
      σ (k + 1) =
        if η₂ ≤ ρ then max σMin (γ₁ * σ k)
        else if ρ ≤ η₁ then min σMax (γ₂ * σ k)
        else σ k
    else
      y k = x k ∧ d k = 0 ∧ β k = 0 ∧ σ (k + 1) = σ k

/-- `(ε_g, ε_H)`-approximate second-order stationarity of `y` on subspace `S` (Section 5,
line 1891): `‖∇_S F(y)‖ ≤ ε_g` and `∇²_S F(y) ≽ -√ε_H I`. -/
def IsApproxSecondOrderStationary (F : EuclideanSpace ℝ (Fin n) → EReal)
    (S : Finset (Fin n)) (y : EuclideanSpace ℝ (Fin n)) (εg εH : ℝ) : Prop :=
  ‖restrictedGrad F S y‖ ≤ εg ∧
    ∀ u : EuclideanSpace ℝ S, -Real.sqrt εH * ‖u‖ ^ 2 ≤ ⟪restrictedHess F S y u, u⟫_ℝ

/-- Defining formula for `IsApproxSecondOrderStationary`. -/
theorem isApproxSecondOrderStationary_def (F : EuclideanSpace ℝ (Fin n) → EReal)
    (S : Finset (Fin n)) (y : EuclideanSpace ℝ (Fin n)) (εg εH : ℝ) :
    IsApproxSecondOrderStationary F S y εg εH =
      (‖restrictedGrad F S y‖ ≤ εg ∧
        ∀ u : EuclideanSpace ℝ S, -Real.sqrt εH * ‖u‖ ^ 2 ≤ ⟪restrictedHess F S y u, u⟫_ℝ) := rfl

end Algorithms

end Papers.arxiv_2606_24600

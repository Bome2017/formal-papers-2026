module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyuan Wang, Donglin Han, Michael Y. Li,
   "MCMC Methods for Parameter Inference in Structurally Nonidentifiable Models",
   arXiv:2607.13243 (v1), https://arxiv.org/abs/2607.13243. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2607_13243.Identifiability

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Function.AreaFormula.Integral

/-!
# Coordinate Partitions, Local Graph Representation, and Area Jacobian

Formalizes coordinate partitions into `d - q` independent and `q` dependent coordinates, block
Jacobians, the prior sensitivity matrix, the implicit-function local graph representation, the
Sylvester determinant Jacobian identity, and the local area-formula
integral on coordinate-partition graph patches.

## Main declarations
- `Papers.arxiv_2607_13243.partitionIndexEquiv`,
  `Papers.arxiv_2607_13243.partitionEquivL2`, `Papers.arxiv_2607_13243.partitionEquiv`:
  isometric and continuous linear coordinate-partition equivalences.
- `Papers.arxiv_2607_13243.indepDeriv`, `Papers.arxiv_2607_13243.depDeriv`,
  `Papers.arxiv_2607_13243.jacobianMatrix`, `Papers.arxiv_2607_13243.indepJacMatrix`,
  `Papers.arxiv_2607_13243.depJacMatrix`,
  `Papers.arxiv_2607_13243.priorSensitivityMatrix`: block derivatives, Jacobian minors, and
  prior sensitivity matrix.
- `Papers.arxiv_2607_13243.exists_local_graph_of_regular`: implicit-function local graph
  representation on `U ×ˢ V` with smooth derivative formula.
- `Papers.arxiv_2607_13243.normDet_graphParam_eq_coareaJacobian_div_abs_det`,
  `Papers.arxiv_2607_13243.coareaJacobian_levelSetPoly_eq`,
  `Papers.arxiv_2607_13243.lintegral_localGraph_eq`: Sylvester determinant Jacobian identity,
  level-set polynomial coarea relation, and local graph area formula.

## Source correspondence
- `Journal_of_Computational_and_Graphical_Statistics_template.tex`:
  Section 3.2.2 (`\label{sec:3.3}`, L1038–1520).

## Formalization Notes
- In `\label{lem:3.2}` (L1164), the statement writes `\mathcal{M}_{\boldsymbol{c}} \cap
  (U \times \mathbb{R}^q) = \{(\boldsymbol{\theta}_{\mathcal{I}},
  \boldsymbol{g}_{\boldsymbol{c}}(\boldsymbol{\theta}_{\mathcal{I}})) :
  \boldsymbol{\theta}_{\mathcal{I}} \in U\}`, whereas the proof (L1297) establishes this graph
  identity on `U \times V` for an open neighborhood `V \subset \mathbb{R}^q` of
  `\boldsymbol{\theta}_{\mathcal{D}}^*`. When fibers contain multiple roots, intersecting with
  `U \times \mathbb{R}^q` can include other branches; `exists_local_graph_of_regular` formalizes
  the exact `U ×ˢ V` identity.
-/

public section

noncomputable section

open MeasureTheory Measure Set Filter Function
open scoped ENNReal Topology ContDiff Matrix InnerProductSpace

namespace Papers.arxiv_2607_13243

/-! ### Coordinate Partitions, Block Jacobians, and Prior Sensitivity Matrix -/

section CoordinatePartitionMap

/-- Index bijection partitioning `Fin d` into `d - q` independent and `q` dependent coordinates
under permutation `σ`. -/
def partitionIndexEquiv {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d)) :
    Fin (d - q) ⊕ Fin q ≃ Fin d :=
  (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hq))).trans σ

theorem partitionIndexEquiv_def {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d)) :
    partitionIndexEquiv hq σ =
      (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hq))).trans σ := (rfl)

/-- Isometric coordinate partition equivalence between `WithLp 2 (ℝ^{d-q} × ℝ^q)` and `ℝ^d`. -/
def partitionEquivL2 {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d)) :
    WithLp 2 (EuclideanSpace ℝ (Fin (d - q)) × EuclideanSpace ℝ (Fin q)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin d) where
  toFun p := WithLp.toLp 2 fun k ↦ Sum.elim p.fst p.snd ((partitionIndexEquiv hq σ).symm k)
  invFun θ := WithLp.toLp 2
    (WithLp.toLp 2 fun i ↦ θ (partitionIndexEquiv hq σ (Sum.inl i)),
     WithLp.toLp 2 fun j ↦ θ (partitionIndexEquiv hq σ (Sum.inr j)))
  left_inv p := by apply WithLp.ofLp_injective; apply Prod.ext <;> ext i <;> simp
  right_inv θ := by
    ext k; simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    rcases hs : (partitionIndexEquiv hq σ).symm k with i | j <;>
      simpa [hs] using congrArg θ (by rw [← hs, Equiv.apply_symm_apply])
  map_add' p₁ p₂ := by
    apply WithLp.ofLp_injective; funext k
    rcases hs : (partitionIndexEquiv hq σ).symm k with i | j <;>
      simp [PiLp.add_apply, WithLp.add_fst, WithLp.add_snd, hs]
  map_smul' r p := by
    apply WithLp.ofLp_injective; funext k
    rcases hs : (partitionIndexEquiv hq σ).symm k with i | j <;>
      simp [PiLp.smul_apply, WithLp.smul_fst, WithLp.smul_snd, hs]
  norm_map' p := by
    change ‖(WithLp.toLp 2 fun k ↦
      Sum.elim p.fst p.snd ((partitionIndexEquiv hq σ).symm k) : EuclideanSpace ℝ (Fin d))‖ = ‖p‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    dsimp only [WithLp.ofLp_toLp]
    rw [Equiv.sum_comp (partitionIndexEquiv hq σ).symm
        (fun s ↦ (Sum.elim (⇑p.fst) (⇑p.snd) s) ^ 2), Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ← EuclideanSpace.real_norm_sq_eq]
    rw [← real_inner_self_eq_norm_sq p, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    rfl

theorem partitionEquivL2_def {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d)) :
    (partitionEquivL2 hq σ :
        WithLp 2 (EuclideanSpace ℝ (Fin (d - q)) × EuclideanSpace ℝ (Fin q)) →
          EuclideanSpace ℝ (Fin d)) =
      fun p ↦ WithLp.toLp 2 fun k ↦ Sum.elim p.fst p.snd ((partitionIndexEquiv hq σ).symm k) :=
  (rfl)

@[simp, grind =]
theorem partitionEquivL2_apply {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (p : WithLp 2 (EuclideanSpace ℝ (Fin (d - q)) × EuclideanSpace ℝ (Fin q))) (k : Fin d) :
    partitionEquivL2 hq σ p k = Sum.elim p.fst p.snd ((partitionIndexEquiv hq σ).symm k) := (rfl)

@[simp, grind =]
theorem partitionEquivL2_symm_fst_apply {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (i : Fin (d - q)) :
    ((partitionEquivL2 hq σ).symm θ).fst i = θ (partitionIndexEquiv hq σ (Sum.inl i)) := (rfl)

@[simp, grind =]
theorem partitionEquivL2_symm_snd_apply {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (j : Fin q) :
    ((partitionEquivL2 hq σ).symm θ).snd j = θ (partitionIndexEquiv hq σ (Sum.inr j)) := (rfl)

/-- Continuous linear coordinate-partition equivalence between `ℝ^{d-q} × ℝ^q` and `ℝ^d`. -/
def partitionEquiv {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d)) :
    (EuclideanSpace ℝ (Fin (d - q)) × EuclideanSpace ℝ (Fin q)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin d) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (d - q)))
    (EuclideanSpace ℝ (Fin q))).symm.trans (partitionEquivL2 hq σ).toContinuousLinearEquiv

theorem partitionEquiv_def {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d)) :
    (partitionEquiv hq σ :
        (EuclideanSpace ℝ (Fin (d - q)) × EuclideanSpace ℝ (Fin q)) →
          EuclideanSpace ℝ (Fin d)) =
      fun p ↦ partitionEquivL2 hq σ (WithLp.toLp 2 p) := (rfl)

@[simp, grind =]
theorem partitionEquiv_apply {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (p : EuclideanSpace ℝ (Fin (d - q)) × EuclideanSpace ℝ (Fin q)) :
    partitionEquiv hq σ p = partitionEquivL2 hq σ (WithLp.toLp 2 p) := (rfl)

@[simp, grind =]
theorem partitionEquiv_symm_fst {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    ((partitionEquiv hq σ).symm θ).1 = ((partitionEquivL2 hq σ).symm θ).fst := (rfl)

@[simp, grind =]
theorem partitionEquiv_symm_snd {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    ((partitionEquiv hq σ).symm θ).2 = ((partitionEquivL2 hq σ).symm θ).snd := (rfl)

theorem partitionEquiv_apply_inl_single {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (i : Fin (d - q)) (r : ℝ) :
    partitionEquiv hq σ (EuclideanSpace.single i r, 0) =
      EuclideanSpace.single (partitionIndexEquiv hq σ (Sum.inl i)) r := by
  ext k; simp only [partitionEquiv_apply, partitionEquivL2_apply, WithLp.toLp_fst, WithLp.toLp_snd]
  rcases hks : (partitionIndexEquiv hq σ).symm k with i' | j' <;>
    · have hk := (Equiv.symm_apply_eq (partitionIndexEquiv hq σ)).mp hks
      subst hk; simp [PiLp.single_apply, Pi.single_apply]

theorem partitionEquiv_apply_inr_single {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (j : Fin q) (r : ℝ) :
    partitionEquiv hq σ (0, EuclideanSpace.single j r) =
      EuclideanSpace.single (partitionIndexEquiv hq σ (Sum.inr j)) r := by
  ext k; simp only [partitionEquiv_apply, partitionEquivL2_apply, WithLp.toLp_fst, WithLp.toLp_snd]
  rcases hks : (partitionIndexEquiv hq σ).symm k with i' | j' <;>
    · have hk := (Equiv.symm_apply_eq (partitionIndexEquiv hq σ)).mp hks
      subst hk; simp [PiLp.single_apply, Pi.single_apply]

/-- Derivative block with respect to the independent coordinates
`\boldsymbol{\theta}_{\mathcal{I}}`. -/
def indepDeriv {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (θ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d - q)) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
  fderiv ℝ f θ ∘L (partitionEquiv hq σ).toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (d - q))) (EuclideanSpace ℝ (Fin q))

theorem indepDeriv_def {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (θ : EuclideanSpace ℝ (Fin d)) :
    indepDeriv hq σ f θ = fderiv ℝ f θ ∘L (partitionEquiv hq σ).toContinuousLinearMap ∘L
      ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (d - q))) (EuclideanSpace ℝ (Fin q)) := (rfl)

@[simp, grind =]
theorem indepDeriv_apply {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (θ : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin (d - q))) :
    indepDeriv hq σ f θ u = fderiv ℝ f θ (partitionEquiv hq σ (u, 0)) := (rfl)

/-- Derivative block with respect to the dependent coordinates `\boldsymbol{\theta}_{\mathcal{D}}`.
-/
def depDeriv {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (θ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
  fderiv ℝ f θ ∘L (partitionEquiv hq σ).toContinuousLinearMap ∘L
    ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin (d - q))) (EuclideanSpace ℝ (Fin q))

theorem depDeriv_def {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (θ : EuclideanSpace ℝ (Fin d)) :
    depDeriv hq σ f θ = fderiv ℝ f θ ∘L (partitionEquiv hq σ).toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin (d - q))) (EuclideanSpace ℝ (Fin q)) := (rfl)

@[simp, grind =]
theorem depDeriv_apply {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (θ : EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin q)) :
    depDeriv hq σ f θ v = fderiv ℝ f θ (partitionEquiv hq σ (0, v)) := (rfl)

private theorem toEuclideanLin_symm_entry {m n : ℕ}
    (T : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (j : Fin n) (i : Fin m) :
    Matrix.toEuclideanLin.symm T j i = T (EuclideanSpace.single i 1) j := by
  have h : (Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm T) (EuclideanSpace.single i 1)) j =
      T (EuclideanSpace.single i 1) j := by
    rw [LinearEquiv.apply_symm_apply]
  rw [← h, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  simp [Matrix.mulVec, dotProduct, PiLp.single_apply]

/-- Full Jacobian matrix `Df(θ) ∈ ℝ^{q × d}` in the standard Euclidean bases. -/
def jacobianMatrix {d q : ℕ} (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (θ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin q) (Fin d) ℝ :=
  Matrix.toEuclideanLin.symm (fderiv ℝ f θ).toLinearMap

theorem jacobianMatrix_def {d q : ℕ} (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (θ : EuclideanSpace ℝ (Fin d)) :
    jacobianMatrix f θ = Matrix.toEuclideanLin.symm (fderiv ℝ f θ).toLinearMap := (rfl)

@[simp, grind =]
theorem jacobianMatrix_apply {d q : ℕ} (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (θ : EuclideanSpace ℝ (Fin d)) (j : Fin q) (i : Fin d) :
    jacobianMatrix f θ j i = fderiv ℝ f θ (EuclideanSpace.single i 1) j := by
  rw [jacobianMatrix_def]; exact toEuclideanLin_symm_entry _ j i

/-- Independent-block Jacobian matrix `\partial f / \partial \boldsymbol{\theta}_{\mathcal{I}}`.
-/
def indepJacMatrix {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (θ : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin q) (Fin (d - q)) ℝ :=
  Matrix.toEuclideanLin.symm (indepDeriv hq σ f θ).toLinearMap

theorem indepJacMatrix_def {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (θ : EuclideanSpace ℝ (Fin d)) :
    indepJacMatrix hq σ f θ = Matrix.toEuclideanLin.symm (indepDeriv hq σ f θ).toLinearMap := (rfl)

@[simp, grind =]
theorem indepJacMatrix_apply {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (θ : EuclideanSpace ℝ (Fin d))
    (j : Fin q) (i : Fin (d - q)) :
    indepJacMatrix hq σ f θ j i =
      jacobianMatrix f θ j (partitionIndexEquiv hq σ (Sum.inl i)) := by
  rw [indepJacMatrix_def, toEuclideanLin_symm_entry, ContinuousLinearMap.coe_coe,
    indepDeriv_apply, partitionEquiv_apply_inl_single, jacobianMatrix_apply]

/-- Dependent-block Jacobian matrix `\partial f / \partial \boldsymbol{\theta}_{\mathcal{D}}`.
-/
def depJacMatrix {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (θ : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin q) (Fin q) ℝ :=
  Matrix.toEuclideanLin.symm (depDeriv hq σ f θ).toLinearMap

theorem depJacMatrix_def {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (θ : EuclideanSpace ℝ (Fin d)) :
    depJacMatrix hq σ f θ = Matrix.toEuclideanLin.symm (depDeriv hq σ f θ).toLinearMap := (rfl)

@[simp, grind =]
theorem depJacMatrix_apply {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (θ : EuclideanSpace ℝ (Fin d))
    (j k : Fin q) :
    depJacMatrix hq σ f θ j k = jacobianMatrix f θ j (partitionIndexEquiv hq σ (Sum.inr k)) := by
  rw [depJacMatrix_def, toEuclideanLin_symm_entry, ContinuousLinearMap.coe_coe,
    depDeriv_apply, partitionEquiv_apply_inr_single, jacobianMatrix_apply]

theorem det_depDeriv_eq_det_depJacMatrix {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (θ : EuclideanSpace ℝ (Fin d)) :
    (depDeriv hq σ f θ).det = (depJacMatrix hq σ f θ).det := by
  rw [ContinuousLinearMap.det, depJacMatrix_def]
  have h :=
    (LinearEquiv.apply_symm_apply Matrix.toEuclideanLin (depDeriv hq σ f θ).toLinearMap).symm
  conv_lhs => rw [h, LinearMap.det_toLpLin]

/-- Invertibility of the dependent-coordinate block derivative is equivalent to nonvanishing of
its Jacobian minor determinant. -/
theorem isInvertible_depDeriv_iff_det_ne_zero {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)) (θ : EuclideanSpace ℝ (Fin d)) :
    (depDeriv hq σ f θ).IsInvertible ↔ (depJacMatrix hq σ f θ).det ≠ 0 := by
  rw [← det_depDeriv_eq_det_depJacMatrix]
  constructor
  · intro hinv
    have hmul : (depDeriv hq σ f θ).det * (depDeriv hq σ f θ).inverse.det = 1 := by
      have hcomp := congrArg ContinuousLinearMap.det hinv.self_comp_inverse
      simpa [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
        LinearMap.det_id] using hcomp
    exact left_ne_zero_of_mul_eq_one hmul
  · intro hdet
    let B := depDeriv hq σ f θ
    have hcoe : (B.toContinuousLinearEquivOfDetNeZero hdet :
        EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q)) = B :=
      B.coe_toContinuousLinearEquivOfDetNeZero hdet
    dsimp only [B] at hcoe ⊢
    rw [← hcoe]
    exact ContinuousLinearMap.isInvertible_equiv

/-- Nonvanishing of the dependent-coordinate Jacobian minor implies surjectivity of `Df(θ)` and
positivity of the coarea Jacobian `J_f(θ)`. -/
theorem surjective_fderiv_of_isInvertible_depDeriv {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)} {θ : EuclideanSpace ℝ (Fin d)}
    (hinv : (depDeriv hq σ f θ).IsInvertible) : Surjective (fderiv ℝ f θ) := fun y ↦ by
  obtain ⟨v, hv⟩ := hinv.surjective y
  exact ⟨partitionEquiv hq σ (0, v), by simpa using hv⟩

theorem coareaJacobian_pos_of_det_depJacMatrix_ne_zero {d q : ℕ} (hq : q ≤ d)
    (σ : Equiv.Perm (Fin d)) {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)}
    {θ : EuclideanSpace ℝ (Fin d)} (hdet : (depJacMatrix hq σ f θ).det ≠ 0) :
    0 < coareaJacobian f θ :=
  (coareaJacobian_pos_iff_surjective f θ).mpr
    (surjective_fderiv_of_isInvertible_depDeriv hq σ
      ((isInvertible_depDeriv_iff_det_ne_zero hq σ f θ).mpr hdet))

/-- Prior sensitivity matrix `\boldsymbol{S} = \int D\boldsymbol{F}_{\boldsymbol{c}}
(\boldsymbol{\theta})^\top D\boldsymbol{F}_{\boldsymbol{c}}(\boldsymbol{\theta})\,
p(\boldsymbol{\theta})\, d\boldsymbol{\theta}`. -/
def priorSensitivityMatrix {d q : ℕ} (ξ : RationalCombinationMap d q)
    (c : EuclideanSpace ℝ (Fin q)) (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    ∫ θ, p θ * ((jacobianMatrix (levelSetPoly ξ c) θ)ᵀ * jacobianMatrix (levelSetPoly ξ c) θ) i j

theorem priorSensitivityMatrix_def {d q : ℕ} (ξ : RationalCombinationMap d q)
    (c : EuclideanSpace ℝ (Fin q)) (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    priorSensitivityMatrix ξ c p = Matrix.of fun i j ↦
      ∫ θ, p θ * ((jacobianMatrix (levelSetPoly ξ c) θ)ᵀ *
        jacobianMatrix (levelSetPoly ξ c) θ) i j := (rfl)

/-- Entrywise representation of the prior sensitivity matrix. -/
theorem priorSensitivityMatrix_apply {d q : ℕ} (ξ : RationalCombinationMap d q)
    (c : EuclideanSpace ℝ (Fin q)) (p : EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin d) :
    priorSensitivityMatrix ξ c p i j =
      ∫ θ, p θ * ((jacobianMatrix (levelSetPoly ξ c) θ)ᵀ *
        jacobianMatrix (levelSetPoly ξ c) θ) i j := (rfl)

/-- The prior sensitivity matrix is positive semidefinite for any nonnegative integrable prior `p`.
-/
theorem priorSensitivityMatrix_posSemidef {d q : ℕ} (ξ : RationalCombinationMap d q)
    (c : EuclideanSpace ℝ (Fin q)) (p : EuclideanSpace ℝ (Fin d) → ℝ) (hp : ∀ θ, 0 ≤ p θ)
    (hij : ∀ i j : Fin d, Integrable fun θ ↦ p θ *
      ((jacobianMatrix (levelSetPoly ξ c) θ)ᵀ * jacobianMatrix (levelSetPoly ξ c) θ) i j) :
    (priorSensitivityMatrix ξ c p).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, priorSensitivityMatrix_apply,
      Matrix.mul_apply, Matrix.transpose_apply]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  · let M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun θ ↦
      (jacobianMatrix (levelSetPoly ξ c) θ)ᵀ * jacobianMatrix (levelSetPoly ξ c) θ
    have hint : ∀ i j : Fin d,
        Integrable fun θ ↦ x i * (p θ * M θ i j * x j) := fun i j ↦
      ((hij i j).mul_const (x j)).const_mul (x i)
    have hdot : star x ⬝ᵥ (priorSensitivityMatrix ξ c p *ᵥ x) =
        ∫ θ, p θ * (star x ⬝ᵥ (M θ *ᵥ x)) := by
      calc star x ⬝ᵥ (priorSensitivityMatrix ξ c p *ᵥ x)
          = ∑ i : Fin d, x i * ∑ j : Fin d, (∫ θ, p θ * M θ i j) * x j := by
              simp [dotProduct, Matrix.mulVec, priorSensitivityMatrix_apply, M]
        _ = ∑ i : Fin d, ∑ j : Fin d, ∫ θ, x i * (p θ * M θ i j * x j) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← integral_mul_const, ← integral_const_mul]
        _ = ∫ θ, ∑ i : Fin d, ∑ j : Fin d, x i * (p θ * M θ i j * x j) := by
              have hi : ∀ i : Fin d,
                  ∑ j : Fin d, ∫ θ, x i * (p θ * M θ i j * x j) =
                    ∫ θ, ∑ j : Fin d, x i * (p θ * M θ i j * x j) := fun i ↦
                (integral_finsetSum Finset.univ fun j _ ↦ hint i j).symm
              simp_rw [hi]
              exact (integral_finsetSum Finset.univ fun i _ ↦
                integrable_finsetSum Finset.univ fun j _ ↦ hint i j).symm
        _ = ∫ θ, p θ * (star x ⬝ᵥ (M θ *ᵥ x)) := by
              refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
              simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdot]
    refine integral_nonneg fun θ ↦ mul_nonneg (hp θ) ?_
    let J := jacobianMatrix (levelSetPoly ξ c) θ
    have hquad : star x ⬝ᵥ (M θ *ᵥ x) = (J *ᵥ x) ⬝ᵥ (J *ᵥ x) := by
      change star x ⬝ᵥ ((Jᵀ * J) *ᵥ x) = _
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, star_trivial]
    rw [hquad]
    exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _

/-- If the prior sensitivity matrix is positive definite, then any coordinate-partition dependent
block is positive definite and invertible. -/
theorem posDef_depSubmatrix_of_priorSensitivityMatrix_posDef {d q : ℕ} (hq : q ≤ d)
    (σ : Equiv.Perm (Fin d)) (ξ : RationalCombinationMap d q) (c : EuclideanSpace ℝ (Fin q))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (hS : (priorSensitivityMatrix ξ c p).PosDef) :
    ((priorSensitivityMatrix ξ c p).submatrix
      (fun j : Fin q ↦ partitionIndexEquiv hq σ (Sum.inr j))
      (fun j : Fin q ↦ partitionIndexEquiv hq σ (Sum.inr j))).PosDef :=
  hS.submatrix fun _ _ h ↦ Sum.inr.inj ((partitionIndexEquiv hq σ).injective h)

end CoordinatePartitionMap

/-! ### Local Graph Representation -/

section LocalGraph

private theorem toEuclideanLin_symm_comp {k m n : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    Matrix.toEuclideanLin.symm (A.toLinearMap.comp B.toLinearMap) =
      Matrix.toEuclideanLin.symm A.toLinearMap * Matrix.toEuclideanLin.symm B.toLinearMap := by
  apply Matrix.toEuclideanLin.injective; rw [LinearEquiv.apply_symm_apply]; ext x i
  have h1 : (A.toLinearMap.comp B.toLinearMap) x = Matrix.toEuclideanLin
      (Matrix.toEuclideanLin.symm A.toLinearMap)
      (Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm B.toLinearMap) x) := by
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]; rfl
  rw [h1]; simp [Matrix.toEuclideanLin]

private theorem toEuclideanLin_symm_adjoint {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin.symm A.adjoint.toLinearMap =
      (Matrix.toEuclideanLin.symm A.toLinearMap)ᵀ := by
  apply Matrix.toEuclideanLin.injective
  have h1 : (Matrix.toEuclideanLin.symm A.toLinearMap)ᵀ =
      (Matrix.toEuclideanLin.symm A.toLinearMap)ᴴ := (rfl)
  rw [h1, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  refine LinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.adjoint_inner_left,
    LinearMap.adjoint_inner_left]
  rfl

private theorem toEuclideanLin_symm_inv {q : ℕ}
    {B : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q)} (hB : B.IsInvertible) :
    Matrix.toEuclideanLin.symm B.inverse.toLinearMap =
      (Matrix.toEuclideanLin.symm B.toLinearMap)⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← toEuclideanLin_symm_comp, ← ContinuousLinearMap.toLinearMap_comp, hB.self_comp_inverse]
  apply Matrix.toEuclideanLin.injective; ext x i; simp [Matrix.toEuclideanLin]

/-- Implicit-function local graph representation on `U ×ˢ V` around any regular interior point of
`\mathcal{M}_{\boldsymbol{c}}` with nonsingular dependent-coordinate Jacobian.
-/
theorem exists_local_graph_of_regular {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin q)) {θStar : EuclideanSpace ℝ (Fin d)}
    (hmem : θStar ∈ identifiableLevelSet ξ Θ c) (hint : θStar ∈ interior Θ)
    (hreg : θStar ∈ ξ.regularDomain)
    (hinv : (depDeriv hq σ (levelSetPoly ξ c) θStar).IsInvertible) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin (d - q)))) (V : Set (EuclideanSpace ℝ (Fin q)))
      (ψ : EuclideanSpace ℝ (Fin (d - q)) → EuclideanSpace ℝ (Fin q)),
      IsOpen U ∧ ((partitionEquiv hq σ).symm θStar).1 ∈ U ∧
      IsOpen V ∧ ((partitionEquiv hq σ).symm θStar).2 ∈ V ∧
      ContDiffOn ℝ ⊤ ψ U ∧
      ψ ((partitionEquiv hq σ).symm θStar).1 = ((partitionEquiv hq σ).symm θStar).2 ∧
      (∀ x ∈ U, ψ x ∈ V ∧ levelSetPoly ξ c (partitionEquiv hq σ (x, ψ x)) = 0) ∧
      (∀ x ∈ U, (depDeriv hq σ (levelSetPoly ξ c) (partitionEquiv hq σ (x, ψ x))).IsInvertible) ∧
      (∀ x ∈ U, HasFDerivAt ψ
        (-(depDeriv hq σ (levelSetPoly ξ c) (partitionEquiv hq σ (x, ψ x))).inverse ∘L
          indepDeriv hq σ (levelSetPoly ξ c) (partitionEquiv hq σ (x, ψ x))) x) ∧
      (partitionEquiv hq σ) ⁻¹' identifiableLevelSet ξ Θ c ∩ (U ×ˢ V) =
        {p | p.1 ∈ U ∧ p.2 = ψ p.1} := by
  let e := partitionEquiv hq σ
  let f : EuclideanSpace ℝ (Fin (d - q)) × EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) :=
    fun p ↦ levelSetPoly ξ c (e p)
  let pStar := e.symm θStar
  have hpStar_eq : e pStar = θStar := e.apply_symm_apply θStar
  have hf_at : ContDiffAt ℝ ⊤ f pStar :=
    ((contDiff_levelSetPoly ξ c).comp_continuousLinearMap
      (g := e.toContinuousLinearMap)).contDiffAt
  have hf_fderiv :
      fderiv ℝ f pStar = fderiv ℝ (levelSetPoly ξ c) θStar ∘L e.toContinuousLinearMap := by
    have hd := ((contDiff_levelSetPoly ξ c).differentiable (by simp) (e pStar)).hasFDerivAt
    have hcomp : HasFDerivAt f
        (fderiv ℝ (levelSetPoly ξ c) (e pStar) ∘L e.toContinuousLinearMap) pStar :=
      hd.comp pStar e.toContinuousLinearMap.hasFDerivAt
    rw [hpStar_eq] at hcomp
    exact hcomp.fderiv
  have hinv_f : (fderiv ℝ f pStar ∘L ContinuousLinearMap.inr ℝ
      (EuclideanSpace ℝ (Fin (d - q))) (EuclideanSpace ℝ (Fin q))).IsInvertible := by
    rw [hf_fderiv]
    exact hinv
  let ψ := hf_at.implicitFunction (by simp) hinv_f
  have hψ_self : ψ pStar.1 = pStar.2 := hf_at.implicitFunction_apply_self (by simp) hinv_f
  have hψ_at : ContDiffAt ℝ ⊤ ψ pStar.1 := hf_at.contDiffAt_implicitFunction (by simp) hinv_f
  have hψ_contAt : ContinuousAt ψ pStar.1 := hψ_at.continuousAt
  have hf_zero : f pStar = 0 := by
    simpa [f, hpStar_eq] using
      ((mem_identifiableLevelSet_iff_levelSetPoly_eq_zero ξ Θ c hreg).mp hmem).2
  have hdom_nhds : e ⁻¹' (interior Θ ∩ ξ.regularDomain) ∈ 𝓝 pStar :=
    ((isOpen_interior.inter (isOpen_regularDomain ξ)).preimage e.continuous).mem_nhds
      (by rw [mem_preimage, hpStar_eq]; exact ⟨hint, hreg⟩)
  have hev_prod : ∀ᶠ p in 𝓝 pStar,
      p ∈ e ⁻¹' (interior Θ ∩ ξ.regularDomain) ∧ (f p = 0 ↔ ψ p.1 = p.2) :=
    have hdom_ev : ∀ᶠ p in 𝓝 pStar, p ∈ e ⁻¹' (interior Θ ∩ ξ.regularDomain) := hdom_nhds
    hdom_ev.and
      (by simpa [hf_zero] using hf_at.eventually_apply_eq_iff_implicitFunction (by simp) hinv_f)
  rw [nhds_prod_eq] at hev_prod
  obtain ⟨U₁, hU₁_nhds, V₀, hV₀_nhds, hUV₀⟩ := Filter.mem_prod_iff.mp hev_prod
  obtain ⟨V, hV_sub, hV_open, hpStar2_V⟩ := mem_nhds_iff.mp hV₀_nhds
  obtain ⟨U₂, hU₂_nhds, hψ_on⟩ := hψ_at.contDiffOn (m := ⊤) le_rfl (by simp)
  have hev_V : ∀ᶠ x in 𝓝 pStar.1, ψ x ∈ V :=
    hψ_contAt.preimage_mem_nhds (hV_open.mem_nhds (hψ_self.symm ▸ hpStar2_V))
  have hev_eq : ∀ᶠ x in 𝓝 pStar.1, f (x, ψ x) = 0 := by
    simpa [hf_zero] using hf_at.eventually_apply_implicitFunction (by simp) hinv_f
  have hdep_mat_cont : Continuous fun θ ↦ depJacMatrix hq σ (levelSetPoly ξ c) θ :=
    continuous_matrix fun j k ↦ ((EuclideanSpace.proj j (𝕜 := ℝ)).continuous.comp
      (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin q))
        (EuclideanSpace.single (partitionIndexEquiv hq σ (Sum.inr k)) 1)).continuous).comp
        ((contDiff_levelSetPoly ξ c).continuous_fderiv (by simp)))).congr fun θ ↦ (by simp)
  have hisOpen_inv : IsOpen {θ | (depDeriv hq σ (levelSetPoly ξ c) θ).IsInvertible} := by
    have heq : {θ | (depDeriv hq σ (levelSetPoly ξ c) θ).IsInvertible} =
        {θ | (depJacMatrix hq σ (levelSetPoly ξ c) θ).det ≠ 0} := by
      ext θ; exact isInvertible_depDeriv_iff_det_ne_zero hq σ (levelSetPoly ξ c) θ
    rw [heq]; exact isOpen_ne.preimage hdep_mat_cont.matrix_det
  have hev_inv :
      ∀ᶠ x in 𝓝 pStar.1, (depDeriv hq σ (levelSetPoly ξ c) (e (x, ψ x))).IsInvertible := by
    have hpre :
        {θ | (depDeriv hq σ (levelSetPoly ξ c) θ).IsInvertible} ∈ 𝓝 (e (pStar.1, ψ pStar.1)) := by
      rw [hψ_self, Prod.mk.eta, hpStar_eq]; exact hisOpen_inv.mem_nhds hinv
    exact (e.continuous.continuousAt.comp (continuousAt_id.prodMk hψ_contAt)).preimage_mem_nhds hpre
  obtain ⟨U, hU_sub, hU_open, hpStar1_U⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hU₁_nhds hU₂_nhds)
      hev_V) hev_eq) hev_inv)
  refine ⟨U, V, ψ, hU_open, hpStar1_U, hV_open, hpStar2_V,
    hψ_on.mono (fun x hx ↦ (hU_sub hx).1.1.1.2), hψ_self,
    fun x hx ↦ ⟨(hU_sub hx).1.1.2, (hU_sub hx).1.2⟩, fun x hx ↦ (hU_sub hx).2, ?_, ?_⟩
  · intro x hx
    have hψ_diff : DifferentiableAt ℝ ψ x :=
      ((hψ_on.mono (fun y hy ↦ (hU_sub hy).1.1.1.2)).contDiffAt
        (hU_open.mem_nhds hx)).differentiableAt (by simp)
    have hconst : HasFDerivAt (fun x' ↦ levelSetPoly ξ c (e (x', ψ x'))) (0 : _ →L[ℝ] _) x :=
      (hasFDerivAt_const _ _).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU_open.mem_nhds hx) fun x' hx' ↦ (hU_sub hx').1.2)
    have hchain : HasFDerivAt (fun x' ↦ levelSetPoly ξ c (e (x', ψ x')))
        (indepDeriv hq σ (levelSetPoly ξ c) (e (x, ψ x)) +
          depDeriv hq σ (levelSetPoly ξ c) (e (x, ψ x)) ∘L fderiv ℝ ψ x) x := by
      have hF_diff :=
        ((contDiff_levelSetPoly ξ c).differentiable (by simp) (e (x, ψ x))).hasFDerivAt
      have hfd := hF_diff.comp x (e.toContinuousLinearMap.hasFDerivAt.comp x
        ((hasFDerivAt_id x).prodMk hψ_diff.hasFDerivAt))
      have heq_df : fderiv ℝ (levelSetPoly ξ c) (e (x, ψ x)) ∘L
          (e.toContinuousLinearMap ∘L
            ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d - q)))).prod (fderiv ℝ ψ x))) =
          indepDeriv hq σ (levelSetPoly ξ c) (e (x, ψ x)) +
            depDeriv hq σ (levelSetPoly ξ c) (e (x, ψ x)) ∘L fderiv ℝ ψ x := by
        refine ContinuousLinearMap.ext fun u ↦ ?_
        simp only [add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq,
          indepDeriv_apply, depDeriv_apply, ContinuousLinearEquiv.coe_coe]
        rw [← map_add, ← map_add]
        congr 2; ext <;> simp
      rw [← heq_df]
      exact hfd
    have heq0 := hchain.unique hconst
    have hinv_x := (hU_sub hx).2
    have hcomp := congrArg ((depDeriv hq σ (levelSetPoly ξ c) (e (x, ψ x))).inverse ∘L ·) heq0
    simp only [ContinuousLinearMap.comp_add, ← ContinuousLinearMap.comp_assoc,
      hinv_x.inverse_comp_self, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_zero] at hcomp
    rw [add_eq_zero_iff_eq_neg] at hcomp
    have hfd_eq : fderiv ℝ ψ x = -(depDeriv hq σ (levelSetPoly ξ c) (e (x, ψ x))).inverse ∘L
        indepDeriv hq σ (levelSetPoly ξ c) (e (x, ψ x)) :=
      (neg_neg (fderiv ℝ ψ x)).symm.trans (congrArg Neg.neg hcomp.symm)
    rw [← hfd_eq]; exact hψ_diff.hasFDerivAt
  · ext p; simp only [mem_inter_iff, mem_preimage, mem_prod, mem_ofPred_eq]; constructor
    · rintro ⟨hp_mem, hpU, hpV⟩
      have hdom := hUV₀ ⟨(hU_sub hpU).1.1.1.1, hV_sub hpV⟩
      exact ⟨hpU, (hdom.2.mp ((mem_identifiableLevelSet_iff_levelSetPoly_eq_zero ξ Θ c
        hdom.1.2).mp hp_mem).2).symm⟩
    · rintro ⟨hpU, hp2⟩
      have hdom := hUV₀ (a := (p.1, ψ p.1))
        ⟨(hU_sub hpU).1.1.1.1, hV_sub (hU_sub hpU).1.1.2⟩
      have hf0 : levelSetPoly ξ c (e (p.1, ψ p.1)) = 0 := (hU_sub hpU).1.2
      have hp_eq : p = (p.1, ψ p.1) := Prod.ext rfl hp2
      rw [hp_eq]
      exact ⟨(mem_identifiableLevelSet_iff_levelSetPoly_eq_zero ξ Θ c hdom.1.2).mpr
        ⟨interior_subset hdom.1.1, hf0⟩, hpU, (hU_sub hpU).1.1.2⟩

end LocalGraph

/-! ### Sylvester Jacobian Identity and Local Graph Area Formula -/

section JacobianAndArea

/-- Sylvester determinant identity relating the graph parametrization Jacobian `normDet (Dφ)` to
the ratio `J_F(φ x) / |det (∂F / ∂θ_D)(φ x)|`. -/
theorem normDet_graphParam_eq_coareaJacobian_div_abs_det {d q : ℕ} (hq : q ≤ d)
    (σ : Equiv.Perm (Fin d)) {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)}
    {ψ : EuclideanSpace ℝ (Fin (d - q)) → EuclideanSpace ℝ (Fin q)}
    {x : EuclideanSpace ℝ (Fin (d - q))}
    (hinv : (depDeriv hq σ F (partitionEquiv hq σ (x, ψ x))).IsInvertible)
    (hψ : HasFDerivAt ψ
      (-(depDeriv hq σ F (partitionEquiv hq σ (x, ψ x))).inverse ∘L
        indepDeriv hq σ F (partitionEquiv hq σ (x, ψ x))) x) :
    (fderiv ℝ (fun u ↦ partitionEquiv hq σ (u, ψ u)) x).normDet =
      coareaJacobian F (partitionEquiv hq σ (x, ψ x)) /
        |(depJacMatrix hq σ F (partitionEquiv hq σ (x, ψ x))).det| := by
  let θ := partitionEquiv hq σ (x, ψ x)
  let A := indepDeriv hq σ F θ
  let B := depDeriv hq σ F θ
  let G : EuclideanSpace ℝ (Fin (d - q)) →L[ℝ] EuclideanSpace ℝ (Fin q) := -B.inverse ∘L A
  let φ : EuclideanSpace ℝ (Fin (d - q)) → EuclideanSpace ℝ (Fin d) :=
    fun u ↦ partitionEquiv hq σ (u, ψ u)
  let γ : EuclideanSpace ℝ (Fin (d - q)) →
      WithLp 2 (EuclideanSpace ℝ (Fin (d - q)) × EuclideanSpace ℝ (Fin q)) :=
    fun u ↦ WithLp.toLp 2 (u, ψ u)
  have hγ_fd : HasFDerivAt γ ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (d - q)))
      (EuclideanSpace ℝ (Fin q))).symm.toContinuousLinearMap ∘L
        (ContinuousLinearMap.id ℝ _).prod G) x :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.hasFDerivAt.comp x
      ((hasFDerivAt_id x).prodMk hψ)
  have hφ_fd : HasFDerivAt φ ((partitionEquivL2 hq σ).toContinuousLinearMap ∘L
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (d - q)))
        (EuclideanSpace ℝ (Fin q))).symm.toContinuousLinearMap ∘L
          (ContinuousLinearMap.id ℝ _).prod G)) x :=
    (partitionEquivL2 hq σ).toContinuousLinearMap.hasFDerivAt.comp x hγ_fd
  have hφ_apply : ∀ v, fderiv ℝ φ x v = partitionEquivL2 hq σ ((fderiv ℝ γ x) v) := fun v ↦ by
    rw [hφ_fd.fderiv, ← hγ_fd.fderiv]; rfl
  let bI := EuclideanSpace.basisFun (Fin (d - q)) ℝ
  let M_A := indepJacMatrix hq σ F θ
  let M_B := depJacMatrix hq σ F θ
  let M_G : Matrix (Fin q) (Fin (d - q)) ℝ := Matrix.toEuclideanLin.symm G.toLinearMap
  have hG_mat : M_G = -M_B⁻¹ * M_A := by
    have hG_comp : G.toLinearMap = (-B.inverse).toLinearMap.comp A.toLinearMap := rfl
    change Matrix.toEuclideanLin.symm G.toLinearMap = _
    rw [hG_comp, toEuclideanLin_symm_comp, ContinuousLinearMap.toLinearMap_neg, map_neg,
      toEuclideanLin_symm_inv hinv]; rfl
  have hA_mat : M_A = -M_B * M_G := by
    have hB_det : M_B.det ≠ 0 := (isInvertible_depDeriv_iff_det_ne_zero hq σ F θ).mp hinv
    rw [hG_mat]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB_det), Matrix.one_mul]
  have hγ_apply : ∀ v, fderiv ℝ γ x v = WithLp.toLp 2 (v, G v) := fun v ↦ by
    rw [hγ_fd.fderiv]; rfl
  have hgram : Matrix.gram ℝ (fun i ↦ (fderiv ℝ φ x) (bI i)) = 1 + M_Gᵀ * M_G := by
    ext i j
    rw [Matrix.gram_apply, hφ_apply, hφ_apply, (partitionEquivL2 hq σ).inner_map_map,
      hγ_apply, hγ_apply, WithLp.prod_inner_apply]
    have h1 : ⟪bI i, bI j⟫_ℝ = (1 : Matrix (Fin (d - q)) (Fin (d - q)) ℝ) i j := by
      simpa [Matrix.one_apply] using bI.inner_eq_ite i j
    have h2 : ⟪G (bI i), G (bI j)⟫_ℝ = (M_Gᵀ * M_G) i j := by
      rw [← ContinuousLinearMap.adjoint_inner_right]
      have hGG := LinearEquiv.apply_symm_apply Matrix.toEuclideanLin ((G.adjoint ∘L G).toLinearMap)
      rw [ContinuousLinearMap.toLinearMap_comp, toEuclideanLin_symm_comp,
        toEuclideanLin_symm_adjoint] at hGG
      have hGG' : G.adjoint (G (bI j)) = Matrix.toEuclideanLin (M_Gᵀ * M_G) (bI j) :=
        congrArg (fun T ↦ T (bI j)) hGG.symm
      rw [hGG']
      simp [bI, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rw [h1, h2]; rfl
  have hφ_sq : (fderiv ℝ φ x).normDet ^ 2 = (1 + M_Gᵀ * M_G).det := by
    have hsq := (fderiv ℝ φ x).toLinearMap.normDet_sq_eq_det_gram bI
    simpa [RCLike.ofReal_real_eq_id, id_eq, hgram] using hsq
  let L_F : WithLp 2 (EuclideanSpace ℝ (Fin (d - q)) × EuclideanSpace ℝ (Fin q)) →L[ℝ]
      EuclideanSpace ℝ (Fin q) := fderiv ℝ F θ ∘L (partitionEquivL2 hq σ).toContinuousLinearMap
  have hLF_adj_comp : L_F ∘L L_F.adjoint = fderiv ℝ F θ ∘L (fderiv ℝ F θ).adjoint := by
    have he_adj : ((partitionEquivL2 hq σ).toContinuousLinearMap).adjoint =
        (partitionEquivL2 hq σ).symm.toContinuousLinearMap := by
      ext u; refine ext_inner_left ℝ fun v ↦ ?_; rw [ContinuousLinearMap.adjoint_inner_right]
      simpa using (partitionEquivL2 hq σ).inner_map_map v ((partitionEquivL2 hq σ).symm u)
    have hid : (partitionEquivL2 hq σ).toContinuousLinearMap ∘L
        (partitionEquivL2 hq σ).symm.toContinuousLinearMap = ContinuousLinearMap.id ℝ _ := by
      ext u; simp
    simp only [L_F, ContinuousLinearMap.adjoint_comp]
    rw [ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc _ _ (fderiv ℝ F θ).adjoint,
      he_adj, hid, ContinuousLinearMap.id_comp]
  have hLF_split : L_F ∘L L_F.adjoint = A ∘L A.adjoint + B ∘L B.adjoint := by
    have hLF_apply : ∀ u v, L_F (WithLp.toLp 2 (u, v)) = A u + B v := fun u v ↦ by
      have harg : (partitionEquivL2 hq σ).toContinuousLinearMap (WithLp.toLp 2 (u, v)) =
          partitionEquiv hq σ (u, 0) + partitionEquiv hq σ (0, v) := by
        ext k
        change partitionEquivL2 hq σ (WithLp.toLp 2 (u, v)) k =
          partitionEquivL2 hq σ (WithLp.toLp 2 (u, 0)) k +
            partitionEquivL2 hq σ (WithLp.toLp 2 (0, v)) k
        simp only [partitionEquivL2_apply, WithLp.toLp_fst, WithLp.toLp_snd]
        rcases (partitionIndexEquiv hq σ).symm k with i | j <;> simp
      simp only [L_F, ContinuousLinearMap.comp_apply, harg, map_add, A, B,
        indepDeriv_apply, depDeriv_apply]
    have hLF_adj_apply : ∀ w, L_F.adjoint w = WithLp.toLp 2 (A.adjoint w, B.adjoint w) := by
      intro w; refine ext_inner_right ℝ fun z ↦ ?_; rw [ContinuousLinearMap.adjoint_inner_left]
      rcases z with ⟨u, v⟩
      rw [WithLp.prod_inner_apply, hLF_apply u v, inner_add_right]
      simp only [ContinuousLinearMap.adjoint_inner_left]
    ext w
    simp [ContinuousLinearMap.comp_apply, hLF_adj_apply, hLF_apply]
  have hF_mat :
      Matrix.toEuclideanLin.symm (fderiv ℝ F θ ∘L (fderiv ℝ F θ).adjoint).toLinearMap =
        M_B * (1 + M_G * M_Gᵀ) * M_Bᵀ := by
    rw [← hLF_adj_comp, hLF_split, ContinuousLinearMap.toLinearMap_add, map_add,
      ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
      toEuclideanLin_symm_comp, toEuclideanLin_symm_comp, toEuclideanLin_symm_adjoint,
      toEuclideanLin_symm_adjoint]
    change M_A * M_Aᵀ + M_B * M_Bᵀ = M_B * (1 + M_G * M_Gᵀ) * M_Bᵀ
    simp only [hA_mat, Matrix.transpose_mul, Matrix.transpose_neg, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [add_comm]
  have hcoarea_sq : coareaJacobian F θ ^ 2 = M_B.det ^ 2 * (1 + M_G * M_Gᵀ).det := by
    rw [coareaJacobian_sq, ← ContinuousLinearMap.toLinearMap_comp]
    have h := (LinearEquiv.apply_symm_apply Matrix.toEuclideanLin
      (fderiv ℝ F θ ∘L (fderiv ℝ F θ).adjoint).toLinearMap).symm
    have hdet_eq : LinearMap.det (fderiv ℝ F θ ∘L (fderiv ℝ F θ).adjoint).toLinearMap =
        (Matrix.toEuclideanLin.symm (fderiv ℝ F θ ∘L (fderiv ℝ F θ).adjoint).toLinearMap).det := by
      conv_lhs => rw [h, LinearMap.det_toLpLin]
    rw [hdet_eq, hF_mat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  rw [Matrix.det_one_add_mul_comm M_G M_Gᵀ, ← hφ_sq] at hcoarea_sq
  have hcoarea_eq : coareaJacobian F θ = |M_B.det| * (fderiv ℝ φ x).normDet :=
    (sq_eq_sq₀ (coareaJacobian_nonneg F θ)
      (mul_nonneg (abs_nonneg _) (LinearMap.normDet_nonneg _))).mp
      (by rw [mul_pow, sq_abs, hcoarea_sq])
  exact eq_div_of_mul_eq
    (abs_ne_zero.mpr ((isInvertible_depDeriv_iff_det_ne_zero hq σ F θ).mp hinv))
    (by rw [mul_comm, hcoarea_eq])

/-- Coarea Jacobian relation between `\boldsymbol{F}_{\boldsymbol{c}}` and `\boldsymbol{\xi}` on
`\mathcal{M}_{\boldsymbol{c}} \cap \Theta_{\mathrm{reg}}`. -/
theorem coareaJacobian_levelSetPoly_eq {d q : ℕ} (ξ : RationalCombinationMap d q)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin q)}
    {θ : EuclideanSpace ℝ (Fin d)} (hmem : θ ∈ identifiableLevelSet ξ Θ c)
    (hreg : θ ∈ ξ.regularDomain) :
    coareaJacobian (levelSetPoly ξ c) θ =
      (∏ j : Fin q, |evalPoly (ξ.den j) θ|) * coareaJacobian ξ.eval θ := by
  let D : Matrix (Fin q) (Fin q) ℝ := Matrix.diagonal fun j ↦ evalPoly (ξ.den j) θ
  let D_CLM : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
    D.toEuclideanLin.toContinuousLinearMap
  have hcomp : fderiv ℝ (levelSetPoly ξ c) θ = D_CLM ∘L fderiv ℝ ξ.eval θ := by
    ext v j
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', D_CLM,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, PiLp.toLp_apply, D]
    exact fderiv_levelSetPoly_apply_of_mem ξ hmem hreg v j
  have hD_adj : D_CLM.adjoint = D_CLM := by
    rw [← ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    simp [D_CLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
      PiLp.inner_apply, mul_left_comm, mul_comm, D]
  have hco_eq : (D_CLM ∘L fderiv ℝ ξ.eval θ) ∘L (D_CLM ∘L fderiv ℝ ξ.eval θ).adjoint =
      D_CLM ∘L ((fderiv ℝ ξ.eval θ ∘L (fderiv ℝ ξ.eval θ).adjoint) ∘L D_CLM) := by
    rw [ContinuousLinearMap.adjoint_comp, hD_adj]; simp [ContinuousLinearMap.comp_assoc]
  have hD_det : LinearMap.det D_CLM.toLinearMap = ∏ j : Fin q, evalPoly (ξ.den j) θ := by
    change LinearMap.det D.toEuclideanLin = _; rw [LinearMap.det_toLpLin, Matrix.det_diagonal]
  have hdet_eq : coareaJacobian (levelSetPoly ξ c) θ ^ 2 =
      ((∏ j : Fin q, |evalPoly (ξ.den j) θ|) * coareaJacobian ξ.eval θ) ^ 2 := by
    rw [coareaJacobian_sq, hcomp, ← ContinuousLinearMap.toLinearMap_comp, hco_eq,
      ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp, LinearMap.det_comp, hD_det, ContinuousLinearMap.toLinearMap_comp,
      ← coareaJacobian_sq, mul_pow, ← Finset.prod_pow]
    simp_rw [sq_abs, Finset.prod_pow]; ring
  exact (sq_eq_sq₀ (coareaJacobian_nonneg _ _)
    (mul_nonneg (Finset.prod_nonneg fun j _ ↦ abs_nonneg _) (coareaJacobian_nonneg _ _))).mp
    hdet_eq

/-- Local area-formula integration on a smooth coordinate-partition graph patch. -/
theorem lintegral_localGraph_eq {d q : ℕ} (hq : q ≤ d) (σ : Equiv.Perm (Fin d))
    (ξ : RationalCombinationMap d q) (c : EuclideanSpace ℝ (Fin q))
    {U : Set (EuclideanSpace ℝ (Fin (d - q)))}
    {ψ : EuclideanSpace ℝ (Fin (d - q)) → EuclideanSpace ℝ (Fin q)}
    (hψ_diff : ∀ x ∈ U, DifferentiableAt ℝ ψ x)
    (hψ_fd : ∀ x ∈ U, HasFDerivAt ψ
      (-(depDeriv hq σ (levelSetPoly ξ c) (partitionEquiv hq σ (x, ψ x))).inverse ∘L
        indepDeriv hq σ (levelSetPoly ξ c) (partitionEquiv hq σ (x, ψ x))) x)
    (hinv : ∀ x ∈ U,
      (depDeriv hq σ (levelSetPoly ξ c) (partitionEquiv hq σ (x, ψ x))).IsInvertible)
    {s : Set (EuclideanSpace ℝ (Fin (d - q)))} (hs : MeasurableSet s) (hsU : s ⊆ U)
    (h : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∫⁻ θ in (fun x ↦ partitionEquiv hq σ (x, ψ x)) '' s, h θ ∂μHE[d - q] =
      ∫⁻ x in s,
        ENNReal.ofReal (coareaJacobian (levelSetPoly ξ c) (partitionEquiv hq σ (x, ψ x)) /
          |(depJacMatrix hq σ (levelSetPoly ξ c) (partitionEquiv hq σ (x, ψ x))).det|) *
        h (partitionEquiv hq σ (x, ψ x)) := by
  let φ : EuclideanSpace ℝ (Fin (d - q)) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ partitionEquiv hq σ (x, ψ x)
  have hφ_diff : ∀ x ∈ s, DifferentiableAt ℝ φ x := fun x hx ↦
    (partitionEquiv hq σ).differentiableAt.comp x
      ((differentiableAt_id).prodMk (hψ_diff x (hsU hx)))
  have hφ_inj_fd : ∀ x ∈ s, Injective (fderiv ℝ φ x) := fun x hx u₁ u₂ hu ↦ by
    have hfd : HasFDerivAt φ ((partitionEquiv hq σ).toContinuousLinearMap ∘L
        ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ ψ x))) x :=
      (partitionEquiv hq σ).toContinuousLinearMap.hasFDerivAt.comp x
        ((hasFDerivAt_id x).prodMk (hψ_diff x (hsU hx)).hasFDerivAt)
    rw [hfd.fderiv] at hu
    have hu' := congrArg (partitionEquiv hq σ).symm hu
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_id', id_eq] at hu'
    exact congrArg Prod.fst hu'
  have hφ_inj : InjOn φ s := fun x₁ _ x₂ _ h12 ↦ by
    have h12' := congrArg (partitionEquiv hq σ).symm h12
    simp only [φ, ContinuousLinearEquiv.symm_apply_apply] at h12'
    exact congrArg Prod.fst h12'
  have harea := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul
    (U := EuclideanSpace ℝ (Fin (d - q))) (V := EuclideanSpace ℝ (Fin d))
    hs hφ_diff hφ_inj_fd hφ_inj h
  rw [finrank_euclideanSpace_fin] at harea; rw [harea]
  refine setLIntegral_congr_fun hs fun x hx ↦ ?_
  rw [normDet_graphParam_eq_coareaJacobian_div_abs_det hq σ (hinv x (hsU hx)) (hψ_fd x (hsU hx))]

end JacobianAndArea

end Papers.arxiv_2607_13243

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Bai, Clarice Poon, Jingwei Liang,
   "Adaptive Dimension Reduction for Overlapping Group Sparsity", arXiv:2601.20697 (v1),
   https://arxiv.org/abs/2601.20697. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.GroupSparse
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import TauCeti.Analysis.Convex.Subdifferential

/-!
# Core Definitions for Overlapping Group Sparsity and Dual Certificates

Core definitions and foundational API for overlapping group LASSO, the lifted nonoverlapping
formulation, extended coordinate/group supports and subspaces, the effective lifting operator
$\widehat{L}$, and the LASSO ($\beta^\star$) and OGN ($u^\dagger$) dual certificates.

## Main declarations

* `Papers.arxiv_2601_20697.LiftedIdx`, `groupOf`, `coordOf`, `liftedGroup`, `liftedEquiv`:
  nonoverlapping lifted index space and isometric identification with block Hilbert product
  `PiLp 2 (fun t ↦ EuclideanSpace ℝ (G t))`.
* `groupSlice`, `liftedBlock`, `liftMatrix`, `liftOp`: coordinate restrictions and lifting map.
* `overlappingGroupNorm`, `liftedGroupL12Norm`, `dataFidelity`, `groupLassoObj`, `lassoCert`:
  overlapping group regularizer, lifted $\ell_{1,2}$-norm, least-squares objective, and LASSO
  certificate.
* `vecSupport`, `activeGroups`, `extCoordSupp`, `extGroupSupp`, `extLiftedCoordSupp`,
  `coordSubspace`, `coordProj`: extended supports and orthogonal coordinate projections.
* `effLiftOp`, `effLiftMatrix`, `uHatMin`, `ognCert`: effective lifting operator, minimal-norm
  lifted solution, and OGN certificate.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2601.20697v1`):
* Equation : `groupLassoObj`, `dataFidelity`, `overlappingGroupNorm`.
* Section : `LiftedIdx`, `groupOf`, `coordOf`, `liftedGroup`, `liftMatrix`,
  `liftOp`, `liftedGroupL12Norm`.
* Section : `activeGroups`, `extCoordSupp`, `extGroupSupp`,
  `extLiftedCoordSupp`, `coordSubspace`, `coordProj`.
* Effective lifting operator: `effLiftOp`, `effLiftMatrix`.
* Definitions  and : `lassoCert`, `uHatMin`,
  `ognCert`.

## Formalization notes

None in definitions.
-/

open Finset
open scoped Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2601_20697

section LiftedIndex

variable {ι γ : Type*}

/-- Canonical index type of the lifted space $\mathbb{R}^p$ with $p = \sum_{t} |G_t|$,
indexing pairs $(t, i)$ with $i \in G_t$. -/
public abbrev LiftedIdx (G : γ → Finset ι) : Type _ :=
  (t : γ) × { i : ι // i ∈ G t }

end LiftedIndex

public section

noncomputable section

section PartitionCoords

variable {ι γ : Type*}

/-- Group-number retrieval mapping $\phi(k)$ returning the unique group $t$ with $k \in J_t$. -/
def groupOf {G : γ → Finset ι} (k : LiftedIdx G) : γ :=
  k.1

/-- Underlying primal coordinate $j_k \in G_{\phi(k)}$ corresponding to lifted index $k$. -/
def coordOf {G : γ → Finset ι} (k : LiftedIdx G) : ι :=
  k.2.1

theorem groupOf_def {G : γ → Finset ι} (k : LiftedIdx G) : groupOf k = k.1 := by
  rfl

theorem coordOf_def {G : γ → Finset ι} (k : LiftedIdx G) : coordOf k = k.2.1 := by
  rfl

@[simp, grind =]
theorem groupOf_mk {G : γ → Finset ι} (t : γ) (i : { x : ι // x ∈ G t }) :
    groupOf (G := G) ⟨t, i⟩ = t := by
  rfl

@[simp, grind =]
theorem coordOf_mk {G : γ → Finset ι} (t : γ) (i : { x : ι // x ∈ G t }) :
    coordOf (G := G) ⟨t, i⟩ = i.1 := by
  rfl

/-- Membership of `coordOf k` in `G (groupOf k)`. -/
theorem coordOf_mem_groupOf {G : γ → Finset ι} (k : LiftedIdx G) :
    coordOf k ∈ G (groupOf k) :=
  k.2.2

end PartitionCoords

section PartitionBlocks

variable {ι γ : Type*} [Fintype γ]

/-- Nonoverlapping group block $J_t \subseteq \mathrm{LiftedIdx}(G)$ associated with group $t$. -/
def liftedGroup (G : γ → Finset ι) (t : γ) : Finset (LiftedIdx G) := by
  classical exact Finset.univ.filter fun k ↦ groupOf k = t

theorem liftedGroup_def (G : γ → Finset ι) (t : γ) :
    liftedGroup G t = by classical exact Finset.univ.filter fun k ↦ groupOf k = t := by
  rfl

@[simp, grind =]
theorem mem_liftedGroup_iff {G : γ → Finset ι} {t : γ} {k : LiftedIdx G} :
    k ∈ liftedGroup G t ↔ groupOf k = t := by
  classical
  simp [liftedGroup_def]

/-- The lifted blocks $J_t$ are pairwise disjoint. -/
theorem liftedGroup_pairwiseDisjoint (G : γ → Finset ι) :
    ((Finset.univ : Finset γ) : Set γ).PairwiseDisjoint (liftedGroup G) := by
  intro t _ s _ hts
  change Disjoint (liftedGroup G t) (liftedGroup G s)
  rw [Finset.disjoint_left]
  intro k hkt hks
  rw [mem_liftedGroup_iff] at hkt hks
  exact hts (hkt.symm.trans hks)

/-- The lifted blocks $J_t$ partition the lifted index space. -/
theorem biUnion_liftedGroup [DecidableEq ι] [DecidableEq γ] (G : γ → Finset ι) :
    Finset.univ.biUnion (liftedGroup G) = (Finset.univ : Finset (LiftedIdx G)) := by
  ext k
  simp [mem_liftedGroup_iff]

/-- Each lifted block $J_t$ has cardinality $|G_t|$. -/
theorem card_liftedGroup (G : γ → Finset ι) (t : γ) :
    (liftedGroup G t).card = (G t).card := by
  classical
  have hbij : liftedGroup G t =
      Finset.univ.map ⟨fun i : { x : ι // x ∈ G t } ↦ ⟨t, i⟩,
        fun i₁ i₂ h ↦ by simpa using h⟩ := by
    ext ⟨s, j⟩
    simp only [mem_liftedGroup_iff, groupOf_mk, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro rfl; exact ⟨j, rfl⟩
    · rintro ⟨i, hi⟩; exact (Sigma.ext_iff.mp hi).1.symm
  rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_coe]

/-- Total lifted dimension $p = \sum_{t} |G_t|$. -/
theorem card_liftedIdx (G : γ → Finset ι) :
    Fintype.card (LiftedIdx G) = ∑ t : γ, (G t).card := by
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun t _ ↦ Fintype.card_coe (G t)

end PartitionBlocks

section Slices

variable {ι γ : Type*}

/-- Restriction $x_{G_t} \in \mathbb{R}^{|G_t|}$ of $x \in \mathbb{R}^n$ to group $G_t$. -/
def groupSlice (G : γ → Finset ι) (x : EuclideanSpace ℝ ι) (t : γ) :
    EuclideanSpace ℝ (G t) :=
  WithLp.toLp 2 (fun i : G t ↦ x i.1)

theorem groupSlice_def (G : γ → Finset ι) (x : EuclideanSpace ℝ ι) (t : γ) :
    groupSlice G x t = WithLp.toLp 2 (fun i : G t ↦ x i.1) := by
  rfl

@[simp, grind =]
theorem groupSlice_apply (G : γ → Finset ι) (x : EuclideanSpace ℝ ι) (t : γ) (i : G t) :
    groupSlice G x t i = x i.1 := by
  rfl

@[simp, grind =]
theorem groupSlice_zero (G : γ → Finset ι) (t : γ) :
    groupSlice G 0 t = 0 := by
  ext i; simp

@[simp, grind =]
theorem groupSlice_add (G : γ → Finset ι) (x y : EuclideanSpace ℝ ι) (t : γ) :
    groupSlice G (x + y) t = groupSlice G x t + groupSlice G y t := by
  ext i; simp

@[simp, grind =]
theorem groupSlice_sub (G : γ → Finset ι) (x y : EuclideanSpace ℝ ι) (t : γ) :
    groupSlice G (x - y) t = groupSlice G x t - groupSlice G y t := by
  ext i; simp

@[simp, grind =]
theorem groupSlice_smul (G : γ → Finset ι) (c : ℝ) (x : EuclideanSpace ℝ ι) (t : γ) :
    groupSlice G (c • x) t = c • groupSlice G x t := by
  ext i; simp

/-- Continuous linear restriction map $x \mapsto x_{G_t}$. -/
def groupSliceCLM [Fintype ι] (G : γ → Finset ι) (t : γ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (G t) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ groupSlice G x t
      map_add' := fun x y ↦ groupSlice_add G x y t
      map_smul' := fun c x ↦ groupSlice_smul G c x t }

@[simp, grind =]
theorem groupSliceCLM_apply [Fintype ι] (G : γ → Finset ι) (t : γ) (x : EuclideanSpace ℝ ι) :
    groupSliceCLM G t x = groupSlice G x t := by
  rfl

/-- Squared Euclidean norm of $x_{G_t}$. -/
theorem norm_sq_groupSlice (G : γ → Finset ι) (x : EuclideanSpace ℝ ι) (t : γ) :
    ‖groupSlice G x t‖ ^ 2 = ∑ i ∈ G t, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, groupSlice_apply]
  exact Finset.sum_coe_sort (G t) fun i ↦ (x i) ^ 2

/-- Characterization of vanishing group slice $x_{G_t} = 0$. -/
theorem groupSlice_eq_zero_iff (G : γ → Finset ι) (x : EuclideanSpace ℝ ι) (t : γ) :
    groupSlice G x t = 0 ↔ ∀ i ∈ G t, x i = 0 := by
  constructor
  · intro h i hi
    have h0 := congrArg (fun v : EuclideanSpace ℝ (G t) ↦ v ⟨i, hi⟩) h
    simpa using h0
  · intro h
    ext ⟨i, hi⟩
    simp [h i hi]

/-- Block slice $z_{J_t} \in \mathbb{R}^{|G_t|}$ of a lifted vector $z \in \mathbb{R}^p$. -/
def liftedBlock (G : γ → Finset ι) (z : EuclideanSpace ℝ (LiftedIdx G)) (t : γ) :
    EuclideanSpace ℝ (G t) :=
  WithLp.toLp 2 (fun i : G t ↦ z ⟨t, i⟩)

theorem liftedBlock_def (G : γ → Finset ι) (z : EuclideanSpace ℝ (LiftedIdx G)) (t : γ) :
    liftedBlock G z t = WithLp.toLp 2 (fun i : G t ↦ z ⟨t, i⟩) := by
  rfl

@[simp, grind =]
theorem liftedBlock_apply (G : γ → Finset ι) (z : EuclideanSpace ℝ (LiftedIdx G)) (t : γ)
    (i : G t) :
    liftedBlock G z t i = z ⟨t, i⟩ := by
  rfl

@[simp, grind =]
theorem liftedBlock_zero (G : γ → Finset ι) (t : γ) :
    liftedBlock G 0 t = 0 := by
  ext i; simp

@[simp, grind =]
theorem liftedBlock_add (G : γ → Finset ι) (z₁ z₂ : EuclideanSpace ℝ (LiftedIdx G)) (t : γ) :
    liftedBlock G (z₁ + z₂) t = liftedBlock G z₁ t + liftedBlock G z₂ t := by
  ext i; simp

@[simp, grind =]
theorem liftedBlock_sub (G : γ → Finset ι) (z₁ z₂ : EuclideanSpace ℝ (LiftedIdx G)) (t : γ) :
    liftedBlock G (z₁ - z₂) t = liftedBlock G z₁ t - liftedBlock G z₂ t := by
  ext i; simp

@[simp, grind =]
theorem liftedBlock_smul (G : γ → Finset ι) (c : ℝ) (z : EuclideanSpace ℝ (LiftedIdx G))
    (t : γ) :
    liftedBlock G (c • z) t = c • liftedBlock G z t := by
  ext i; simp

/-- Extensionality of lifted vectors by their nonoverlapping blocks $z_{J_t}$. -/
theorem ext_liftedBlock {G : γ → Finset ι} {z₁ z₂ : EuclideanSpace ℝ (LiftedIdx G)}
    (h : ∀ t : γ, liftedBlock G z₁ t = liftedBlock G z₂ t) : z₁ = z₂ := by
  ext ⟨t, i⟩
  simpa using congrArg (fun v : EuclideanSpace ℝ (G t) ↦ v i) (h t)

/-- Squared Euclidean norm of $z_{J_t}$ expressed as sum over $k \in J_t$. -/
theorem norm_sq_liftedBlock [Fintype γ] (G : γ → Finset ι) (z : EuclideanSpace ℝ (LiftedIdx G))
    (t : γ) :
    ‖liftedBlock G z t‖ ^ 2 = ∑ k ∈ liftedGroup G t, (z k) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, liftedBlock_apply]
  refine Finset.sum_bij (fun i _ ↦ ⟨t, i⟩)
    (fun i _ ↦ mem_liftedGroup_iff.mpr rfl)
    (fun i₁ _ i₂ _ h ↦ (Sigma.ext_iff.mp h).2 |> eq_of_heq)
    (fun k hk ↦ by
      rcases k with ⟨s, j⟩
      rw [mem_liftedGroup_iff, groupOf_mk] at hk
      subst hk
      exact ⟨j, Finset.mem_univ j, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Canonical linear isometry equivalence identifying `EuclideanSpace ℝ (LiftedIdx G)` with the
block Hilbert product `PiLp 2 (fun t : γ ↦ EuclideanSpace ℝ (G t))`. -/
def liftedEquiv [Fintype γ] (G : γ → Finset ι) :
    EuclideanSpace ℝ (LiftedIdx G) ≃ₗᵢ[ℝ] PiLp 2 (fun t : γ ↦ EuclideanSpace ℝ (G t)) where
  toFun z := WithLp.toLp 2 (liftedBlock G z)
  invFun b := WithLp.toLp 2 (fun k : LiftedIdx G ↦ b k.1 k.2)
  map_add' z₁ z₂ := by ext t i; simp
  map_smul' c z := by ext t i; simp
  left_inv z := by ext ⟨t, i⟩; rfl
  right_inv b := by ext t i; rfl
  norm_map' z := by
    classical
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    calc ∑ t : γ, ‖WithLp.toLp 2 (liftedBlock G z) t‖ ^ 2
        = ∑ t : γ, ∑ k ∈ liftedGroup G t, (z k) ^ 2 :=
          Finset.sum_congr rfl fun t _ ↦ norm_sq_liftedBlock G z t
      _ = ∑ k : LiftedIdx G, (z k) ^ 2 := by
          rw [← Finset.sum_biUnion (liftedGroup_pairwiseDisjoint G), biUnion_liftedGroup]

@[simp, grind =]
theorem liftedEquiv_apply [Fintype γ] (G : γ → Finset ι) (z : EuclideanSpace ℝ (LiftedIdx G))
    (t : γ) :
    liftedEquiv G z t = liftedBlock G z t := by
  rfl

@[simp, grind =]
theorem liftedEquiv_symm_apply [Fintype γ] (G : γ → Finset ι)
    (b : PiLp 2 (fun t : γ ↦ EuclideanSpace ℝ (G t))) (k : LiftedIdx G) :
    (liftedEquiv G).symm b k = b k.1 k.2 := by
  rfl

end Slices

section LiftingOperator

variable {ι γ : Type*}

/-- Matrix representation of the lifting operator $L \in \mathbb{R}^{p \times n}$ satisfying
$L_{k, j} = w_{\phi(k)}$ if $j = j_k$ and $0$ otherwise. -/
def liftMatrix (G : γ → Finset ι) (w : γ → ℝ) : Matrix (LiftedIdx G) ι ℝ := by
  classical exact Matrix.of fun k j ↦ if j = coordOf k then w (groupOf k) else 0

theorem liftMatrix_def (G : γ → Finset ι) (w : γ → ℝ) :
    liftMatrix G w =
      by classical exact Matrix.of fun k j ↦ if j = coordOf k then w (groupOf k) else 0 := by
  rfl

@[simp, grind =]
theorem liftMatrix_apply [DecidableEq ι] (G : γ → Finset ι) (w : γ → ℝ) (k : LiftedIdx G)
    (j : ι) :
    liftMatrix G w k j = if j = coordOf k then w (groupOf k) else 0 := by
  classical
  simp [liftMatrix_def]

/-- Continuous linear lifting operator $L : \mathbb{R}^n \to \mathbb{R}^p$ mapping $x$ to
$(w_t x_{G_t})_{t \in \gamma}$. -/
def liftOp [Fintype ι] [DecidableEq ι] [Fintype γ] (G : γ → Finset ι) (w : γ → ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (LiftedIdx G) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (liftMatrix G w))

theorem liftOp_def [Fintype ι] [DecidableEq ι] [Fintype γ] (G : γ → Finset ι) (w : γ → ℝ) :
    liftOp G w = LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (liftMatrix G w)) := by
  rfl

theorem liftOp_toLinearMap [Fintype ι] [DecidableEq ι] [Fintype γ] (G : γ → Finset ι)
    (w : γ → ℝ) :
    (liftOp G w : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ (LiftedIdx G)) =
      Matrix.toEuclideanLin (liftMatrix G w) := by
  rfl

@[simp, grind =]
theorem liftOp_apply [Fintype ι] [DecidableEq ι] [Fintype γ] (G : γ → Finset ι) (w : γ → ℝ)
    (x : EuclideanSpace ℝ ι) (k : LiftedIdx G) :
    liftOp G w x k = w (groupOf k) * x (coordOf k) := by
  rw [liftOp_def]
  change (Matrix.toLpLin 2 2 (liftMatrix G w) x) k = _
  rw [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct]
  simp [liftMatrix_apply]

/-- Block evaluation $(L x)_{J_t} = w_t x_{G_t}$. -/
@[simp, grind =]
theorem liftedBlock_liftOp [Fintype ι] [DecidableEq ι] [Fintype γ] (G : γ → Finset ι)
    (w : γ → ℝ) (x : EuclideanSpace ℝ ι) (t : γ) :
    liftedBlock G (liftOp G w x) t = w t • groupSlice G x t := by
  ext i
  simp

/-- Pointwise evaluation of the adjoint lifting operator $(L^\top z)_i$. -/
@[simp, grind =]
theorem liftOp_adjoint_apply [Fintype ι] [DecidableEq ι] [Fintype γ] (G : γ → Finset ι)
    (w : γ → ℝ) (z : EuclideanSpace ℝ (LiftedIdx G)) (i : ι) :
    (liftOp G w).adjoint z i =
      ∑ t : γ, if h : i ∈ G t then w t * z ⟨t, ⟨i, h⟩⟩ else 0 := by
  classical
  let e : EuclideanSpace ℝ ι := WithLp.toLp 2 (Pi.single i (1 : ℝ))
  have hlhs : ⟪(liftOp G w).adjoint z, e⟫_ℝ = (liftOp G w).adjoint z i := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp [e]
    · intro j _ hj
      simp [e, Pi.single_eq_of_ne hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hadj : ⟪(liftOp G w).adjoint z, e⟫_ℝ = ⟪z, liftOp G w e⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_left (liftOp G w) e z
  rw [← hlhs, hadj, PiLp.inner_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hi : i ∈ G t
  · rw [dite_eq_left_of_eq_true (eq_true hi), Finset.sum_eq_single ⟨i, hi⟩]
    · simp [e]
    · intro j _ hj
      have hne : j.1 ≠ i := fun hEq ↦ hj (Subtype.ext hEq)
      simp [e, hne]
    · intro hmem; exact absurd (Finset.mem_univ (⟨i, hi⟩ : G t)) hmem
  · rw [dite_eq_right_of_eq_false (eq_false hi)]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : j.1 ≠ i := fun hEq ↦ hi (hEq ▸ j.2)
    simp [e, hne]

/-- Adjoint lifting matrix $L^\top$ acting on $z \in \mathbb{R}^p$. -/
theorem liftOp_adjoint_toLinearMap [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    (G : γ → Finset ι) (w : γ → ℝ) :
    ((liftOp G w).adjoint : EuclideanSpace ℝ (LiftedIdx G) →ₗ[ℝ] EuclideanSpace ℝ ι) =
      Matrix.toEuclideanLin (liftMatrix G w)ᵀ := by
  ext z i
  change (liftOp G w).adjoint z i = (Matrix.toLpLin 2 2 (liftMatrix G w)ᵀ z) i
  rw [liftOp_adjoint_apply, Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hi : i ∈ G t
  · rw [dite_eq_left_of_eq_true (eq_true hi), Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · intro j _ hj
      have hne : i ≠ j.1 := fun hEq ↦ hj (Subtype.ext hEq.symm)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ (⟨i, hi⟩ : G t)) hmem
  · rw [dite_eq_right_of_eq_false (eq_false hi)]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : i ≠ j.1 := fun hEq ↦ hi (hEq ▸ j.2)
    simp [hne]

end LiftingOperator

section NormsAndObjectives

variable {ι γ κ : Type*}

/-- Overlapping group sparsity regularizer $R(x) = \sum_{t} w_t \|x_{G_t}\|$. -/
def overlappingGroupNorm [Fintype γ] (G : γ → Finset ι) (w : γ → ℝ) (x : EuclideanSpace ℝ ι) :
    ℝ :=
  ∑ t : γ, w t * ‖groupSlice G x t‖

theorem overlappingGroupNorm_def [Fintype γ] (G : γ → Finset ι) (w : γ → ℝ)
    (x : EuclideanSpace ℝ ι) :
    overlappingGroupNorm G w x = ∑ t : γ, w t * ‖groupSlice G x t‖ := by
  rfl

@[simp, grind =]
theorem overlappingGroupNorm_zero [Fintype γ] (G : γ → Finset ι) (w : γ → ℝ) :
    overlappingGroupNorm G w 0 = 0 := by
  simp [overlappingGroupNorm_def]

/-- Lifted mixed $\ell_{1,2}$-norm $\|z\|_{1,2} = \sum_t \|z_{J_t}\|$. -/
def liftedGroupL12Norm [Fintype γ] (G : γ → Finset ι) (z : EuclideanSpace ℝ (LiftedIdx G)) : ℝ :=
  ∑ t : γ, ‖liftedBlock G z t‖

theorem liftedGroupL12Norm_def [Fintype γ] (G : γ → Finset ι)
    (z : EuclideanSpace ℝ (LiftedIdx G)) :
    liftedGroupL12Norm G z = ∑ t : γ, ‖liftedBlock G z t‖ := by
  rfl

@[simp, grind =]
theorem liftedGroupL12Norm_zero [Fintype γ] (G : γ → Finset ι) :
    liftedGroupL12Norm G 0 = 0 := by
  simp [liftedGroupL12Norm_def]

/-- Identification of `liftedGroupL12Norm G z` with `Optimization.weightedGroupL21 1` under
`liftedEquiv G`. -/
theorem liftedGroupL12Norm_eq_weightedGroupL21 [Fintype γ] (G : γ → Finset ι)
    (z : EuclideanSpace ℝ (LiftedIdx G)) :
    liftedGroupL12Norm G z = Optimization.weightedGroupL21 1 (liftedEquiv G z) := by
  simp [liftedGroupL12Norm_def, Optimization.weightedGroupL21_def]

/-- Lifted reformulation $R(x) = \|L x\|_{1,2}$ for nonnegative weights $w_t \ge 0$. -/
theorem overlappingGroupNorm_eq_liftedGroupL12Norm [Fintype ι] [DecidableEq ι] [Fintype γ]
    (G : γ → Finset ι) {w : γ → ℝ} (hw : ∀ t, 0 ≤ w t) (x : EuclideanSpace ℝ ι) :
    overlappingGroupNorm G w x = liftedGroupL12Norm G (liftOp G w x) := by
  simp only [overlappingGroupNorm_def, liftedGroupL12Norm_def, liftedBlock_liftOp, norm_smul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Real.norm_of_nonneg (hw t)]

/-- Least-squares data fidelity $F(x) = \frac{1}{2} \|A x - y\|^2$. -/
def dataFidelity [Fintype κ] (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)
    (y : EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ‖A x - y‖ ^ 2

theorem dataFidelity_def [Fintype κ] (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)
    (y x : _) :
    dataFidelity A y x = (1 / 2 : ℝ) * ‖A x - y‖ ^ 2 := by
  rfl

/-- Overlapping group LASSO objective $\Phi(x) = \frac{1}{2\lambda}\|Ax - y\|^2 + R(x)$. -/
def groupLassoObj [Fintype γ] [Fintype κ] (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  (1 / lam) * dataFidelity A y x + overlappingGroupNorm G w x

theorem groupLassoObj_def [Fintype γ] [Fintype κ] (G : γ → Finset ι) (w : γ → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) (lam : ℝ)
    (x : EuclideanSpace ℝ ι) :
    groupLassoObj G w A y lam x =
      (1 / lam) * dataFidelity A y x + overlappingGroupNorm G w x := by
  rfl

/-- LASSO dual certificate $\beta^\star = -\frac{1}{\lambda} A^\top (A x^\star - y)$. -/
def lassoCert [Fintype ι] [Fintype κ] (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)
    (y : EuclideanSpace ℝ κ) (lam : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (-(1 / lam)) • A.adjoint (A x - y)

theorem lassoCert_def [Fintype ι] [Fintype κ] (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)
    (y : EuclideanSpace ℝ κ) (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    lassoCert A y lam x = (-(1 / lam)) • A.adjoint (A x - y) := by
  rfl

end NormsAndObjectives

section SupportsAndSubspaces

variable {α ι γ : Type*}

/-- Coordinate support $\mathrm{supp}(x) = \{ i \mid x_i \neq 0 \}$. -/
def vecSupport [Fintype α] (x : EuclideanSpace ℝ α) : Finset α := by
  classical exact Finset.univ.filter fun i ↦ x i ≠ 0

theorem vecSupport_def [Fintype α] (x : EuclideanSpace ℝ α) :
    vecSupport x = by classical exact Finset.univ.filter fun i ↦ x i ≠ 0 := by
  rfl

@[simp, grind =]
theorem mem_vecSupport_iff [Fintype α] {x : EuclideanSpace ℝ α} {i : α} :
    i ∈ vecSupport x ↔ x i ≠ 0 := by
  classical
  simp [vecSupport_def]

/-- Active group index set $\mathcal{I}_x = \{ t \mid \|x_{G_t}\| \neq 0 \}$. -/
def activeGroups [Fintype γ] (G : γ → Finset ι) (x : EuclideanSpace ℝ ι) : Finset γ := by
  classical exact Finset.univ.filter fun t ↦ ‖groupSlice G x t‖ ≠ 0

theorem activeGroups_def [Fintype γ] (G : γ → Finset ι) (x : EuclideanSpace ℝ ι) :
    activeGroups G x = by classical exact Finset.univ.filter fun t ↦ ‖groupSlice G x t‖ ≠ 0 := by
  rfl

@[simp, grind =]
theorem mem_activeGroups_iff [Fintype γ] {G : γ → Finset ι} {x : EuclideanSpace ℝ ι} {t : γ} :
    t ∈ activeGroups G x ↔ groupSlice G x t ≠ 0 := by
  classical
  simp [activeGroups_def]

/-- Extended coordinate support $\mathcal{E}_x(I) = \llbracket n \rrbracket \setminus
\bigcup_{t \in I^c} G_t$. -/
def extCoordSupp [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    (G : γ → Finset ι) (I : Finset γ) : Finset ι :=
  Finset.univ \ (Iᶜ.biUnion G)

theorem extCoordSupp_def [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    (G : γ → Finset ι) (I : Finset γ) :
    extCoordSupp G I = Finset.univ \ (Iᶜ.biUnion G) := by
  rfl

@[simp, grind =]
theorem mem_extCoordSupp_iff [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    {G : γ → Finset ι} {I : Finset γ} {i : ι} :
    i ∈ extCoordSupp G I ↔ ∀ t : γ, i ∈ G t → t ∈ I := by
  simp only [extCoordSupp_def, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
    Finset.mem_compl, not_exists, not_and]
  constructor
  · intro h t hit
    by_contra hnt
    exact h t hnt hit
  · intro h t hnt hit
    exact hnt (h t hit)

/-- Extended group support $\mathcal{E}_z(I) = \bigcup_{t \in I} J_t$. -/
def extGroupSupp [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    (G : γ → Finset ι) (I : Finset γ) : Finset (LiftedIdx G) :=
  I.biUnion (liftedGroup G)

theorem extGroupSupp_def [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    (G : γ → Finset ι) (I : Finset γ) :
    extGroupSupp G I = I.biUnion (liftedGroup G) := by
  rfl

@[simp, grind =]
theorem mem_extGroupSupp_iff [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    {G : γ → Finset ι} {I : Finset γ} {k : LiftedIdx G} :
    k ∈ extGroupSupp G I ↔ groupOf k ∈ I := by
  simp only [extGroupSupp_def, Finset.mem_biUnion, mem_liftedGroup_iff]
  exact ⟨fun ⟨t, ht, hkt⟩ ↦ hkt ▸ ht, fun hk ↦ ⟨groupOf k, hk, rfl⟩⟩

/-- Coordinate subspace $\mathcal{T}_S = \{ x \mid \mathrm{supp}(x) \subseteq S \}$. -/
def coordSubspace (S : Finset α) : Submodule ℝ (EuclideanSpace ℝ α) where
  carrier := { x | ∀ i, i ∉ S → x i = 0 }
  zero_mem' := by simp
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  smul_mem' c x hx i hi := by simp [hx i hi]

@[simp, grind =]
theorem mem_coordSubspace_iff {S : Finset α} {x : EuclideanSpace ℝ α} :
    x ∈ coordSubspace S ↔ ∀ i, i ∉ S → x i = 0 := Iff.rfl

/-- Membership in `coordSubspace S` expressed via `vecSupport x ⊆ S`. -/
theorem mem_coordSubspace_iff_support_subset [Fintype α] {S : Finset α}
    {x : EuclideanSpace ℝ α} :
    x ∈ coordSubspace S ↔ vecSupport x ⊆ S := by
  rw [mem_coordSubspace_iff, Finset.subset_iff]
  constructor
  · intro h i hi
    by_contra hnot
    exact (mem_vecSupport_iff.mp hi) (h i hnot)
  · intro h i hi
    by_contra hnz
    exact hi (h (mem_vecSupport_iff.mpr hnz))

/-- Orthogonal projection $P_{\mathcal{T}_S}$ onto the coordinate subspace $\mathcal{T}_S$. -/
def coordProj [Fintype α] (S : Finset α) : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ by classical exact WithLp.toLp 2 (fun i ↦ if i ∈ S then x i else 0)
      map_add' := fun x y ↦ by
        classical
        ext i; by_cases hi : i ∈ S <;> simp [hi]
      map_smul' := fun c x ↦ by
        classical
        ext i; by_cases hi : i ∈ S <;> simp [hi] }

@[simp, grind =]
theorem coordProj_apply [Fintype α] (S : Finset α) (x : EuclideanSpace ℝ α) (i : α) :
    coordProj S x i = by classical exact if i ∈ S then x i else 0 := by
  classical
  rfl

/-- `coordProj S` is self-adjoint. -/
@[simp, grind =]
theorem coordProj_adjoint [Fintype α] (S : Finset α) :
    (coordProj S).adjoint = coordProj S := by
  classical
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, coordProj_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S <;> simp [hi]

/-- `coordProj S` is idempotent. -/
@[simp, grind =]
theorem coordProj_comp_self [Fintype α] (S : Finset α) :
    (coordProj S).comp (coordProj S) = coordProj S := by
  classical
  ext x i
  by_cases hi : i ∈ S <;> simp [hi]

/-- Complementary projection identity $P_{\mathcal{T}_{S^c}} = \mathrm{Id} - P_{\mathcal{T}_S}$. -/
theorem coordProj_compl [Fintype α] [DecidableEq α] (S : Finset α) :
    coordProj Sᶜ = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ α) - coordProj S := by
  ext x i
  by_cases hi : i ∈ S <;> simp [hi]

/-- Range characterization of `coordProj S`. -/
theorem coordProj_mem_coordSubspace [Fintype α] (S : Finset α) (x : EuclideanSpace ℝ α) :
    coordProj S x ∈ coordSubspace S := by
  classical
  intro i hi
  simp [hi]

/-- Fixed-point characterization of `coordSubspace S` under `coordProj S`. -/
theorem coordProj_eq_self_iff [Fintype α] {S : Finset α} {x : EuclideanSpace ℝ α} :
    coordProj S x = x ↔ x ∈ coordSubspace S := by
  classical
  constructor
  · intro h; rw [← h]; exact coordProj_mem_coordSubspace S x
  · intro hx; ext i; by_cases hi : i ∈ S <;> simp [hi, hx i]

/-- Equivalence between `coordProj S` and `Submodule.starProjection (coordSubspace S)`. -/
theorem coordProj_eq_starProjection [Fintype α] (S : Finset α)
    [(coordSubspace S).HasOrthogonalProjection] :
    coordProj S = (coordSubspace S).starProjection := by
  classical
  ext x i
  have hmem : coordProj S x ∈ coordSubspace S := coordProj_mem_coordSubspace S x
  have horth : x - coordProj S x ∈ (coordSubspace S)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j ∈ S
    · simp [hj]
    · simp [hu j hj]
  have hstar : (coordSubspace S).starProjection x = coordProj S x :=
    Submodule.eq_starProjection_of_mem_orthogonal hmem horth
  exact congrArg (fun v : EuclideanSpace ℝ α ↦ v i) hstar.symm

/-- Complementary `starProjection` equivalence for `coordProj Sᶜ`. -/
theorem coordProj_compl_eq_starProjection [Fintype α] [DecidableEq α] (S : Finset α)
    [(coordSubspace S).HasOrthogonalProjection] :
    coordProj Sᶜ = (coordSubspace S)ᗮ.starProjection := by
  rw [coordProj_compl, coordProj_eq_starProjection, Submodule.starProjection_orthogonal]

/-- All-ones vector $\mathbf{1}_n \in \mathbb{R}^n$. -/
def onesVec (α : Type*) : EuclideanSpace ℝ α :=
  WithLp.toLp 2 (fun _ ↦ 1)

@[simp, grind =]
theorem onesVec_apply (i : α) : onesVec α i = 1 := by
  rfl

/-- Extended lifted coordinate support
$\mathcal{E}_L(I) = \mathrm{supp}(L P_{\mathcal{T}_x(I)} \mathbf{1}_n)$. -/
def extLiftedCoordSupp [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ) : Finset (LiftedIdx G) :=
  vecSupport (liftOp G w (coordProj (extCoordSupp G I) (onesVec ι)))

theorem extLiftedCoordSupp_def [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ) :
    extLiftedCoordSupp G w I =
      vecSupport (liftOp G w (coordProj (extCoordSupp G I) (onesVec ι))) := by
  rfl

/-- Membership characterization for $\mathcal{E}_L(I)$ when weights are nonzero. -/
@[simp, grind =]
theorem mem_extLiftedCoordSupp_iff [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    {G : γ → Finset ι} {w : γ → ℝ} (hw : ∀ t, w t ≠ 0) {I : Finset γ} {k : LiftedIdx G} :
    k ∈ extLiftedCoordSupp G w I ↔ coordOf k ∈ extCoordSupp G I := by
  rw [extLiftedCoordSupp_def, mem_vecSupport_iff, liftOp_apply, coordProj_apply, onesVec_apply]
  by_cases hmem : coordOf k ∈ extCoordSupp G I
  · simp [hmem, hw (groupOf k)]
  · simp [hmem]

end SupportsAndSubspaces

section EffectiveLiftingAndCertificates

variable {ι γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]

/-- Effective lifting operator
$\widehat{L}_I = L - P_{\mathcal{T}_z(I)} L P_{\mathcal{T}_x(I)^\perp}$. -/
def effLiftOp (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (LiftedIdx G) :=
  liftOp G w -
    (coordProj (extGroupSupp G I)).comp ((liftOp G w).comp (coordProj (extCoordSupp G I)ᶜ))

theorem effLiftOp_def (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ) :
    effLiftOp G w I =
      liftOp G w -
        (coordProj (extGroupSupp G I)).comp
          ((liftOp G w).comp (coordProj (extCoordSupp G I)ᶜ)) := by
  rfl

@[simp, grind =]
theorem effLiftOp_apply (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ)
    (x : EuclideanSpace ℝ ι) (k : LiftedIdx G) :
    effLiftOp G w I x k =
      if groupOf k ∈ I ∧ coordOf k ∉ extCoordSupp G I then 0
      else w (groupOf k) * x (coordOf k) := by
  rw [effLiftOp_def]
  by_cases hkI : groupOf k ∈ I <;> by_cases hj : coordOf k ∈ extCoordSupp G I <;>
    simp [hkI, hj]

/-- Matrix representation of $\widehat{L}_I \in \mathbb{R}^{p \times n}$. -/
def effLiftMatrix (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ) :
    Matrix (LiftedIdx G) ι ℝ :=
  Matrix.of fun k j ↦
    if groupOf k ∈ I ∧ coordOf k ∉ extCoordSupp G I then 0
    else if j = coordOf k then w (groupOf k) else 0

theorem effLiftMatrix_def (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ) :
    effLiftMatrix G w I = Matrix.of fun k j ↦
      if groupOf k ∈ I ∧ coordOf k ∉ extCoordSupp G I then 0
      else if j = coordOf k then w (groupOf k) else 0 := by
  rfl

@[simp, grind =]
theorem effLiftMatrix_apply (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ)
    (k : LiftedIdx G) (j : ι) :
    effLiftMatrix G w I k j =
      if groupOf k ∈ I ∧ coordOf k ∉ extCoordSupp G I then 0
      else if j = coordOf k then w (groupOf k) else 0 := by
  rfl

/-- Identification of `effLiftOp` with `Matrix.toEuclideanLin (effLiftMatrix G w I)`. -/
theorem effLiftOp_toLinearMap (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ) :
    (effLiftOp G w I : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ (LiftedIdx G)) =
      Matrix.toEuclideanLin (effLiftMatrix G w I) := by
  ext x k
  change effLiftOp G w I x k = (Matrix.toLpLin 2 2 (effLiftMatrix G w I) x) k
  rw [effLiftOp_apply, Matrix.toLpLin_apply, PiLp.toLp_apply]
  dsimp only [Matrix.mulVec, dotProduct]
  by_cases hcond : groupOf k ∈ I ∧ coordOf k ∉ extCoordSupp G I
  · simp [hcond]
  · simp

/-- Pointwise evaluation of the adjoint effective lifting operator $(\widehat{L}_I^\top z)_i$. -/
@[simp, grind =]
theorem effLiftOp_adjoint_apply (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ)
    (z : EuclideanSpace ℝ (LiftedIdx G)) (i : ι) :
    (effLiftOp G w I).adjoint z i =
      ∑ t : γ, if h : i ∈ G t then
        if t ∈ I ∧ i ∉ extCoordSupp G I then 0 else w t * z ⟨t, ⟨i, h⟩⟩
      else 0 := by
  let e : EuclideanSpace ℝ ι := WithLp.toLp 2 (Pi.single i (1 : ℝ))
  have hlhs : ⟪(effLiftOp G w I).adjoint z, e⟫_ℝ = (effLiftOp G w I).adjoint z i := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp [e]
    · intro j _ hj; simp [e, Pi.single_eq_of_ne hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hadj : ⟪(effLiftOp G w I).adjoint z, e⟫_ℝ = ⟪z, effLiftOp G w I e⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_left (effLiftOp G w I) e z
  rw [← hlhs, hadj, PiLp.inner_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hi : i ∈ G t
  · rw [dite_eq_left_of_eq_true (eq_true hi), Finset.sum_eq_single ⟨i, hi⟩]
    · simp [e]
    · intro j _ hj
      have hne : j.1 ≠ i := fun hEq ↦ hj (Subtype.ext hEq)
      simp [e, hne]
    · intro hmem; exact absurd (Finset.mem_univ (⟨i, hi⟩ : G t)) hmem
  · rw [dite_eq_right_of_eq_false (eq_false hi)]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : j.1 ≠ i := fun hEq ↦ hi (hEq ▸ j.2)
    simp [e, hne]

/-- Adjoint of `effLiftOp` represented by `(effLiftMatrix G w I)ᵀ`. -/
theorem effLiftOp_adjoint_toLinearMap (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ) :
    ((effLiftOp G w I).adjoint :
        EuclideanSpace ℝ (LiftedIdx G) →ₗ[ℝ] EuclideanSpace ℝ ι) =
      Matrix.toEuclideanLin (effLiftMatrix G w I)ᵀ := by
  ext z i
  change (effLiftOp G w I).adjoint z i = (Matrix.toLpLin 2 2 (effLiftMatrix G w I)ᵀ z) i
  rw [effLiftOp_adjoint_apply, Matrix.toLpLin_apply, PiLp.toLp_apply]
  dsimp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hi : i ∈ G t
  · rw [dite_eq_left_of_eq_true (eq_true hi), Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · intro j _ hj
      have hne : i ≠ j.1 := fun hEq ↦ hj (Subtype.ext hEq.symm)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ (⟨i, hi⟩ : G t)) hmem
  · rw [dite_eq_right_of_eq_false (eq_false hi)]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : i ≠ j.1 := fun hEq ↦ hi (hEq ▸ j.2)
    simp [hne]

/-- Minimal-norm lifted solution
$\widehat{u}_{\min} = \widehat{L} (\widehat{L}^\top \widehat{L})^{-1} \beta$. -/
def uHatMin (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ)
    (beta : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (LiftedIdx G) :=
  effLiftOp G w I
    (Matrix.toEuclideanLin ((effLiftMatrix G w I)ᵀ * effLiftMatrix G w I)⁻¹ beta)

theorem uHatMin_def (G : γ → Finset ι) (w : γ → ℝ) (I : Finset γ)
    (beta : EuclideanSpace ℝ ι) :
    uHatMin G w I beta =
      effLiftOp G w I
        (Matrix.toEuclideanLin ((effLiftMatrix G w I)ᵀ * effLiftMatrix G w I)⁻¹ beta) := by
  rfl

/-- OGN certificate $u^\dagger$: equals $x_{G_t} / \|x_{G_t}\|$ on active groups
$t \in \mathcal{I}_x$ and $(\widehat{u}_{\min})_{J_t}$ on inactive groups
$t \in \mathcal{I}_x^c$. -/
def ognCert (G : γ → Finset ι) (w : γ → ℝ) (x beta : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ (LiftedIdx G) :=
  let uMin := uHatMin G w (activeGroups G x) beta
  WithLp.toLp 2 fun k : LiftedIdx G ↦
    if groupOf k ∈ activeGroups G x then
      x (coordOf k) / ‖groupSlice G x (groupOf k)‖
    else
      uMin k

theorem ognCert_def (G : γ → Finset ι) (w : γ → ℝ) (x beta : EuclideanSpace ℝ ι) :
    ognCert G w x beta =
      let uMin := uHatMin G w (activeGroups G x) beta
      WithLp.toLp 2 fun k : LiftedIdx G ↦
        if groupOf k ∈ activeGroups G x then
          x (coordOf k) / ‖groupSlice G x (groupOf k)‖
        else
          uMin k := by
  rfl

@[simp, grind =]
theorem ognCert_apply (G : γ → Finset ι) (w : γ → ℝ) (x beta : EuclideanSpace ℝ ι)
    (k : LiftedIdx G) :
    ognCert G w x beta k =
      if groupOf k ∈ activeGroups G x then
        x (coordOf k) / ‖groupSlice G x (groupOf k)‖
      else
        uHatMin G w (activeGroups G x) beta k := by
  rfl

/-- Block form of the OGN certificate on active groups $t \in \mathcal{I}_x$. -/
theorem liftedBlock_ognCert_of_mem (G : γ → Finset ι) (w : γ → ℝ)
    {x beta : EuclideanSpace ℝ ι} {t : γ} (ht : t ∈ activeGroups G x) :
    liftedBlock G (ognCert G w x beta) t =
      (‖groupSlice G x t‖⁻¹) • groupSlice G x t := by
  ext i
  rw [liftedBlock_apply, ognCert_apply]
  dsimp only [groupOf]
  simp only [coordOf_mk, ht, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, groupSlice_apply,
    div_eq_inv_mul, mul_comm]
  rfl

/-- Block form of the OGN certificate on inactive groups $t \notin \mathcal{I}_x$. -/
theorem liftedBlock_ognCert_of_notMem (G : γ → Finset ι) (w : γ → ℝ)
    {x beta : EuclideanSpace ℝ ι} {t : γ} (ht : t ∉ activeGroups G x) :
    liftedBlock G (ognCert G w x beta) t =
      liftedBlock G (uHatMin G w (activeGroups G x) beta) t := by
  ext i
  simp only [liftedBlock_apply, ognCert_apply, groupOf_mk, ht, ↓reduceIte]

end EffectiveLiftingAndCertificates

end

end

end Papers.arxiv_2601_20697

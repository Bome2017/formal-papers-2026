module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonah A. Reeger, Anders R. Johnson, Shelby
   W. Woodrum, "Adaptivity in Local Kernel Based Methods for Approximating Solutions to the
   Poisson Equation", arXiv:2607.14057, https://arxiv.org/abs/2607.14057v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14057.Approx
public import PaperLib.Geometry.Euclidean.DelaunayEdges

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Preconditioned Solves and Adaptive Refinement Algorithms (`arXiv:2607.14057`, Section 7)

This module formalizes preconditioned linear solving with $G_n$, the adaptive kernel-based
collocation algorithm (`alg:akba`), and local Delaunay triangle/edge node addition
(`alg:barynodeadd`) from Section 7 of *"Adaptivity in Local Kernel Based Methods for Approximating
Solutions to the Poisson Equation"* (`arXiv:2607.14057v1`).

## Main declarations

* `Papers.arxiv_2607_14057.preconditionedSolve`, `preconditionedSolve_eq`,
  `preconditionedSolve_rowScale_eq`: row-preconditioned solve $(G_n D_{n,m})^{-1}(G_n \mathbf{f})$.
* `Papers.arxiv_2607_14057.stencilPointSet`, `needsWeightRecompute`,
  `not_needsWeightRecompute_iff`, `akbaReuse_sound`, `akbaReuse_sound_of_equiv`,
  `exists_perm_of_not_needsWeightRecompute`, `akbaNextNodes`, `akbaNextNodes_eq_range_of_le`,
  `akbaNextNodes_sdiff_eq_empty_iff`: adaptive loop weight reuse and stopping criterion
  (`alg:akba`).
* `Papers.arxiv_2607_14057.IsDelaunayTriangle`, `isDelaunayTriangle_witness`,
  `perturbedBaryWeights`, `perturbedBarycenter`, `perturbedBarycenter_mem_convexHull`,
  `delaunayBoundaryEdgeCond`, `perturbedEdgeMidpoint`, `perturbedEdgeMidpoint_mem_convexHull`,
  `exists_closest_frontier`, `closestFrontierPoint`: local Delaunay barycenter and boundary-edge
  node refinement (`alg:barynodeadd`).

## Source correspondence

* `main.tex` (`\label{sec:Implementation}`, L590–670;
  `\label{alg:akba}`).
-/

public section

namespace Papers.arxiv_2607_14057

open Set Function Filter Metric
open scoped Matrix Topology

/-! ### 1. Preconditioned Solves and Adaptive Kernel-Based Approximation (`alg:akba`) -/

section AdaptiveAlgorithm

/-- Preconditioned linear solve $(G_n D_{n,m})^{-1} (G_n \mathbf{f})$ (`main.tex:634`). -/
noncomputable def preconditionedSolve {N : ℕ} (G D : Matrix (Fin N) (Fin N) ℝ)
    (fNode : Fin N → ℝ) : Fin N → ℝ :=
  (G * D)⁻¹ *ᵥ (G *ᵥ fNode)

/-- Definitional formula for `preconditionedSolve`. -/
theorem preconditionedSolve_def {N : ℕ} (G D : Matrix (Fin N) (Fin N) ℝ) (fNode : Fin N → ℝ) :
    preconditionedSolve G D fNode = (G * D)⁻¹ *ᵥ (G *ᵥ fNode) := by rfl

/-- Exact equivalence of the preconditioned solve $(G D)^{-1}(G\mathbf{f})$ and the unpreconditioned
collocation approximation $D^{-1}\mathbf{f}$ (`main.tex:634`). -/
theorem preconditionedSolve_eq {N : ℕ} {G D : Matrix (Fin N) (Fin N) ℝ} (hG : IsUnit G)
    (hD : IsUnit D) (fNode : Fin N → ℝ) :
    preconditionedSolve G D fNode = globalCollocApprox D fNode := by
  rw [preconditionedSolve_def, globalCollocApprox_def, Matrix.mulVec_mulVec,
    ← inv_eq_inv_rowScale_mul hG hD]

/-- Specialization of `preconditionedSolve_eq` to the row-scaling matrix `rowScaleMatrix` whenever
every characteristic spacing `hVec k` is strictly positive (`main.tex:634`). -/
theorem preconditionedSolve_rowScale_eq {d N : ℕ}
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ)
    (xNodes : Fin N → EuclideanSpace ℝ (Fin d)) {hVec : Fin N → ℝ}
    (hh : ∀ k, 0 < hVec k) {D : Matrix (Fin N) (Fin N) ℝ} (hD : IsUnit D)
    (fNode : Fin N → ℝ) :
    preconditionedSolve (rowScaleMatrix c m xNodes hVec) D fNode =
      globalCollocApprox D fNode :=
  preconditionedSolve_eq (isUnit_rowScaleMatrix c m xNodes fun k ↦ (hh k).ne') hD fNode

/-- Finite point set $\mathcal{N}_{k,n} = \{\mathbf{x}_{k,j} : j \in \mathrm{Fin}\,n\}$ of a
local stencil (`main.tex:610`). -/
noncomputable def stencilPointSet {d N n : ℕ} (xNodes : Fin N → EuclideanSpace ℝ (Fin d))
    (stencilIdx : Fin N → Fin n → Fin N) (k : Fin N) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  Finset.univ.image fun j ↦ xNodes (stencilIdx k j)

/-- Definitional formula for `stencilPointSet`. -/
theorem stencilPointSet_def {d N n : ℕ} (xNodes : Fin N → EuclideanSpace ℝ (Fin d))
    (stencilIdx : Fin N → Fin n → Fin N) (k : Fin N) :
    stencilPointSet xNodes stencilIdx k = Finset.univ.image fun j ↦ xNodes (stencilIdx k j) := by
  rfl

/-- Membership characterization of `stencilPointSet`. -/
@[simp, grind =]
theorem mem_stencilPointSet {d N n : ℕ} {xNodes : Fin N → EuclideanSpace ℝ (Fin d)}
    {stencilIdx : Fin N → Fin n → Fin N} {k : Fin N} {z : EuclideanSpace ℝ (Fin d)} :
    z ∈ stencilPointSet xNodes stencilIdx k ↔ ∃ j : Fin n, xNodes (stencilIdx k j) = z := by
  simp [stencilPointSet_def]

/-- When `xNodes` and `stencilIdx k` are injective, `stencilPointSet` has cardinality `n`. -/
theorem card_stencilPointSet_eq {d N n : ℕ} {xNodes : Fin N → EuclideanSpace ℝ (Fin d)}
    (hinjNodes : Function.Injective xNodes) {stencilIdx : Fin N → Fin n → Fin N} {k : Fin N}
    (hinjStencil : Function.Injective (stencilIdx k)) :
    (stencilPointSet xNodes stencilIdx k).card = n := by
  rw [stencilPointSet_def]
  change (Finset.univ.image (xNodes ∘ stencilIdx k)).card = n
  rw [Finset.card_image_of_injective _ (hinjNodes.comp hinjStencil), Finset.card_fin]

/-- Recomputation predicate for the adaptive loop (`alg:akba`, `main.tex:611`): weights at node
`k` at level `l` must be computed if `l = 0`, if `xCurr k` is a newly added node not present in
`xPrev`, or if the corresponding previous node's neighbor set differs. -/
def needsWeightRecompute {d NPrev NCurr n : ℕ} (l : ℕ)
    (xPrev : Fin NPrev → EuclideanSpace ℝ (Fin d))
    (stPrev : Fin NPrev → Fin n → Fin NPrev)
    (xCurr : Fin NCurr → EuclideanSpace ℝ (Fin d))
    (stCurr : Fin NCurr → Fin n → Fin NCurr) (k : Fin NCurr) : Prop :=
  l = 0 ∨ (∀ i : Fin NPrev, xCurr k ≠ xPrev i) ∨
    ∃ i : Fin NPrev, xCurr k = xPrev i ∧
      stencilPointSet xCurr stCurr k \ stencilPointSet xPrev stPrev i ≠ ∅

/-- Definitional characterization of `needsWeightRecompute`. -/
theorem needsWeightRecompute_iff {d NPrev NCurr n : ℕ} (l : ℕ)
    (xPrev : Fin NPrev → EuclideanSpace ℝ (Fin d))
    (stPrev : Fin NPrev → Fin n → Fin NPrev)
    (xCurr : Fin NCurr → EuclideanSpace ℝ (Fin d))
    (stCurr : Fin NCurr → Fin n → Fin NCurr) (k : Fin NCurr) :
    needsWeightRecompute l xPrev stPrev xCurr stCurr k ↔
      l = 0 ∨ (∀ i : Fin NPrev, xCurr k ≠ xPrev i) ∨
        ∃ i : Fin NPrev, xCurr k = xPrev i ∧
          stencilPointSet xCurr stCurr k \ stencilPointSet xPrev stPrev i ≠ ∅ :=
  Iff.rfl

/-- Characterization of weight reuse (`¬ needsWeightRecompute`): when `xPrev` is injective, weights
are reused at `(l, k)` if and only if `l ≠ 0` and some previous node `i` satisfies
$\mathbf{x}_k^{(l)} = \mathbf{x}_i^{(l-1)}$ and
$\mathcal{N}_{k,n}^{(l)} \subseteq \mathcal{N}_{i,n}^{(l-1)}$ (`main.tex:611–615`). -/
theorem not_needsWeightRecompute_iff {d NPrev NCurr n : ℕ} (l : ℕ)
    {xPrev : Fin NPrev → EuclideanSpace ℝ (Fin d)} (hinjPrev : Function.Injective xPrev)
    (stPrev : Fin NPrev → Fin n → Fin NPrev)
    (xCurr : Fin NCurr → EuclideanSpace ℝ (Fin d))
    (stCurr : Fin NCurr → Fin n → Fin NCurr) (k : Fin NCurr) :
    ¬ needsWeightRecompute l xPrev stPrev xCurr stCurr k ↔
      l ≠ 0 ∧ ∃ i : Fin NPrev, xCurr k = xPrev i ∧
        stencilPointSet xCurr stCurr k ⊆ stencilPointSet xPrev stPrev i := by
  rw [needsWeightRecompute_iff]
  constructor
  · intro h
    push Not at h
    rcases h with ⟨hl, ⟨i, hi⟩, hrest⟩
    exact ⟨hl, i, hi, Finset.sdiff_eq_empty_iff_subset.mp (hrest i hi)⟩
  · rintro ⟨hl, i, hi, hsub⟩ hneed
    rcases hneed with rfl | hnone | ⟨i', hi', hdiff⟩
    · exact hl rfl
    · exact hnone i hi
    · have hii' : i' = i := hinjPrev (hi'.symm.trans hi)
      subst hii'
      exact hdiff (Finset.sdiff_eq_empty_iff_subset.mpr hsub)

/-- Soundness of weight reuse for identical center and ordered stencil (`main.tex:614`):
$(\mathcal{L}\psi_{k,n,m,j}^{(l)})(\mathbf{x}_k^{(l)}) =
(\mathcal{L}\psi_{i,n,m,j}^{(l-1)})(\mathbf{x}_i^{(l-1)})$. -/
theorem akbaReuse_sound {d ρ m NPrev NCurr n : ℕ}
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    {xPrev : Fin NPrev → EuclideanSpace ℝ (Fin d)}
    {stPrev : Fin NPrev → Fin n → Fin NPrev}
    {xCurr : Fin NCurr → EuclideanSpace ℝ (Fin d)}
    {stCurr : Fin NCurr → Fin n → Fin NCurr}
    {k : Fin NCurr} {i : Fin NPrev}
    (hcenter : xCurr k = xPrev i)
    (hstencil : ∀ a : Fin n, xCurr (stCurr k a) = xPrev (stPrev i a)) (j : Fin n) :
    linearDiffOp c m
        (cardinalBasis d ρ m (xCurr k) (fun a ↦ xCurr (stCurr k a)) j) (xCurr k) =
      linearDiffOp c m
        (cardinalBasis d ρ m (xPrev i) (fun a ↦ xPrev (stPrev i a)) j) (xPrev i) := by
  rw [hcenter, show (fun a ↦ xCurr (stCurr k a)) = fun a ↦ xPrev (stPrev i a) from funext hstencil]

private lemma phsCardinalBasis_comp_equiv {d ℓ deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (RadialBasis.phsSaddleMatrix d ℓ deg x))
    (σ : Equiv.Perm ι) (j : ι) (z : EuclideanSpace ℝ (Fin d)) :
    RadialBasis.phsCardinalBasis d ℓ deg (x ∘ σ) j z =
      RadialBasis.phsCardinalBasis d ℓ deg x (σ j) z := by
  let e : ι ⊕ MvPolynomial.PrincipalLattice d deg ≃
      ι ⊕ MvPolynomial.PrincipalLattice d deg := Equiv.sumCongr σ (Equiv.refl _)
  have hM : RadialBasis.phsSaddleMatrix d ℓ deg (x ∘ σ) =
      (RadialBasis.phsSaddleMatrix d ℓ deg x).submatrix e e := by
    ext a b; cases a <;> cases b <;> simp [RadialBasis.phsSaddleMatrix_def, e]
  have hunit' : IsUnit (RadialBasis.phsSaddleMatrix d ℓ deg (x ∘ σ)) := by
    rw [hM, Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self e]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hunit
  let v : ι ⊕ MvPolynomial.PrincipalLattice d deg → ℝ :=
    fun a ↦ RadialBasis.phsCardinalCoeffs d ℓ deg x (σ j) (e a)
  have hv_sol : RadialBasis.phsSaddleMatrix d ℓ deg (x ∘ σ) *ᵥ v = Sum.elim (Pi.single j 1) 0 := by
    ext a
    rw [hM, Matrix.mulVec, dotProduct]
    simp only [Matrix.submatrix_apply, v]
    have he := Equiv.sum_comp e fun y ↦
      RadialBasis.phsSaddleMatrix d ℓ deg x (e a) y *
        RadialBasis.phsCardinalCoeffs d ℓ deg x (σ j) y
    have hmul := congrFun (RadialBasis.phsSaddleMatrix_mulVec_phsCardinalCoeffs hunit (σ j)) (e a)
    change ∑ y, RadialBasis.phsSaddleMatrix d ℓ deg x (e a) (e y) *
        RadialBasis.phsCardinalCoeffs d ℓ deg x (σ j) (e y) = _
    rw [he]
    change (RadialBasis.phsSaddleMatrix d ℓ deg x *ᵥ
        RadialBasis.phsCardinalCoeffs d ℓ deg x (σ j)) (e a) = _
    rw [hmul]
    cases a with
    | inl i => simp [e, Pi.single_apply, σ.apply_eq_iff_eq]
    | inr α => simp [e]
  have hcoeffs : RadialBasis.phsCardinalCoeffs d ℓ deg (x ∘ σ) j = v := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr hunit'
    rw [RadialBasis.phsSaddleMatrix_mulVec_phsCardinalCoeffs hunit' j, hv_sol]
  rw [RadialBasis.phsCardinalBasis_def, RadialBasis.phsCardinalBasis_def, hcoeffs]
  congr 1
  exact Equiv.sum_comp σ fun y ↦
    RadialBasis.phsCardinalCoeffs d ℓ deg x (σ j) (Sum.inl y) *
      RadialBasis.polyharmonicKernel ℓ z (x y)

/-- Permutation-invariant reuse soundness: if `xCurr k = xPrev i` and `xCurr ∘ stCurr k` is a
permutation `σ` of `xPrev ∘ stPrev i` on a unisolvent/invertible stencil, then the cardinal
basis functions and differential-operator weights match up to `σ` (`main.tex:614`). -/
theorem akbaReuse_sound_of_equiv {d ρ m NPrev NCurr n : ℕ}
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ)
    {xPrev : Fin NPrev → EuclideanSpace ℝ (Fin d)}
    {stPrev : Fin NPrev → Fin n → Fin NPrev}
    {xCurr : Fin NCurr → EuclideanSpace ℝ (Fin d)}
    {stCurr : Fin NCurr → Fin n → Fin NCurr}
    {k : Fin NCurr} {i : Fin NPrev} (σ : Equiv.Perm (Fin n))
    (hcenter : xCurr k = xPrev i)
    (hstencil : ∀ a : Fin n, xCurr (stCurr k a) = xPrev (stPrev i (σ a)))
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d ρ m
      (fun a ↦ xPrev (stPrev i a) - xPrev i))) (j : Fin n) :
    linearDiffOp c m
        (cardinalBasis d ρ m (xCurr k) (fun a ↦ xCurr (stCurr k a)) j) (xCurr k) =
      linearDiffOp c m
        (cardinalBasis d ρ m (xPrev i) (fun a ↦ xPrev (stPrev i a)) (σ j)) (xPrev i) := by
  have hcard : cardinalBasis d ρ m (xCurr k) (fun a ↦ xCurr (stCurr k a)) j =
      cardinalBasis d ρ m (xPrev i) (fun a ↦ xPrev (stPrev i a)) (σ j) := by
    ext z
    have hshift : (fun a ↦ xCurr (stCurr k a) - xCurr k) =
        (fun a ↦ xPrev (stPrev i a) - xPrev i) ∘ σ := by
      ext a; simp [hstencil a, hcenter]
    rw [cardinalBasis_def, cardinalBasis_def, hshift, hcenter,
      phsCardinalBasis_comp_equiv hunit σ j (z - xPrev i)]
  rw [hcard, hcenter]

/-- Whenever weights are reused at `(l, k)` under injective node/stencil maps, there exists a
previous node `i` with the same center and a stencil permutation `σ : Equiv.Perm (Fin n)`. -/
theorem exists_perm_of_not_needsWeightRecompute {d NPrev NCurr n : ℕ} {l : ℕ}
    {xPrev : Fin NPrev → EuclideanSpace ℝ (Fin d)} (hinjPrev : Function.Injective xPrev)
    {stPrev : Fin NPrev → Fin n → Fin NPrev} (hinjStPrev : ∀ i, Function.Injective (stPrev i))
    {xCurr : Fin NCurr → EuclideanSpace ℝ (Fin d)} (hinjCurr : Function.Injective xCurr)
    {stCurr : Fin NCurr → Fin n → Fin NCurr} {k : Fin NCurr}
    (hinjStCurr : Function.Injective (stCurr k))
    (hreuse : ¬ needsWeightRecompute l xPrev stPrev xCurr stCurr k) :
    l ≠ 0 ∧ ∃ (i : Fin NPrev) (σ : Equiv.Perm (Fin n)),
      xCurr k = xPrev i ∧ ∀ a : Fin n, xCurr (stCurr k a) = xPrev (stPrev i (σ a)) := by
  classical
  obtain ⟨hl, i, hi, hsub⟩ :=
    (not_needsWeightRecompute_iff l hinjPrev stPrev xCurr stCurr k).mp hreuse
  have heq_set : stencilPointSet xCurr stCurr k = stencilPointSet xPrev stPrev i :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [card_stencilPointSet_eq hinjPrev (hinjStPrev i),
        card_stencilPointSet_eq hinjCurr hinjStCurr])
  have hex_b : ∀ a : Fin n, ∃ b : Fin n, xPrev (stPrev i b) = xCurr (stCurr k a) := fun a ↦ by
    have hmem : xCurr (stCurr k a) ∈ stencilPointSet xPrev stPrev i := by
      rw [← heq_set]; exact mem_stencilPointSet.mpr ⟨a, rfl⟩
    exact mem_stencilPointSet.mp hmem
  let f : Fin n → Fin n := fun a ↦ Classical.choose (hex_b a)
  have hf_eq : ∀ a : Fin n, xCurr (stCurr k a) = xPrev (stPrev i (f a)) := fun a ↦
    (Classical.choose_spec (hex_b a)).symm
  have hf_inj : Function.Injective f := fun a₁ a₂ ha ↦
    hinjStCurr (hinjCurr (by rw [hf_eq a₁, hf_eq a₂, ha]))
  refine ⟨hl, i, Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, rfl⟩), hi, fun a ↦ hf_eq a⟩

/-- Single adaptive step node set $\mathcal{S}^{(l+1)} = \mathcal{S}^{(l)} \cup
\bigcup_{|\mathbf{u}_{\mathrm{ref},k}| > \varepsilon} \text{newNodesNear}(k)$
(`alg:akba`, `main.tex:618–623`). -/
def akbaNextNodes {d N : ℕ} (xNodes : Fin N → EuclideanSpace ℝ (Fin d))
    (u_ref : Fin N → ℝ) (ε : ℝ)
    (newNodesNear : Fin N → Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Set.range xNodes ∪ ⋃ (k : Fin N) (_ : ε < |u_ref k|), newNodesNear k

/-- Definitional formula for `akbaNextNodes`. -/
theorem akbaNextNodes_def {d N : ℕ} (xNodes : Fin N → EuclideanSpace ℝ (Fin d))
    (u_ref : Fin N → ℝ) (ε : ℝ)
    (newNodesNear : Fin N → Set (EuclideanSpace ℝ (Fin d))) :
    akbaNextNodes xNodes u_ref ε newNodesNear =
      Set.range xNodes ∪ ⋃ (k : Fin N) (_ : ε < |u_ref k|), newNodesNear k := by rfl

/-- Existing nodes always remain in `akbaNextNodes`. -/
theorem subset_akbaNextNodes {d N : ℕ} (xNodes : Fin N → EuclideanSpace ℝ (Fin d))
    (u_ref : Fin N → ℝ) (ε : ℝ)
    (newNodesNear : Fin N → Set (EuclideanSpace ℝ (Fin d))) :
    Set.range xNodes ⊆ akbaNextNodes xNodes u_ref ε newNodesNear :=
  Set.subset_union_left

/-- Fixed-point property: when `∀ k, |u_ref k| ≤ ε`, no new nodes are added and
`akbaNextNodes = Set.range xNodes` (`main.tex:620–626`). -/
theorem akbaNextNodes_eq_range_of_le {d N : ℕ} (xNodes : Fin N → EuclideanSpace ℝ (Fin d))
    (u_ref : Fin N → ℝ) {ε : ℝ} (hle : ∀ k, |u_ref k| ≤ ε)
    (newNodesNear : Fin N → Set (EuclideanSpace ℝ (Fin d))) :
    akbaNextNodes xNodes u_ref ε newNodesNear = Set.range xNodes := by
  rw [akbaNextNodes_def]
  refine Set.union_eq_left.mpr fun z hz ↦ ?_
  obtain ⟨k, hk, -⟩ := by simpa only [Set.mem_iUnion] using hz
  exact absurd hk (not_lt.mpr (hle k))

/-- Termination criterion characterization (`main.tex:624`): $\mathcal{S}^{(l+1)} \setminus
\mathcal{S}^{(l)} = \emptyset$ if and only if every marked neighborhood lies inside
$\mathcal{S}^{(l)}$. -/
theorem akbaNextNodes_sdiff_eq_empty_iff {d N : ℕ}
    (xNodes : Fin N → EuclideanSpace ℝ (Fin d)) (u_ref : Fin N → ℝ) (ε : ℝ)
    (newNodesNear : Fin N → Set (EuclideanSpace ℝ (Fin d))) :
    akbaNextNodes xNodes u_ref ε newNodesNear \ Set.range xNodes = ∅ ↔
      ∀ k, ε < |u_ref k| → newNodesNear k ⊆ Set.range xNodes := by
  rw [akbaNextNodes_def, Set.union_sdiff_left, Set.sdiff_eq_empty]
  simp only [Set.iUnion_subset_iff]

/-- Whenever `∀ k, |u_ref k| ≤ ε`, the termination condition $\mathcal{S}^{(l+1)} \setminus
\mathcal{S}^{(l)} = \emptyset$ holds (`main.tex:620–626`). -/
theorem akbaNextNodes_sdiff_eq_empty_of_le {d N : ℕ}
    (xNodes : Fin N → EuclideanSpace ℝ (Fin d)) (u_ref : Fin N → ℝ) {ε : ℝ}
    (hle : ∀ k, |u_ref k| ≤ ε) (newNodesNear : Fin N → Set (EuclideanSpace ℝ (Fin d))) :
    akbaNextNodes xNodes u_ref ε newNodesNear \ Set.range xNodes = ∅ :=
  (akbaNextNodes_sdiff_eq_empty_iff xNodes u_ref ε newNodesNear).mpr
    fun k hk ↦ absurd hk (not_lt.mpr (hle k))

end AdaptiveAlgorithm

/-! ### 2. Local Delaunay Triangulation Refinement (`alg:barynodeadd`, `main.tex:636–668`) -/

section DelaunayRefinement

/-- Non-degenerate Delaunay triangle `(x₁, x₂, x₃)` in a finite planar site set `S`: vertices belong
to `S`, are affinely independent, and share a positive-radius empty circumcircle
(`main.tex:650, 669`). -/
def IsDelaunayTriangle (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  x₁ ∈ S ∧ x₂ ∈ S ∧ x₃ ∈ S ∧ AffineIndependent ℝ ![x₁, x₂, x₃] ∧
    ∃ (p : EuclideanSpace ℝ (Fin 2)) (R : ℝ), 0 < R ∧
      dist p x₁ = R ∧ dist p x₂ = R ∧ dist p x₃ = R ∧ EuclideanGeometry.IsEmptyCircle S p R

/-- Definitional characterization of `IsDelaunayTriangle`. -/
theorem isDelaunayTriangle_def (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 2)) :
    IsDelaunayTriangle S x₁ x₂ x₃ ↔
      x₁ ∈ S ∧ x₂ ∈ S ∧ x₃ ∈ S ∧ AffineIndependent ℝ ![x₁, x₂, x₃] ∧
        ∃ (p : EuclideanSpace ℝ (Fin 2)) (R : ℝ), 0 < R ∧
          dist p x₁ = R ∧ dist p x₂ = R ∧ dist p x₃ = R ∧
          EuclideanGeometry.IsEmptyCircle S p R :=
  Iff.rfl

/-- Characterization of `IsDelaunayTriangle`. -/
@[simp, grind =]
theorem isDelaunayTriangle_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 2)} :
    IsDelaunayTriangle S x₁ x₂ x₃ ↔
      x₁ ∈ S ∧ x₂ ∈ S ∧ x₃ ∈ S ∧ AffineIndependent ℝ ![x₁, x₂, x₃] ∧
        ∃ (p : EuclideanSpace ℝ (Fin 2)) (R : ℝ), 0 < R ∧
          dist p x₁ = R ∧ dist p x₂ = R ∧ dist p x₃ = R ∧
          EuclideanGeometry.IsEmptyCircle S p R :=
  Iff.rfl

/-- Distinctness of the first two vertices of a Delaunay triangle. -/
theorem IsDelaunayTriangle.ne₁₂ {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 2)} (h : IsDelaunayTriangle S x₁ x₂ x₃) : x₁ ≠ x₂ :=
  h.2.2.2.1.injective.ne (by decide : (0 : Fin 3) ≠ 1)

/-- Distinctness of the last two vertices of a Delaunay triangle. -/
theorem IsDelaunayTriangle.ne₂₃ {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 2)} (h : IsDelaunayTriangle S x₁ x₂ x₃) : x₂ ≠ x₃ :=
  h.2.2.2.1.injective.ne (by decide : (1 : Fin 3) ≠ 2)

/-- Distinctness of the first and third vertices of a Delaunay triangle. -/
theorem IsDelaunayTriangle.ne₁₃ {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 2)} (h : IsDelaunayTriangle S x₁ x₂ x₃) : x₁ ≠ x₃ :=
  h.2.2.2.1.injective.ne (by decide : (0 : Fin 3) ≠ 2)

/-- Non-vacuity witness for `IsDelaunayTriangle` on the right triangle in $\mathbb{R}^2$. -/
theorem isDelaunayTriangle_witness :
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let x₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    IsDelaunayTriangle {x₁, x₂, x₃} x₁ x₂ x₃ := by
  intro x₁ x₂ x₃
  have hdist : ∀ z ∈ ({x₁, x₂, x₃} : Finset (EuclideanSpace ℝ (Fin 2))),
      dist (WithLp.toLp 2 ![1 / 2, 1 / 2]) z = Real.sqrt 2 / 2 := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;>
      · rw [dist_eq_norm, EuclideanSpace.norm_eq]
        simp only [Fin.sum_univ_two, PiLp.sub_apply, Fin.isValue, x₁, x₂, x₃]
        norm_num
        rw [eq_div_iff (by norm_num)]
        calc (Real.sqrt 2)⁻¹ * 2 = (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.sqrt 2) := by
              rw [Real.mul_self_sqrt (by norm_num)]
          _ = Real.sqrt 2 := inv_mul_cancel_left₀ (by positivity) (Real.sqrt 2)
  refine ⟨by simp, by simp, by simp, ?_, WithLp.toLp 2 ![1 / 2, 1 / 2], Real.sqrt 2 / 2,
    by positivity, hdist _ (by simp), hdist _ (by simp), hdist _ (by simp), ?_⟩
  · rw [affineIndependent_iff_linearIndependent_vsub ℝ ![x₁, x₂, x₃] 0,
      Fintype.linearIndependent_iff]
    intro g hg i
    have huniv : (Finset.univ : Finset {j : Fin 3 // j ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} :=
      by decide
    have h0 := congrFun (congrArg WithLp.ofLp hg) 0
    have h1 := congrFun (congrArg WithLp.ofLp hg) 1
    rw [WithLp.ofLp_sum, Finset.sum_apply, huniv, Finset.sum_pair (by decide)] at h0 h1
    simp only [PiLp.smul_apply, vsub_eq_sub, PiLp.sub_apply, WithLp.ofLp_zero, Pi.zero_apply,
      smul_eq_mul, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      x₁, x₂, x₃] at h0 h1
    fin_cases i <;> [change g ⟨1, by decide⟩ = 0; change g ⟨2, by decide⟩ = 0] <;> linarith
  · rw [EuclideanGeometry.isEmptyCircle_iff]; exact fun w hw ↦ (hdist w hw).ge

/-- Perturbed barycentric weights $(r_1, r_2, r_3)$ with $r_1 = 1/3 + \vartheta\beta_1$,
$r_2 = 1/3 + \vartheta\beta_2$, and $r_3 = 1 - r_1 - r_2$ (`alg:barynodeadd`, `main.tex:653`). -/
noncomputable def perturbedBaryWeights (ϑ β₁ β₂ : ℝ) : Fin 3 → ℝ :=
  ![1 / 3 + ϑ * β₁, 1 / 3 + ϑ * β₂, 1 - (1 / 3 + ϑ * β₁) - (1 / 3 + ϑ * β₂)]

/-- Definitional formula for `perturbedBaryWeights`. -/
theorem perturbedBaryWeights_def (ϑ β₁ β₂ : ℝ) :
    perturbedBaryWeights ϑ β₁ β₂ =
      ![1 / 3 + ϑ * β₁, 1 / 3 + ϑ * β₂, 1 - (1 / 3 + ϑ * β₁) - (1 / 3 + ϑ * β₂)] := by rfl

/-- Perturbed barycentric weights sum identically to `1`. -/
theorem perturbedBaryWeights_sum_eq_one (ϑ β₁ β₂ : ℝ) :
    ∑ i : Fin 3, perturbedBaryWeights ϑ β₁ β₂ i = 1 := by
  rw [perturbedBaryWeights_def, Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Nonnegativity of `perturbedBaryWeights` whenever `0 ≤ ϑ ≤ 1 / 6` and `|β₁|, |β₂| ≤ 1`. -/
theorem perturbedBaryWeights_nonneg {ϑ β₁ β₂ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1 / 6)
    (hβ₁ : |β₁| ≤ 1) (hβ₂ : |β₂| ≤ 1) (i : Fin 3) :
    0 ≤ perturbedBaryWeights ϑ β₁ β₂ i := by
  have hb₁ := abs_le.mp hβ₁
  have hb₂ := abs_le.mp hβ₂
  have hmul₁ : -ϑ ≤ ϑ * β₁ ∧ ϑ * β₁ ≤ ϑ := ⟨by nlinarith, by nlinarith⟩
  have hmul₂ : -ϑ ≤ ϑ * β₂ ∧ ϑ * β₂ ≤ ϑ := ⟨by nlinarith, by nlinarith⟩
  rw [perturbedBaryWeights_def]
  fin_cases i <;> dsimp <;> linarith

/-- Perturbed barycenter $r_1\mathbf{x}_1 + r_2\mathbf{x}_2 + r_3\mathbf{x}_3$ of a triangle
(`alg:barynodeadd`, `main.tex:654`). -/
noncomputable def perturbedBarycenter {d : ℕ} (x₁ x₂ x₃ : EuclideanSpace ℝ (Fin d))
    (ϑ β₁ β₂ : ℝ) : EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin 3, perturbedBaryWeights ϑ β₁ β₂ i • ![x₁, x₂, x₃] i

/-- Definitional formula for `perturbedBarycenter`. -/
theorem perturbedBarycenter_def {d : ℕ} (x₁ x₂ x₃ : EuclideanSpace ℝ (Fin d))
    (ϑ β₁ β₂ : ℝ) :
    perturbedBarycenter x₁ x₂ x₃ ϑ β₁ β₂ =
      ∑ i : Fin 3, perturbedBaryWeights ϑ β₁ β₂ i • ![x₁, x₂, x₃] i := by rfl

/-- Expanded formula for `perturbedBarycenter`. -/
theorem perturbedBarycenter_eq {d : ℕ} (x₁ x₂ x₃ : EuclideanSpace ℝ (Fin d)) (ϑ β₁ β₂ : ℝ) :
    perturbedBarycenter x₁ x₂ x₃ ϑ β₁ β₂ =
      (1 / 3 + ϑ * β₁) • x₁ + (1 / 3 + ϑ * β₂) • x₂ +
        (1 - (1 / 3 + ϑ * β₁) - (1 / 3 + ϑ * β₂)) • x₃ := by
  rw [perturbedBarycenter_def, Fin.sum_univ_three, perturbedBaryWeights_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- For `0 ≤ ϑ ≤ 1 / 6` and `|β₁|, |β₂| ≤ 1`, the perturbed barycenter lies inside the convex hull
of the triangle vertices `{x₁, x₂, x₃}`. -/
theorem perturbedBarycenter_mem_convexHull {d : ℕ} (x₁ x₂ x₃ : EuclideanSpace ℝ (Fin d))
    {ϑ β₁ β₂ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1 / 6) (hβ₁ : |β₁| ≤ 1) (hβ₂ : |β₂| ≤ 1) :
    perturbedBarycenter x₁ x₂ x₃ ϑ β₁ β₂ ∈
      convexHull ℝ ({x₁, x₂, x₃} : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [perturbedBarycenter_def,
    ← Finset.univ.centerMass_eq_of_sum_1 _ (perturbedBaryWeights_sum_eq_one ϑ β₁ β₂)]
  refine Finset.univ.centerMass_mem_convexHull
    (fun i _ ↦ perturbedBaryWeights_nonneg hϑ0 hϑ1 hβ₁ hβ₂ i)
    (by rw [perturbedBaryWeights_sum_eq_one]; exact zero_lt_one) ?_
  intro i _; fin_cases i <;> simp

/-- Boundary-edge refinement predicate (`alg:barynodeadd`, `main.tex:658–660`): both endpoints
`x_γ, x_γ'` lie on `frontier Ω`, form a Delaunay edge of a Delaunay triangle `(x_γ, x_γ', x_γ'')`,
and satisfy the perimeter threshold
$\|\mathbf{x}_\gamma - \mathbf{x}_{\gamma'}\|_2 \ge \zeta(\|\mathbf{x}_\gamma -
\mathbf{x}_{\gamma'}\|_2 + \|\mathbf{x}_\gamma - \mathbf{x}_{\gamma''}\|_2 +
\|\mathbf{x}_{\gamma'} - \mathbf{x}_{\gamma''}\|_2)$. -/
def delaunayBoundaryEdgeCond (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (S : Finset (EuclideanSpace ℝ (Fin 2))) (ζ : ℝ)
    (x_γ x_γ' x_γ'' : EuclideanSpace ℝ (Fin 2)) : Prop :=
  x_γ ∈ frontier Ω ∧ x_γ' ∈ frontier Ω ∧
    IsDelaunayEdge S x_γ x_γ' ∧
    IsDelaunayTriangle S x_γ x_γ' x_γ'' ∧
    ζ * (dist x_γ x_γ' + dist x_γ x_γ'' + dist x_γ' x_γ'') ≤ dist x_γ x_γ'

/-- Definitional characterization of `delaunayBoundaryEdgeCond`. -/
theorem delaunayBoundaryEdgeCond_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (S : Finset (EuclideanSpace ℝ (Fin 2))) (ζ : ℝ)
    (x_γ x_γ' x_γ'' : EuclideanSpace ℝ (Fin 2)) :
    delaunayBoundaryEdgeCond Ω S ζ x_γ x_γ' x_γ'' ↔
      x_γ ∈ frontier Ω ∧ x_γ' ∈ frontier Ω ∧
        IsDelaunayEdge S x_γ x_γ' ∧
        IsDelaunayTriangle S x_γ x_γ' x_γ'' ∧
        ζ * (dist x_γ x_γ' + dist x_γ x_γ'' + dist x_γ' x_γ'') ≤ dist x_γ x_γ' :=
  Iff.rfl

/-- Characterization of `delaunayBoundaryEdgeCond`. -/
@[simp, grind =]
theorem delaunayBoundaryEdgeCond_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {S : Finset (EuclideanSpace ℝ (Fin 2))} {ζ : ℝ}
    {x_γ x_γ' x_γ'' : EuclideanSpace ℝ (Fin 2)} :
    delaunayBoundaryEdgeCond Ω S ζ x_γ x_γ' x_γ'' ↔
      x_γ ∈ frontier Ω ∧ x_γ' ∈ frontier Ω ∧
        IsDelaunayEdge S x_γ x_γ' ∧
        IsDelaunayTriangle S x_γ x_γ' x_γ'' ∧
        ζ * (dist x_γ x_γ' + dist x_γ x_γ'' + dist x_γ' x_γ'') ≤ dist x_γ x_γ' :=
  Iff.rfl

/-- By the triangle inequality, no boundary edge can satisfy `delaunayBoundaryEdgeCond` when
`1 / 2 < ζ`. -/
theorem not_delaunayBoundaryEdgeCond_of_half_lt {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {S : Finset (EuclideanSpace ℝ (Fin 2))} {ζ : ℝ} (hζ : 1 / 2 < ζ)
    {x_γ x_γ' x_γ'' : EuclideanSpace ℝ (Fin 2)} :
    ¬ delaunayBoundaryEdgeCond Ω S ζ x_γ x_γ' x_γ'' := by
  rintro ⟨-, -, hedge, -, hgate⟩
  have hpos : 0 < dist x_γ x_γ' := dist_pos.mpr (isDelaunayEdge_iff.mp hedge).2.2.1
  have htri : dist x_γ x_γ' ≤ dist x_γ x_γ'' + dist x_γ' x_γ'' := by
    simpa [dist_comm] using dist_triangle_right x_γ x_γ' x_γ''
  have hmul : ζ * (2 * dist x_γ x_γ') ≤ ζ * (dist x_γ x_γ' + dist x_γ x_γ'' + dist x_γ' x_γ'') :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have : 1 * dist x_γ x_γ' < (2 * ζ) * dist x_γ x_γ' := mul_lt_mul_of_pos_right (by linarith) hpos
  linarith

/-- Perturbed edge midpoint $\mathbf{x}_1 + (1/2 + \vartheta\beta)(\mathbf{x}_2 - \mathbf{x}_1)$
(`alg:barynodeadd`, `main.tex:661`). -/
noncomputable def perturbedEdgeMidpoint {d : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin d))
    (ϑ β : ℝ) : EuclideanSpace ℝ (Fin d) :=
  x₁ + (1 / 2 + ϑ * β) • (x₂ - x₁)

/-- Definitional formula for `perturbedEdgeMidpoint`. -/
theorem perturbedEdgeMidpoint_def {d : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin d)) (ϑ β : ℝ) :
    perturbedEdgeMidpoint x₁ x₂ ϑ β = x₁ + (1 / 2 + ϑ * β) • (x₂ - x₁) := by rfl

/-- When `0 ≤ ϑ ≤ 1 / 2` and `|β| ≤ 1`, `perturbedEdgeMidpoint x₁ x₂ ϑ β` lies on the closed
line segment between `x₁` and `x₂`. -/
theorem perturbedEdgeMidpoint_mem_segment {d : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin d))
    {ϑ β : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1 / 2) (hβ : |β| ≤ 1) :
    perturbedEdgeMidpoint x₁ x₂ ϑ β ∈ segment ℝ x₁ x₂ := by
  have hb := abs_le.mp hβ
  have hmul : -ϑ ≤ ϑ * β ∧ ϑ * β ≤ ϑ := ⟨by nlinarith, by nlinarith⟩
  refine ⟨1 - (1 / 2 + ϑ * β), 1 / 2 + ϑ * β, by linarith, by linarith, by ring, ?_⟩
  rw [perturbedEdgeMidpoint_def]; module

/-- When `0 ≤ ϑ ≤ 1 / 2` and `|β| ≤ 1`, `perturbedEdgeMidpoint x₁ x₂ ϑ β` lies in
`convexHull ℝ {x₁, x₂}`. -/
theorem perturbedEdgeMidpoint_mem_convexHull {d : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin d))
    {ϑ β : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1 / 2) (hβ : |β| ≤ 1) :
    perturbedEdgeMidpoint x₁ x₂ ϑ β ∈
      convexHull ℝ ({x₁, x₂} : Set (EuclideanSpace ℝ (Fin d))) :=
  (convex_convexHull ℝ _).segment_subset
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
    (perturbedEdgeMidpoint_mem_segment x₁ x₂ hϑ0 hϑ1 hβ)

/-- Existence of a closest-point projection onto `frontier Ω` for any bounded domain `Ω ⊂ ℝ^d`
with nonempty boundary (`alg:barynodeadd`, `main.tex:661`). -/
theorem exists_closest_frontier {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded Ω) (hne : (frontier Ω).Nonempty)
    (p : EuclideanSpace ℝ (Fin d)) :
    ∃ y ∈ frontier Ω, ∀ z ∈ frontier Ω, dist p y ≤ dist p z := by
  have hcomp : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hbdd.closure.subset frontier_subset_closure)
  obtain ⟨y, hy_mem, hy_min⟩ :=
    hcomp.exists_isMinOn hne (continuous_const.dist continuous_id).continuousOn
  exact ⟨y, hy_mem, fun _ hz ↦ hy_min hz⟩

/-- Chosen closest point on `frontier Ω` to `p` when `Ω` is bounded and `frontier Ω` is
nonempty (`alg:barynodeadd`, `main.tex:661`). -/
noncomputable def closestFrontierPoint {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let _ := Classical.propDecidable
  if h : Bornology.IsBounded Ω ∧ (frontier Ω).Nonempty then
    Classical.choose (exists_closest_frontier h.1 h.2 p)
  else p

/-- When `Ω` is bounded and `frontier Ω` is nonempty, `closestFrontierPoint Ω p ∈ frontier Ω`. -/
theorem closestFrontierPoint_mem_frontier {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded Ω) (hne : (frontier Ω).Nonempty)
    (p : EuclideanSpace ℝ (Fin d)) :
    closestFrontierPoint Ω p ∈ frontier Ω := by
  dsimp only [closestFrontierPoint]
  rw [dite_eq_left ⟨hbdd, hne⟩]
  exact (Classical.choose_spec (exists_closest_frontier hbdd hne p)).1

/-- Distance minimality of `closestFrontierPoint Ω p` over all points of `frontier Ω`. -/
theorem dist_closestFrontierPoint_le {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded Ω) (hne : (frontier Ω).Nonempty)
    (p : EuclideanSpace ℝ (Fin d)) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ frontier Ω) :
    dist p (closestFrontierPoint Ω p) ≤ dist p z := by
  dsimp only [closestFrontierPoint]
  rw [dite_eq_left ⟨hbdd, hne⟩]
  exact (Classical.choose_spec (exists_closest_frontier hbdd hne p)).2 z hz

end DelaunayRefinement

end Papers.arxiv_2607_14057

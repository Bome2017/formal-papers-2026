module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, Siqi Na, "Differentiable
   Conditional Mutual Information for Multi-Terminal Linear Gaussian Wireless Networks",
   arXiv:2606.22301 (v1), https://arxiv.org/abs/2606.22301v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.ComplexGaussianBlock
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2606_22301.GaussianDAG
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Euclidean.Matrix
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Proper Complex Gaussian Probability Model for Linear Gaussian DAGs

This module constructs the underlying probability space `(DAGNoiseSpace, dagMeasure)` and node
random vectors `{V_j}` satisfying the linear structural equations `(1)` of Wadayama and Na
(`arXiv:2606.22301v1`), proving:

- existence and uniqueness of `{V_j}` from `(1)` (`eq:struct_eq`) and `(I - A) V = Z`,
- mutual independence of non-root noises `{Z_j}_{j ∉ R}` from each other, from `V_R`, and from
  all preceding nodes `V_k` (`k < j`),
- exact proper complex Gaussian laws `V ~ CN(0, K_V)` and `V_S ~ CN(0, Σ_{S,S})` via
  `TauCeti.Probability.properComplexGaussianMeasure`,
- the second-moment identity `E[V_j V_kᴴ] = K_{jk}` (Remark `1`, `rem:krec_proof`), and
- independence and Schur-complement Gaussian law of the MMSE residual
  `V_A - Σ_{AX} Σ_{XX}⁻¹ V_X` given `V_X` (Proposition `1`, part `(a)`).

## Source correspondence

- Section II-A (`sec:notation`), Section II-B (`sec:krec_review`), equation `(1)`
  (`eq:struct_eq`), Remark `1` (`rem:krec_proof`), Section III-A (`eq:block_extract`), and
  Proposition `1` part `(a)` (`prop:cmi_schur`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_22301

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped Matrix ComplexOrder InnerProductSpace

section ProbabilitySpace

/-- Root node subtype `{r : Fin M // r.val < K}` (`R = {0, ..., K - 1}`). -/
abbrev RootIdx (M K : ℕ) := {r : Fin M // r.val < K}

/-- Non-root node subtype `{j : Fin M // K ≤ j.val}` (`V \ R`). -/
abbrev NonRootNode (M K : ℕ) := {j : Fin M // K ≤ j.val}

/-- Stacked root random-vector space `∏_{r ∈ R} ℂ^{d_r}`. -/
abbrev StackedRootVec (M K : ℕ) (d : Fin M → ℕ) :=
  (Σ r : RootIdx M K, Fin (d r.1)) → ℂ

/-- Tuple space of independent non-root additive channel noise vectors `{Z_j}_{j ∈ V \ R}`. -/
abbrev NonRootNoiseVec (M K : ℕ) (d : Fin M → ℕ) :=
  ∀ j : NonRootNode M K, Fin (d j.1) → ℂ

/-- Canonical sample space `(V_R, {Z_j}_{j ∉ R})` supporting a `LinearGaussianDAG`. -/
abbrev DAGNoiseSpace (M K : ℕ) (d : Fin M → ℕ) :=
  StackedRootVec M K d × NonRootNoiseVec M K d

namespace LinearGaussianDAG

variable {M K : ℕ} {d : Fin M → ℕ}

/-- Joint probability measure `(CN(0, Σ_R)) ⊗ (∏_{j ∉ R} CN(0, Σ_j))` on `DAGNoiseSpace`
(Section II-B). -/
noncomputable def dagMeasure (G : LinearGaussianDAG M K d) : Measure (DAGNoiseSpace M K d) :=
  (properComplexGaussianMeasure 0 G.stackedRootCov).prod
    (Measure.pi fun j : NonRootNode M K => properComplexGaussianMeasure 0 (G.noiseCov j.1 j.2))

theorem dagMeasure_def (G : LinearGaussianDAG M K d) :
    G.dagMeasure =
      (properComplexGaussianMeasure 0 G.stackedRootCov).prod
        (Measure.pi fun j : NonRootNode M K =>
          properComplexGaussianMeasure 0 (G.noiseCov j.1 j.2)) :=
  (rfl)

instance instIsProbabilityMeasureDagMeasure (G : LinearGaussianDAG M K d) :
    IsProbabilityMeasure G.dagMeasure := by
  rw [LinearGaussianDAG.dagMeasure_def]
  infer_instance

end LinearGaussianDAG

/-- Stacked root input vector `V_R = {V_r}_{r < K}` on `DAGNoiseSpace`. -/
def stackedRootVec {M K : ℕ} {d : Fin M → ℕ} (ω : DAGNoiseSpace M K d) :
    StackedRootVec M K d :=
  ω.1

theorem stackedRootVec_apply {M K : ℕ} {d : Fin M → ℕ} (ω : DAGNoiseSpace M K d)
    (u : Σ r : RootIdx M K, Fin (d r.1)) :
    stackedRootVec ω u = ω.1 u :=
  (rfl)

/-- Individual root input vector `V_r ∈ ℂ^{d_r}` for `r < K`. -/
def rootVec {M K : ℕ} {d : Fin M → ℕ} (r : Fin M) (hr : r.val < K)
    (ω : DAGNoiseSpace M K d) : Fin (d r) → ℂ :=
  fun c => ω.1 ⟨⟨r, hr⟩, c⟩

theorem rootVec_apply {M K : ℕ} {d : Fin M → ℕ} (r : Fin M) (hr : r.val < K)
    (ω : DAGNoiseSpace M K d) (c : Fin (d r)) :
    rootVec r hr ω c = ω.1 ⟨⟨r, hr⟩, c⟩ :=
  (rfl)

/-- Additive complex Gaussian noise vector `Z_j ∈ ℂ^{d_j}` at non-root node `j` (`K ≤ j`). -/
def noiseVec {M K : ℕ} {d : Fin M → ℕ} (j : Fin M) (hj : K ≤ j.val)
    (ω : DAGNoiseSpace M K d) : Fin (d j) → ℂ :=
  ω.2 ⟨j, hj⟩

theorem noiseVec_apply {M K : ℕ} {d : Fin M → ℕ} (j : Fin M) (hj : K ≤ j.val)
    (ω : DAGNoiseSpace M K d) (c : Fin (d j)) :
    noiseVec j hj ω c = ω.2 ⟨j, hj⟩ c :=
  (rfl)

/-- Global stacked source-and-noise vector `Z = (V_R, {Z_j}_{j ∉ R})` on `NodeIdx d`. -/
def globalNoiseVec {M K : ℕ} {d : Fin M → ℕ} (ω : DAGNoiseSpace M K d) :
    LinearGaussianDAG.NodeIdx d → ℂ :=
  fun u =>
    if hu : u.1.val < K then ω.1 ⟨⟨u.1, hu⟩, u.2⟩
    else ω.2 ⟨u.1, Nat.not_lt.mp hu⟩ u.2

theorem globalNoiseVec_apply {M K : ℕ} {d : Fin M → ℕ} (ω : DAGNoiseSpace M K d)
    (u : LinearGaussianDAG.NodeIdx d) :
    globalNoiseVec ω u =
      if hu : u.1.val < K then ω.1 ⟨⟨u.1, hu⟩, u.2⟩
      else ω.2 ⟨u.1, Nat.not_lt.mp hu⟩ u.2 :=
  (rfl)

namespace LinearGaussianDAG

variable {M K : ℕ} {d : Fin M → ℕ}

/-- Random vector `V_j ∈ ℂ^{d_j}` at node `j`, defined inductively by `(1)` (`eq:struct_eq`). -/
def nodeVec (G : LinearGaussianDAG M K d) (j : Fin M) (ω : DAGNoiseSpace M K d) :
    Fin (d j) → ℂ :=
  if hj : j.val < K then rootVec j hj ω
  else
    let hjK : K ≤ j.val := Nat.not_lt.mp hj
    (∑ i ∈ (G.parents j).attach, G.edgeMat j i.1 *ᵥ G.nodeVec i.1 ω) + noiseVec j hjK ω
termination_by j.val
decreasing_by
  exact G.parents_lt hjK i.1 i.2

/-- Structural-equation base case for a root node (`j < K`): `V_j = V_r`. -/
theorem nodeVec_root (G : LinearGaussianDAG M K d) {j : Fin M} (hj : j.val < K)
    (ω : DAGNoiseSpace M K d) :
    G.nodeVec j ω = rootVec j hj ω := by
  rw [nodeVec]
  simp only [hj, ↓reduceDIte]

/-- Linear structural equation `(1)` (`eq:struct_eq`) for every non-root node (`K ≤ j`):
`V_j = ∑_{i ∈ Pa(j)} A_{ji} V_i + Z_j`. -/
theorem nodeVec_nonroot (G : LinearGaussianDAG M K d) {j : Fin M} (hj : K ≤ j.val)
    (ω : DAGNoiseSpace M K d) :
    G.nodeVec j ω =
      (∑ i ∈ G.parents j, G.edgeMat j i *ᵥ G.nodeVec i ω) + noiseVec j hj ω := by
  rw [nodeVec]
  simp only [Nat.not_lt.mpr hj, ↓reduceDIte]
  rw [Finset.sum_attach (G.parents j) (fun i => G.edgeMat j i *ᵥ G.nodeVec i ω)]

/-- Uniqueness of solutions `{V_j}` to the linear structural equations `(1)` (`eq:struct_eq`). -/
theorem eq_nodeVec_of_struct_eq (G : LinearGaussianDAG M K d)
    {V : ∀ j : Fin M, DAGNoiseSpace M K d → Fin (d j) → ℂ}
    (hroot : ∀ (r : Fin M) (hr : r.val < K) (ω : DAGNoiseSpace M K d),
      V r ω = rootVec r hr ω)
    (hnonroot : ∀ (j : Fin M) (hj : K ≤ j.val) (ω : DAGNoiseSpace M K d),
      V j ω = (∑ i ∈ G.parents j, G.edgeMat j i *ᵥ V i ω) + noiseVec j hj ω)
    (j : Fin M) (ω : DAGNoiseSpace M K d) :
    V j ω = G.nodeVec j ω := by
  by_cases hj : j.val < K
  · rw [hroot j hj ω, G.nodeVec_root hj ω]
  · have hjK : K ≤ j.val := Nat.not_lt.mp hj
    rw [hnonroot j hjK ω, G.nodeVec_nonroot hjK ω]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt : i.val < j.val := G.parents_lt hjK i hi
    rw [G.eq_nodeVec_of_struct_eq hroot hnonroot i ω]
termination_by j.val

/-- Global stacked node vector `V : NodeIdx d → ℂ` across all `M` nodes. -/
def nodeComponent (G : LinearGaussianDAG M K d) (ω : DAGNoiseSpace M K d) :
    NodeIdx d → ℂ :=
  fun u => G.nodeVec u.1 ω u.2

theorem nodeComponent_apply (G : LinearGaussianDAG M K d) (ω : DAGNoiseSpace M K d)
    (u : NodeIdx d) :
    G.nodeComponent ω u = G.nodeVec u.1 ω u.2 :=
  (rfl)

/-- Stacked sub-vector `V_X` for an indexed node collection `eX : α → Fin M`
(`sec03_cmi.tex`, lines 24--26). -/
def blockVec (G : LinearGaussianDAG M K d) {α : Type*} (eX : α → Fin M)
    (ω : DAGNoiseSpace M K d) : (Σ a : α, Fin (d (eX a))) → ℂ :=
  fun u => G.nodeVec (eX u.1) ω u.2

theorem blockVec_apply (G : LinearGaussianDAG M K d) {α : Type*} (eX : α → Fin M)
    (ω : DAGNoiseSpace M K d) (u : Σ a : α, Fin (d (eX a))) :
    G.blockVec eX ω u = G.nodeVec (eX u.1) ω u.2 :=
  (rfl)

theorem blockVec_def (G : LinearGaussianDAG M K d) {α : Type*} (eX : α → Fin M) :
    G.blockVec eX = fun ω u => G.nodeVec (eX u.1) ω u.2 :=
  (rfl)

theorem blockVec_eq_nodeComponent_comp (G : LinearGaussianDAG M K d) {α : Type*}
    (eX : α → Fin M) (ω : DAGNoiseSpace M K d) :
    G.blockVec eX ω =
      G.nodeComponent ω ∘ fun u : Σ a : α, Fin (d (eX a)) => ⟨eX u.1, u.2⟩ :=
  (rfl)

/-- Global structural equation `(I - A) V = Z` on `NodeIdx d`. -/
theorem one_sub_globalEdgeMat_mulVec_nodeComponent (G : LinearGaussianDAG M K d)
    (ω : DAGNoiseSpace M K d) :
    (1 - G.globalEdgeMat) *ᵥ G.nodeComponent ω = globalNoiseVec ω := by
  ext ⟨j, c⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  have hmul :
      (G.globalEdgeMat *ᵥ G.nodeComponent ω) ⟨j, c⟩ =
        ∑ i ∈ G.parents j, (G.edgeMat j i *ᵥ G.nodeVec i ω) c := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, globalEdgeMat_apply,
      nodeComponent_apply]
    have hsplit : ∀ i : Fin M,
        (∑ k : Fin (d i), G.edgeMat j i c k * G.nodeVec i ω k) =
          (G.edgeMat j i *ᵥ G.nodeVec i ω) c := fun i => rfl
    simp_rw [hsplit]
    symm
    refine Finset.sum_subset (Finset.subset_univ (G.parents j)) fun i _ hi => ?_
    rw [G.edgeMat_eq_zero_of_not_mem hi, Matrix.zero_mulVec, Pi.zero_apply]
  rw [hmul, nodeComponent_apply]
  by_cases hj : j.val < K
  · have hpar : G.parents j = ∅ := G.parents_root hj
    rw [G.nodeVec_root hj ω, rootVec_apply, hpar, Finset.sum_empty, sub_zero,
      globalNoiseVec_apply]
    simp [hj]
  · have hjK : K ≤ j.val := Nat.not_lt.mp hj
    rw [G.nodeVec_nonroot hjK ω, Pi.add_apply, Finset.sum_apply, add_sub_cancel_left,
      noiseVec_apply, globalNoiseVec_apply]
    simp [hj]

/-- Explicit closed-form solution `V = (I - A)⁻¹ Z` of the structural equations `(1)`. -/
theorem nodeComponent_eq_inv_mulVec_globalNoiseVec (G : LinearGaussianDAG M K d)
    (ω : DAGNoiseSpace M K d) :
    G.nodeComponent ω = (1 - G.globalEdgeMat)⁻¹ *ᵥ globalNoiseVec ω := by
  have hu : IsUnit (1 - G.globalEdgeMat) := G.isUnit_one_sub_globalEdgeMat
  have hdet : IsUnit (1 - G.globalEdgeMat).det :=
    hu.map (Matrix.detMonoidHom : Matrix (NodeIdx d) (NodeIdx d) ℂ →* ℂ)
  rw [← G.one_sub_globalEdgeMat_mulVec_nodeComponent ω, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Canonical block index equivalence for a disjoint union `α ⊕ β` of node subsets. -/
def sigmaSumEquiv {α β : Type*} (eA : α → Fin M) (eB : β → Fin M) :
    (Σ u : α ⊕ β, Fin (d (Sum.elim eA eB u))) ≃
      (Σ a : α, Fin (d (eA a))) ⊕ (Σ b : β, Fin (d (eB b))) where
  toFun
    | ⟨Sum.inl a, i⟩ => Sum.inl ⟨a, i⟩
    | ⟨Sum.inr b, j⟩ => Sum.inr ⟨b, j⟩
  invFun
    | Sum.inl ⟨a, i⟩ => ⟨Sum.inl a, i⟩
    | Sum.inr ⟨b, j⟩ => ⟨Sum.inr b, j⟩
  left_inv u := by rcases u with ⟨a | b, i⟩ <;> rfl
  right_inv u := by rcases u with ⟨a, i⟩ | ⟨b, j⟩ <;> rfl

@[simp]
theorem sigmaSumEquiv_apply_inl {α β : Type*} (eA : α → Fin M) (eB : β → Fin M)
    (a : α) (i : Fin (d (eA a))) :
    sigmaSumEquiv eA eB ⟨Sum.inl a, i⟩ = Sum.inl ⟨a, i⟩ := (rfl)

@[simp]
theorem sigmaSumEquiv_apply_inr {α β : Type*} (eA : α → Fin M) (eB : β → Fin M)
    (b : β) (j : Fin (d (eB b))) :
    sigmaSumEquiv eA eB ⟨Sum.inr b, j⟩ = Sum.inr ⟨b, j⟩ := (rfl)

@[simp]
theorem sigmaSumEquiv_symm_inl {α β : Type*} (eA : α → Fin M) (eB : β → Fin M)
    (u : Σ a : α, Fin (d (eA a))) :
    (sigmaSumEquiv eA eB).symm (Sum.inl u) = ⟨Sum.inl u.1, u.2⟩ := (rfl)

@[simp]
theorem sigmaSumEquiv_symm_inr {α β : Type*} (eA : α → Fin M) (eB : β → Fin M)
    (v : Σ b : β, Fin (d (eB b))) :
    (sigmaSumEquiv eA eB).symm (Sum.inr v) = ⟨Sum.inr v.1, v.2⟩ := (rfl)

/-- Off-diagonal block extraction satisfies `Σ_{X,A} = Σ_{A,X}ᴴ`. -/
theorem blockExtract_conjTranspose (G : LinearGaussianDAG M K d) {α β : Type*}
    (eA : α → Fin M) (eB : β → Fin M) :
    (G.blockExtract eA eB)ᴴ = G.blockExtract eB eA := by
  ext u v
  rw [Matrix.conjTranspose_apply, LinearGaussianDAG.blockExtract_apply,
    LinearGaussianDAG.blockExtract_apply]
  exact congrFun (congrFun (G.kBlock_conjTranspose (eA v.1) (eB u.1)) u.2) v.2

/-- Reindexing `Σ_{A∪B, A∪B}` along `sigmaSumEquiv` yields the `2 × 2` block matrix
`fromBlocks Σ_{A,A} Σ_{A,B} Σ_{B,A} Σ_{B,B}` (`fig:schur`). -/
theorem blockExtract_sum_eq_fromBlocks (G : LinearGaussianDAG M K d) {α β : Type*}
    (eA : α → Fin M) (eB : β → Fin M) :
    (G.blockExtract (Sum.elim eA eB) (Sum.elim eA eB)).submatrix
        (sigmaSumEquiv eA eB).symm (sigmaSumEquiv eA eB).symm =
      Matrix.fromBlocks (G.blockExtract eA eA) (G.blockExtract eA eB)
        (G.blockExtract eB eA) (G.blockExtract eB eB) := by
  ext (u | u) (v | v) <;> simp [LinearGaussianDAG.blockExtract_apply, sigmaSumEquiv]

end LinearGaussianDAG

end ProbabilitySpace

section MeasurabilityAndIndependence

variable {M K : ℕ} {d : Fin M → ℕ}

private theorem measurable_stackedRootVec :
    Measurable (stackedRootVec (M := M) (K := K) (d := d)) :=
  measurable_fst

private theorem measurable_rootVec (r : Fin M) (hr : r.val < K) :
    Measurable (rootVec (M := M) (K := K) (d := d) r hr) :=
  measurable_pi_iff.mpr fun c =>
    (measurable_pi_apply (⟨⟨r, hr⟩, c⟩ : Σ r : RootIdx M K, Fin (d r.1))).comp measurable_fst

private theorem measurable_noiseVec (j : Fin M) (hj : K ≤ j.val) :
    Measurable (noiseVec (M := M) (K := K) (d := d) j hj) :=
  (measurable_pi_apply (⟨j, hj⟩ : NonRootNode M K)).comp measurable_snd

private theorem measurable_globalNoiseVec :
    Measurable (globalNoiseVec (M := M) (K := K) (d := d)) := by
  refine measurable_pi_iff.mpr fun u => ?_
  by_cases hu : u.1.val < K
  · have heq :
        (fun ω : DAGNoiseSpace M K d => globalNoiseVec ω u) =
          fun ω => ω.1 (⟨⟨u.1, hu⟩, u.2⟩ : Σ r : RootIdx M K, Fin (d r.1)) := by
      funext ω; simp [globalNoiseVec_apply, hu]
    rw [heq]
    exact (measurable_pi_apply (⟨⟨u.1, hu⟩, u.2⟩ : Σ r : RootIdx M K, Fin (d r.1))).comp
      measurable_fst
  · have heq :
        (fun ω : DAGNoiseSpace M K d => globalNoiseVec ω u) =
          fun ω => ω.2 (⟨u.1, Nat.not_lt.mp hu⟩ : NonRootNode M K) u.2 := by
      funext ω; simp [globalNoiseVec_apply, hu]
    rw [heq]
    exact (measurable_pi_apply u.2).comp
      ((measurable_pi_apply (⟨u.1, Nat.not_lt.mp hu⟩ : NonRootNode M K)).comp measurable_snd)

private theorem measurable_nodeVec_aux (G : LinearGaussianDAG M K d) :
    ∀ n : ℕ, ∀ j : Fin M, j.val < n → Measurable (G.nodeVec j) := by
  intro n
  induction n with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero _)
  | succ n ih =>
    intro j hj
    by_cases hjK : j.val < K
    · have heq : G.nodeVec j = rootVec j hjK := funext (G.nodeVec_root hjK)
      rw [heq]; exact measurable_rootVec j hjK
    · have hjK' : K ≤ j.val := Nat.not_lt.mp hjK
      have heq : G.nodeVec j = fun ω =>
          (∑ i ∈ G.parents j, G.edgeMat j i *ᵥ G.nodeVec i ω) + noiseVec j hjK' ω :=
        funext (G.nodeVec_nonroot hjK')
      rw [heq]
      refine Measurable.add ?_ (measurable_noiseVec j hjK')
      refine measurable_pi_iff.mpr fun c => ?_
      simp_rw [Finset.sum_apply]
      refine Finset.measurable_sum (G.parents j) fun i hi => ?_
      have hi_lt : i.val < n :=
        Nat.lt_of_lt_of_le (G.parents_lt hjK' i hi) (Nat.lt_succ_iff.mp hj)
      change Measurable fun ω => ∑ k : Fin (d i), G.edgeMat j i c k * G.nodeVec i ω k
      exact Finset.measurable_sum Finset.univ fun k _ =>
        measurable_const.mul ((measurable_pi_apply k).comp (ih i hi_lt))

theorem LinearGaussianDAG.measurable_nodeVec (G : LinearGaussianDAG M K d) (j : Fin M) :
    Measurable (G.nodeVec j) :=
  measurable_nodeVec_aux G (j.val + 1) j (Nat.lt_succ_self _)

theorem LinearGaussianDAG.measurable_nodeComponent (G : LinearGaussianDAG M K d) :
    Measurable G.nodeComponent :=
  measurable_pi_iff.mpr fun u => (measurable_pi_apply u.2).comp (G.measurable_nodeVec u.1)

theorem LinearGaussianDAG.measurable_blockVec (G : LinearGaussianDAG M K d) {α : Type*}
    (eX : α → Fin M) :
    Measurable (G.blockVec eX) :=
  measurable_pi_iff.mpr fun u => (measurable_pi_apply u.2).comp (G.measurable_nodeVec (eX u.1))

/-- Indexed family of root and non-root noise spaces on `Unit ⊕ NonRootNode M K`. -/
abbrev RootOrNoiseSpace (M K : ℕ) (d : Fin M → ℕ) : Unit ⊕ NonRootNode M K → Type
  | Sum.inl () => StackedRootVec M K d
  | Sum.inr j => Fin (d j.1) → ℂ

/-- Measurable space instance on each component of `RootOrNoiseSpace M K d`. -/
noncomputable scoped instance instMeasurableSpaceRootOrNoiseSpace {M K : ℕ} {d : Fin M → ℕ}
    (u : Unit ⊕ NonRootNode M K) : MeasurableSpace (RootOrNoiseSpace M K d u) :=
  match u with
  | Sum.inl () => inferInstance
  | Sum.inr _ => inferInstance

/-- Coordinate projection selecting either `stackedRootVec` or `noiseVec j`. -/
def rootOrNoiseVec {M K : ℕ} {d : Fin M → ℕ} :
    (u : Unit ⊕ NonRootNode M K) → DAGNoiseSpace M K d → RootOrNoiseSpace M K d u
  | Sum.inl () => stackedRootVec
  | Sum.inr j => noiseVec j.1 j.2

/-- Joint mutual independence of the stacked root vector `V_R` and all non-root additive
noise vectors `{Z_j}_{j ∈ V \ R}` under `G.dagMeasure` (Section II-B). -/
theorem LinearGaussianDAG.iIndepFun_rootAndNoise (G : LinearGaussianDAG M K d) :
    iIndepFun (rootOrNoiseVec (M := M) (K := K) (d := d)) G.dagMeasure := by
  let μR : Measure (StackedRootVec M K d) := properComplexGaussianMeasure 0 G.stackedRootCov
  let νZ : Measure (NonRootNoiseVec M K d) :=
    Measure.pi fun j : NonRootNode M K => properComplexGaussianMeasure 0 (G.noiseCov j.1 j.2)
  have hpi : iIndepFun (fun j : NonRootNode M K => fun z : NonRootNoiseVec M K d => z j) νZ :=
    iIndepFun_pi fun _ => measurable_id.aemeasurable
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let SZ : Finset (NonRootNode M K) := S.preimage Sum.inr (Sum.inr_injective.injOn)
  let A : Set (StackedRootVec M K d) := if Sum.inl () ∈ S then sets (Sum.inl ()) else Set.univ
  let B : Set (NonRootNoiseVec M K d) :=
    ⋂ j ∈ SZ, (fun z : NonRootNoiseVec M K d => z j) ⁻¹' sets (Sum.inr j)
  have hinter :
      (⋂ i ∈ S, rootOrNoiseVec (M := M) (K := K) (d := d) i ⁻¹' sets i) = A ×ˢ B := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, A, B, SZ, Finset.mem_preimage]
    constructor
    · intro hω
      refine ⟨?_, fun j hj => hω (Sum.inr j) hj⟩
      split_ifs with hinl
      · exact hω (Sum.inl ()) hinl
      · trivial
    · rintro ⟨hA, hB⟩ (u | j) hi
      · rcases u with ⟨⟩
        simpa [hi, rootOrNoiseVec, stackedRootVec] using hA
      · exact hB j hi
  have hprod_eq : G.dagMeasure (A ×ˢ B) = μR A * νZ B := by
    rw [LinearGaussianDAG.dagMeasure_def]
    exact Measure.prod_prod A B
  have hB_eq :
      νZ B = ∏ j ∈ SZ, νZ ((fun z : NonRootNoiseVec M K d => z j) ⁻¹' sets (Sum.inr j)) :=
    (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hpi) SZ fun j hj =>
      hsets (Sum.inr j) (Finset.mem_preimage.mp hj)
  have h_inl_meas : ∀ (s : Set (StackedRootVec M K d)),
      G.dagMeasure (Prod.fst ⁻¹' s) = μR s := fun s => by
    have heq : (Prod.fst : DAGNoiseSpace M K d → StackedRootVec M K d) ⁻¹' s =
        s ×ˢ (Set.univ : Set (NonRootNoiseVec M K d)) := by ext ⟨_, _⟩; simp
    rw [heq, LinearGaussianDAG.dagMeasure_def, Measure.prod_prod, measure_univ, mul_one]
  have h_inr_meas : ∀ (j : NonRootNode M K) (s : Set (Fin (d j.1) → ℂ)),
      G.dagMeasure ((noiseVec j.1 j.2) ⁻¹' s) =
        νZ ((fun z : NonRootNoiseVec M K d => z j) ⁻¹' s) := fun j s => by
    have heq : (noiseVec (M := M) (K := K) (d := d) j.1 j.2) ⁻¹' s =
        (Set.univ : Set (StackedRootVec M K d)) ×ˢ
          ((fun z : NonRootNoiseVec M K d => z j) ⁻¹' s) := by
      ext ⟨_, _⟩; simp [noiseVec]
    rw [heq, LinearGaussianDAG.dagMeasure_def, Measure.prod_prod, measure_univ, one_mul]
  have hS_split :
      (∏ i ∈ S, G.dagMeasure (rootOrNoiseVec i ⁻¹' sets i)) =
        (if Sum.inl () ∈ S then G.dagMeasure (Prod.fst ⁻¹' sets (Sum.inl ())) else 1) *
          ∏ j ∈ SZ, G.dagMeasure ((noiseVec j.1 j.2) ⁻¹' sets (Sum.inr j)) := by
    by_cases hinl : Sum.inl () ∈ S
    · simp only [hinl, ↓reduceIte]
      rw [← Finset.mul_prod_erase S _ hinl]
      congr 1
      refine Finset.prod_bij (fun i _ => match i with
        | Sum.inr j => j
        | Sum.inl () => ⟨⟨K, G.hK⟩, le_rfl⟩) ?_ ?_ ?_ ?_
      · intro i hi
        rcases i with ⟨⟩ | j
        · exact absurd hi (Finset.notMem_erase _ _)
        · exact Finset.mem_preimage.mpr (Finset.mem_of_mem_erase hi)
      · intro i₁ hi₁ i₂ hi₂ heq
        rcases i₁ with ⟨⟩ | j₁
        · exact absurd hi₁ (Finset.notMem_erase _ _)
        · rcases i₂ with ⟨⟩ | j₂
          · exact absurd hi₂ (Finset.notMem_erase _ _)
          · exact congrArg Sum.inr heq
      · intro j hj
        exact ⟨Sum.inr j, Finset.mem_erase.mpr ⟨Sum.inr_ne_inl, Finset.mem_preimage.mp hj⟩, rfl⟩
      · intro i hi
        rcases i with ⟨⟩ | j
        · exact absurd hi (Finset.notMem_erase _ _)
        · rfl
    · simp only [hinl, ↓reduceIte, one_mul]
      refine Finset.prod_bij (fun i _ => match i with
        | Sum.inr j => j
        | Sum.inl () => ⟨⟨K, G.hK⟩, le_rfl⟩) ?_ ?_ ?_ ?_
      · intro i hi
        rcases i with ⟨⟩ | j
        · exact absurd hi hinl
        · exact Finset.mem_preimage.mpr hi
      · intro i₁ hi₁ i₂ hi₂ heq
        rcases i₁ with ⟨⟩ | j₁
        · exact absurd hi₁ hinl
        · rcases i₂ with ⟨⟩ | j₂
          · exact absurd hi₂ hinl
          · exact congrArg Sum.inr heq
      · intro j hj
        exact ⟨Sum.inr j, Finset.mem_preimage.mp hj, rfl⟩
      · intro i hi
        rcases i with ⟨⟩ | j
        · exact absurd hi hinl
        · rfl
  rw [hinter, hprod_eq, hB_eq, hS_split]
  congr 1
  · by_cases hinl : Sum.inl () ∈ S
    · simp only [A, hinl, ↓reduceIte, h_inl_meas]
    · simp only [A, hinl, ↓reduceIte, measure_univ]
  · refine Finset.prod_congr rfl fun j _ => (h_inr_meas j (sets (Sum.inr j))).symm

/-- Mutual independence of the additive non-root noise vectors `{Z_j}_{j ∈ V \ R}` under
`G.dagMeasure` (Section II-B). -/
theorem LinearGaussianDAG.iIndepFun_noiseVec (G : LinearGaussianDAG M K d) :
    iIndepFun (fun j : NonRootNode M K => noiseVec (M := M) (K := K) (d := d) j.1 j.2)
      G.dagMeasure :=
  G.iIndepFun_rootAndNoise.precomp Sum.inr_injective

/-- Independence of non-root noise `Z_j` from the stacked root input `V_R`. -/
theorem LinearGaussianDAG.indepFun_noiseVec_stackedRootVec (G : LinearGaussianDAG M K d)
    (j : Fin M) (hj : K ≤ j.val) :
    (noiseVec (M := M) (K := K) (d := d) j hj) ⟂ᵢ[G.dagMeasure]
      (stackedRootVec (M := M) (K := K) (d := d)) :=
  G.iIndepFun_rootAndNoise.indepFun (i := Sum.inr ⟨j, hj⟩) (j := Sum.inl ()) Sum.inr_ne_inl

private noncomputable def evalPrefixNodeVec (G : LinearGaussianDAG M K d) (bound : ℕ)
    (r : StackedRootVec M K d)
    (z : ∀ i : NonRootNode M K, i.1.val < bound → Fin (d i.1) → ℂ)
    (k : Fin M) (hk : k.val < bound) : Fin (d k) → ℂ :=
  if hkK : k.val < K then fun c => r ⟨⟨k, hkK⟩, c⟩
  else
    let hkK' : K ≤ k.val := Nat.not_lt.mp hkK
    (∑ i ∈ (G.parents k).attach,
      G.edgeMat k i.1 *ᵥ
        evalPrefixNodeVec G bound r z i.1 (lt_trans (G.parents_lt hkK' i.1 i.2) hk)) +
      z ⟨k, hkK'⟩ hk
termination_by k.val
decreasing_by
  exact G.parents_lt hkK' i.1 i.2

private theorem evalPrefixNodeVec_eq_nodeVec (G : LinearGaussianDAG M K d) (bound : ℕ)
    (ω : DAGNoiseSpace M K d) :
    ∀ n : ℕ, ∀ (k : Fin M) (hk : k.val < bound), k.val < n →
      evalPrefixNodeVec G bound (stackedRootVec ω)
        (fun i _ => noiseVec i.1 i.2 ω) k hk = G.nodeVec k ω := by
  intro n
  induction n with
  | zero => intro k _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro k hk hlt
    rw [evalPrefixNodeVec]
    by_cases hkK : k.val < K
    · simp only [hkK, ↓reduceDIte, G.nodeVec_root hkK ω]
      ext c
      rfl
    · have hkK' : K ≤ k.val := Nat.not_lt.mp hkK
      simp only [hkK, ↓reduceDIte, G.nodeVec_nonroot hkK' ω]
      congr 1
      rw [← Finset.sum_attach (G.parents k) (fun i => G.edgeMat k i *ᵥ G.nodeVec i ω)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi_lt : i.1.val < n :=
        Nat.lt_of_lt_of_le (G.parents_lt hkK' i.1 i.2) (Nat.lt_succ_iff.mp hlt)
      rw [ih i.1 (lt_trans (G.parents_lt hkK' i.1 i.2) hk) hi_lt]

private theorem measurable_evalPrefixNodeVec (G : LinearGaussianDAG M K d) (bound : ℕ) :
    ∀ n : ℕ, ∀ (k : Fin M) (hk : k.val < bound), k.val < n →
      Measurable (fun p : StackedRootVec M K d ×
          (∀ i : {i : NonRootNode M K // i.1.val < bound}, Fin (d i.1.1) → ℂ) =>
        evalPrefixNodeVec G bound p.1 (fun i hi => p.2 ⟨i, hi⟩) k hk) := by
  intro n
  induction n with
  | zero => intro k _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro k hk hlt
    by_cases hkK : k.val < K
    · have heq :
          (fun p : StackedRootVec M K d ×
              (∀ i : {i : NonRootNode M K // i.1.val < bound}, Fin (d i.1.1) → ℂ) =>
            evalPrefixNodeVec G bound p.1 (fun i hi => p.2 ⟨i, hi⟩) k hk) =
          fun p => fun c => p.1 ⟨⟨k, hkK⟩, c⟩ := by
        funext p
        rw [evalPrefixNodeVec]
        simp only [hkK, ↓reduceDIte]
      rw [heq]
      exact measurable_pi_iff.mpr fun c =>
        (measurable_pi_apply (⟨⟨k, hkK⟩, c⟩ : Σ r : RootIdx M K, Fin (d r.1))).comp measurable_fst
    · have hkK' : K ≤ k.val := Nat.not_lt.mp hkK
      have heq :
          (fun p : StackedRootVec M K d ×
              (∀ i : {i : NonRootNode M K // i.1.val < bound}, Fin (d i.1.1) → ℂ) =>
            evalPrefixNodeVec G bound p.1 (fun i hi => p.2 ⟨i, hi⟩) k hk) =
          fun p => (∑ i ∈ (G.parents k).attach, G.edgeMat k i.1 *ᵥ
            evalPrefixNodeVec G bound p.1 (fun j hj => p.2 ⟨j, hj⟩) i.1
              (lt_trans (G.parents_lt hkK' i.1 i.2) hk)) + p.2 ⟨⟨k, hkK'⟩, hk⟩ := by
        funext p
        rw [evalPrefixNodeVec]
        simp only [hkK, ↓reduceDIte]
      rw [heq]
      refine Measurable.add ?_
        ((measurable_pi_apply (⟨⟨k, hkK'⟩, hk⟩ :
          {i : NonRootNode M K // i.1.val < bound})).comp measurable_snd)
      refine measurable_pi_iff.mpr fun c => ?_
      simp_rw [Finset.sum_apply]
      refine Finset.measurable_sum (G.parents k).attach fun i _ => ?_
      have hi_lt : i.1.val < n :=
        Nat.lt_of_lt_of_le (G.parents_lt hkK' i.1 i.2) (Nat.lt_succ_iff.mp hlt)
      change Measurable fun p : StackedRootVec M K d ×
          (∀ i : {i : NonRootNode M K // i.1.val < bound}, Fin (d i.1.1) → ℂ) =>
        ∑ r : Fin (d i.1), G.edgeMat k i.1 c r *
          evalPrefixNodeVec G bound p.1 (fun j hj => p.2 ⟨j, hj⟩) i.1
            (lt_trans (G.parents_lt hkK' i.1 i.2) hk) r
      exact Finset.measurable_sum Finset.univ fun r _ =>
        measurable_const.mul ((measurable_pi_apply r).comp
          (ih i.1 (lt_trans (G.parents_lt hkK' i.1 i.2) hk) hi_lt))

/-- Independence of non-root noise `Z_j` from all topologically preceding node vectors
`{V_k}_{k < j}` (Remark 1 / Section II-B). -/
theorem LinearGaussianDAG.indepFun_noiseVec_priorNodes (G : LinearGaussianDAG M K d)
    (j : Fin M) (hj : K ≤ j.val) :
    (noiseVec (M := M) (K := K) (d := d) j hj) ⟂ᵢ[G.dagMeasure]
      (fun ω (k : {k : Fin M // k.val < j.val}) => G.nodeVec k.1 ω) := by
  let S : Finset (Unit ⊕ NonRootNode M K) := {Sum.inr ⟨j, hj⟩}
  let T : Finset (Unit ⊕ NonRootNode M K) :=
    insert (Sum.inl ()) ((Finset.univ.filter fun i : NonRootNode M K => i.1.val < j.val).image
      Sum.inr)
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_singleton_left]
    simp only [T, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Sum.inr.injEq, not_or, not_exists, not_and]
    refine ⟨Sum.inr_ne_inl, fun i hi heq => ?_⟩
    rw [heq] at hi
    exact lt_irrefl _ hi
  have hmeas_elem : ∀ u : Unit ⊕ NonRootNode M K,
      Measurable (rootOrNoiseVec (M := M) (K := K) (d := d) u)
    | Sum.inl () => measurable_stackedRootVec
    | Sum.inr i => measurable_noiseVec i.1 i.2
  have hind := G.iIndepFun_rootAndNoise.indepFun_finset S T hdisj hmeas_elem
  let φ : (∀ u : ↥S, RootOrNoiseSpace M K d u.1) → Fin (d j) → ℂ :=
    fun f => f ⟨Sum.inr ⟨j, hj⟩, Finset.mem_singleton_self _⟩
  let ψ : (∀ u : ↥T, RootOrNoiseSpace M K d u.1) →
      ∀ k : {k : Fin M // k.val < j.val}, Fin (d k.1) → ℂ :=
    fun g k =>
      let r : StackedRootVec M K d := g ⟨Sum.inl (), Finset.mem_insert_self _ _⟩
      let z : ∀ i : NonRootNode M K, i.1.val < j.val → Fin (d i.1) → ℂ := fun i hi =>
        g ⟨Sum.inr i, Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)⟩
      evalPrefixNodeVec G j.val r z k.1 k.2
  have hφ : Measurable φ :=
    measurable_pi_apply (⟨Sum.inr ⟨j, hj⟩, Finset.mem_singleton_self _⟩ : ↥S)
  have hψ : Measurable ψ := by
    refine measurable_pi_iff.mpr fun k => ?_
    let proj : (∀ u : ↥T, RootOrNoiseSpace M K d u.1) →
        StackedRootVec M K d ×
          (∀ i : {i : NonRootNode M K // i.1.val < j.val}, Fin (d i.1.1) → ℂ) := fun g =>
      (g ⟨Sum.inl (), Finset.mem_insert_self _ _⟩,
       fun i => g ⟨Sum.inr i.1, Finset.mem_insert_of_mem
         (Finset.mem_image.mpr ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)⟩)
    have hproj : Measurable proj :=
      (measurable_pi_apply (⟨Sum.inl (), Finset.mem_insert_self _ _⟩ : ↥T)).prodMk
        (measurable_pi_iff.mpr fun i => measurable_pi_apply
          (⟨Sum.inr i.1, Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨i.1, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, i.2⟩, rfl⟩)⟩ : ↥T))
    exact (measurable_evalPrefixNodeVec G j.val (k.1.val + 1) k.1 k.2 (Nat.lt_succ_self _)).comp
      hproj
  have hcomp := hind.comp hφ hψ
  refine hcomp.congr (ae_of_all _ fun _ => rfl) (ae_of_all _ fun ω => ?_)
  ext k c
  exact congrFun (evalPrefixNodeVec_eq_nodeVec G j.val ω (k.1.val + 1) k.1 k.2 (Nat.lt_succ_self _))
    c

end MeasurabilityAndIndependence

section ComplexGaussianLawAndMoments

variable {M K : ℕ} {d : Fin M → ℕ}

private theorem dotProduct_globalNoiseCov_mulVec (G : LinearGaussianDAG M K d)
    (z : LinearGaussianDAG.NodeIdx d → ℂ) :
    star z ⬝ᵥ G.globalNoiseCov *ᵥ z =
      star (fun u : Σ r : RootIdx M K, Fin (d r.1) => z ⟨u.1.1, u.2⟩) ⬝ᵥ
        G.stackedRootCov *ᵥ (fun u : Σ r : RootIdx M K, Fin (d r.1) => z ⟨u.1.1, u.2⟩) +
      ∑ j : NonRootNode M K,
        star (fun c => z ⟨j.1, c⟩) ⬝ᵥ G.noiseCov j.1 j.2 *ᵥ (fun c => z ⟨j.1, c⟩) := by
  have hsplit :
      (∑ j : Fin M, ∑ c : Fin (d j),
        star (z ⟨j, c⟩) * (G.globalNoiseCov *ᵥ z) ⟨j, c⟩) =
      (∑ r : RootIdx M K, ∑ c : Fin (d r.1),
        star (z ⟨r.1, c⟩) * (G.globalNoiseCov *ᵥ z) ⟨r.1, c⟩) +
      (∑ j : NonRootNode M K, ∑ c : Fin (d j.1),
        star (z ⟨j.1, c⟩) * (G.globalNoiseCov *ᵥ z) ⟨j.1, c⟩) := by
    conv_rhs =>
      rw [← Finset.sum_subtype (p := fun j : Fin M => j.val < K)
            (Finset.univ.filter (fun j : Fin M => j.val < K))
            (fun _ => by simp)
            (fun j => ∑ c : Fin (d j), star (z ⟨j, c⟩) * (G.globalNoiseCov *ᵥ z) ⟨j, c⟩),
          ← Finset.sum_subtype (p := fun j : Fin M => K ≤ j.val)
            (Finset.univ.filter (fun j : Fin M => K ≤ j.val))
            (fun _ => by simp)
            (fun j => ∑ c : Fin (d j), star (z ⟨j, c⟩) * (G.globalNoiseCov *ᵥ z) ⟨j, c⟩)]
    have hcomp :
        Finset.univ.filter (fun j : Fin M => K ≤ j.val) =
          Finset.univ.filter (fun j : Fin M => ¬ j.val < K) := by
      ext j; simp
    rw [hcomp, Finset.sum_filter_add_sum_filter_not]
  have hroot :
      (∑ r : RootIdx M K, ∑ c : Fin (d r.1),
        star (z ⟨r.1, c⟩) * (G.globalNoiseCov *ᵥ z) ⟨r.1, c⟩) =
      star (fun u : Σ r : RootIdx M K, Fin (d r.1) => z ⟨u.1.1, u.2⟩) ⬝ᵥ
        G.stackedRootCov *ᵥ (fun u : Σ r : RootIdx M K, Fin (d r.1) => z ⟨u.1.1, u.2⟩) := by
    simp only [dotProduct, Fintype.sum_sigma, Pi.star_apply, Matrix.mulVec,
      LinearGaussianDAG.globalNoiseCov_apply, LinearGaussianDAG.stackedRootCov_apply]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
    congr 1
    simp only [r.2, ↓reduceDIte]
    have hsub :
        (∑ j ∈ Finset.univ.filter (fun j : Fin M => j.val < K), ∑ c' : Fin (d j),
          (if hj : j.val < K then G.rootCov r.1 j r.2 hj c c' else 0) * z ⟨j, c'⟩) =
        ∑ a : RootIdx M K, ∑ c' : Fin (d a.1), G.rootCov r.1 a.1 r.2 a.2 c c' * z ⟨a.1, c'⟩ := by
      rw [Finset.sum_subtype (p := fun j : Fin M => j.val < K)
        (Finset.univ.filter (fun j : Fin M => j.val < K)) (fun _ => by simp)
        (fun j => ∑ c' : Fin (d j),
          (if hj : j.val < K then G.rootCov r.1 j r.2 hj c c' else 0) * z ⟨j, c'⟩)]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [a.2]
    rw [← hsub]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp [hj]
  have hnoise : ∀ j : NonRootNode M K,
      (∑ c : Fin (d j.1), star (z ⟨j.1, c⟩) * (G.globalNoiseCov *ᵥ z) ⟨j.1, c⟩) =
      star (fun c => z ⟨j.1, c⟩) ⬝ᵥ G.noiseCov j.1 j.2 *ᵥ (fun c => z ⟨j.1, c⟩) := by
    intro j
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    have hj_not_lt : ¬ j.1.val < K := Nat.not_lt.mpr j.2
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma,
      LinearGaussianDAG.globalNoiseCov_apply, hj_not_lt, ↓reduceDIte]
    rw [Finset.sum_eq_single j.1]
    · simp
    · intro i _ hij; have hji : j.1 ≠ i := Ne.symm hij; simp [hji]
    · intro hm; exact absurd (Finset.mem_univ j.1) hm
  calc
    star z ⬝ᵥ G.globalNoiseCov *ᵥ z
        = ∑ j : Fin M, ∑ c : Fin (d j), star (z ⟨j, c⟩) * (G.globalNoiseCov *ᵥ z) ⟨j, c⟩ := by
          simp only [dotProduct, Fintype.sum_sigma, Pi.star_apply]
    _ = _ := hsplit
    _ = _ := by rw [hroot]; congr 1; exact Finset.sum_congr rfl fun j _ => hnoise j

/-- Sufficient blockwise condition for `globalNoiseCov.PosSemidef`: `Σ_R ⪰ 0` and every
non-root noise covariance `Σ_j ⪰ 0`. -/
theorem LinearGaussianDAG.globalNoiseCov_posSemidef_of_blocks (G : LinearGaussianDAG M K d)
    (hroot : G.stackedRootCov.PosSemidef)
    (hnoise : ∀ (j : Fin M) (hj : K ≤ j.val), (G.noiseCov j hj).PosSemidef) :
    G.globalNoiseCov.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg G.globalNoiseCov_isHermitian fun z => ?_
  rw [dotProduct_globalNoiseCov_mulVec]
  refine add_nonneg (hroot.dotProduct_mulVec_nonneg _) (Finset.sum_nonneg fun j _ => ?_)
  exact (hnoise j.1 j.2).dotProduct_mulVec_nonneg _

private theorem dotProduct_complexGaussianRealCovariance {ι : Type*} [Fintype ι]
    (C : Matrix ι ι ℂ) (z : ι → ℂ) :
    (complexToRealEuclidean ι z) ⬝ᵥ
        (complexGaussianRealCovariance C *ᵥ complexToRealEuclidean ι z) =
      (2⁻¹ : ℝ) * (star z ⬝ᵥ C *ᵥ z).re := by
  classical
  rw [complexGaussianRealCovariance_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  have h1 :
      inner ℝ (complexToRealEuclidean ι z) (complexToRealEuclidean ι (C *ᵥ z)) =
        (star z ⬝ᵥ C *ᵥ z).re :=
    TauCeti.inner_complexToRealEuclidean ι z (C *ᵥ z)
  rw [TauCeti.complexToRealEuclidean_mulVec, EuclideanSpace.inner_eq_star_dotProduct] at h1
  simpa [TauCeti.ofLp_complexToRealEuclidean, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    dotProduct_comm] using h1

/-- Exact complex Gaussian law `Z ~ CN(0, Σ_noise)` of the global noise vector
`globalNoiseVec` under `G.dagMeasure`. -/
theorem LinearGaussianDAG.hasLaw_globalNoiseVec (G : LinearGaussianDAG M K d)
    (hroot : G.stackedRootCov.PosSemidef)
    (hnoise : ∀ (j : Fin M) (hj : K ≤ j.val), (G.noiseCov j hj).PosSemidef) :
    HasLaw (globalNoiseVec (M := M) (K := K) (d := d))
      (properComplexGaussianMeasure 0 G.globalNoiseCov) G.dagMeasure := by
  refine ⟨measurable_globalNoiseVec.aemeasurable, ?_⟩
  let e := complexToRealEuclidean (LinearGaussianDAG.NodeIdx d)
  let eR := complexToRealEuclidean (Σ r : RootIdx M K, Fin (d r.1))
  let eJ := fun j : NonRootNode M K => complexToRealEuclidean (Fin (d j.1))
  have hGnoise : G.globalNoiseCov.PosSemidef := G.globalNoiseCov_posSemidef_of_blocks hroot hnoise
  have h_real :
      G.dagMeasure.map (fun ω => e (globalNoiseVec ω)) =
        multivariateGaussian 0 (complexGaussianRealCovariance G.globalNoiseCov) := by
    have hm1 : AEMeasurable (fun ω => e (globalNoiseVec ω)) G.dagMeasure :=
      (e.continuous.measurable.comp measurable_globalNoiseVec).aemeasurable
    have : IsProbabilityMeasure (G.dagMeasure.map (fun ω => e (globalNoiseVec ω))) :=
      (Measure.isProbabilityMeasure_map_iff hm1).mpr inferInstance
    refine Measure.ext_of_charFun (funext fun t => ?_)
    let z : LinearGaussianDAG.NodeIdx d → ℂ := e.symm t
    have ht : t = e z := (e.apply_symm_apply t).symm
    let zR : StackedRootVec M K d := fun u => z ⟨u.1.1, u.2⟩
    let zJ : ∀ j : NonRootNode M K, Fin (d j.1) → ℂ := fun j c => z ⟨j.1, c⟩
    rw [ht, charFun_apply, integral_map hm1 (Continuous.aestronglyMeasurable (by fun_prop))]
    have hexp : ∀ ω : DAGNoiseSpace M K d,
        Complex.exp ((inner ℝ (e (globalNoiseVec ω)) (e z) : ℂ) * Complex.I) =
          Complex.exp ((inner ℝ (eR ω.1) (eR zR) : ℂ) * Complex.I) *
          ∏ j : NonRootNode M K,
            Complex.exp ((inner ℝ (eJ j (ω.2 j)) (eJ j (zJ j)) : ℂ) * Complex.I) := by
      intro ω
      have hdot :
          star (globalNoiseVec (M := M) (K := K) (d := d) ω) ⬝ᵥ z =
            star ω.1 ⬝ᵥ zR + ∑ j : NonRootNode M K, star (ω.2 j) ⬝ᵥ zJ j := by
        simp only [dotProduct, Fintype.sum_sigma, Pi.star_apply, zR, zJ]
        have hsplit :
            (∑ j : Fin M, ∑ c : Fin (d j), star (globalNoiseVec ω ⟨j, c⟩) * z ⟨j, c⟩) =
              (∑ r : RootIdx M K, ∑ c : Fin (d r.1), star (ω.1 ⟨r, c⟩) * z ⟨r.1, c⟩) +
              (∑ j : NonRootNode M K, ∑ c : Fin (d j.1), star (ω.2 j c) * z ⟨j.1, c⟩) := by
          conv_lhs =>
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin M => j.val < K)
              (fun j => ∑ c : Fin (d j), star (globalNoiseVec ω ⟨j, c⟩) * z ⟨j, c⟩)]
          congr 1
          · rw [Finset.sum_subtype (p := fun j : Fin M => j.val < K)
              (Finset.univ.filter (fun j : Fin M => j.val < K)) (fun _ => by simp)
              (fun j => ∑ c : Fin (d j), star (globalNoiseVec ω ⟨j, c⟩) * z ⟨j, c⟩)]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
            simp [globalNoiseVec_apply, r.2]
          · have hcomp :
                Finset.univ.filter (fun j : Fin M => ¬ j.val < K) =
                  Finset.univ.filter (fun j : Fin M => K ≤ j.val) := by ext j; simp
            rw [hcomp, Finset.sum_subtype (p := fun j : Fin M => K ≤ j.val)
              (Finset.univ.filter (fun j : Fin M => K ≤ j.val)) (fun _ => by simp)
              (fun j => ∑ c : Fin (d j), star (globalNoiseVec ω ⟨j, c⟩) * z ⟨j, c⟩)]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_
            simp [globalNoiseVec_apply, Nat.not_lt.mpr j.2]
        exact hsplit
      have hinner :
          inner ℝ (e (globalNoiseVec ω)) (e z) =
            inner ℝ (eR ω.1) (eR zR) +
              ∑ j : NonRootNode M K, inner ℝ (eJ j (ω.2 j)) (eJ j (zJ j)) := by
        rw [TauCeti.inner_complexToRealEuclidean, TauCeti.inner_complexToRealEuclidean]
        dsimp only [eJ]
        simp_rw [TauCeti.inner_complexToRealEuclidean]
        rw [hdot, Complex.add_re, Complex.re_sum]
      rw [hinner, Complex.ofReal_add, Complex.ofReal_sum, add_mul, Finset.sum_mul,
        Complex.exp_add, Complex.exp_sum]
    simp_rw [hexp]
    rw [LinearGaussianDAG.dagMeasure_def,
      MeasureTheory.integral_prod_mul
        (fun x : StackedRootVec M K d =>
          Complex.exp ((inner ℝ (eR x) (eR zR) : ℂ) * Complex.I))
        (fun y : NonRootNoiseVec M K d =>
          ∏ j : NonRootNode M K,
            Complex.exp ((inner ℝ (eJ j (y j)) (eJ j (zJ j)) : ℂ) * Complex.I)),
      MeasureTheory.integral_fintype_prod_eq_prod
        (fun j (v : Fin (d j.1) → ℂ) =>
          Complex.exp ((inner ℝ (eJ j v) (eJ j (zJ j)) : ℂ) * Complex.I))]
    have hcharR :
        (∫ x : StackedRootVec M K d,
            Complex.exp ((inner ℝ (eR x) (eR zR) : ℂ) * Complex.I)
            ∂properComplexGaussianMeasure 0 G.stackedRootCov) =
          Complex.exp (-(((eR zR ⬝ᵥ complexGaussianRealCovariance G.stackedRootCov *ᵥ eR zR : ℝ) :
            ℂ) / 2)) := by
      have hmap :
          (∫ x : StackedRootVec M K d,
              Complex.exp ((inner ℝ (eR x) (eR zR) : ℂ) * Complex.I)
              ∂properComplexGaussianMeasure 0 G.stackedRootCov) =
            charFun (multivariateGaussian 0 (complexGaussianRealCovariance G.stackedRootCov))
              (eR zR) := by
        rw [charFun_apply, ← map_zero eR, ← map_complexToRealEuclidean_properComplexGaussianMeasure,
          integral_map eR.continuous.measurable.aemeasurable
            (Continuous.aestronglyMeasurable (by fun_prop))]
      rw [hmap, charFun_multivariateGaussian ((posSemidef_complexGaussianRealCovariance_iff _).mpr
        hroot)]
      simp
    have hcharJ : ∀ j : NonRootNode M K,
        (∫ x : Fin (d j.1) → ℂ,
            Complex.exp ((inner ℝ (eJ j x) (eJ j (zJ j)) : ℂ) * Complex.I)
            ∂properComplexGaussianMeasure 0 (G.noiseCov j.1 j.2)) =
          Complex.exp (-(((eJ j (zJ j) ⬝ᵥ
            complexGaussianRealCovariance (G.noiseCov j.1 j.2) *ᵥ eJ j (zJ j) : ℝ) : ℂ) / 2)) := by
      intro j
      have hmap :
          (∫ x : Fin (d j.1) → ℂ,
              Complex.exp ((inner ℝ (eJ j x) (eJ j (zJ j)) : ℂ) * Complex.I)
              ∂properComplexGaussianMeasure 0 (G.noiseCov j.1 j.2)) =
            charFun (multivariateGaussian 0 (complexGaussianRealCovariance (G.noiseCov j.1 j.2)))
              (eJ j (zJ j)) := by
        rw [charFun_apply, ← map_zero (eJ j),
          ← map_complexToRealEuclidean_properComplexGaussianMeasure,
          integral_map (eJ j).continuous.measurable.aemeasurable
            (Continuous.aestronglyMeasurable (by fun_prop))]
      rw [hmap, charFun_multivariateGaussian ((posSemidef_complexGaussianRealCovariance_iff _).mpr
        (hnoise j.1 j.2))]
      simp
    rw [hcharR]
    simp_rw [hcharJ]
    rw [← Complex.exp_sum, ← Complex.exp_add,
      charFun_multivariateGaussian ((posSemidef_complexGaussianRealCovariance_iff _).mpr hGnoise)]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    congr 1
    dsimp only [eR, eJ]
    rw [dotProduct_complexGaussianRealCovariance G.globalNoiseCov z,
      dotProduct_complexGaussianRealCovariance G.stackedRootCov zR]
    simp_rw [dotProduct_complexGaussianRealCovariance]
    rw [dotProduct_globalNoiseCov_mulVec G z, Complex.add_re, Complex.re_sum]
    dsimp only [zR, zJ]
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sum, mul_add,
      Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.sum_div]
    ring
  have he_map : G.dagMeasure.map globalNoiseVec =
      (G.dagMeasure.map (fun ω => e (globalNoiseVec ω))).map e.symm := by
    have hm_comp : Measurable (fun ω : DAGNoiseSpace M K d => e (globalNoiseVec ω)) :=
      e.continuous.measurable.comp (measurable_globalNoiseVec (M := M) (K := K) (d := d))
    rw [Measure.map_map e.symm.continuous.measurable hm_comp]
    congr 1
    funext ω
    exact (e.symm_apply_apply (globalNoiseVec ω)).symm
  rw [he_map, h_real]
  dsimp [e]
  rw [← map_zero (complexToRealEuclidean _), ← properComplexGaussianMeasure_def]

/-- Exact proper complex Gaussian law `V ~ CN(0, K_V)` of the global node vector
`G.nodeComponent` under `G.dagMeasure`. -/
theorem LinearGaussianDAG.hasLaw_nodeComponent (G : LinearGaussianDAG M K d)
    (hroot : G.stackedRootCov.PosSemidef)
    (hnoise : ∀ (j : Fin M) (hj : K ≤ j.val), (G.noiseCov j hj).PosSemidef) :
    HasLaw G.nodeComponent (properComplexGaussianMeasure 0 G.globalCov) G.dagMeasure := by
  have hZ := G.hasLaw_globalNoiseVec hroot hnoise
  have hGnoise : G.globalNoiseCov.PosSemidef := G.globalNoiseCov_posSemidef_of_blocks hroot hnoise
  have haff := hZ.affine_properComplexGaussianMeasure hGnoise (1 - G.globalEdgeMat)⁻¹ 0
  have hL : (fun ω => (1 - G.globalEdgeMat)⁻¹ *ᵥ globalNoiseVec ω + 0) = G.nodeComponent := by
    funext ω; rw [add_zero, ← G.nodeComponent_eq_inv_mulVec_globalNoiseVec ω]
  rw [hL, Matrix.mulVec_zero, add_zero, ← G.globalCov_eq_inv_mul_noiseCov_mul_conjTranspose] at haff
  exact haff

/-- Exact proper complex Gaussian law `V_S ~ CN(0, Σ_{S,S})` of any extracted block vector
`G.blockVec eS` under `G.dagMeasure` (Section III-A). -/
theorem LinearGaussianDAG.hasLaw_blockVec (G : LinearGaussianDAG M K d)
    (hroot : G.stackedRootCov.PosSemidef)
    (hnoise : ∀ (j : Fin M) (hj : K ≤ j.val), (G.noiseCov j hj).PosSemidef)
    {α : Type*} [Fintype α] [DecidableEq α] (eS : α → Fin M) :
    HasLaw (G.blockVec eS) (properComplexGaussianMeasure 0 (G.blockExtract eS eS))
      G.dagMeasure := by
  have hV := G.hasLaw_nodeComponent hroot hnoise
  have hK : G.globalCov.PosSemidef :=
    G.globalCov_posSemidef (G.globalNoiseCov_posSemidef_of_blocks hroot hnoise)
  have hcomp := hV.comp_properComplexGaussianMeasure hK
    (fun u : Σ a : α, Fin (d (eS a)) => ⟨eS u.1, u.2⟩)
  have hfun : (fun ω => G.nodeComponent ω ∘ fun u : Σ a : α, Fin (d (eS a)) => ⟨eS u.1, u.2⟩) =
      G.blockVec eS := by
    funext ω u; rfl
  rw [hfun, ← LinearGaussianDAG.blockExtract_eq_submatrix] at hcomp
  exact hcomp

private theorem integral_eval_mul_eval_multivariateGaussian {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C : Matrix κ κ ℝ} (hC : C.PosSemidef) (a b : κ) :
    ∫ x : EuclideanSpace ℝ κ, x a * x b ∂(multivariateGaussian 0 C) = C a b := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ κ) C
  have hgauss : HasGaussianLaw (id : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) μ :=
    ⟨measurable_id.aemeasurable, by
      simpa [Measure.map_id] using (inferInstance : IsGaussian μ)⟩
  have hmem : MemLp id 2 μ := hgauss.memLp (by simp)
  have hma : MemLp (fun x : EuclideanSpace ℝ κ => x a) 2 μ := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' hmem
  have hmb : MemLp (fun x : EuclideanSpace ℝ κ => x b) 2 μ := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp' hmem
  have hcov := covariance_eval_multivariateGaussian hC (μ := (0 : EuclideanSpace ℝ κ)) a b
  rw [covariance_eq_sub hma hmb, integral_eval_multivariateGaussian,
    integral_eval_multivariateGaussian] at hcov
  simpa using hcov

/-- Second-moment matrix identity `E[Z_i Z_j*] = S_{ij}` for a centered proper complex
Gaussian vector `Z ~ CN(0, S)`. -/
theorem integral_mul_star_of_hasLaw_properComplexGaussian {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    {Z : Ω → ι → ℂ} {S : Matrix ι ι ℂ} (hS : S.PosSemidef)
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 S) P) (i j : ι) :
    ∫ ω, Z ω i * star (Z ω j) ∂P = S i j := by
  let X : Ω → EuclideanSpace ℝ (ι ⊕ ι) := fun ω => complexToRealEuclidean ι (Z ω)
  have hX : HasLaw X (multivariateGaussian 0 (complexGaussianRealCovariance S)) P := by
    simpa [map_zero] using hZ.complexToRealEuclidean_properComplexGaussianMeasure
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι)) (complexGaussianRealCovariance S)
  have hC : (complexGaussianRealCovariance S).PosSemidef :=
    (posSemidef_complexGaussianRealCovariance_iff S).mpr hS
  have hgauss : HasGaussianLaw (id : EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ (ι ⊕ ι)) μ :=
    ⟨measurable_id.aemeasurable, by
      simpa [Measure.map_id] using (inferInstance : IsGaussian μ)⟩
  have hmem : MemLp id 2 μ := hgauss.memLp (by simp)
  have hmem_coord : ∀ a : ι ⊕ ι, MemLp (fun x : EuclideanSpace ℝ (ι ⊕ ι) => x a) 2 μ :=
    fun a => by simpa using (EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' hmem
  have hint_prod : ∀ a b : ι ⊕ ι, Integrable (fun ω => X ω a * X ω b) P := by
    intro a b
    have hint_μ : Integrable (fun x : EuclideanSpace ℝ (ι ⊕ ι) => x a * x b) μ :=
      (hmem_coord a).integrable_mul (hmem_coord b)
    have hint_map : Integrable (fun x : EuclideanSpace ℝ (ι ⊕ ι) => x a * x b) (P.map X) := by
      rw [hX.map_eq]; exact hint_μ
    exact (integrable_map_measure hint_map.aestronglyMeasurable hX.aemeasurable).mp hint_map
  have hint_eq : ∀ a b : ι ⊕ ι,
      ∫ ω, X ω a * X ω b ∂P = complexGaussianRealCovariance S a b := by
    intro a b
    have hcont : Continuous (fun x : EuclideanSpace ℝ (ι ⊕ ι) => x a * x b) :=
      (EuclideanSpace.proj a).continuous.mul (EuclideanSpace.proj b).continuous
    rw [← integral_eval_mul_eval_multivariateGaussian hC a b, ← hX.map_eq,
      integral_map hX.aemeasurable hcont.aestronglyMeasurable]
  have hdecomp : ∀ ω : Ω,
      Z ω i * star (Z ω j) =
        (((X ω (Sum.inl i) * X ω (Sum.inl j) + X ω (Sum.inr i) * X ω (Sum.inr j) : ℝ) : ℂ)) +
          (((X ω (Sum.inr i) * X ω (Sum.inl j) -
            X ω (Sum.inl i) * X ω (Sum.inr j) : ℝ) : ℂ)) * Complex.I := by
    intro ω
    have hre_i : (Z ω i).re = X ω (Sum.inl i) := by
      simp [X, TauCeti.complexToRealEuclidean_apply]
    have him_i : (Z ω i).im = X ω (Sum.inr i) := by
      simp [X, TauCeti.complexToRealEuclidean_apply]
    have hre_j : (Z ω j).re = X ω (Sum.inl j) := by
      simp [X, TauCeti.complexToRealEuclidean_apply]
    have him_j : (Z ω j).im = X ω (Sum.inr j) := by
      simp [X, TauCeti.complexToRealEuclidean_apply]
    apply Complex.ext
    · simp [hre_i, him_i, hre_j, him_j]
    · simp [hre_i, him_i, hre_j, him_j]; ring
  simp_rw [hdecomp]
  have hi1 : Integrable (fun ω =>
      ((X ω (Sum.inl i) * X ω (Sum.inl j) + X ω (Sum.inr i) * X ω (Sum.inr j) : ℝ) : ℂ)) P :=
    Complex.ofRealCLM.integrable_comp ((hint_prod _ _).add (hint_prod _ _))
  have hi2 : Integrable (fun ω =>
      ((X ω (Sum.inr i) * X ω (Sum.inl j) - X ω (Sum.inl i) * X ω (Sum.inr j) : ℝ) : ℂ) *
        Complex.I) P :=
    (Complex.ofRealCLM.integrable_comp ((hint_prod _ _).sub (hint_prod _ _))).mul_const Complex.I
  have h_re_int :
      (∫ ω,
        ((X ω (Sum.inl i) * X ω (Sum.inl j) + X ω (Sum.inr i) * X ω (Sum.inr j) : ℝ) : ℂ) ∂P) =
      (((∫ ω, (X ω (Sum.inl i) * X ω (Sum.inl j) + X ω (Sum.inr i) * X ω (Sum.inr j)) ∂P : ℝ)) :
        ℂ) :=
    Complex.ofRealCLM.integral_comp_comm
      (φ := fun ω => X ω (Sum.inl i) * X ω (Sum.inl j) + X ω (Sum.inr i) * X ω (Sum.inr j))
      ((hint_prod _ _).add (hint_prod _ _))
  have h_im_int :
      (∫ ω,
        ((X ω (Sum.inr i) * X ω (Sum.inl j) - X ω (Sum.inl i) * X ω (Sum.inr j) : ℝ) : ℂ) ∂P) =
      (((∫ ω, (X ω (Sum.inr i) * X ω (Sum.inl j) - X ω (Sum.inl i) * X ω (Sum.inr j)) ∂P : ℝ)) :
        ℂ) :=
    Complex.ofRealCLM.integral_comp_comm
      (φ := fun ω => X ω (Sum.inr i) * X ω (Sum.inl j) - X ω (Sum.inl i) * X ω (Sum.inr j))
      ((hint_prod _ _).sub (hint_prod _ _))
  rw [integral_add hi1 hi2, integral_mul_const, h_re_int, h_im_int,
    integral_add (hint_prod _ _) (hint_prod _ _),
    integral_sub (hint_prod _ _) (hint_prod _ _),
    hint_eq, hint_eq, hint_eq, hint_eq,
    complexGaussianRealCovariance_inl_inl, complexGaussianRealCovariance_inr_inr,
    complexGaussianRealCovariance_inr_inl, complexGaussianRealCovariance_inl_inr]
  apply Complex.ext
  · simp
  · simp; ring

/-- Entrywise second-moment identity `E[V_j(r) V_k(s)*] = K_{jk}(r, s)` on `NodeIdx d`. -/
theorem LinearGaussianDAG.integral_nodeComponent_mul_star (G : LinearGaussianDAG M K d)
    (hroot : G.stackedRootCov.PosSemidef)
    (hnoise : ∀ (j : Fin M) (hj : K ≤ j.val), (G.noiseCov j hj).PosSemidef)
    (u v : NodeIdx d) :
    ∫ ω, G.nodeComponent ω u * star (G.nodeComponent ω v) ∂G.dagMeasure = G.globalCov u v :=
  integral_mul_star_of_hasLaw_properComplexGaussian
    (G.globalCov_posSemidef (G.globalNoiseCov_posSemidef_of_blocks hroot hnoise))
    (G.hasLaw_nodeComponent hroot hnoise) u v

/-- Second-moment identity `E[V_j(r) V_k(s)*] = K_{jk}(r, s)` justifying the `K`-recursion `(4)`
(Remark 1 `rem:krec_proof`). -/
theorem LinearGaussianDAG.integral_nodeVec_mul_star_eq_kBlock (G : LinearGaussianDAG M K d)
    (hroot : G.stackedRootCov.PosSemidef)
    (hnoise : ∀ (j : Fin M) (hj : K ≤ j.val), (G.noiseCov j hj).PosSemidef)
    (j k : Fin M) (r : Fin (d j)) (s : Fin (d k)) :
    ∫ ω, G.nodeVec j ω r * star (G.nodeVec k ω s) ∂G.dagMeasure = G.kBlock j k r s := by
  rw [← G.globalCov_apply ⟨j, r⟩ ⟨k, s⟩]
  exact G.integral_nodeComponent_mul_star hroot hnoise ⟨j, r⟩ ⟨k, s⟩

end ComplexGaussianLawAndMoments

section MMSEResidual

variable {M K : ℕ} {d : Fin M → ℕ}

/-- Linear MMSE residual `V_A - Σ_{AX} Σ_{XX}⁻¹ V_X` (Proposition 1 part `(a)`). -/
noncomputable def LinearGaussianDAG.mmseResidual (G : LinearGaussianDAG M K d) {α ξ : Type*}
    [Fintype ξ] [DecidableEq ξ] (eA : α → Fin M) (eX : ξ → Fin M)
    (ω : DAGNoiseSpace M K d) : (Σ a : α, Fin (d (eA a))) → ℂ :=
  G.blockVec eA ω - (G.blockExtract eA eX * (G.blockExtract eX eX)⁻¹) *ᵥ G.blockVec eX ω

theorem LinearGaussianDAG.mmseResidual_def (G : LinearGaussianDAG M K d) {α ξ : Type*}
    [Fintype ξ] [DecidableEq ξ] (eA : α → Fin M) (eX : ξ → Fin M) :
    G.mmseResidual eA eX = fun ω =>
      G.blockVec eA ω - (G.blockExtract eA eX * (G.blockExtract eX eX)⁻¹) *ᵥ G.blockVec eX ω :=
  (rfl)

private theorem hasLaw_blockVec_sum (G : LinearGaussianDAG M K d)
    (hroot : G.stackedRootCov.PosSemidef)
    (hnoise : ∀ (j : Fin M) (hj : K ≤ j.val), (G.noiseCov j hj).PosSemidef)
    {α ξ : Type*} [Fintype α] [Fintype ξ] [DecidableEq α] [DecidableEq ξ]
    (eA : α → Fin M) (eX : ξ → Fin M) :
    HasLaw
      (fun ω => G.blockVec (Sum.elim eA eX) ω ∘ (LinearGaussianDAG.sigmaSumEquiv eA eX).symm)
      (properComplexGaussianMeasure 0
        (Matrix.fromBlocks (G.blockExtract eA eA) (G.blockExtract eA eX)
          (G.blockExtract eX eA) (G.blockExtract eX eX))) G.dagMeasure := by
  have hS : (G.blockExtract (Sum.elim eA eX) (Sum.elim eA eX)).PosSemidef := by
    rw [LinearGaussianDAG.blockExtract_eq_submatrix]
    exact (G.globalCov_posSemidef (G.globalNoiseCov_posSemidef_of_blocks hroot hnoise)).submatrix _
  have hlaw :=
    (G.hasLaw_blockVec hroot hnoise (Sum.elim eA eX)).comp_properComplexGaussianMeasure hS
      (LinearGaussianDAG.sigmaSumEquiv eA eX).symm
  simpa [G.blockExtract_sum_eq_fromBlocks eA eX] using hlaw

/-- Independence of the MMSE residual `V_A - Σ_{AX} Σ_{XX}⁻¹ V_X` from `V_X`
(Proposition 1 part `(a)`, `prop:cmi_schur`). -/
theorem LinearGaussianDAG.indepFun_mmseResidual_blockVec (G : LinearGaussianDAG M K d)
    (hroot : G.stackedRootCov.PosSemidef)
    (hnoise : ∀ (j : Fin M) (hj : K ≤ j.val), (G.noiseCov j hj).PosSemidef)
    {α ξ : Type*} [Finite α] [Fintype ξ] [DecidableEq ξ]
    {eA : α → Fin M} {eX : ξ → Fin M}
    (hAX : (G.blockExtract (Sum.elim eA eX) (Sum.elim eA eX)).PosDef) :
    G.mmseResidual eA eX ⟂ᵢ[G.dagMeasure] G.blockVec eX := by
  classical
  have := Fintype.ofFinite α
  have hM : (Matrix.fromBlocks (G.blockExtract eA eA) (G.blockExtract eA eX)
      (G.blockExtract eX eA) (G.blockExtract eX eX)).PosDef := by
    rw [← G.blockExtract_sum_eq_fromBlocks eA eX]
    exact hAX.submatrix (LinearGaussianDAG.sigmaSumEquiv eA eX).symm.injective
  have hind :=
    PaperLib.InformationTheory.indepFun_sub_mulVec_of_hasLaw_properComplexGaussianMeasure hM
      (hasLaw_blockVec_sum G hroot hnoise eA eX)
  simpa [LinearGaussianDAG.mmseResidual_def, LinearGaussianDAG.blockVec_def,
    LinearGaussianDAG.blockVec_apply, LinearGaussianDAG.sigmaSumEquiv, Function.comp_def] using
    hind

/-- Schur-complement proper complex Gaussian law `CN(0, Σ_{A|X})` of the MMSE residual
`V_A - Σ_{AX} Σ_{XX}⁻¹ V_X` (Proposition 1 part `(a)`, equation `(7)` `eq:schur`). -/
theorem LinearGaussianDAG.hasLaw_mmseResidual (G : LinearGaussianDAG M K d)
    (hroot : G.stackedRootCov.PosSemidef)
    (hnoise : ∀ (j : Fin M) (hj : K ≤ j.val), (G.noiseCov j hj).PosSemidef)
    {α ξ : Type*} [Fintype α] [Fintype ξ] [DecidableEq α] [DecidableEq ξ]
    {eA : α → Fin M} {eX : ξ → Fin M}
    (hAX : (G.blockExtract (Sum.elim eA eX) (Sum.elim eA eX)).PosDef) :
    HasLaw (G.mmseResidual eA eX)
      (properComplexGaussianMeasure 0
        (Matrix.schurComplement (G.blockExtract eA eA) (G.blockExtract eA eX)
          (G.blockExtract eX eX))) G.dagMeasure := by
  classical
  have hM : (Matrix.fromBlocks (G.blockExtract eA eA) (G.blockExtract eA eX)
      (G.blockExtract eX eA) (G.blockExtract eX eX)).PosDef := by
    rw [← G.blockExtract_sum_eq_fromBlocks eA eX]
    exact hAX.submatrix (LinearGaussianDAG.sigmaSumEquiv eA eX).symm.injective
  have hlaw :=
    PaperLib.InformationTheory.hasLaw_sub_mulVec_of_hasLaw_properComplexGaussianMeasure hM
      (hasLaw_blockVec_sum G hroot hnoise eA eX)
  have hzero₁ : (fun _ : (Σ a : α, Fin (d (eA a))) => (0 : ℂ)) = 0 := rfl
  have hzero₂ : (fun _ : (Σ x : ξ, Fin (d (eX x))) => (0 : ℂ)) = 0 := rfl
  simpa [LinearGaussianDAG.mmseResidual_def, LinearGaussianDAG.blockVec_def,
    LinearGaussianDAG.blockVec_apply, LinearGaussianDAG.sigmaSumEquiv, Function.comp_def,
    hzero₁, hzero₂, Matrix.mulVec_zero, sub_zero, neg_zero] using hlaw

end MMSEResidual

end Papers.arxiv_2606_22301

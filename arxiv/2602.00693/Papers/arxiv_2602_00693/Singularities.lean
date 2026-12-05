module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Nurisso, Pierrick Leroy, Giovanni
   Petri, Francesco Vaccarino, "Topology and Geometry of the Learning Space of ReLU Networks:
   Connectivity and Singularities", arXiv:2602.00693 (v1), https://arxiv.org/abs/2602.00693.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Geometry.RealAlgebraic.LebesgueZero
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2602_00693.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Instances.Matrix

/-!
# Singularities of Invariant Sets, Relative Cohomology, Measure-Zero Rarity, and Nuclear Norm

Complete formalization of Section 3.3 (*Singularities*, up to Proposition 6 and nuclear-norm
regularization) and Appendix E (*Proof of Theorem 2*) of arXiv:2602.00693v1 (*Topology and
Geometry of the Learning Space of ReLU Networks: Connectivity and Singularities*):

1. **Fréchet calculus of the quadratic balance map (`eq:jacobian`)**:
   `hasFDerivAt_quadraticBalance` proves that the Fréchet derivative of
   `θ ↦ reducedIncidenceMatrix G *ᵥ (fun e ↦ θ e ^ 2) - c` at `θ` is the continuous linear map
   induced by `invariantJacobian G θ = 2 • (reducedIncidenceMatrix G * diagonal θ)`.
2. **Relative chains, relative 0-th cohomology, and Theorem 2 (`th:sing_are_subnetworks`)**:
   - `deletedReducedIncidence G E₀` sets columns in `E₀` to zero and satisfies
     `rank_invariantJacobian_eq_rank_deleted`:
     `(invariantJacobian G θ).rank = (deletedReducedIncidence G (zeroEdges G θ)).rank`.
   - `ZeroChains`, `OneChains`, `BoundaryZeroSubmodule`, `RelativeZeroChains`,
     `relativeZeroChainsEquiv`, `relativeIncidenceMap`, and `relCohomologyZero` formalize the
     Appendix E chain/cochain bridge `C_1(G) → C_0(G, ∂V) ≃ ℝ^{Hidden G}` and identify
     `H^0(G_{-E₀}, ∂V) = ker (deletedReducedIncidence G E₀)ᵀ` with component-constant functions on
     `gluedDeletedGraph G E₀` vanishing on the glued boundary component, yielding
     `finrank_relCohomologyZero_eq`:
     `Module.finrank ℝ (relCohomologyZero G E₀) =`
     `Fintype.card (gluedDeletedGraph G E₀).ConnectedComponent - 1`.
   - `rank_invariantJacobian_eq` (**Theorem 2**) proves
     `(invariantJacobian G θ).rank = Fintype.card (Hidden G) + 1 -`
     `Fintype.card (gluedDeletedGraph G (zeroEdges G θ)).ConnectedComponent`,
     paired with the exact unguarded identity `rank_invariantJacobian_add_card_connectedComponent`
     and bounds `one_le_card_connectedComponent_gluedDeletedGraph` and
     `card_connectedComponent_gluedDeletedGraph_le`, plus disconnected-subnetwork characterizations
     `isSingularity_iff_two_le_card_connectedComponent` and
     `isSingularity_iff_exists_disconnectedHiddenSet`.
3. **Proposition 6 (`prop:no_sing`) and generic Lebesgue-a.e. absence of singularities**:
   - `exists_nonempty_sum_eq_zero_of_isSingularity`: if `IsSingularity G c θ` (`[Nonempty V]`),
     then there exists a nonempty `W : Finset (Hidden G)` with `∑ v ∈ W, c v = 0`.
   - `ae_forall_nonempty_sum_ne_zero` and `ae_forall_not_isSingularity`: for Lebesgue-almost every
     initialization `θ₀ : Edge G → ℝ`, every nonempty subset `W : Finset (Hidden G)` has nonzero
     balance sum, so `invariantSet G (reducedIncidenceMatrix G *ᵥ (fun e ↦ θ₀ e ^ 2))` admits no
     singularities.
4. **Jacobian nuclear-norm surrogate**:
   `jacobianNuclearNorm G θ = Matrix.nuclearNorm (invariantJacobian G θ)`, singular-value sum
   identity, nonnegativity, rank-Frobenius upper bound, and continuity.

## Main declarations

- `Papers.arxiv_2602_00693.hasFDerivAt_quadraticBalance`,
  `Papers.arxiv_2602_00693.deletedReducedIncidence`,
  `Papers.arxiv_2602_00693.rank_invariantJacobian_eq_rank_deleted`.
- `Papers.arxiv_2602_00693.ZeroChains`, `Papers.arxiv_2602_00693.OneChains`,
  `Papers.arxiv_2602_00693.BoundaryZeroSubmodule`,
  `Papers.arxiv_2602_00693.RelativeZeroChains`,
  `Papers.arxiv_2602_00693.relativeZeroChainsEquiv`,
  `Papers.arxiv_2602_00693.relativeIncidenceMap`,
  `Papers.arxiv_2602_00693.relCohomologyZero`,
  `Papers.arxiv_2602_00693.finrank_relCohomologyZero_eq`.
- `Papers.arxiv_2602_00693.rank_invariantJacobian_add_card_connectedComponent`,
  `Papers.arxiv_2602_00693.rank_invariantJacobian_eq`,
  `Papers.arxiv_2602_00693.rank_reducedIncidenceMatrix`,
  `Papers.arxiv_2602_00693.isSingularity_iff_two_le_card_connectedComponent`,
  `Papers.arxiv_2602_00693.IsDisconnectedHiddenSet`,
  `Papers.arxiv_2602_00693.isSingularity_iff_exists_disconnectedHiddenSet`.
- `Papers.arxiv_2602_00693.exists_nonempty_sum_eq_zero_of_isSingularity`,
  `Papers.arxiv_2602_00693.ae_forall_nonempty_sum_ne_zero`,
  `Papers.arxiv_2602_00693.ae_forall_not_isSingularity`.
- `Papers.arxiv_2602_00693.jacobianNuclearNorm`,
  `Papers.arxiv_2602_00693.jacobianNuclearNorm_eq_sum_singularValues`,
  `Papers.arxiv_2602_00693.jacobianNuclearNorm_nonneg`,
  `Papers.arxiv_2602_00693.jacobianNuclearNorm_le_sqrt_rank_mul_frobenius`,
  `Papers.arxiv_2602_00693.continuous_jacobianNuclearNorm`.

## Source correspondence

- `main.tex` (`arXiv:2602.00693v1`):
  - Section 3.3 (`eq:jacobian`, L433–436): `hasFDerivAt_quadraticBalance`.
  - Section 3.3 (`th:sing_are_subnetworks`, L439–452) and Appendix E (`proof:sing_are_subnetworks`,
    L1140–1197): `deletedReducedIncidence`, `rank_invariantJacobian_eq_rank_deleted`,
    `BoundaryZeroSubmodule`, `RelativeZeroChains`, `relativeZeroChainsEquiv`,
    `relativeIncidenceMap`, `relCohomologyZero`, `finrank_relCohomologyZero_eq`,
    `rank_invariantJacobian_eq`, `isSingularity_iff_two_le_card_connectedComponent`,
    `IsDisconnectedHiddenSet`, `isSingularity_iff_exists_disconnectedHiddenSet`.
  - Section 3.3 (`prop:no_sing`, L478–488): `exists_nonempty_sum_eq_zero_of_isSingularity`,
    `ae_forall_nonempty_sum_ne_zero`, `ae_forall_not_isSingularity`.
  - Section 3.3 (L509–511): `jacobianNuclearNorm` and basic properties.

## Formalization Notes

None (in Proposition 6, `W` is stated and proved nonempty so that `∑_{v ∈ W} c_v = 0` is a
nontrivial linear constraint rather than the vacuous empty sum).
-/

public section

open Filter Finset Matrix MeasureTheory Relation Set SimpleGraph

namespace Papers.arxiv_2602_00693

/-! ### 1. Fréchet Derivative of the Quadratic Balance Map -/

section FrechetDerivative

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

private lemma hasFDerivAt_coord_sq {G : FeedForwardDAG V} (θ : Edge G → ℝ) :
    HasFDerivAt (fun ω : Edge G → ℝ ↦ fun e : Edge G ↦ ω e ^ 2)
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin' ((2 : ℝ) • Matrix.diagonal θ))) θ := by
  rw [hasFDerivAt_pi']
  intro e
  let pe : (Edge G → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) e
  have hproj : HasFDerivAt (fun ω : Edge G → ℝ ↦ ω e) pe θ := pe.hasFDerivAt
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * θ e) (θ e) := by
    simpa using hasDerivAt_pow 2 (θ e)
  have hcomp : HasFDerivAt (fun ω : Edge G → ℝ ↦ ω e ^ 2) ((2 * θ e) • pe) θ := by
    simpa [Function.comp_def] using hsq.comp_hasFDerivAt θ hproj
  refine hcomp.congr_fderiv ?_
  ext ω
  simp only [FunLike.coe_smul, ContinuousLinearMap.comp_apply, pe,
    ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
    Matrix.smul_mulVec, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Equation (`eq:jacobian`)**: the Fréchet derivative of the quadratic balance map
`θ ↦ reducedIncidenceMatrix G *ᵥ (fun e ↦ θ e ^ 2) - c` at `θ` is the continuous linear map
associated with `invariantJacobian G θ = 2 • (reducedIncidenceMatrix G * diagonal θ)`. -/
theorem hasFDerivAt_quadraticBalance (G : FeedForwardDAG V) (c : Hidden G → ℝ)
    (θ : Edge G → ℝ) :
    HasFDerivAt (fun ω : Edge G → ℝ ↦ reducedIncidenceMatrix G *ᵥ (fun e ↦ ω e ^ 2) - c)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (invariantJacobian G θ))) θ := by
  rw [hasFDerivAt_sub_const_iff]
  let L : (Edge G → ℝ) →L[ℝ] (Hidden G → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' (reducedIncidenceMatrix G))
  have hmain : HasFDerivAt (fun ω : Edge G → ℝ ↦ reducedIncidenceMatrix G *ᵥ (fun e ↦ ω e ^ 2))
      (L.comp (LinearMap.toContinuousLinearMap
        (Matrix.toLin' ((2 : ℝ) • Matrix.diagonal θ)))) θ := by
    simpa [L, Function.comp_def, Matrix.toLin'_apply] using
      L.hasFDerivAt.comp θ (hasFDerivAt_coord_sq θ)
  refine hmain.congr_fderiv ?_
  ext ω v
  simp only [L, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLin'_apply, invariantJacobian_def, Matrix.smul_mulVec, Matrix.mulVec_smul,
    ← Matrix.mulVec_mulVec]

end FrechetDerivative

/-! ### 2. Deleted Reduced Incidence Matrix and Jacobian Rank Reduction -/

section DeletedIncidence

universe u
variable {V : Type u}

/-- Reduced incidence matrix `\tilde{B}_{-E₀}` with all columns in `E₀` set to `0` (Appendix E,
L1149–1151). -/
noncomputable def deletedReducedIncidence [DecidableEq V] (G : FeedForwardDAG V)
    (E₀ : Set (Edge G)) : Matrix (Hidden G) (Edge G) ℝ :=
  Matrix.of fun v e ↦ @ite _ (e ∈ E₀) (Classical.dec _) 0 (reducedIncidenceMatrix G v e)

theorem deletedReducedIncidence_def [DecidableEq V] (G : FeedForwardDAG V)
    (E₀ : Set (Edge G)) :
    deletedReducedIncidence G E₀ =
      Matrix.of fun v e ↦ @ite _ (e ∈ E₀) (Classical.dec _) 0 (reducedIncidenceMatrix G v e) := by
  rfl

@[simp, grind =]
theorem deletedReducedIncidence_apply [DecidableEq V] (G : FeedForwardDAG V)
    (E₀ : Set (Edge G)) (v : Hidden G) (e : Edge G) :
    deletedReducedIncidence G E₀ v e =
      @ite _ (e ∈ E₀) (Classical.dec _) 0 (reducedIncidenceMatrix G v e) := by
  rfl

theorem deletedReducedIncidence_apply_of_mem [DecidableEq V] (G : FeedForwardDAG V)
    {E₀ : Set (Edge G)} (v : Hidden G) {e : Edge G} (he : e ∈ E₀) :
    deletedReducedIncidence G E₀ v e = 0 := by
  rw [deletedReducedIncidence_apply]
  split_ifs
  rfl

theorem deletedReducedIncidence_apply_of_notMem [DecidableEq V] (G : FeedForwardDAG V)
    {E₀ : Set (Edge G)} (v : Hidden G) {e : Edge G} (he : e ∉ E₀) :
    deletedReducedIncidence G E₀ v e = reducedIncidenceMatrix G v e := by
  rw [deletedReducedIncidence_apply]
  exact @ite_eq_right_iff _ _ (Classical.dec _) _ _ |>.mpr fun h ↦ False.elim (he h)

@[simp]
theorem deletedReducedIncidence_empty [DecidableEq V] (G : FeedForwardDAG V) :
    deletedReducedIncidence G ∅ = reducedIncidenceMatrix G := by
  ext v e
  exact deletedReducedIncidence_apply_of_notMem G v (Set.notMem_empty e)

/-- Appendix E (`L1149`): the Jacobian `invariantJacobian G θ = 2 \tilde{B} \mathrm{diag}(θ)` has
the same rank as `\tilde{B}_{-\mathcal{E}(θ)}`. -/
theorem rank_invariantJacobian_eq_rank_deleted [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (θ : Edge G → ℝ) :
    (invariantJacobian G θ).rank = (deletedReducedIncidence G (zeroEdges G θ)).rank := by
  classical
  let d : Edge G → ℝ := fun e ↦ if θ e = 0 then 1 else 2 * θ e
  let dinv : Edge G → ℝ := fun e ↦ if θ e = 0 then 1 else (2 * θ e)⁻¹
  have hmul : deletedReducedIncidence G (zeroEdges G θ) * Matrix.diagonal d =
      invariantJacobian G θ := by
    ext v e
    rw [Matrix.mul_diagonal, invariantJacobian_apply]
    by_cases h0 : θ e = 0
    · rw [deletedReducedIncidence_apply_of_mem G v (mem_zeroEdges_iff.mpr h0), h0]
      ring
    · have hnot : e ∉ zeroEdges G θ := fun h ↦ h0 (mem_zeroEdges_iff.mp h)
      have hd_eq : d e = 2 * θ e := ite_eq_right_iff.mpr fun h ↦ False.elim (h0 h)
      rw [deletedReducedIncidence_apply_of_notMem G v hnot, hd_eq]
      ring
  have hdinv : Matrix.diagonal d * Matrix.diagonal dinv = 1 := by
    ext e₁ e₂
    by_cases he : e₁ = e₂
    · subst he
      rw [Matrix.mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      by_cases h0 : θ e₁ = 0
      · simp [d, dinv, h0]
      · have h2 : 2 * θ e₁ ≠ 0 := mul_ne_zero two_ne_zero h0
        simp only [d, dinv, h0, ↓reduceIte]
        exact mul_inv_cancel₀ h2
    · rw [Matrix.mul_diagonal, Matrix.diagonal_apply_ne _ he, zero_mul,
        Matrix.one_apply_ne he]
  have hle1 : (invariantJacobian G θ).rank ≤
      (deletedReducedIncidence G (zeroEdges G θ)).rank := by
    rw [← hmul]
    exact Matrix.rank_mul_le_left _ _
  have hle2 : (deletedReducedIncidence G (zeroEdges G θ)).rank ≤
      (invariantJacobian G θ).rank := by
    calc (deletedReducedIncidence G (zeroEdges G θ)).rank
        = (deletedReducedIncidence G (zeroEdges G θ) *
            (Matrix.diagonal d * Matrix.diagonal dinv)).rank := by
          rw [hdinv, Matrix.mul_one]
      _ = ((deletedReducedIncidence G (zeroEdges G θ) * Matrix.diagonal d) *
            Matrix.diagonal dinv).rank := by
          rw [Matrix.mul_assoc]
      _ = (invariantJacobian G θ * Matrix.diagonal dinv).rank := by
          rw [hmul]
      _ ≤ (invariantJacobian G θ).rank := Matrix.rank_mul_le_left _ _
  exact le_antisymm hle1 hle2

end DeletedIncidence

/-! ### 3. Chains, Relative 0-Chains, Relative 0-th Cohomology, and Theorem 2 -/

section RelativeCohomologyAndTheorem2

universe u
variable {V : Type u}

/-- Space `C_0(G) = (V → ℝ)` of real 0-chains on the vertices of `G` (Appendix E, L1160). -/
abbrev ZeroChains (V : Type u) : Type u := V → ℝ

/-- Space `C_1(G) = (Edge G → ℝ)` of real 1-chains on the directed edges of `G` (Appendix E, L1161).
-/
abbrev OneChains (G : FeedForwardDAG V) : Type u := Edge G → ℝ

/-- Submodule `C_0(∂V) ⊆ C_0(G)` of 0-chains supported on the boundary `∂V = inputs ∪ outputs`,
i.e., vanishing on all hidden neurons `Hidden G` (Appendix E, L1170). -/
def BoundaryZeroSubmodule (G : FeedForwardDAG V) : Submodule ℝ (ZeroChains V) where
  carrier := {x : V → ℝ | ∀ v : Hidden G, x v.val = 0}
  add_mem' hx hy v := by simp [hx v, hy v]
  zero_mem' _ := rfl
  smul_mem' _ _ hx v := by simp [hx v]

theorem mem_boundaryZeroSubmodule_iff {G : FeedForwardDAG V} {x : ZeroChains V} :
    x ∈ BoundaryZeroSubmodule G ↔ ∀ v : Hidden G, x v.val = 0 := by
  rfl

/-- Space `C_0(G, ∂V) = C_0(G) / C_0(∂V)` of relative 0-chains modulo boundary 0-chains
(Appendix E, L1170–1175). -/
abbrev RelativeZeroChains (G : FeedForwardDAG V) : Type u :=
  ZeroChains V ⧸ BoundaryZeroSubmodule G

/-- Restriction linear map `C_0(G) →ₗ[ℝ] (Hidden G → ℝ)` sending `x` to `fun v ↦ x v.val`. -/
def restrictToHiddenLinearMap (G : FeedForwardDAG V) :
    ZeroChains V →ₗ[ℝ] (Hidden G → ℝ) where
  toFun x v := x v.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem restrictToHiddenLinearMap_apply (G : FeedForwardDAG V) (x : ZeroChains V)
    (v : Hidden G) :
    restrictToHiddenLinearMap G x v = x v.val := by
  rfl

theorem ker_restrictToHiddenLinearMap (G : FeedForwardDAG V) :
    LinearMap.ker (restrictToHiddenLinearMap G) = BoundaryZeroSubmodule G := by
  ext x
  simp [LinearMap.mem_ker, funext_iff, mem_boundaryZeroSubmodule_iff]

theorem surjective_restrictToHiddenLinearMap (G : FeedForwardDAG V) :
    Function.Surjective (restrictToHiddenLinearMap G) := by
  classical
  intro y
  refine ⟨fun v ↦ if hv : v ∉ G.inputs ∧ v ∉ G.outputs then y ⟨v, hv.1, hv.2⟩ else 0, ?_⟩
  ext ⟨v, hvi, hvo⟩
  have hv : v ∉ G.inputs ∧ v ∉ G.outputs := ⟨hvi, hvo⟩
  simp [restrictToHiddenLinearMap_apply, hv]

/-- Canonical linear isomorphism `C_0(G, ∂V) ≃ₗ[ℝ] (Hidden G → ℝ)` identifying a relative 0-chain
class `[x]` with its values on hidden neurons `Hidden G` (Appendix E, L1170–1184). -/
noncomputable def relativeZeroChainsEquiv (G : FeedForwardDAG V) :
    RelativeZeroChains G ≃ₗ[ℝ] (Hidden G → ℝ) :=
  (Submodule.quotEquivOfEq (BoundaryZeroSubmodule G)
      (LinearMap.ker (restrictToHiddenLinearMap G))
      (ker_restrictToHiddenLinearMap G).symm).trans
    (LinearMap.quotKerEquivOfSurjective (restrictToHiddenLinearMap G)
      (surjective_restrictToHiddenLinearMap G))

@[simp]
theorem relativeZeroChainsEquiv_mk (G : FeedForwardDAG V) (x : ZeroChains V) (v : Hidden G) :
    relativeZeroChainsEquiv G (Submodule.Quotient.mk x) v = x v.val := by
  rfl

/-- Relative incidence operator `C_1(G) →ₗ[ℝ] C_0(G, ∂V)` sending `y` to `[B y]` (Appendix E,
L1177–1178). -/
noncomputable def relativeIncidenceMap [Fintype V] [DecidableEq V] (G : FeedForwardDAG V) :
    OneChains G →ₗ[ℝ] RelativeZeroChains G :=
  (BoundaryZeroSubmodule G).mkQ.comp (Matrix.toLin' (fullIncidenceMatrix G))

@[simp]
theorem relativeZeroChainsEquiv_relativeIncidenceMap [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (y : OneChains G) :
    relativeZeroChainsEquiv G (relativeIncidenceMap G y) =
      Matrix.toLin' (reducedIncidenceMatrix G) y := by
  ext v
  simp [relativeIncidenceMap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    reducedIncidenceMatrix_apply, fullIncidenceMatrix_apply]

/-- Relative 0-th cohomology `H^0(G_{-E₀}, ∂V) = ker (\tilde{B}_{-E₀})ᵀ` of the pair
`(G_{-E₀}, ∂V)` (Appendix E, L1186). -/
noncomputable abbrev relCohomologyZero [Fintype V] [DecidableEq V] (G : FeedForwardDAG V)
    (E₀ : Set (Edge G)) : Submodule ℝ (Hidden G → ℝ) :=
  LinearMap.ker (Matrix.toLin' (deletedReducedIncidence G E₀)ᵀ)

theorem mem_relCohomologyZero_iff [Fintype V] [DecidableEq V] {G : FeedForwardDAG V}
    {E₀ : Set (Edge G)} {y : Hidden G → ℝ} :
    y ∈ relCohomologyZero G E₀ ↔
      (deletedReducedIncidence G E₀)ᵀ *ᵥ y = 0 := by
  rfl

/-- Extending `y : Hidden G → ℝ` by `0` on all boundary vertices `∂V` yields a well-defined
function on the boundary-glued vertex quotient `gluedVertex G`. -/
private noncomputable def extendHiddenZero (G : FeedForwardDAG V) (y : Hidden G → ℝ) :
    gluedVertex G → ℝ :=
  let _ := Classical.propDecidable
  Quotient.lift
    (fun v : V ↦ if hv : v ∉ G.inputs ∧ v ∉ G.outputs then y ⟨v, hv.1, hv.2⟩ else 0)
    (by
      intro u v huv
      rcases boundarySetoid_rel_iff.mp huv with rfl | ⟨hu, hv⟩
      · rfl
      · have hu' : ¬ (u ∉ G.inputs ∧ u ∉ G.outputs) := by
          rwa [← not_mem_boundarySet_iff, Classical.not_not]
        have hv' : ¬ (v ∉ G.inputs ∧ v ∉ G.outputs) := by
          rwa [← not_mem_boundarySet_iff, Classical.not_not]
        simp [hu', hv'])

private lemma extendHiddenZero_mk_hidden (G : FeedForwardDAG V) (y : Hidden G → ℝ)
    (v : Hidden G) :
    extendHiddenZero G y (Quotient.mk (boundarySetoid G) v.val) = y v := by
  have hv : v.val ∉ G.inputs ∧ v.val ∉ G.outputs := ⟨v.notMem_inputs, v.notMem_outputs⟩
  simp [extendHiddenZero, hv]

private lemma extendHiddenZero_mk_boundary (G : FeedForwardDAG V) (y : Hidden G → ℝ)
    {v : V} (hv : v ∈ boundarySet G) :
    extendHiddenZero G y (Quotient.mk (boundarySetoid G) v) = 0 := by
  have hv' : ¬ (v ∉ G.inputs ∧ v ∉ G.outputs) := by
    rwa [← not_mem_boundarySet_iff, Classical.not_not]
  simp [extendHiddenZero, hv']

private lemma sum_hidden_indicator_mul [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (y : Hidden G → ℝ) (w : V) :
    (∑ x : Hidden G, (if x.val = w then (1 : ℝ) else 0) * y x) =
      extendHiddenZero G y (Quotient.mk (boundarySetoid G) w) := by
  by_cases hw : w ∈ boundarySet G
  · rw [extendHiddenZero_mk_boundary G y hw]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hne : x.val ≠ w := fun h ↦ x.notMem_boundarySet (h ▸ hw)
    simp [hne]
  · obtain ⟨hwi, hwo⟩ := not_mem_boundarySet_iff.mp hw
    let wH : Hidden G := ⟨w, hwi, hwo⟩
    rw [show Quotient.mk (boundarySetoid G) w = Quotient.mk (boundarySetoid G) wH.val from rfl,
      extendHiddenZero_mk_hidden G y wH]
    have hrew : ∀ x : Hidden G,
        (if x.val = w then (1 : ℝ) else 0) * y x = if x = wH then y wH else 0 := by
      intro x
      by_cases hx : x = wH
      · subst hx
        simp [wH]
      · have hne : x.val ≠ w := fun h ↦ hx (Hidden.ext h)
        simp [hx, hne]
    simp [hrew]

private lemma deletedReducedIncidence_transpose_mulVec_of_notMem [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) {E₀ : Set (Edge G)} (y : Hidden G → ℝ) {e : Edge G} (he : e ∉ E₀) :
    ((deletedReducedIncidence G E₀)ᵀ *ᵥ y) e =
      extendHiddenZero G y (Quotient.mk (boundarySetoid G) e.dst) -
        extendHiddenZero G y (Quotient.mk (boundarySetoid G) e.src) := by
  rw [Matrix.mulVec, dotProduct]
  have hstep :
      (∑ x : Hidden G, (deletedReducedIncidence G E₀)ᵀ e x * y x) =
        (∑ x : Hidden G, (if x.val = e.dst then (1 : ℝ) else 0) * y x) -
          (∑ x : Hidden G, (if x.val = e.src then (1 : ℝ) else 0) * y x) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.transpose_apply, deletedReducedIncidence_apply_of_notMem G x he,
      reducedIncidenceMatrix_apply, sub_mul]
  rw [hstep, sum_hidden_indicator_mul G y e.dst, sum_hidden_indicator_mul G y e.src]

private lemma deletedReducedIncidence_transpose_mulVec_of_mem [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) {E₀ : Set (Edge G)} (y : Hidden G → ℝ) {e : Edge G} (he : e ∈ E₀) :
    ((deletedReducedIncidence G E₀)ᵀ *ᵥ y) e = 0 := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [Matrix.transpose_apply, deletedReducedIncidence_apply_of_mem G x he, zero_mul]

private lemma mem_relCohomologyZero_iff_adj_eq [Fintype V] [DecidableEq V]
    {G : FeedForwardDAG V} {E₀ : Set (Edge G)} {y : Hidden G → ℝ} :
    y ∈ relCohomologyZero G E₀ ↔
      ∀ x z : gluedVertex G, (gluedDeletedGraph G E₀).Adj x z →
        extendHiddenZero G y x = extendHiddenZero G y z := by
  rw [mem_relCohomologyZero_iff, funext_iff]
  constructor
  · intro hy x z hxz
    rw [gluedDeletedGraph_adj] at hxz
    obtain ⟨_, e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hxz
    · have he0 := hy e
      rw [deletedReducedIncidence_transpose_mulVec_of_notMem G y he, Pi.zero_apply,
        sub_eq_zero] at he0
      exact he0.symm
    · have he0 := hy e
      rw [deletedReducedIncidence_transpose_mulVec_of_notMem G y he, Pi.zero_apply,
        sub_eq_zero] at he0
      exact he0
  · intro hadj e
    rw [Pi.zero_apply]
    by_cases he : e ∈ E₀
    · exact deletedReducedIncidence_transpose_mulVec_of_mem G y he
    · rw [deletedReducedIncidence_transpose_mulVec_of_notMem G y he, sub_eq_zero]
      let xs := Quotient.mk (boundarySetoid G) e.src
      let xd := Quotient.mk (boundarySetoid G) e.dst
      by_cases hxeq : xd = xs
      · exact congrArg (extendHiddenZero G y) hxeq
      · exact hadj xd xs ((gluedDeletedGraph_adj G E₀ xd xs).mpr
          ⟨hxeq, e, he, Or.inr ⟨rfl, rfl⟩⟩)

private lemma eq_of_reachable_of_adj_eq {W : Type*} {H : SimpleGraph W} {f : W → ℝ}
    (hf : ∀ x z : W, H.Adj x z → f x = f z) {x z : W} (hr : H.Reachable x z) :
    f x = f z := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => rfl
  | tail _ hadj ih => exact ih.trans (hf _ _ hadj)

noncomputable instance instFintypeGluedVertex [Fintype V] (G : FeedForwardDAG V) :
    Fintype (gluedVertex G) := by
  classical
  exact Quotient.fintype (boundarySetoid G)

noncomputable instance instFintypeConnectedComponentGlued [Fintype V]
    (G : FeedForwardDAG V) (E₀ : Set (Edge G)) :
    Fintype (gluedDeletedGraph G E₀).ConnectedComponent := by
  classical
  let _ : DecidableEq (gluedVertex G) := Classical.decEq _
  let _ : DecidableRel (gluedDeletedGraph G E₀).Adj := Classical.decRel _
  infer_instance

/-- Canonical boundary point `[∂V]` in `gluedVertex G` when `V` is nonempty and finite. -/
noncomputable def boundaryGluedVertex [Finite V] [Nonempty V] (G : FeedForwardDAG V) :
    gluedVertex G :=
  Quotient.mk (boundarySetoid G) G.nonempty_boundarySet.some

theorem mk_eq_boundaryGluedVertex_of_mem [Finite V] [Nonempty V] (G : FeedForwardDAG V)
    {v : V} (hv : v ∈ boundarySet G) :
    Quotient.mk (boundarySetoid G) v = boundaryGluedVertex G :=
  mk_boundarySetoid_eq_iff.mpr (Or.inr ⟨hv, G.nonempty_boundarySet.some_mem⟩)

theorem mk_hidden_ne_boundaryGluedVertex [Finite V] [Nonempty V] (G : FeedForwardDAG V)
    (v : Hidden G) :
    Quotient.mk (boundarySetoid G) v.val ≠ boundaryGluedVertex G := by
  intro h
  rcases mk_boundarySetoid_eq_iff.mp h with heq | ⟨hv, _⟩
  · exact v.notMem_boundarySet (heq ▸ G.nonempty_boundarySet.some_mem)
  · exact v.notMem_boundarySet hv

theorem injective_mk_hidden (G : FeedForwardDAG V) :
    Function.Injective (fun v : Hidden G ↦ Quotient.mk (boundarySetoid G) v.val) := by
  intro u v h
  rcases mk_boundarySetoid_eq_iff.mp h with heq | ⟨hu, _⟩
  · exact Hidden.ext heq
  · exact False.elim (u.notMem_boundarySet hu)

/-- Bijection between `Option (Hidden G)` and `gluedVertex G` sending `none` to `[∂V]` and
`some v` to `[v.val]`. -/
noncomputable def optionHiddenEquivGluedVertex [Finite V] [Nonempty V] (G : FeedForwardDAG V) :
    Option (Hidden G) ≃ gluedVertex G := by
  classical
  refine Equiv.ofBijective
    (fun o ↦ match o with
      | none => boundaryGluedVertex G
      | some v => Quotient.mk (boundarySetoid G) v.val)
    ⟨?_, ?_⟩
  · rintro (_ | u) (_ | v) h
    · rfl
    · exact False.elim (mk_hidden_ne_boundaryGluedVertex G v h.symm)
    · exact False.elim (mk_hidden_ne_boundaryGluedVertex G u h)
    · exact congrArg some (injective_mk_hidden G h)
  · intro x
    refine Quotient.inductionOn x fun v ↦ ?_
    by_cases hv : v ∈ boundarySet G
    · exact ⟨none, (mk_eq_boundaryGluedVertex_of_mem G hv).symm⟩
    · obtain ⟨hvi, hvo⟩ := not_mem_boundarySet_iff.mp hv
      exact ⟨some ⟨v, hvi, hvo⟩, rfl⟩

theorem card_gluedVertex [Fintype V] [Nonempty V] (G : FeedForwardDAG V) :
    Fintype.card (gluedVertex G) = Fintype.card (Hidden G) + 1 := by
  rw [← Fintype.card_congr (optionHiddenEquivGluedVertex G), Fintype.card_option]

/-- At least one connected component exists in `gluedDeletedGraph G E₀` when `V` is nonempty. -/
theorem one_le_card_connectedComponent_gluedDeletedGraph [Fintype V] [Nonempty V]
    (G : FeedForwardDAG V) (E₀ : Set (Edge G)) :
    1 ≤ Fintype.card (gluedDeletedGraph G E₀).ConnectedComponent :=
  Fintype.card_pos_iff.mpr ⟨(gluedDeletedGraph G E₀).connectedComponentMk (boundaryGluedVertex G)⟩

/-- The number of connected components of `gluedDeletedGraph G E₀` is at most `|Hidden G| + 1`. -/
theorem card_connectedComponent_gluedDeletedGraph_le [Fintype V] [Nonempty V]
    (G : FeedForwardDAG V) (E₀ : Set (Edge G)) :
    Fintype.card (gluedDeletedGraph G E₀).ConnectedComponent ≤ Fintype.card (Hidden G) + 1 := by
  rw [← card_gluedVertex G]
  exact Fintype.card_le_of_surjective (gluedDeletedGraph G E₀).connectedComponentMk
    Quot.exists_rep

/-- Linear isomorphism between `relCohomologyZero G E₀` and functions on connected components of
`gluedDeletedGraph G E₀` vanishing on the boundary component. -/
private noncomputable def relCohomologyZeroEquiv [Fintype V] [DecidableEq V] [Nonempty V]
    (G : FeedForwardDAG V) (E₀ : Set (Edge G)) :
    relCohomologyZero G E₀ ≃ₗ[ℝ]
      LinearMap.ker
        (LinearMap.proj
          ((gluedDeletedGraph G E₀).connectedComponentMk (boundaryGluedVertex G)) :
          ((gluedDeletedGraph G E₀).ConnectedComponent → ℝ) →ₗ[ℝ] ℝ) where
  toFun y :=
    have hconst : ∀ (u w : gluedVertex G) (p : (gluedDeletedGraph G E₀).Walk u w),
        p.IsPath → extendHiddenZero G y.1 u = extendHiddenZero G y.1 w :=
      fun _ _ p _ ↦
        eq_of_reachable_of_adj_eq (mem_relCohomologyZero_iff_adj_eq.mp y.2) p.reachable
    ⟨ConnectedComponent.lift (extendHiddenZero G y.1) hconst, by
      rw [LinearMap.mem_ker, LinearMap.proj_apply, ConnectedComponent.lift_mk]
      exact extendHiddenZero_mk_boundary G y.1 G.nonempty_boundarySet.some_mem⟩
  invFun f :=
    ⟨fun v ↦ f.1 ((gluedDeletedGraph G E₀).connectedComponentMk
        (Quotient.mk (boundarySetoid G) v.val)),
      by
        rw [mem_relCohomologyZero_iff_adj_eq]
        have hext : ∀ x : gluedVertex G,
            extendHiddenZero G
              (fun v : Hidden G ↦ f.1 ((gluedDeletedGraph G E₀).connectedComponentMk
                (Quotient.mk (boundarySetoid G) v.val))) x =
              f.1 ((gluedDeletedGraph G E₀).connectedComponentMk x) := by
          intro x
          refine Quotient.inductionOn x fun w ↦ ?_
          by_cases hw : w ∈ boundarySet G
          · rw [extendHiddenZero_mk_boundary G _ hw, mk_eq_boundaryGluedVertex_of_mem G hw]
            exact (LinearMap.mem_ker.mp f.2).symm
          · obtain ⟨hwi, hwo⟩ := not_mem_boundarySet_iff.mp hw
            exact extendHiddenZero_mk_hidden G _ ⟨w, hwi, hwo⟩
        intro x z hxz
        rw [hext x, hext z, ConnectedComponent.eq.mpr hxz.reachable]⟩
  left_inv y := by
    ext v
    dsimp only
    rw [ConnectedComponent.lift_mk, extendHiddenZero_mk_hidden]
  right_inv f := by
    ext c
    refine ConnectedComponent.recOn c (fun x ↦ ?_) (fun _ _ _ _ ↦ Subsingleton.elim _ _)
    dsimp only
    rw [ConnectedComponent.lift_mk]
    refine Quotient.inductionOn x fun w ↦ ?_
    by_cases hw : w ∈ boundarySet G
    · rw [extendHiddenZero_mk_boundary G _ hw, mk_eq_boundaryGluedVertex_of_mem G hw]
      exact (LinearMap.mem_ker.mp f.2).symm
    · obtain ⟨hwi, hwo⟩ := not_mem_boundarySet_iff.mp hw
      exact extendHiddenZero_mk_hidden G _ ⟨w, hwi, hwo⟩
  map_add' y₁ y₂ := by
    ext c
    refine ConnectedComponent.recOn c (fun x ↦ ?_) (fun _ _ _ _ ↦ Subsingleton.elim _ _)
    simp only [Submodule.coe_add, Pi.add_apply, ConnectedComponent.lift_mk]
    refine Quotient.inductionOn x fun w ↦ ?_
    by_cases hw : w ∈ boundarySet G
    · simp [extendHiddenZero_mk_boundary G _ hw]
    · obtain ⟨hwi, hwo⟩ := not_mem_boundarySet_iff.mp hw
      simp [extendHiddenZero_mk_hidden G _ ⟨w, hwi, hwo⟩]
  map_smul' r y := by
    ext c
    refine ConnectedComponent.recOn c (fun x ↦ ?_) (fun _ _ _ _ ↦ Subsingleton.elim _ _)
    simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
      ConnectedComponent.lift_mk]
    refine Quotient.inductionOn x fun w ↦ ?_
    by_cases hw : w ∈ boundarySet G
    · simp [extendHiddenZero_mk_boundary G _ hw]
    · obtain ⟨hwi, hwo⟩ := not_mem_boundarySet_iff.mp hw
      simp [extendHiddenZero_mk_hidden G _ ⟨w, hwi, hwo⟩]

/-- **Appendix E (`L1188`)**: the dimension of the relative 0-th cohomology `H^0(G_{-E₀}, ∂V)`
equals `CC(G'_{-E₀}) - 1`. -/
theorem finrank_relCohomologyZero_eq [Fintype V] [DecidableEq V] [Nonempty V]
    (G : FeedForwardDAG V) (E₀ : Set (Edge G)) :
    Module.finrank ℝ (relCohomologyZero G E₀) =
      Fintype.card (gluedDeletedGraph G E₀).ConnectedComponent - 1 := by
  classical
  let c₀ : (gluedDeletedGraph G E₀).ConnectedComponent :=
    (gluedDeletedGraph G E₀).connectedComponentMk (boundaryGluedVertex G)
  let proj : ((gluedDeletedGraph G E₀).ConnectedComponent → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj c₀
  have hsurj : Function.Surjective proj := fun r ↦ ⟨Function.const _ r, rfl⟩
  have hrange : Module.finrank ℝ (LinearMap.range proj) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have hrn := LinearMap.finrank_range_add_finrank_ker proj
  rw [hrange, Module.finrank_pi] at hrn
  rw [(relCohomologyZeroEquiv G E₀).finrank_eq]
  change Module.finrank ℝ (LinearMap.ker proj) = _
  omega

/-- Exact unguarded additive form of **Theorem 2 (`th:sing_are_subnetworks`)**:
`rank J_G(θ) + CC(G'_{-\mathcal{E}(θ)}) = |Hidden G| + 1`. -/
theorem rank_invariantJacobian_add_card_connectedComponent [Fintype V] [DecidableEq V]
    [Nonempty V] (G : FeedForwardDAG V) (θ : Edge G → ℝ) :
    (invariantJacobian G θ).rank +
        Fintype.card (gluedDeletedGraph G (zeroEdges G θ)).ConnectedComponent =
      Fintype.card (Hidden G) + 1 := by
  have hrk : (deletedReducedIncidence G (zeroEdges G θ))ᵀ.rank +
      Module.finrank ℝ (relCohomologyZero G (zeroEdges G θ)) =
      Fintype.card (Hidden G) := by
    have h := LinearMap.finrank_range_add_finrank_ker
      (Matrix.toLin' (deletedReducedIncidence G (zeroEdges G θ))ᵀ)
    rwa [Module.finrank_pi] at h
  rw [Matrix.rank_transpose, ← rank_invariantJacobian_eq_rank_deleted,
    finrank_relCohomologyZero_eq] at hrk
  have hpos := one_le_card_connectedComponent_gluedDeletedGraph G (zeroEdges G θ)
  omega

/-- **Theorem 2 (`th:sing_are_subnetworks`, L439–445)**: the rank of `invariantJacobian G θ`
equals `|Hidden G| + 1 - CC(G'_{-\mathcal{E}(θ)})`. -/
theorem rank_invariantJacobian_eq [Fintype V] [DecidableEq V] [Nonempty V]
    (G : FeedForwardDAG V) (θ : Edge G → ℝ) :
    (invariantJacobian G θ).rank =
      Fintype.card (Hidden G) + 1 -
        Fintype.card (gluedDeletedGraph G (zeroEdges G θ)).ConnectedComponent := by
  have h := rank_invariantJacobian_add_card_connectedComponent G θ
  omega

/-- Every finite feed-forward DAG has full row rank `|Hidden G|` for `reducedIncidenceMatrix G`:
every hidden neuron reaches an output neuron along directed walks, so `gluedDeletedGraph G ∅` is
connected (`CC = 1`). -/
theorem rank_reducedIncidenceMatrix [Fintype V] [DecidableEq V] (G : FeedForwardDAG V) :
    (reducedIncidenceMatrix G).rank = Fintype.card (Hidden G) := by
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · have : IsEmpty (Hidden G) := ⟨fun v ↦ isEmptyElim v.val⟩
    have hle := (reducedIncidenceMatrix G).rank_le_card_height
    rw [Fintype.card_eq_zero] at hle ⊢
    exact Nat.eq_zero_of_le_zero hle
  · have hwalk_reach : ∀ {s t : V},
        TauCeti.ArrowWalk G.graph.AdjHom s t →
        (gluedDeletedGraph G ∅).Reachable
          (Quotient.mk (boundarySetoid G) s) (Quotient.mk (boundarySetoid G) t) := by
      intro s t p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y q e ih =>
        refine ih.trans ?_
        by_cases hxy : Quotient.mk (boundarySetoid G) x = Quotient.mk (boundarySetoid G) y
        · rw [hxy]
        · exact SimpleGraph.Adj.reachable ((gluedDeletedGraph_adj G ∅ _ _).mpr
            ⟨hxy, ⟨x, y, e.down⟩, Set.notMem_empty _, Or.inl ⟨rfl, rfl⟩⟩)
    have hcard1 : Fintype.card (gluedDeletedGraph G ∅).ConnectedComponent = 1 := by
      refine Fintype.card_eq_one_iff.mpr
        ⟨(gluedDeletedGraph G ∅).connectedComponentMk (boundaryGluedVertex G), fun c ↦ ?_⟩
      refine ConnectedComponent.recOn c (fun x ↦ ?_) (fun _ _ _ _ ↦ Subsingleton.elim _ _)
      refine Quotient.inductionOn x fun v ↦ ?_
      by_cases hv : v ∈ boundarySet G
      · rw [mk_eq_boundaryGluedVertex_of_mem G hv]
      · obtain ⟨hvi, hvo⟩ := not_mem_boundarySet_iff.mp hv
        obtain ⟨t, hto, ⟨p⟩⟩ := G.exists_walk_to_outputs v hvi hvo
        have hr := hwalk_reach p
        rw [mk_eq_boundaryGluedVertex_of_mem G (mem_boundarySet_iff.mpr (Or.inr hto))] at hr
        exact ConnectedComponent.eq.mpr hr
    have htheta := rank_invariantJacobian_eq G (fun _ ↦ (1 : ℝ))
    have hzero : zeroEdges G (fun _ ↦ (1 : ℝ)) = ∅ := by
      ext e
      simp [mem_zeroEdges_iff]
    rw [rank_invariantJacobian_eq_rank_deleted, hzero, deletedReducedIncidence_empty, hcard1]
      at htheta
    omega

/-- **Regularity and singularity via connected components (`L450–452`, `L1195`)**: `θ` is a
singularity of `invariantSet G c` if and only if `θ ∈ invariantSet G c` and `G'_{-\mathcal{E}(θ)}`
has at least `2` connected components. -/
theorem isSingularity_iff_two_le_card_connectedComponent [Fintype V] [DecidableEq V]
    [Nonempty V] {G : FeedForwardDAG V} {c : Hidden G → ℝ} {θ : Edge G → ℝ} :
    IsSingularity G c θ ↔
      θ ∈ invariantSet G c ∧
        2 ≤ Fintype.card (gluedDeletedGraph G (zeroEdges G θ)).ConnectedComponent := by
  rw [isSingularity_def]
  refine and_congr_right fun _ ↦ ?_
  have h := rank_invariantJacobian_add_card_connectedComponent G θ
  omega

/-- A nonempty subset `W ⊆ Hidden G` is disconnected from `V \ W` at parameter `θ` if every edge
crossing between `W` and `V \ W` has zero weight (`L465`, `L483`, `L1196`). -/
def IsDisconnectedHiddenSet (G : FeedForwardDAG V) (θ : Edge G → ℝ) (W : Set (Hidden G)) :
    Prop :=
  W.Nonempty ∧
    ∀ e : Edge G, ((∃ u ∈ W, u.val = e.src) ↔ ¬ ∃ v ∈ W, v.val = e.dst) → θ e = 0

theorem isDisconnectedHiddenSet_def (G : FeedForwardDAG V) (θ : Edge G → ℝ)
    (W : Set (Hidden G)) :
    IsDisconnectedHiddenSet G θ W ↔
      W.Nonempty ∧
        ∀ e : Edge G, ((∃ u ∈ W, u.val = e.src) ↔ ¬ ∃ v ∈ W, v.val = e.dst) → θ e = 0 := by
  rfl

private lemma reach_mem_of_closed {α : Type*} {R : α → α → Prop} {S : Set α}
    (hclosed : ∀ x y : α, R x y → (x ∈ S ↔ y ∈ S)) {a b : α}
    (hr : ReflTransGen R a b) (ha : a ∈ S) : b ∈ S := by
  induction hr with
  | refl => exact ha
  | tail _ hadj ih => exact (hclosed _ _ hadj).mp ih

private lemma iff_of_not_iff_not {P Q : Prop} (h : ¬ (P ↔ ¬ Q)) : P ↔ Q := by
  by_cases hp : P <;> by_cases hq : Q <;> simp_all

/-- **Disconnected-subnetwork characterization of singularities (`L450–452`, `L1195–1196`)**:
`θ` is a singularity of `invariantSet G c` if and only if `θ ∈ invariantSet G c` and there exists a
nonempty hidden neuron set `W` disconnected from `V \ W` by `zeroEdges G θ`. -/
theorem isSingularity_iff_exists_disconnectedHiddenSet [Fintype V] [DecidableEq V]
    [Nonempty V] {G : FeedForwardDAG V} {c : Hidden G → ℝ} {θ : Edge G → ℝ} :
    IsSingularity G c θ ↔
      θ ∈ invariantSet G c ∧ ∃ W : Set (Hidden G), IsDisconnectedHiddenSet G θ W := by
  rw [isSingularity_iff_two_le_card_connectedComponent]
  refine and_congr_right fun _ ↦ ?_
  set b₀ := boundaryGluedVertex G
  set c₀ := (gluedDeletedGraph G (zeroEdges G θ)).connectedComponentMk b₀
  constructor
  · intro hcard
    have hex : ∃ c : (gluedDeletedGraph G (zeroEdges G θ)).ConnectedComponent, c ≠ c₀ := by
      by_contra! hall
      have hle : Fintype.card (gluedDeletedGraph G (zeroEdges G θ)).ConnectedComponent ≤ 1 :=
        Fintype.card_le_one_iff.mpr fun x y ↦ (hall x).trans (hall y).symm
      omega
    obtain ⟨c, hc⟩ := hex
    obtain ⟨x₀, rfl⟩ := Quot.exists_rep c
    obtain ⟨w₀, rfl⟩ := Quotient.exists_rep x₀
    let W : Set (Hidden G) :=
      {u : Hidden G |
        (gluedDeletedGraph G (zeroEdges G θ)).connectedComponentMk
          (Quotient.mk (boundarySetoid G) u.val) =
        (gluedDeletedGraph G (zeroEdges G θ)).connectedComponentMk
          (Quotient.mk (boundarySetoid G) w₀)}
    refine ⟨W, ?_, ?_⟩
    · by_cases hw : w₀ ∈ boundarySet G
      · exact False.elim (hc (congrArg
          (gluedDeletedGraph G (zeroEdges G θ)).connectedComponentMk
          (mk_eq_boundaryGluedVertex_of_mem G hw)))
      · obtain ⟨hwi, hwo⟩ := not_mem_boundarySet_iff.mp hw
        exact ⟨⟨w₀, hwi, hwo⟩, rfl⟩
    · intro e hcross
      by_contra hne0
      have hnot_mem : e ∉ zeroEdges G θ := by rwa [mem_zeroEdges_iff]
      have hmem_iff : ∀ z : V,
          (∃ u ∈ W, u.val = z) ↔
            (gluedDeletedGraph G (zeroEdges G θ)).connectedComponentMk
              (Quotient.mk (boundarySetoid G) z) =
            (gluedDeletedGraph G (zeroEdges G θ)).connectedComponentMk
              (Quotient.mk (boundarySetoid G) w₀) := by
        intro z
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact hu
        · intro hz
          by_cases hzb : z ∈ boundarySet G
          · rw [mk_eq_boundaryGluedVertex_of_mem G hzb] at hz
            exact False.elim (hc hz.symm)
          · obtain ⟨hzi, hzo⟩ := not_mem_boundarySet_iff.mp hzb
            exact ⟨⟨z, hzi, hzo⟩, hz, rfl⟩
      have hcomp_eq :
          (gluedDeletedGraph G (zeroEdges G θ)).connectedComponentMk
            (Quotient.mk (boundarySetoid G) e.src) =
          (gluedDeletedGraph G (zeroEdges G θ)).connectedComponentMk
            (Quotient.mk (boundarySetoid G) e.dst) := by
        by_cases hq : Quotient.mk (boundarySetoid G) e.src =
            Quotient.mk (boundarySetoid G) e.dst
        · rw [hq]
        · exact ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable
            ((gluedDeletedGraph_adj G (zeroEdges G θ) _ _).mpr
              ⟨hq, e, hnot_mem, Or.inl ⟨rfl, rfl⟩⟩))
      rw [hmem_iff e.src, hmem_iff e.dst, hcomp_eq] at hcross
      exact iff_not_self hcross
  · rintro ⟨W, ⟨w₀, hw₀⟩, hcut⟩
    let S : Set (gluedVertex G) := (fun u : Hidden G ↦ Quotient.mk (boundarySetoid G) u.val) '' W
    have hclosed : ∀ x y : gluedVertex G,
        (gluedDeletedGraph G (zeroEdges G θ)).Adj x y → (x ∈ S ↔ y ∈ S) := by
      intro x y hadj
      rw [gluedDeletedGraph_adj] at hadj
      obtain ⟨_, e, he, hdir⟩ := hadj
      have hiff_end : ∀ z : V,
          Quotient.mk (boundarySetoid G) z ∈ S ↔ ∃ u ∈ W, u.val = z := by
        intro z
        constructor
        · rintro ⟨u, huW, huq⟩
          rcases mk_boundarySetoid_eq_iff.mp huq with hval | ⟨hub, _⟩
          · exact ⟨u, huW, hval⟩
          · exact False.elim (u.notMem_boundarySet hub)
        · rintro ⟨u, huW, hval⟩
          exact ⟨u, huW, congrArg (Quotient.mk (boundarySetoid G)) hval⟩
      have hsame : (∃ u ∈ W, u.val = e.src) ↔ (∃ v ∈ W, v.val = e.dst) :=
        iff_of_not_iff_not fun hc ↦ he (mem_zeroEdges_iff.mpr (hcut e hc))
      rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hiff_end e.src, hiff_end e.dst]
        exact hsame
      · rw [hiff_end e.dst, hiff_end e.src]
        exact hsame.symm
    have hnot_reach : ¬ (gluedDeletedGraph G (zeroEdges G θ)).Reachable
        (Quotient.mk (boundarySetoid G) w₀.val) b₀ := by
      intro hr
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr
      have hbS : b₀ ∈ S := reach_mem_of_closed hclosed hr ⟨w₀, hw₀, rfl⟩
      obtain ⟨u, _, huq⟩ := hbS
      exact mk_hidden_ne_boundaryGluedVertex G u huq
    have hne_comp :
        (gluedDeletedGraph G (zeroEdges G θ)).connectedComponentMk
          (Quotient.mk (boundarySetoid G) w₀.val) ≠ c₀ := by
      intro heq
      exact hnot_reach (ConnectedComponent.eq.mp heq)
    exact Fintype.one_lt_card_iff.mpr
      ⟨(gluedDeletedGraph G (zeroEdges G θ)).connectedComponentMk
        (Quotient.mk (boundarySetoid G) w₀.val), c₀, hne_comp⟩

end RelativeCohomologyAndTheorem2

/-! ### 4. Proposition 6 (`prop:no_sing`) and Generic Absence of Singularities -/

section Proposition6

universe u
variable {V : Type u}

/-- Balance sum cancellation over any disconnected hidden subset `W`: internal edges cancel in
pairs (`+θ_e^2 - θ_e^2 = 0`) and boundary-crossing edges vanish (`θ_e = 0`). -/
theorem sum_neuronInner_eq_zero_of_isDisconnectedHiddenSet [Fintype V] [DecidableEq V]
    {G : FeedForwardDAG V} {θ : Edge G → ℝ} {W : Finset (Hidden G)}
    (hW : IsDisconnectedHiddenSet G θ (W : Set (Hidden G))) :
    ∑ v ∈ W, neuronInner G θ θ v.val = 0 := by
  simp only [neuronInner_def]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  rw [← Finset.sum_mul]
  by_cases h0 : θ e = 0
  · simp [h0]
  · have hsame : (∃ u ∈ W, u.val = e.src) ↔ (∃ v ∈ W, v.val = e.dst) :=
      iff_of_not_iff_not fun hc ↦ h0 (hW.2 e (by simpa using hc))
    have hsum_ind : ∀ z : V,
        (∑ v ∈ W, if v.val = z then (1 : ℝ) else 0) =
          let _ := Classical.propDecidable
          if ∃ u ∈ W, u.val = z then 1 else 0 := by
      classical
      intro z
      split_ifs with hz
      · obtain ⟨u, huW, rfl⟩ := hz
        have hrew : ∀ v ∈ W,
            (if v.val = u.val then (1 : ℝ) else 0) = if v = u then 1 else 0 := by
          intro v _
          by_cases hvu : v = u
          · subst hvu; simp
          · have hne : v.val ≠ u.val := fun h ↦ hvu (Hidden.ext h)
            simp [hvu, hne]
        rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq']
        simp [huW]
      · refine Finset.sum_eq_zero fun v hv ↦ ?_
        have hne : v.val ≠ z := fun h ↦ hz ⟨v, hv, h⟩
        simp [hne]
    have hcol : (∑ v ∈ W, fullIncidenceMatrix G v.val e) = 0 := by
      simp only [fullIncidenceMatrix_apply, Finset.sum_sub_distrib, hsum_ind]
      split_ifs <;> simp_all
    rw [hcol, zero_mul]

/-- **Proposition 6 (`prop:no_sing`, L478–486)**: if `invariantSet G c` admits a singularity `θ`
(`IsSingularity G c θ`), then there exists a **nonempty** subset `W : Finset (Hidden G)` of hidden
neurons satisfying `∑ v ∈ W, c v = 0`. -/
theorem exists_nonempty_sum_eq_zero_of_isSingularity [Fintype V] [DecidableEq V] [Nonempty V]
    {G : FeedForwardDAG V} {c : Hidden G → ℝ} {θ : Edge G → ℝ}
    (hsing : IsSingularity G c θ) :
    ∃ W : Finset (Hidden G), W.Nonempty ∧ ∑ v ∈ W, c v = 0 := by
  classical
  obtain ⟨hmem, Wset, hW⟩ := isSingularity_iff_exists_disconnectedHiddenSet.mp hsing
  let W : Finset (Hidden G) := Finset.univ.filter (· ∈ Wset)
  have hW_coe : (W : Set (Hidden G)) = Wset := by
    ext u
    simp [W]
  obtain ⟨w₀, hw₀⟩ := hW.1
  refine ⟨W, ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hw₀⟩⟩, ?_⟩
  have hc_eq : ∀ v : Hidden G, c v = neuronInner G θ θ v.val :=
    fun v ↦ (mem_invariantSet_iff_neuronInner.mp hmem v).symm
  simp_rw [hc_eq]
  exact sum_neuronInner_eq_zero_of_isDisconnectedHiddenSet (hW_coe.symm ▸ hW)

/-- Multivariate polynomial representing `∑_{v ∈ W} (reducedIncidenceMatrix G *ᵥ θ^{\odot 2})_v`
in `MvPolynomial (Edge G) ℝ`. -/
private noncomputable def subsetBalanceMvPolynomial [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (W : Finset (Hidden G)) : MvPolynomial (Edge G) ℝ :=
  ∑ v ∈ W, ∑ e : Edge G, MvPolynomial.C (reducedIncidenceMatrix G v e) * MvPolynomial.X e ^ 2

private lemma eval_subsetBalanceMvPolynomial [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (W : Finset (Hidden G)) (θ : Edge G → ℝ) :
    MvPolynomial.eval θ (subsetBalanceMvPolynomial G W) =
      ∑ v ∈ W, (reducedIncidenceMatrix G *ᵥ (fun e ↦ θ e ^ 2)) v := by
  simp [subsetBalanceMvPolynomial, Matrix.mulVec, dotProduct]

private lemma subsetBalanceMvPolynomial_ne_zero [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) {W : Finset (Hidden G)} (hW : W.Nonempty) :
    subsetBalanceMvPolynomial G W ≠ 0 := by
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp G.acyclic
  obtain ⟨w, hwW, hwmax⟩ := W.exists_max_image (fun u : Hidden G ↦ σ u.val) hW
  obtain ⟨z, hwz⟩ := G.exists_out_of_mem_hidden w.val w.notMem_inputs w.notMem_outputs
  have hz_not_W : ∀ v ∈ W, v.val ≠ z := by
    intro v hvW hvz
    have hlt : σ w.val < σ v.val := hvz ▸ hσ hwz
    exact lt_irrefl _ (hlt.trans_le (hwmax v hvW))
  let e₀ : Edge G := ⟨w.val, z, hwz⟩
  let θ₀ : Edge G → ℝ := fun e ↦ if e = e₀ then 1 else 0
  refine MvPolynomial.ne_zero_of_exists_eval_ne_zero ⟨θ₀, ?_⟩
  rw [eval_subsetBalanceMvPolynomial]
  have hterm : ∀ v ∈ W, (reducedIncidenceMatrix G *ᵥ (fun e ↦ θ₀ e ^ 2)) v =
      if v = w then -1 else 0 := by
    intro v hvW
    have hsq : (fun e : Edge G ↦ θ₀ e ^ 2) = fun e : Edge G ↦ if e = e₀ then 1 else 0 := by
      ext e
      by_cases he : e = e₀ <;> simp [θ₀, he]
    rw [hsq, Matrix.mulVec, dotProduct]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      reducedIncidenceMatrix_apply]
    have hdst : v.val ≠ e₀.dst := hz_not_W v hvW
    by_cases hvw : v = w
    · subst hvw
      simp [hdst, e₀]
    · have hsrc : v.val ≠ e₀.src := fun h ↦ hvw (Hidden.ext h)
      simp [hdst, hsrc, hvw]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' W w]
  simp [hwW]

/-- **Generic nonvanishing of subset balance sums (`L488`)**: for Lebesgue-almost every initial
parameter `θ₀ : Edge G → ℝ`, every nonempty hidden subset `W : Finset (Hidden G)` has nonzero
balance sum `∑ v ∈ W, (reducedIncidenceMatrix G *ᵥ (fun e ↦ θ₀ e ^ 2)) v ≠ 0`. -/
theorem ae_forall_nonempty_sum_ne_zero [Fintype V] [DecidableEq V] (G : FeedForwardDAG V) :
    ∀ᵐ θ₀ : Edge G → ℝ ∂volume,
      ∀ W : Finset (Hidden G), W.Nonempty →
        ∑ v ∈ W, (reducedIncidenceMatrix G *ᵥ (fun e ↦ θ₀ e ^ 2)) v ≠ 0 := by
  have hae : ∀ W : {W : Finset (Hidden G) // W.Nonempty},
      ∀ᵐ θ₀ : Edge G → ℝ ∂volume,
        ∑ v ∈ W.1, (reducedIncidenceMatrix G *ᵥ (fun e ↦ θ₀ e ^ 2)) v ≠ 0 := by
    intro W
    filter_upwards [MvPolynomial.ae_eval_ne_zero (subsetBalanceMvPolynomial_ne_zero G W.2)]
      with θ₀ hθ₀
    rwa [eval_subsetBalanceMvPolynomial] at hθ₀
  rw [← Filter.eventually_all] at hae
  filter_upwards [hae] with θ₀ hθ₀ W hW
  exact hθ₀ ⟨W, hW⟩

/-- **Generic absence of singularities (`prop:no_sing` corollary, `L488`)**: for Lebesgue-almost
every initial parameter `θ₀ : Edge G → ℝ`, the invariant set
`invariantSet G (reducedIncidenceMatrix G *ᵥ (fun e ↦ θ₀ e ^ 2))` admits no singularities. -/
theorem ae_forall_not_isSingularity [Fintype V] [DecidableEq V] [Nonempty V]
    (G : FeedForwardDAG V) :
    ∀ᵐ θ₀ : Edge G → ℝ ∂volume,
      ∀ θ : Edge G → ℝ,
        ¬ IsSingularity G (reducedIncidenceMatrix G *ᵥ (fun e ↦ θ₀ e ^ 2)) θ := by
  filter_upwards [ae_forall_nonempty_sum_ne_zero G] with θ₀ hθ₀ θ hsing
  obtain ⟨W, hWne, hWsum⟩ := exists_nonempty_sum_eq_zero_of_isSingularity hsing
  exact hθ₀ W hWne hWsum

end Proposition6

/-! ### 5. Jacobian Nuclear-Norm Surrogate (`L509–511`) -/

section NuclearNormSurrogate

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Nuclear norm `‖J_G(θ)‖_*` of the invariant-set Jacobian `invariantJacobian G θ`, used as a
convex continuous surrogate for `rank (invariantJacobian G θ)` (`L509–511`). -/
noncomputable def jacobianNuclearNorm (G : FeedForwardDAG V) (θ : Edge G → ℝ) : ℝ :=
  Matrix.nuclearNorm (invariantJacobian G θ)

theorem jacobianNuclearNorm_def (G : FeedForwardDAG V) (θ : Edge G → ℝ) :
    jacobianNuclearNorm G θ = Matrix.nuclearNorm (invariantJacobian G θ) := by
  rfl

/-- `jacobianNuclearNorm G θ` equals the sum of all singular values of `invariantJacobian G θ`. -/
theorem jacobianNuclearNorm_eq_sum_singularValues (G : FeedForwardDAG V) (θ : Edge G → ℝ) :
    jacobianNuclearNorm G θ =
      ∑ i : Fin (Fintype.card (Edge G)),
        (invariantJacobian G θ).toEuclideanLin.singularValues i :=
  Matrix.nuclearNorm_eq_sum_singularValues (invariantJacobian G θ)

/-- `jacobianNuclearNorm G θ` is nonnegative. -/
theorem jacobianNuclearNorm_nonneg (G : FeedForwardDAG V) (θ : Edge G → ℝ) :
    0 ≤ jacobianNuclearNorm G θ :=
  Matrix.nuclearNorm_nonneg (invariantJacobian G θ)

@[simp]
theorem jacobianNuclearNorm_eq_zero_iff {G : FeedForwardDAG V} {θ : Edge G → ℝ} :
    jacobianNuclearNorm G θ = 0 ↔ invariantJacobian G θ = 0 :=
  Matrix.nuclearNorm_eq_zero_iff

open scoped Matrix.Norms.Frobenius in
/-- Rank-Frobenius upper bound on `jacobianNuclearNorm G θ`. -/
theorem jacobianNuclearNorm_le_sqrt_rank_mul_frobenius (G : FeedForwardDAG V)
    (θ : Edge G → ℝ) :
    jacobianNuclearNorm G θ ≤
      √((invariantJacobian G θ).rank : ℝ) * ‖invariantJacobian G θ‖ :=
  Matrix.nuclearNorm_le_sqrt_rank_mul_frobenius (invariantJacobian G θ)

/-- `θ ↦ jacobianNuclearNorm G θ` is continuous on `Edge G → ℝ`. -/
theorem continuous_jacobianNuclearNorm (G : FeedForwardDAG V) :
    Continuous (jacobianNuclearNorm G) := by
  rw [funext (jacobianNuclearNorm_def G)]
  refine Matrix.continuous_nuclearNorm.comp (continuous_matrix fun v e ↦ ?_)
  have hfun : (fun θ : Edge G → ℝ ↦ invariantJacobian G θ v e) =
      fun θ : Edge G → ℝ ↦ 2 * (reducedIncidenceMatrix G v e * θ e) := by
    ext θ
    exact invariantJacobian_apply G θ v e
  rw [hfun]
  exact continuous_const.mul (continuous_const.mul (continuous_apply e))

end NuclearNormSurrogate

end Papers.arxiv_2602_00693

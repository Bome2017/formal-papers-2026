module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Belomestny, "Uniform Statistical
   Convergence of Empirical Sinkhorn Potentials with Exponential and Polynomial Dependence on
   the Regularization Parameter", arXiv:2608.29152 (v1), https://arxiv.org/abs/2608.29152.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.SparseEntropic
public import PaperLib.Probability.Finance.FundamentalTheorem
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2608_29152.Basic
public import TauCeti.Data.Matrix.Scaling.Components

import PaperLib.Probability.EmpiricalProcess.Generalization
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Fixed-Cost Discrete Tight-Graph Class and Linear-in-`ε` Convergence Rate

Formalization of Section 5.2 (`subsec:discrete-class`) and its Appendix proofs from
Denis Belomestny, *Uniform Statistical Convergence of Empirical Sinkhorn Potentials with
Exponential and Polynomial Dependence on the Regularization Parameter* (`arXiv:2608.29152v1`).

For finite endpoint spaces `Fin I` and `Fin (J + 1)` with strictly positive probability weights
`(μ, ν)` and a fixed cost matrix `c`, we formalize the strict-complementarity connected tight-graph
class, the restricted Kullback–Leibler projection `π^E` onto couplings supported on the zero-cost
edge set `E`, the unique gauge-fixed log-scaling parameter `θ^E` and invertibility of the reduced
marginal Jacobian at `(θ^E, μ, ν, z⁰)`, and the resulting `O(ε n^{-1/2})` high-probability
convergence rate in quotient supremum distance via the Implicit Function Theorem and Hoeffding
concentration.

## Main declarations

- `Papers.«arxiv-2608.29152».tightEdgeSet`, `Papers.«arxiv-2608.29152».edgeIndicatorMatrix`,
  `Papers.«arxiv-2608.29152».IsTightGraphModel`: zero-set `E` of a reduced cost matrix, its `0–1`
  indicator matrix `z⁰`, and the connected tight-graph model predicate.
- `Papers.«arxiv-2608.29152».tightIProjection`,
  `Papers.«arxiv-2608.29152».relEntropy_prod_eq_sparseEntropicObj_sub`,
  `Papers.«arxiv-2608.29152».isMinOn_relEntropy_tightIProjection`: restricted entropy-minimizing
  coupling `π^E` on `Matrix.sparseTransportPolytope E μ ν` and its exact KL-divergence optimality.
- `Papers.«arxiv-2608.29152».vExt`, `Papers.«arxiv-2608.29152».edgeMarginalMap`,
  `Papers.«arxiv-2608.29152».existsUnique_edge_scaling`,
  `Papers.«arxiv-2608.29152».injective_fderiv_edgeMarginalMap`,
  `Papers.«arxiv-2608.29152».bijective_fderiv_edgeMarginalMap`: gauge-fixed reduced marginal map,
  unique scaling representation `π^E_{ij} = μ_i ν_j exp(α^E_i + v^E_j) 1_E(i, j)`, and Jacobian
  invertibility at `(θ^E, μ, ν, z⁰)`.
- `Papers.«arxiv-2608.29152».discrete_tight_graph_rate_bound`: high-probability `O(ε n^{-1/2})`
  quotient-distance error bound for empirical Sinkhorn potentials under `IsTightGraphModel`.
- `Papers.«arxiv-2608.29152».exists_isTightGraphModel_fin2`: non-vacuity witness with a genuinely
  nonseparable discrete cost on `Fin 2 × Fin 2`.

## Source correspondence

- Definition 5.6 (`def:tight-graph-model`): `tightEdgeSet`, `edgeIndicatorMatrix`,
  `IsTightGraphModel`.
- Equation (`eq:edge-I-projection`): `tightIProjection`,
  `relEntropy_prod_eq_sparseEntropicObj_sub`, `isMinOn_relEntropy_tightIProjection`.
- Lemma 5.7 (`lem:edge-jacobian`): `vExt`, `edgeMarginalMap`, `existsUnique_edge_scaling`,
  `injective_fderiv_edgeMarginalMap`, `bijective_fderiv_edgeMarginalMap`.
- Theorem 5.8 (`thm:discrete-poly`): `discrete_tight_graph_rate_bound`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2608_29152

/-! ### 1. Finite Weight Measures and Tight-Graph Model (`def:tight-graph-model`) -/

section DiscreteModel

private lemma integral_fintype_eq_sum_measureReal {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (ρ : Measure ι) [IsFiniteMeasure ρ] (f : ι → ℝ) :
    ∫ i, f i ∂ρ = ∑ i : ι, ρ.real {i} * f i := by
  classical
  have hf_eq : f = fun x ↦ ∑ i : ι, ({i} : Set ι).indicator (fun _ ↦ f i) x := by
    ext x; simp [Set.indicator_apply]
  have hint : ∀ i : ι, Integrable (({i} : Set ι).indicator fun _ ↦ f i) ρ := fun i ↦
    (integrable_const (f i)).indicator (measurableSet_singleton i)
  conv_lhs => rw [hf_eq]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_indicator_const (f i) (measurableSet_singleton i), smul_eq_mul]

/-- Zero-cost edge set `E := {(i, j) : cbar i j = 0}` of a reduced cost matrix `cbar`. -/
def tightEdgeSet {ι κ : Type*} [Fintype ι] [Fintype κ] (cbar : Matrix ι κ ℝ) :
    Finset (ι × κ) := by
  classical exact Finset.univ.filter fun p ↦ cbar p.1 p.2 = 0

/-- Definitional expansion of `tightEdgeSet`. -/
theorem tightEdgeSet_def {ι κ : Type*} [Fintype ι] [Fintype κ] (cbar : Matrix ι κ ℝ) :
    tightEdgeSet cbar = (by classical exact Finset.univ.filter fun p ↦ cbar p.1 p.2 = 0) := by
  rfl

/-- Membership in `tightEdgeSet cbar` holds iff `cbar p.1 p.2 = 0`. -/
@[simp]
theorem mem_tightEdgeSet_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {cbar : Matrix ι κ ℝ} {p : ι × κ} :
    p ∈ tightEdgeSet cbar ↔ cbar p.1 p.2 = 0 := by
  classical simp [tightEdgeSet_def]

/-- Zero–one indicator matrix `z⁰_{ij} = 1_{(i, j) ∈ E}` of a finite edge set `E`. -/
def edgeIndicatorMatrix {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (E : Finset (ι × κ)) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ if (i, j) ∈ E then 1 else 0

/-- Definitional expansion of `edgeIndicatorMatrix`. -/
theorem edgeIndicatorMatrix_def {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (E : Finset (ι × κ)) :
    edgeIndicatorMatrix E = Matrix.of fun i j ↦ if (i, j) ∈ E then 1 else 0 := by rfl

/-- Entrywise evaluation of `edgeIndicatorMatrix`. -/
@[simp]
theorem edgeIndicatorMatrix_apply {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (E : Finset (ι × κ)) (i : ι) (j : κ) :
    edgeIndicatorMatrix E i j = if (i, j) ∈ E then 1 else 0 := by rfl

/-- A finite optimal-transport model `(μ, ν, c)` on `Fin I × Fin (J + 1)` belongs to the connected
tight-graph strict-complementarity class if `μ` and `ν` are strictly positive probability vectors
and there exist dual shifts `(a, b)` with nonnegative reduced cost `cbar_{ij} = c_{ij} - a_i - b_j`
whose zero set `E` is strictly separated from positive off-edge costs, induces a connected
bipartite support graph, and admits a strictly positive feasible coupling on `E`. -/
def IsTightGraphModel {I J : ℕ} (μ : Fin I → ℝ) (ν : Fin (J + 1) → ℝ)
    (c : Matrix (Fin I) (Fin (J + 1)) ℝ) : Prop :=
  ((∀ i, 0 < μ i) ∧ ∑ i, μ i = 1) ∧
  ((∀ j, 0 < ν j) ∧ ∑ j, ν j = 1) ∧
  ∃ (a : Fin I → ℝ) (b : Fin (J + 1) → ℝ),
    let cbar : Matrix (Fin I) (Fin (J + 1)) ℝ := Matrix.of fun i j ↦ c i j - a i - b j
    let E : Finset (Fin I × Fin (J + 1)) := tightEdgeSet cbar
    (∀ i j, 0 ≤ cbar i j) ∧ (∀ i j, (i, j) ∉ E → 0 < cbar i j) ∧
      (edgeIndicatorMatrix E).supportGraph.Connected ∧ Matrix.HasStrictSupportFeasible E μ ν

/-- Definitional expansion of `IsTightGraphModel`. -/
theorem isTightGraphModel_def {I J : ℕ} (μ : Fin I → ℝ) (ν : Fin (J + 1) → ℝ)
    (c : Matrix (Fin I) (Fin (J + 1)) ℝ) :
    IsTightGraphModel μ ν c =
      (((∀ i, 0 < μ i) ∧ ∑ i, μ i = 1) ∧ ((∀ j, 0 < ν j) ∧ ∑ j, ν j = 1) ∧
      ∃ (a : Fin I → ℝ) (b : Fin (J + 1) → ℝ),
        let cbar : Matrix (Fin I) (Fin (J + 1)) ℝ := Matrix.of fun i j ↦ c i j - a i - b j
        let E : Finset (Fin I × Fin (J + 1)) := tightEdgeSet cbar
        (∀ i j, 0 ≤ cbar i j) ∧ (∀ i j, (i, j) ∉ E → 0 < cbar i j) ∧
          (edgeIndicatorMatrix E).supportGraph.Connected ∧
          Matrix.HasStrictSupportFeasible E μ ν) := by rfl

/-- Equivalence characterization of `IsTightGraphModel`. -/
@[simp]
theorem isTightGraphModel_iff {I J : ℕ} {μ : Fin I → ℝ} {ν : Fin (J + 1) → ℝ}
    {c : Matrix (Fin I) (Fin (J + 1)) ℝ} :
    IsTightGraphModel μ ν c ↔
      ((∀ i, 0 < μ i) ∧ ∑ i, μ i = 1) ∧ ((∀ j, 0 < ν j) ∧ ∑ j, ν j = 1) ∧
      ∃ (a : Fin I → ℝ) (b : Fin (J + 1) → ℝ),
        let cbar : Matrix (Fin I) (Fin (J + 1)) ℝ := Matrix.of fun i j ↦ c i j - a i - b j
        let E : Finset (Fin I × Fin (J + 1)) := tightEdgeSet cbar
        (∀ i j, 0 ≤ cbar i j) ∧ (∀ i j, (i, j) ∉ E → 0 < cbar i j) ∧
          (edgeIndicatorMatrix E).supportGraph.Connected ∧
          Matrix.HasStrictSupportFeasible E μ ν := by rfl

/-- Any `IsTightGraphModel` on `Fin I × Fin (J + 1)` has `0 < I` since `∑ i, μ i = 1`. -/
theorem IsTightGraphModel.pos_rows {I J : ℕ} {μ : Fin I → ℝ} {ν : Fin (J + 1) → ℝ}
    {c : Matrix (Fin I) (Fin (J + 1)) ℝ} (h : IsTightGraphModel μ ν c) : 0 < I :=
  Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact absurd h.1.2 (by simp)

end DiscreteModel

/-! ### 2. Restricted `I`-Projection `π^E` and Edge Jacobian (`lem:edge-jacobian`) -/

section EdgeJacobian

/-- Restricted entropy-minimizing coupling `π^E` on `Matrix.sparseTransportPolytope E μ ν`,
defined via `Matrix.sparseEntropicOpt E 1 μ ν 0`. -/
def tightIProjection {I J : ℕ} (E : Finset (Fin I × Fin (J + 1)))
    (μ : Fin I → ℝ) (ν : Fin (J + 1) → ℝ) : Matrix (Fin I) (Fin (J + 1)) ℝ :=
  Matrix.sparseEntropicOpt E 1 μ ν 0

/-- Definitional expansion of `tightIProjection`. -/
theorem tightIProjection_def {I J : ℕ} (E : Finset (Fin I × Fin (J + 1)))
    (μ : Fin I → ℝ) (ν : Fin (J + 1) → ℝ) :
    tightIProjection E μ ν = Matrix.sparseEntropicOpt E 1 μ ν 0 := by rfl

/-- Under `Matrix.HasStrictSupportFeasible E μ ν`, `tightIProjection E μ ν` belongs to
`Matrix.sparseTransportPolytope E μ ν`. -/
theorem tightIProjection_mem {I J : ℕ} {E : Finset (Fin I × Fin (J + 1))}
    {μ : Fin I → ℝ} {ν : Fin (J + 1) → ℝ} (hfeas : Matrix.HasStrictSupportFeasible E μ ν) :
    tightIProjection E μ ν ∈ Matrix.sparseTransportPolytope E μ ν := by
  obtain ⟨Q, hQ, _⟩ := hfeas
  exact Matrix.sparseEntropicOpt_mem zero_lt_one ⟨Q, hQ⟩ 0

/-- On `Matrix.sparseTransportPolytope E μ ν` with strictly positive marginals `(μ, ν)`, the
Kullback–Leibler divergence `Matrix.relEntropy P (μ ⊗ ν)` differs from
`Matrix.sparseEntropicObj E 1 0 P` by `-∑ i, μ i * log (μ i) - ∑ j, ν j * log (ν j)`. -/
theorem relEntropy_prod_eq_sparseEntropicObj_sub {I J : ℕ}
    {E : Finset (Fin I × Fin (J + 1))} {μ : Fin I → ℝ} {ν : Fin (J + 1) → ℝ}
    (hμ : ∀ i, 0 < μ i) (hν : ∀ j, 0 < ν j) {P : Matrix (Fin I) (Fin (J + 1)) ℝ}
    (hP : P ∈ Matrix.sparseTransportPolytope E μ ν) :
    Matrix.relEntropy P (Matrix.of fun i j ↦ μ i * ν j) =
      Matrix.sparseEntropicObj E 1 0 P -
        (∑ i, μ i * Real.log (μ i)) - ∑ j, ν j * Real.log (ν j) := by
  rw [Matrix.relEntropy_def]
  simp only [Matrix.of_apply]
  have hsplit : ∑ i, ∑ j, (P i j * Real.log (P i j) - P i j * Real.log (μ i * ν j)) =
      (∑ i, ∑ j, P i j * Real.log (P i j)) -
        ∑ i, ∑ j, P i j * (Real.log (μ i) + Real.log (ν j)) := by
    simp_rw [Finset.sum_sub_distrib]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.log_mul (hμ i).ne' (hν j).ne']
  rw [hsplit, hP.2.1.sum_sum_mul_add (fun i ↦ Real.log (μ i)) (fun j ↦ Real.log (ν j))]
  have hobj : Matrix.sparseEntropicObj E 1 0 P = ∑ i, ∑ j, P i j * Real.log (P i j) := by
    rw [Matrix.sparseEntropicObj_def]; simp only [Matrix.zero_apply, zero_mul, one_mul, zero_add]
    exact Matrix.sum_eq_sum_sum_of_support hP.2.2 fun p ↦ Real.log (P p.1 p.2)
  rw [hobj]; ring

/-- `tightIProjection E μ ν` minimizes `KL(P | μ ⊗ ν)` on `Matrix.sparseTransportPolytope E μ ν`. -/
theorem isMinOn_relEntropy_tightIProjection {I J : ℕ}
    {E : Finset (Fin I × Fin (J + 1))} {μ : Fin I → ℝ} {ν : Fin (J + 1) → ℝ}
    (hμ : ∀ i, 0 < μ i) (hν : ∀ j, 0 < ν j) (hfeas : Matrix.HasStrictSupportFeasible E μ ν) :
    IsMinOn (fun P ↦ Matrix.relEntropy P (Matrix.of fun i j ↦ μ i * ν j))
      (Matrix.sparseTransportPolytope E μ ν) (tightIProjection E μ ν) := by
  have hmem := tightIProjection_mem hfeas
  obtain ⟨Q, hQ, _⟩ := hfeas
  have hmin := Matrix.isMinOn_sparseEntropicOpt zero_lt_one ⟨Q, hQ⟩
    (0 : Matrix (Fin I) (Fin (J + 1)) ℝ)
  rw [← tightIProjection_def] at hmin
  refine isMinOn_iff.mpr fun P hP ↦ ?_
  rw [relEntropy_prod_eq_sparseEntropicObj_sub hμ hν hmem,
    relEntropy_prod_eq_sparseEntropicObj_sub hμ hν hP]
  linarith [isMinOn_iff.mp hmin P hP]

/-- Gauge-fixed extension `vExt v : Fin (J + 1) → ℝ` of `v : Fin J → ℝ` setting `v_J = 0` at
`Fin.last J`. -/
def vExt {J : ℕ} (v : Fin J → ℝ) : Fin (J + 1) → ℝ :=
  Fin.lastCases 0 v

/-- Definitional expansion of `vExt`. -/
theorem vExt_def {J : ℕ} (v : Fin J → ℝ) : vExt v = Fin.lastCases 0 v := by rfl

/-- `vExt v` agrees with `v` on the first `J` coordinates `j.castSucc`. -/
@[simp]
theorem vExt_castSucc {J : ℕ} (v : Fin J → ℝ) (j : Fin J) : vExt v j.castSucc = v j := by
  simp [vExt_def]

/-- `vExt v` vanishes at the gauge coordinate `Fin.last J`. -/
@[simp]
theorem vExt_last {J : ℕ} (v : Fin J → ℝ) : vExt v (Fin.last J) = 0 := by
  simp [vExt_def]

private def vExtCoordCLM {J : ℕ} (j : Fin (J + 1)) : (Fin J → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ vExt v j
      map_add' := fun v₁ v₂ ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) j
      map_smul' := fun r v ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) j }

@[simp]
private lemma vExtCoordCLM_apply {J : ℕ} (j : Fin (J + 1)) (v : Fin J → ℝ) :
    vExtCoordCLM j v = vExt v j := rfl

/-- Reduced marginal residual map `F(α, v; m, n', Z)` associated with the gauge `v_J = 0`,
returning row marginal residuals on `Fin I` and the first `J` column marginal residuals on
`Fin J`. -/
def edgeMarginalMap {I J : ℕ} (m : Fin I → ℝ) (n' : Fin (J + 1) → ℝ)
    (Z : Matrix (Fin I) (Fin (J + 1)) ℝ) (θ : (Fin I → ℝ) × (Fin J → ℝ)) :
    (Fin I → ℝ) × (Fin J → ℝ) :=
  (fun i ↦ m i * (∑ j : Fin (J + 1), n' j * Z i j * Real.exp (θ.1 i + vExt θ.2 j)) - m i,
   fun j ↦ n' j.castSucc *
     (∑ i : Fin I, m i * Z i j.castSucc * Real.exp (θ.1 i + vExt θ.2 j.castSucc)) -
     n' j.castSucc)

/-- Definitional expansion of `edgeMarginalMap`. -/
theorem edgeMarginalMap_def {I J : ℕ} (m : Fin I → ℝ) (n' : Fin (J + 1) → ℝ)
    (Z : Matrix (Fin I) (Fin (J + 1)) ℝ) (θ : (Fin I → ℝ) × (Fin J → ℝ)) :
    edgeMarginalMap m n' Z θ =
      (fun i ↦ m i * (∑ j : Fin (J + 1), n' j * Z i j * Real.exp (θ.1 i + vExt θ.2 j)) - m i,
       fun j ↦ n' j.castSucc *
         (∑ i : Fin I, m i * Z i j.castSucc * Real.exp (θ.1 i + vExt θ.2 j.castSucc)) -
         n' j.castSucc) := by rfl

/-- Row-residual evaluation of `edgeMarginalMap`. -/
@[simp]
theorem edgeMarginalMap_fst_apply {I J : ℕ} (m : Fin I → ℝ) (n' : Fin (J + 1) → ℝ)
    (Z : Matrix (Fin I) (Fin (J + 1)) ℝ) (θ : (Fin I → ℝ) × (Fin J → ℝ)) (i : Fin I) :
    (edgeMarginalMap m n' Z θ).1 i =
      m i * (∑ j : Fin (J + 1), n' j * Z i j * Real.exp (θ.1 i + vExt θ.2 j)) - m i := by rfl

/-- Column-residual evaluation of `edgeMarginalMap`. -/
@[simp]
theorem edgeMarginalMap_snd_apply {I J : ℕ} (m : Fin I → ℝ) (n' : Fin (J + 1) → ℝ)
    (Z : Matrix (Fin I) (Fin (J + 1)) ℝ) (θ : (Fin I → ℝ) × (Fin J → ℝ)) (j : Fin J) :
    (edgeMarginalMap m n' Z θ).2 j =
      n' j.castSucc *
        (∑ i : Fin I, m i * Z i j.castSucc * Real.exp (θ.1 i + vExt θ.2 j.castSucc)) -
        n' j.castSucc := by rfl

/-- Connectedness of the bipartite edge graph plus `w (Fin.last J) = 0` forces `(u, w) = (0, 0)`
whenever `u i + w j = 0` along all edges `(i, j) ∈ E`. -/
private lemma eq_zero_of_add_eq_zero_on_edges {I J : ℕ}
    {E : Finset (Fin I × Fin (J + 1))}
    (hconn : (edgeIndicatorMatrix E).supportGraph.Connected)
    {u : Fin I → ℝ} {w : Fin (J + 1) → ℝ} (hw_last : w (Fin.last J) = 0)
    (hedge : ∀ i j, (i, j) ∈ E → u i + w j = 0) :
    (∀ i, u i = 0) ∧ ∀ j, w j = 0 := by
  let G := (edgeIndicatorMatrix E).supportGraph
  let φ : Fin I ⊕ Fin (J + 1) → ℝ := Sum.elim u (fun j ↦ -w j)
  have hadj : ∀ x y, G.Adj x y → φ x = φ y := by
    rintro (i | j) (i' | j') hxy
    · exact False.elim (Matrix.supportGraph_not_adj_inl_inl _ i i' hxy)
    · have hne := (Matrix.supportGraph_adj_inl_inr _ i j').mp hxy
      have hmem : (i, j') ∈ E := by by_contra hnot; simp [hnot] at hne
      dsimp [φ]; linarith [hedge i j' hmem]
    · have hne := (Matrix.supportGraph_adj_inr_inl _ j i').mp hxy
      have hmem : (i', j) ∈ E := by by_contra hnot; simp [hnot] at hne
      dsimp [φ]; linarith [hedge i' j hmem]
    · exact False.elim (Matrix.supportGraph_not_adj_inr_inr _ j j' hxy)
  have hwalk : ∀ x y (p : G.Walk x y), φ x = φ y := fun x y p ↦ by
    induction p with
    | nil => rfl
    | cons hxy _ ih => exact (hadj _ _ hxy).trans ih
  have hφ_zero : ∀ x, φ x = 0 := fun x ↦ by
    obtain ⟨p⟩ := hconn.preconnected x (.inr (Fin.last J))
    rw [hwalk x (.inr (Fin.last J)) p]; simp [φ, hw_last]
  exact ⟨fun i ↦ hφ_zero (.inl i),
    fun j ↦ by have hj := hφ_zero (.inr j); dsimp [φ] at hj; linarith⟩

/-- Under strict positivity of `(μ, ν)`, connectedness of `E`, and strict support feasibility,
there exists a unique gauge-fixed parameter `θ^E = (α^E, v^E)` representing `π^E` as
`π^E_{ij} = μ_i ν_j exp(α^E_i + (vExt v^E)_j) 1_E(i, j)`. -/
theorem existsUnique_edge_scaling {I J : ℕ} {E : Finset (Fin I × Fin (J + 1))}
    {μ : Fin I → ℝ} {ν : Fin (J + 1) → ℝ}
    (hμ : (∀ i, 0 < μ i) ∧ ∑ i, μ i = 1) (hν : (∀ j, 0 < ν j) ∧ ∑ j, ν j = 1)
    (hconn : (edgeIndicatorMatrix E).supportGraph.Connected)
    (hfeas : Matrix.HasStrictSupportFeasible E μ ν) :
    ∃! θE : (Fin I → ℝ) × (Fin J → ℝ), ∀ i j,
      tightIProjection E μ ν i j =
        if (i, j) ∈ E then μ i * ν j * Real.exp (θE.1 i + vExt θE.2 j) else 0 := by
  have hE : E.Nonempty := by
    obtain ⟨Q, hQmem, _⟩ := hfeas
    have hsum := (Matrix.sum_eq_sum_row_of_mem_sparseTransportPolytope hQmem).trans hμ.2
    exact Finset.nonempty_of_ne_empty fun hemp ↦ by simp [hemp] at hsum
  obtain ⟨u, w, hmin⟩ := (Matrix.exists_isMinOn_sparseEntropicDual_iff hE zero_lt_one hμ.2
    (0 : Matrix (Fin I) (Fin (J + 1)) ℝ)).mpr hfeas
  have hopt : Matrix.sparseGibbsCoupling E 1 0 u w = tightIProjection E μ ν :=
    Matrix.sparseGibbsCoupling_eq_sparseEntropicOpt_of_isMinOn hE zero_lt_one hμ.2 0 hmin
  let f0 : Fin I × Fin (J + 1) → ℝ := fun p ↦ (-(0 : Matrix _ _ ℝ) p.1 p.2 + u p.1 + w p.2) / 1
  let Ssum : ℝ := ∑ p ∈ E, Real.exp (f0 p)
  have hSpos : 0 < Ssum := Finset.sum_exp_pos hE f0
  let w0 : Fin (J + 1) → ℝ := fun j ↦ w j - Real.log (ν j)
  let u0 : Fin I → ℝ := fun i ↦ u i - Real.log (μ i) - Real.log Ssum
  let c0 : ℝ := w0 (Fin.last J)
  let αE : Fin I → ℝ := fun i ↦ u0 i + c0
  let vE : Fin J → ℝ := fun j ↦ w0 j.castSucc - c0
  have hvExt_eq : ∀ j : Fin (J + 1), vExt vE j = w0 j - c0 :=
    Fin.lastCases (by simp [c0]) (fun _ ↦ by simp [vE])
  have hrepr : ∀ i j, tightIProjection E μ ν i j =
      if (i, j) ∈ E then μ i * ν j * Real.exp (αE i + vExt vE j) else 0 := by
    intro i j; rw [← hopt]
    by_cases hij : (i, j) ∈ E
    · rw [Matrix.sparseGibbsCoupling_apply_of_mem 1 0 u w hij]
      simp only [hij, ↓reduceIte, Finset.softmax_apply]
      have harg : αE i + vExt vE j =
          u i + w j - Real.log (μ i) - Real.log (ν j) - Real.log Ssum := by
        rw [hvExt_eq j]; dsimp [αE, u0, w0]; ring
      have hf0_ij : f0 (i, j) = u i + w j := by simp [f0]
      rw [harg, show Real.exp (u i + w j - Real.log (μ i) - Real.log (ν j) - Real.log Ssum) =
          Real.exp (u i + w j) / (μ i * ν j * Ssum) by
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add,
          Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_neg, Real.exp_log (hμ.1 i),
          Real.exp_log (hν.1 j), Real.exp_log hSpos]; ring]
      change Real.exp (f0 (i, j)) / Ssum = μ i * ν j * (Real.exp (u i + w j) / (μ i * ν j * Ssum))
      rw [hf0_ij]; field_simp [(hμ.1 i).ne', (hν.1 j).ne', hSpos.ne']
    · rw [Matrix.sparseGibbsCoupling_of_notMem 1 0 u w hij]; simp [hij]
  refine ⟨(αE, vE), hrepr, fun ⟨α', v'⟩ hrepr' ↦ ?_⟩
  have hedge : ∀ i j, (i, j) ∈ E → (α' i - αE i) + (vExt v' j - vExt vE j) = 0 := by
    intro i j hij
    have heq := (hrepr' i j).symm.trans (hrepr i j)
    simp only [hij, ↓reduceIte] at heq
    have hexp_eq := mul_left_cancel₀ (mul_pos (hμ.1 i) (hν.1 j)).ne' heq
    linarith [Real.exp_injective hexp_eq]
  obtain ⟨hu_eq, hw_eq⟩ := eq_zero_of_add_eq_zero_on_edges hconn (by simp) hedge
  ext i
  · linarith [hu_eq i]
  · have hi := hw_eq i.castSucc; simp only [vExt_castSucc] at hi; linarith

/-- Any scaling representation of `tightIProjection E μ ν` solves the limiting reduced marginal
equation `edgeMarginalMap μ ν (edgeIndicatorMatrix E) θE = 0`. -/
theorem edgeMarginalMap_eq_zero_of_edge_scaling {I J : ℕ}
    {E : Finset (Fin I × Fin (J + 1))} {μ : Fin I → ℝ} {ν : Fin (J + 1) → ℝ}
    (hfeas : Matrix.HasStrictSupportFeasible E μ ν) {θE : (Fin I → ℝ) × (Fin J → ℝ)}
    (hθE : ∀ i j, tightIProjection E μ ν i j =
      if (i, j) ∈ E then μ i * ν j * Real.exp (θE.1 i + vExt θE.2 j) else 0) :
    edgeMarginalMap μ ν (edgeIndicatorMatrix E) θE = 0 := by
  have hm := (Matrix.hasMarginals_def _ _ _).mp (tightIProjection_mem hfeas).2.1
  have hterm : ∀ i j,
      μ i * (ν j * edgeIndicatorMatrix E i j * Real.exp (θE.1 i + vExt θE.2 j)) =
        tightIProjection E μ ν i j := fun i j ↦ by
    rw [hθE i j, edgeIndicatorMatrix_apply]; split_ifs <;> ring
  ext i
  · simp only [edgeMarginalMap_fst_apply, Prod.fst_zero, Pi.zero_apply, Finset.mul_sum]
    simp_rw [hterm i]; rw [hm.1 i, sub_self]
  · simp only [edgeMarginalMap_snd_apply, Prod.snd_zero, Pi.zero_apply, Finset.mul_sum]
    have hcol : ∀ k : Fin I,
        ν i.castSucc * (μ k * edgeIndicatorMatrix E k i.castSucc *
          Real.exp (θE.1 k + vExt θE.2 i.castSucc)) =
          tightIProjection E μ ν k i.castSucc := fun k ↦ by rw [← hterm k i.castSucc]; ring
    simp_rw [hcol]; rw [hm.2 i.castSucc, sub_self]

/-- Explicit continuous linear derivative of `θ ↦ edgeMarginalMap m n' Z θ`. -/
private def edgeMarginalThetaDeriv {I J : ℕ} (m : Fin I → ℝ) (n' : Fin (J + 1) → ℝ)
    (Z : Matrix (Fin I) (Fin (J + 1)) ℝ) (θ : (Fin I → ℝ) × (Fin J → ℝ)) :
    ((Fin I → ℝ) × (Fin J → ℝ)) →L[ℝ] ((Fin I → ℝ) × (Fin J → ℝ)) :=
  let dα : Fin I → ((Fin I → ℝ) × (Fin J → ℝ)) →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin I → ℝ) (Fin J → ℝ))
  let dv : Fin (J + 1) → ((Fin I → ℝ) × (Fin J → ℝ)) →L[ℝ] ℝ := fun j ↦
    (vExtCoordCLM j).comp (ContinuousLinearMap.snd ℝ (Fin I → ℝ) (Fin J → ℝ))
  ContinuousLinearMap.prod
    (ContinuousLinearMap.pi fun i ↦
      m i • ∑ j : Fin (J + 1),
        (n' j * Z i j * Real.exp (θ.1 i + vExt θ.2 j)) • (dα i + dv j))
    (ContinuousLinearMap.pi fun j ↦
      n' j.castSucc • ∑ i : Fin I,
        (m i * Z i j.castSucc * Real.exp (θ.1 i + vExt θ.2 j.castSucc)) •
          (dα i + dv j.castSucc))

private lemma edgeMarginalThetaDeriv_fst_apply {I J : ℕ} (m : Fin I → ℝ) (n' : Fin (J + 1) → ℝ)
    (Z : Matrix (Fin I) (Fin (J + 1)) ℝ) (θ δ : (Fin I → ℝ) × (Fin J → ℝ)) (i : Fin I) :
    (edgeMarginalThetaDeriv m n' Z θ δ).1 i =
      m i * ∑ j : Fin (J + 1),
        n' j * Z i j * Real.exp (θ.1 i + vExt θ.2 j) * (δ.1 i + vExt δ.2 j) := by
  simp only [edgeMarginalThetaDeriv, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.pi_apply, smul_apply, sum_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', vExtCoordCLM_apply, smul_eq_mul]

private lemma edgeMarginalThetaDeriv_snd_apply {I J : ℕ} (m : Fin I → ℝ) (n' : Fin (J + 1) → ℝ)
    (Z : Matrix (Fin I) (Fin (J + 1)) ℝ) (θ δ : (Fin I → ℝ) × (Fin J → ℝ)) (j : Fin J) :
    (edgeMarginalThetaDeriv m n' Z θ δ).2 j =
      n' j.castSucc * ∑ i : Fin I,
        m i * Z i j.castSucc * Real.exp (θ.1 i + vExt θ.2 j.castSucc) *
          (δ.1 i + vExt δ.2 j.castSucc) := by
  simp only [edgeMarginalThetaDeriv, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.pi_apply, smul_apply, sum_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', vExtCoordCLM_apply, smul_eq_mul]

private lemma hasStrictFDerivAt_edgeMarginalMap_theta {I J : ℕ}
    (m : Fin I → ℝ) (n' : Fin (J + 1) → ℝ) (Z : Matrix (Fin I) (Fin (J + 1)) ℝ)
    (θ : (Fin I → ℝ) × (Fin J → ℝ)) :
    HasStrictFDerivAt (edgeMarginalMap m n' Z) (edgeMarginalThetaDeriv m n' Z θ) θ := by
  let dα : Fin I → ((Fin I → ℝ) × (Fin J → ℝ)) →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin I → ℝ) (Fin J → ℝ))
  let dv : Fin (J + 1) → ((Fin I → ℝ) × (Fin J → ℝ)) →L[ℝ] ℝ := fun j ↦
    (vExtCoordCLM j).comp (ContinuousLinearMap.snd ℝ (Fin I → ℝ) (Fin J → ℝ))
  have hexp : ∀ (i : Fin I) (j : Fin (J + 1)),
      HasStrictFDerivAt (fun x : (Fin I → ℝ) × (Fin J → ℝ) ↦ Real.exp (x.1 i + vExt x.2 j))
        (Real.exp (θ.1 i + vExt θ.2 j) • (dα i + dv j)) θ := fun i j ↦
    ((dα i).hasStrictFDerivAt.add (dv j).hasStrictFDerivAt).exp
  refine HasStrictFDerivAt.prodMk (hasStrictFDerivAt_pi.mpr fun i ↦ ?_)
    (hasStrictFDerivAt_pi.mpr fun j ↦ ?_)
  · have hsum := HasStrictFDerivAt.sum (u := Finset.univ) fun j : Fin (J + 1) => fun _ =>
      (hexp i j).const_smul (n' j * Z i j)
    convert (hsum.const_smul (m i)).sub (hasStrictFDerivAt_const (m i) θ) using 1
    · ext x; simp [Finset.sum_apply]
    · refine ContinuousLinearMap.ext fun d ↦ ?_; simp [dα, dv, smul_smul, mul_assoc]
  · have hsum := HasStrictFDerivAt.sum (u := Finset.univ) fun i : Fin I => fun _ =>
      (hexp i j.castSucc).const_smul (m i * Z i j.castSucc)
    convert (hsum.const_smul (n' j.castSucc)).sub (hasStrictFDerivAt_const (n' j.castSucc) θ)
      using 1
    · ext x; simp [Finset.sum_apply]
    · refine ContinuousLinearMap.ext fun d ↦ ?_; simp [dα, dv, smul_smul, mul_assoc]

/-- Injectivity of the Jacobian `D_θ edgeMarginalMap` at the unregularized equilibrium
`(θ^E, μ, ν, z⁰)`, proved via positive-definiteness of `∑_{(i, j) ∈ E} P^E_{ij} (u_i + w_j)^2`
and connectedness of the tight-edge graph. -/
theorem injective_fderiv_edgeMarginalMap {I J : ℕ} {E : Finset (Fin I × Fin (J + 1))}
    {μ : Fin I → ℝ} {ν : Fin (J + 1) → ℝ}
    (hμ : (∀ i, 0 < μ i) ∧ ∑ i, μ i = 1) (hν : (∀ j, 0 < ν j) ∧ ∑ j, ν j = 1)
    (hconn : (edgeIndicatorMatrix E).supportGraph.Connected) {θE : (Fin I → ℝ) × (Fin J → ℝ)}
    (hθE : ∀ i j, tightIProjection E μ ν i j =
      if (i, j) ∈ E then μ i * ν j * Real.exp (θE.1 i + vExt θE.2 j) else 0) :
    Function.Injective (fderiv ℝ (edgeMarginalMap μ ν (edgeIndicatorMatrix E)) θE) := by
  rw [(hasStrictFDerivAt_edgeMarginalMap_theta μ ν (edgeIndicatorMatrix E) θE).hasFDerivAt.fderiv]
  let PE := tightIProjection E μ ν
  have hPE_eq : ∀ i j,
      μ i * (ν j * edgeIndicatorMatrix E i j * Real.exp (θE.1 i + vExt θE.2 j)) = PE i j := by
    intro i j; dsimp [PE]; rw [hθE i j, edgeIndicatorMatrix_apply]; split_ifs <;> ring
  have hker : ∀ δ : (Fin I → ℝ) × (Fin J → ℝ),
      edgeMarginalThetaDeriv μ ν (edgeIndicatorMatrix E) θE δ = 0 → δ = 0 := by
    rintro ⟨u, w⟩ h0
    have hrow : ∀ i : Fin I, ∑ j : Fin (J + 1), PE i j * (u i + vExt w j) = 0 := fun i ↦ by
      have hi := congrFun (congrArg Prod.fst h0) i
      rw [edgeMarginalThetaDeriv_fst_apply, Prod.fst_zero, Pi.zero_apply, Finset.mul_sum] at hi
      have hcongr : ∀ j : Fin (J + 1),
          μ i * (ν j * edgeIndicatorMatrix E i j * Real.exp (θE.1 i + vExt θE.2 j) *
            (u i + vExt w j)) = PE i j * (u i + vExt w j) := fun j ↦ by
        rw [← hPE_eq i j]; ring
      simpa only [hcongr] using hi
    have hcol_cast : ∀ j : Fin J,
        ∑ i : Fin I, PE i j.castSucc * (u i + vExt w j.castSucc) = 0 := fun j ↦ by
      have hj := congrFun (congrArg Prod.snd h0) j
      rw [edgeMarginalThetaDeriv_snd_apply, Prod.snd_zero, Pi.zero_apply, Finset.mul_sum] at hj
      have hcomm : ∀ i : Fin I,
          ν j.castSucc * (μ i * edgeIndicatorMatrix E i j.castSucc *
              Real.exp (θE.1 i + vExt θE.2 j.castSucc) * (u i + vExt w j.castSucc)) =
            PE i j.castSucc * (u i + vExt w j.castSucc) := fun i ↦ by
        rw [← hPE_eq i j.castSucc]; ring
      simpa only [hcomm] using hj
    have hquad : ∑ i : Fin I, ∑ j : Fin (J + 1), PE i j * (u i + vExt w j) ^ 2 = 0 := by
      have hsplit : ∑ i : Fin I, ∑ j : Fin (J + 1), PE i j * (u i + vExt w j) ^ 2 =
          (∑ i : Fin I, u i * ∑ j : Fin (J + 1), PE i j * (u i + vExt w j)) +
            ∑ j : Fin (J + 1), vExt w j * ∑ i : Fin I, PE i j * (u i + vExt w j) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun j i ↦ vExt w j * (PE i j * (u i + vExt w j))), ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have h1 : ∑ i : Fin I, u i * ∑ j : Fin (J + 1), PE i j * (u i + vExt w j) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hrow i, mul_zero]
      have h2 : ∑ j : Fin (J + 1), vExt w j * ∑ i : Fin I, PE i j * (u i + vExt w j) = 0 := by
        have hinit : ∑ j : Fin J, vExt w j.castSucc *
            ∑ i : Fin I, PE i j.castSucc * (u i + vExt w j.castSucc) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [hcol_cast j, mul_zero]
        rw [Fin.sum_univ_castSucc, hinit]; simp
      rw [hsplit, h1, h2, add_zero]
    have hnn : ∀ (i : Fin I) (j : Fin (J + 1)), 0 ≤ PE i j * (u i + vExt w j) ^ 2 := fun i j ↦ by
      refine mul_nonneg ?_ (sq_nonneg _)
      dsimp [PE]; rw [hθE i j]; split_ifs
      · exact mul_nonneg (mul_nonneg (hμ.1 i).le (hν.1 j).le) (Real.exp_pos _).le
      · exact le_rfl
    have hedge : ∀ i j, (i, j) ∈ E → u i + vExt w j = 0 := fun i j hij ↦ by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        Finset.sum_nonneg fun l _ ↦ hnn k l).mp hquad i (Finset.mem_univ i)
      have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ hnn i l).mp hi j (Finset.mem_univ j)
      have hPE_pos : 0 < PE i j := by
        dsimp [PE]; rw [hθE i j, ite_eq_left_iff.mpr fun h ↦ absurd hij h]
        exact mul_pos (mul_pos (hμ.1 i) (hν.1 j)) (Real.exp_pos _)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hij0).resolve_left hPE_pos.ne')
    obtain ⟨hu0, hw0⟩ := eq_zero_of_add_eq_zero_on_edges hconn (vExt_last w) hedge
    ext i
    · exact hu0 i
    · simpa using hw0 i.castSucc
  intro δ₁ δ₂ hδ
  exact sub_eq_zero.mp (hker (δ₁ - δ₂) (by rw [map_sub, hδ, sub_self]))

/-- Bijectivity (invertibility) of the finite-dimensional Jacobian `D_θ edgeMarginalMap` at
`(θ^E, μ, ν, z⁰)`. -/
theorem bijective_fderiv_edgeMarginalMap {I J : ℕ} {E : Finset (Fin I × Fin (J + 1))}
    {μ : Fin I → ℝ} {ν : Fin (J + 1) → ℝ}
    (hμ : (∀ i, 0 < μ i) ∧ ∑ i, μ i = 1) (hν : (∀ j, 0 < ν j) ∧ ∑ j, ν j = 1)
    (hconn : (edgeIndicatorMatrix E).supportGraph.Connected) {θE : (Fin I → ℝ) × (Fin J → ℝ)}
    (hθE : ∀ i j, tightIProjection E μ ν i j =
      if (i, j) ∈ E then μ i * ν j * Real.exp (θE.1 i + vExt θE.2 j) else 0) :
    Function.Bijective (fderiv ℝ (edgeMarginalMap μ ν (edgeIndicatorMatrix E)) θE) := by
  have hinj := injective_fderiv_edgeMarginalMap hμ hν hconn hθE
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

end EdgeJacobian

/-! ### 3. Implicit Function Stability and Theorem 5.8 (`thm:discrete-poly`) -/

section DiscretePolyRate

private abbrev ThetaSpace (I J : ℕ) := (Fin I → ℝ) × (Fin J → ℝ)

private abbrev ParamSpace (I J : ℕ) :=
  (Fin I → ℝ) × (Fin (J + 1) → ℝ) × (Fin I → Fin (J + 1) → ℝ)

/-- Joint strict Fréchet differentiability of `(θ, (m, n', z)) ↦ edgeMarginalMap m n' z θ`. -/
private lemma exists_hasStrictFDerivAt_edgeMarginalMap_joint {I J : ℕ}
    (pt : ThetaSpace I J × ParamSpace I J) :
    ∃ L : (ThetaSpace I J × ParamSpace I J) →L[ℝ] ThetaSpace I J,
      HasStrictFDerivAt
        (fun x : ThetaSpace I J × ParamSpace I J ↦
          edgeMarginalMap x.2.1 x.2.2.1 (Matrix.of x.2.2.2) x.1) L pt ∧
      ∀ dθ : ThetaSpace I J,
        L (dθ, 0) = edgeMarginalThetaDeriv pt.2.1 pt.2.2.1 (Matrix.of pt.2.2.2) pt.1 dθ := by
  let E := ThetaSpace I J × ParamSpace I J
  let pTheta : E →L[ℝ] ThetaSpace I J := ContinuousLinearMap.fst ℝ _ _
  let pParam : E →L[ℝ] ParamSpace I J := ContinuousLinearMap.snd ℝ _ _
  let pm : Fin I → E →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ _ _).comp pParam)
  let pn : Fin (J + 1) → E →L[ℝ] ℝ := fun j ↦
    (ContinuousLinearMap.proj j).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp pParam))
  let pz : Fin I → Fin (J + 1) → E →L[ℝ] ℝ := fun i j ↦
    (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp pParam)))
  let pα : Fin I → E →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ _ _).comp pTheta)
  let pv : Fin (J + 1) → E →L[ℝ] ℝ := fun j ↦
    (vExtCoordCLM j).comp ((ContinuousLinearMap.snd ℝ _ _).comp pTheta)
  have hterm : ∀ (i : Fin I) (j : Fin (J + 1)), ∃ Lij : E →L[ℝ] ℝ, HasStrictFDerivAt
      (fun x : E ↦ x.2.2.1 j * x.2.2.2 i j * Real.exp (x.1.1 i + vExt x.1.2 j)) Lij pt :=
    fun i j ↦ ⟨_, (((pn j).hasStrictFDerivAt.mul (pz i j).hasStrictFDerivAt).mul
      (((pα i).hasStrictFDerivAt.add (pv j).hasStrictFDerivAt).exp))⟩
  choose Lij hLij using hterm
  have hterm_col : ∀ (j : Fin J) (i : Fin I), ∃ Mji : E →L[ℝ] ℝ, HasStrictFDerivAt
      (fun x : E ↦ x.2.1 i * x.2.2.2 i j.castSucc * Real.exp (x.1.1 i + vExt x.1.2 j.castSucc))
      Mji pt :=
    fun j i ↦ ⟨_, (((pm i).hasStrictFDerivAt.mul (pz i j.castSucc).hasStrictFDerivAt).mul
      (((pα i).hasStrictFDerivAt.add (pv j.castSucc).hasStrictFDerivAt).exp))⟩
  choose Mji hMji using hterm_col
  have hrow : ∀ i : Fin I, ∃ Ri : E →L[ℝ] ℝ, HasStrictFDerivAt
      (fun x : E ↦ (edgeMarginalMap x.2.1 x.2.2.1 (Matrix.of x.2.2.2) x.1).1 i) Ri pt := by
    intro i
    have hsum : HasStrictFDerivAt
        (fun x : E ↦ ∑ j : Fin (J + 1), x.2.2.1 j * x.2.2.2 i j * Real.exp (x.1.1 i + vExt x.1.2 j))
        (∑ j : Fin (J + 1), Lij i j) pt := by
      convert HasStrictFDerivAt.sum (u := Finset.univ) fun j _ ↦ hLij i j using 1
      ext x; simp [Finset.sum_apply]
    exact ⟨_, ((pm i).hasStrictFDerivAt.mul hsum).sub (pm i).hasStrictFDerivAt⟩
  choose Ri hRi using hrow
  have hcol : ∀ j : Fin J, ∃ Cj : E →L[ℝ] ℝ, HasStrictFDerivAt
      (fun x : E ↦ (edgeMarginalMap x.2.1 x.2.2.1 (Matrix.of x.2.2.2) x.1).2 j) Cj pt := by
    intro j
    have hsum : HasStrictFDerivAt
        (fun x : E ↦ ∑ i : Fin I,
          x.2.1 i * x.2.2.2 i j.castSucc * Real.exp (x.1.1 i + vExt x.1.2 j.castSucc))
        (∑ i : Fin I, Mji j i) pt := by
      convert HasStrictFDerivAt.sum (u := Finset.univ) fun i _ ↦ hMji j i using 1
      ext x; simp [Finset.sum_apply]
    exact ⟨_, ((pn j.castSucc).hasStrictFDerivAt.mul hsum).sub (pn j.castSucc).hasStrictFDerivAt⟩
  choose Cj hCj using hcol
  let L : E →L[ℝ] ThetaSpace I J :=
    ContinuousLinearMap.prod (ContinuousLinearMap.pi Ri) (ContinuousLinearMap.pi Cj)
  have hL : HasStrictFDerivAt
      (fun x : E ↦ edgeMarginalMap x.2.1 x.2.2.1 (Matrix.of x.2.2.2) x.1) L pt :=
    (hasStrictFDerivAt_pi.mpr hRi).prodMk (hasStrictFDerivAt_pi.mpr hCj)
  refine ⟨L, hL, fun dθ ↦ ?_⟩
  let emb : ThetaSpace I J →L[ℝ] E := ContinuousLinearMap.inl ℝ (ThetaSpace I J) (ParamSpace I J)
  have hemb : HasStrictFDerivAt (fun θ : ThetaSpace I J ↦ (θ, pt.2)) emb pt.1 :=
    (ContinuousLinearMap.id ℝ (ThetaSpace I J)).hasStrictFDerivAt.prodMk
      (hasStrictFDerivAt_const pt.2 pt.1)
  have heq : L.comp emb = edgeMarginalThetaDeriv pt.2.1 pt.2.2.1 (Matrix.of pt.2.2.2) pt.1 :=
    (hL.comp pt.1 hemb).hasFDerivAt.unique
      (hasStrictFDerivAt_edgeMarginalMap_theta
        pt.2.1 pt.2.2.1 (Matrix.of pt.2.2.2) pt.1).hasFDerivAt
  exact DFunLike.congr_fun heq dθ

/-- Local Implicit Function Theorem envelope for `edgeMarginalMap` around `(θ^E, μ, ν, z⁰)`,
providing a scaling map `ψ : ParamSpace I J → ThetaSpace I J` that solves `edgeMarginalMap = 0`
and is Lipschitz on `Metric.ball (μ, ν, z⁰) ρ_IFT`. -/
private lemma exists_local_edge_implicit_map {I J : ℕ}
    {E : Finset (Fin I × Fin (J + 1))} {μ : Fin I → ℝ} {ν : Fin (J + 1) → ℝ}
    (hμ : (∀ i, 0 < μ i) ∧ ∑ i, μ i = 1) (hν : (∀ j, 0 < ν j) ∧ ∑ j, ν j = 1)
    (hconn : (edgeIndicatorMatrix E).supportGraph.Connected)
    (hfeas : Matrix.HasStrictSupportFeasible E μ ν) :
    let p₀ : ParamSpace I J := (μ, ν, fun i j ↦ edgeIndicatorMatrix E i j)
    ∃ (ψ : ParamSpace I J → ThetaSpace I J) (ρ_IFT C₁ : ℝ),
      0 < ρ_IFT ∧ 0 < C₁ ∧
      (∀ p ∈ Metric.ball p₀ ρ_IFT, edgeMarginalMap p.1 p.2.1 (Matrix.of p.2.2) (ψ p) = 0) ∧
      (∀ p ∈ Metric.ball p₀ ρ_IFT, ∀ q ∈ Metric.ball p₀ ρ_IFT, ‖ψ p - ψ q‖ ≤ C₁ * ‖p - q‖) := by
  intro p₀
  obtain ⟨θE, hθE, _⟩ := existsUnique_edge_scaling hμ hν hconn hfeas
  have hzero : edgeMarginalMap μ ν (edgeIndicatorMatrix E) θE = 0 :=
    edgeMarginalMap_eq_zero_of_edge_scaling hfeas hθE
  let pt : ThetaSpace I J × ParamSpace I J := (θE, p₀)
  obtain ⟨L, hL, hL_inl⟩ := exists_hasStrictFDerivAt_edgeMarginalMap_joint pt
  have hbij : Function.Bijective (edgeMarginalThetaDeriv μ ν (edgeIndicatorMatrix E) θE) := by
    have h := bijective_fderiv_edgeMarginalMap hμ hν hconn hθE
    have hf :=
      (hasStrictFDerivAt_edgeMarginalMap_theta μ ν (edgeIndicatorMatrix E) θE).hasFDerivAt.fderiv
    rwa [hf] at h
  let R : (ThetaSpace I J × ParamSpace I J) →L[ℝ] ParamSpace I J :=
    ContinuousLinearMap.snd ℝ (ThetaSpace I J) (ParamSpace I J)
  have hrange_L : L.range = ⊤ := LinearMap.range_eq_top.mpr fun y ↦ by
    obtain ⟨dθ, hdθ⟩ := hbij.2 y
    exact ⟨(dθ, 0), (hL_inl dθ).trans hdθ⟩
  have hrange_R : R.range = ⊤ := LinearMap.range_eq_top.mpr fun dp ↦ ⟨(0, dp), rfl⟩
  have hisCompl : IsCompl L.ker R.ker := by
    refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩
    · rintro ⟨dθ, dp⟩ hkerL hkerR
      have hdp : dp = 0 := hkerR; subst hdp
      have h0 : edgeMarginalThetaDeriv μ ν (edgeIndicatorMatrix E) θE dθ = 0 :=
        (hL_inl dθ).symm.trans hkerL
      simp [hbij.1 (h0.trans (map_zero _).symm)]
    · rw [eq_top_iff]; rintro ⟨dθ, dp⟩ _
      obtain ⟨u, hu⟩ := hbij.2 (-L (0, dp))
      rw [show (dθ, dp) = (u, dp) + (dθ - u, 0) by ext <;> simp]
      refine Submodule.add_mem_sup ?_ rfl
      change L (u, dp) = 0
      rw [show (u, dp) = (u, 0) + (0, dp) by ext <;> simp, map_add, hL_inl u]
      change edgeMarginalThetaDeriv μ ν (edgeIndicatorMatrix E) θE u + L (0, dp) = 0
      rw [hu, neg_add_cancel]
  let φ : ImplicitFunctionData ℝ (ThetaSpace I J × ParamSpace I J)
      (ThetaSpace I J) (ParamSpace I J) :=
    { leftFun := fun x ↦ edgeMarginalMap x.2.1 x.2.2.1 (Matrix.of x.2.2.2) x.1
      leftDeriv := L
      rightFun := Prod.snd
      rightDeriv := R
      pt := pt
      hasStrictFDerivAt_leftFun := hL
      hasStrictFDerivAt_rightFun := hasStrictFDerivAt_snd
      range_leftDeriv := hrange_L
      range_rightDeriv := hrange_R
      isCompl_ker := hisCompl }
  have hleft_pt : φ.leftFun φ.pt = 0 := hzero
  let ψ : ParamSpace I J → ThetaSpace I J := fun p ↦ (φ.implicitFunction 0 p).1
  have hstrict_imp : HasStrictFDerivAt (φ.implicitFunction 0)
      (fderiv ℝ (φ.implicitFunction 0) p₀) p₀ := by
    simpa [hleft_pt] using φ.hasStrictFDerivAt_implicitFunction_fderiv
  let g' : ParamSpace I J →L[ℝ] ThetaSpace I J :=
    (ContinuousLinearMap.fst ℝ _ _).comp (fderiv ℝ (φ.implicitFunction 0) p₀)
  have hev_lip := hstrict_imp.fst.isLittleO.eventuallyLE
  have hcont_zero : Continuous fun p : ParamSpace I J ↦ ((0 : ThetaSpace I J), p) :=
    continuous_const.prodMk continuous_id
  have hev_left : ∀ᶠ p : ParamSpace I J in 𝓝 p₀, φ.leftFun (φ.implicitFunction 0 p) = 0 := by
    have h := φ.leftFun_implicitFunction; rw [φ.prodFun_apply, hleft_pt] at h
    exact hcont_zero.continuousAt.eventually h
  have hev_right : ∀ᶠ p : ParamSpace I J in 𝓝 p₀, φ.rightFun (φ.implicitFunction 0 p) = p := by
    have h := φ.rightFun_implicitFunction; rw [φ.prodFun_apply, hleft_pt] at h
    exact hcont_zero.continuousAt.eventually h
  rw [Metric.eventually_nhds_iff_ball] at hev_lip hev_left hev_right
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := hev_lip
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := hev_left
  obtain ⟨r₃, hr₃_pos, hr₃⟩ := hev_right
  let ρ_IFT := min r₁ (min r₂ r₃)
  refine ⟨ψ, ρ_IFT, ‖g'‖ + 1, lt_min hr₁_pos (lt_min hr₂_pos hr₃_pos), by positivity, ?_, ?_⟩
  · intro p hp
    have hl := hr₂ p (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hp)
    have hr := hr₃ p (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hp)
    have hpair : φ.implicitFunction 0 p = (ψ p, p) := Prod.ext rfl hr
    simpa only [φ, hpair] using hl
  · intro p hp q hq
    have hp₁ := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_left _ _) hp)
    have hq₁ := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_left _ _) hq)
    have hbd := hr₁ (p, q) (Metric.mem_ball.mpr (by rw [Prod.dist_eq]; exact max_lt hp₁ hq₁))
    calc ‖ψ p - ψ q‖
        = ‖(ψ p - ψ q - g' (p - q)) + g' (p - q)‖ := by rw [sub_add_cancel]
      _ ≤ ‖ψ p - ψ q - g' (p - q)‖ + ‖g' (p - q)‖ := norm_add_le _ _
      _ ≤ ‖p - q‖ + ‖g'‖ * ‖p - q‖ := add_le_add hbd (g'.le_opNorm (p - q))
      _ = (‖g'‖ + 1) * ‖p - q‖ := by ring

private lemma softmin_eq_of_marginal_eq {κ : Type*} [Fintype κ] {m ε α : ℝ}
    (hm : 0 < m) (hε : 0 < ε) (w β cost : κ → ℝ)
    (hrow : ∑ k : κ, m * w k * Real.exp (-cost k / ε) * Real.exp (α + β k) = m) :
    -ε * Real.log (∑ k : κ, w k * Real.exp ((ε * β k - cost k) / ε)) = ε * α := by
  have h1 : m * Real.exp α * ∑ k : κ, w k * Real.exp ((ε * β k - cost k) / ε) = m := by
    conv_rhs => rw [← hrow]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : Real.exp α * Real.exp ((ε * β k - cost k) / ε) =
        Real.exp (-cost k / ε) * Real.exp (α + β k) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hε.ne']; ring
    calc m * Real.exp α * (w k * Real.exp ((ε * β k - cost k) / ε))
        = m * w k * (Real.exp α * Real.exp ((ε * β k - cost k) / ε)) := by ring
      _ = m * w k * Real.exp (-cost k / ε) * Real.exp (α + β k) := by rw [hexp]; ring
  have h2 : Real.exp α * ∑ k : κ, w k * Real.exp ((ε * β k - cost k) / ε) = 1 :=
    mul_left_cancel₀ hm.ne' (by linarith)
  have h3 : ∑ k : κ, w k * Real.exp ((ε * β k - cost k) / ε) = Real.exp (-α) := by
    calc ∑ k : κ, w k * Real.exp ((ε * β k - cost k) / ε)
        = Real.exp (-α) * (Real.exp α * ∑ k : κ, w k * Real.exp ((ε * β k - cost k) / ε)) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (-α) := by rw [h2, mul_one]
  rw [h3, Real.log_exp]; ring

/-- Any solution `θ = (α, v)` of `edgeMarginalMap m n' Z(ε) θ = 0` for positive probability
marginals `(m, n')` yields an explicit solution `(a + ε • α, b + ε • vExt v)` of
`IsSchrodingerPair` on `(ρ, σ)` whenever `ρ.real {i} = m i` and `σ.real {j} = n' j`. -/
private lemma isSchrodingerPair_of_edgeMarginalMap_eq_zero {I J : ℕ}
    {ρ : Measure (Fin I)} [IsProbabilityMeasure ρ]
    {σ : Measure (Fin (J + 1))} [IsProbabilityMeasure σ]
    {m : Fin I → ℝ} {n' : Fin (J + 1) → ℝ}
    (hm_eq : ∀ i, ρ.real {i} = m i) (hn_eq : ∀ j, σ.real {j} = n' j)
    (hm_pos : ∀ i, 0 < m i) (hn_pos : ∀ j, 0 < n' j)
    {c : Matrix (Fin I) (Fin (J + 1)) ℝ} {a : Fin I → ℝ} {b : Fin (J + 1) → ℝ}
    {ε : ℝ} (hε : 0 < ε) {θ : (Fin I → ℝ) × (Fin J → ℝ)}
    (hsol : edgeMarginalMap m n'
      (Matrix.of fun i j ↦ Real.exp (-(c i j - a i - b j) / ε)) θ = 0) :
    IsSchrodingerPair (fun q : Fin I × Fin (J + 1) ↦ c q.1 q.2) ε ρ σ
      ⟨fun i ↦ a i + ε * θ.1 i, continuous_of_discreteTopology⟩
      ⟨fun j ↦ b j + ε * vExt θ.2 j, continuous_of_discreteTopology⟩ := by
  let cbar : Matrix (Fin I) (Fin (J + 1)) ℝ := Matrix.of fun i j ↦ c i j - a i - b j
  let Z : Matrix (Fin I) (Fin (J + 1)) ℝ := Matrix.of fun i j ↦ Real.exp (-cbar i j / ε)
  let P : Matrix (Fin I) (Fin (J + 1)) ℝ :=
    Matrix.of fun i j ↦ m i * n' j * Z i j * Real.exp (θ.1 i + vExt θ.2 j)
  have hm_sum : ∑ i : Fin I, m i = 1 := by
    simp_rw [← hm_eq]
    rw [MeasureTheory.sum_measureReal_singleton Finset.univ, Finset.coe_univ, probReal_univ]
  have hn_sum : ∑ j : Fin (J + 1), n' j = 1 := by
    simp_rw [← hn_eq]
    rw [MeasureTheory.sum_measureReal_singleton Finset.univ, Finset.coe_univ, probReal_univ]
  have hrow_P : ∀ i : Fin I, ∑ j : Fin (J + 1), P i j = m i := fun i ↦ by
    have hi := congrFun (congrArg Prod.fst hsol) i
    simp only [edgeMarginalMap_fst_apply, Prod.fst_zero, Pi.zero_apply, sub_eq_zero] at hi
    rw [← hi, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [P, Z, cbar]; ring
  have hcol_cast : ∀ j : Fin J, ∑ i : Fin I, P i j.castSucc = n' j.castSucc := fun j ↦ by
    have hj := congrFun (congrArg Prod.snd hsol) j
    simp only [edgeMarginalMap_snd_apply, Prod.snd_zero, Pi.zero_apply, sub_eq_zero] at hj
    rw [← hj, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [P, Z, cbar]; ring
  have hcol_last : ∑ i : Fin I, P i (Fin.last J) = n' (Fin.last J) := by
    have htot : ∑ j : Fin (J + 1), ∑ i : Fin I, P i j = 1 := by
      rw [Finset.sum_comm]; simp_rw [hrow_P]; exact hm_sum
    rw [Fin.sum_univ_castSucc] at htot hn_sum; simp_rw [hcol_cast] at htot; linarith
  have hcol_P : ∀ j : Fin (J + 1), ∑ i : Fin I, P i j = n' j := Fin.lastCases hcol_last hcol_cast
  let fbar : C(Fin I, ℝ) := ⟨fun i ↦ ε * θ.1 i, continuous_of_discreteTopology⟩
  let gbar : C(Fin (J + 1), ℝ) := ⟨fun j ↦ ε * vExt θ.2 j, continuous_of_discreteTopology⟩
  have hbar_pair : IsSchrodingerPair (fun q : Fin I × Fin (J + 1) ↦ cbar q.1 q.2) ε ρ σ
      fbar gbar := by
    rw [isSchrodingerPair_iff]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · simp only [fbar, gbar, ContinuousMap.coe_mk, sinkhornOpY_def,
        integral_fintype_eq_sum_measureReal σ, hn_eq]
      exact (softmin_eq_of_marginal_eq (hm_pos i) hε n' (vExt θ.2) (fun j ↦ cbar i j)
        (hrow_P i)).symm
    · simp only [fbar, gbar, ContinuousMap.coe_mk, sinkhornOpX_def,
        integral_fintype_eq_sum_measureReal ρ, hm_eq]
      refine (softmin_eq_of_marginal_eq (hn_pos j) hε m θ.1 (fun i ↦ cbar i j) ?_).symm
      conv_rhs => rw [← hcol_P j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [P, Z]
      rw [show vExt θ.2 j + θ.1 i = θ.1 i + vExt θ.2 j by ring]; ring
  let aC : C(Fin I, ℝ) := ⟨a, continuous_of_discreteTopology⟩
  let bC : C(Fin (J + 1), ℝ) := ⟨b, continuous_of_discreteTopology⟩
  have hshift := (isSchrodingerPair_add_separable_iff
    (hc := (continuous_of_discreteTopology : Continuous fun q : Fin I × Fin (J + 1) ↦ cbar q.1 q.2))
    aC bC hε ρ σ fbar gbar).mpr hbar_pair
  have hc_eq : (fun z : Fin I × Fin (J + 1) ↦ cbar z.1 z.2 + aC z.1 + bC z.2) =
      fun q : Fin I × Fin (J + 1) ↦ c q.1 q.2 := by ext ⟨i, j⟩; dsimp [cbar, aC, bC]; ring
  have hf_eq : fbar + aC = ⟨fun i ↦ a i + ε * θ.1 i, continuous_of_discreteTopology⟩ := by
    ext i; dsimp [fbar, aC]; ring
  have hg_eq : gbar + bC = ⟨fun j ↦ b j + ε * vExt θ.2 j, continuous_of_discreteTopology⟩ := by
    ext j; dsimp [gbar, bC]; ring
  rwa [hc_eq, hf_eq, hg_eq] at hshift

/-- Hoeffding tail bound for a single empirical coordinate mass
`|(empiricalMeasure x).real {k} - w k|` on a finite state space `ι`. -/
private lemma measureReal_abs_empiricalMeasure_singleton_sub_ge_le {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {w : ι → ℝ}
    (hw_nn : ∀ k, 0 ≤ w k) (hw_sum : ∑ k, w k = 1) {n : ℕ} (hn : 0 < n) (k : ι)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.finiteWeightMeasure w).real
      {x : Fin n → ι | t ≤ |(empiricalMeasure x).real {k} - w k|} ≤
        2 * Real.exp (-2 * (n : ℝ) * t ^ 2) := by
  let P := ProbabilityTheory.finiteWeightMeasure w
  have : IsProbabilityMeasure P :=
    ProbabilityTheory.isProbabilityMeasure_finiteWeightMeasure hw_nn hw_sum
  let ind : ι → ℝ := ({k} : Set ι).indicator 1
  have hind_meas : Measurable ind := measurable_const.indicator (measurableSet_singleton k)
  have hind_bdd : ∀ᵐ z ∂P, ind z ∈ Set.Icc (0 : ℝ) 1 :=
    ae_of_all P fun z ↦ by dsimp [ind]; by_cases hz : z ∈ ({k} : Set ι) <;> simp [hz]
  have hint_P : ∫ z, ind z ∂P = w k := by
    rw [ProbabilityTheory.integral_finiteWeightMeasure hw_nn ind, dotProduct]; classical
    have hcongr : ∑ j : ι, w j * ind j = ∑ j : ι, if j = k then w j else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp [ind]; by_cases hj : j = k <;> simp [hj]
    rw [hcongr, Finset.sum_ite_eq' Finset.univ k (fun j ↦ w j)]; simp
  have hemp_eq : ∀ x : Fin n → ι,
      ProbabilityTheory.empiricalExpectation x ind = (empiricalMeasure x).real {k} := fun x ↦ by
    rw [← integral_empiricalMeasure x ind]
    have : IsProbabilityMeasure (empiricalMeasure x) := isProbabilityMeasure_empiricalMeasure hn x
    simp [ind]
  have hhoef := ProbabilityTheory.measureReal_abs_empiricalExpectation_sub_integral_ge_le_hoeffding
    (P := P) hn hind_meas zero_lt_one hind_bdd ht
  have hset : {x : Fin n → ι | t ≤ |ProbabilityTheory.empiricalExpectation x ind - ∫ z, ind z ∂P|} =
      {x : Fin n → ι | t ≤ |(empiricalMeasure x).real {k} - w k|} := by
    ext x; simp [hemp_eq x, hint_P]
  rw [hset] at hhoef; simpa using hhoef

/-- High-probability `O(ε n^{-1/2})` convergence rate in quotient supremum distance for empirical
Sinkhorn potentials in a connected tight-graph discrete model. -/
theorem discrete_tight_graph_rate_bound {I J : ℕ} {μ : Fin I → ℝ} {ν : Fin (J + 1) → ℝ}
    {c : Matrix (Fin I) (Fin (J + 1)) ℝ} (hmodel : IsTightGraphModel μ ν c) :
    ∃ ε₀ > 0, ∃ η₀ > 0, ∃ C₀ > 0,
      ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∀ {n : ℕ}, 0 < n →
      ∀ {δ : ℝ}, 0 < δ → δ < 1 →
      √(Real.log (2 * (I + (J + 1)) / δ) / (2 * n)) ≤ η₀ →
      ∀ {f : C(Fin I, ℝ)} {g : C(Fin (J + 1), ℝ)},
        IsSchrodingerPair (fun q : Fin I × Fin (J + 1) ↦ c q.1 q.2) ε
          (ProbabilityTheory.finiteWeightMeasure μ) (ProbabilityTheory.finiteWeightMeasure ν) f g →
      ∀ {fhat : (Fin n → Fin I) → (Fin n → Fin (J + 1)) → C(Fin I, ℝ)}
        {ghat : (Fin n → Fin I) → (Fin n → Fin (J + 1)) → C(Fin (J + 1), ℝ)},
        (∀ x y, IsSchrodingerPair (fun q : Fin I × Fin (J + 1) ↦ c q.1 q.2) ε
          (empiricalMeasure x) (empiricalMeasure y) (fhat x y) (ghat x y)) →
      1 - δ ≤
        ((Measure.pi fun _ : Fin n ↦ ProbabilityTheory.finiteWeightMeasure μ).prod
          (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.finiteWeightMeasure ν)).real
          {p : (Fin n → Fin I) × (Fin n → Fin (J + 1)) |
            dist (Submodule.Quotient.mk (p := constSubmodule (Fin I)) (fhat p.1 p.2))
              (Submodule.Quotient.mk (p := constSubmodule (Fin I)) f) ≤
              C₀ * ε * √(Real.log (2 * (I + (J + 1)) / δ) / n)} := by
  have : Nonempty (Fin I) := Fin.pos_iff_nonempty.mp hmodel.pos_rows
  obtain ⟨hμ, hν, a, b, -, hcbar_pos, hconn, hfeas⟩ := hmodel
  let cbar : Matrix (Fin I) (Fin (J + 1)) ℝ := Matrix.of fun i j ↦ c i j - a i - b j
  let E : Finset (Fin I × Fin (J + 1)) := tightEdgeSet cbar
  let z₀ : Fin I → Fin (J + 1) → ℝ := fun i j ↦ edgeIndicatorMatrix E i j
  obtain ⟨ψ, ρ_IFT, C₁, hρ_pos, hC₁_pos, hψ_sol, hψ_lip⟩ :=
    exists_local_edge_implicit_map hμ hν hconn hfeas
  have hε₀_exists : ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∀ (i : Fin I) (j : Fin (J + 1)), |Real.exp (-cbar i j / ε) - z₀ i j| ≤ ρ_IFT / 2 := by
    by_cases hcompl : (Finset.univ \ E).Nonempty
    · let Δ₀ : ℝ := (Finset.univ \ E).inf' hcompl fun q ↦ cbar q.1 q.2
      have hΔ₀_pos : 0 < Δ₀ :=
        (Finset.lt_inf'_iff hcompl).mpr fun q hq ↦ hcbar_pos q.1 q.2 (Finset.mem_sdiff.mp hq).2
      let r : ℝ := min (ρ_IFT / 2) (1 / 2)
      have hr_pos : 0 < r := lt_min (half_pos hρ_pos) (by norm_num)
      have hr_lt_one : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
      have hneg_log_pos : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr_pos hr_lt_one)
      refine ⟨Δ₀ / (-Real.log r), div_pos hΔ₀_pos hneg_log_pos, fun {ε} hε hε₀ i j ↦ ?_⟩
      by_cases hij : (i, j) ∈ E
      · rw [mem_tightEdgeSet_iff.mp hij]
        simp only [z₀, edgeIndicatorMatrix_apply, hij, ↓reduceIte, neg_zero, zero_div,
          Real.exp_zero, sub_self, abs_zero]
        positivity
      · have hΔ_le : Δ₀ ≤ cbar i j :=
          Finset.inf'_le (fun q ↦ cbar q.1 q.2) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hij⟩)
        have hdiv_ge : -Real.log r ≤ Δ₀ / ε :=
          (le_div_iff₀ hε).mpr (by linarith [(le_div_iff₀ hneg_log_pos).mp hε₀])
        have hexp_le : Real.exp (-cbar i j / ε) ≤ r := by
          calc Real.exp (-cbar i j / ε)
              ≤ Real.exp (-Δ₀ / ε) := Real.exp_le_exp.mpr
                (div_le_div_of_nonneg_right (neg_le_neg hΔ_le) hε.le)
            _ ≤ Real.exp (Real.log r) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
            _ = r := Real.exp_log hr_pos
        simp only [z₀, edgeIndicatorMatrix_apply, hij, ↓reduceIte, sub_zero,
          abs_of_pos (Real.exp_pos _)]
        exact hexp_le.trans (min_le_left _ _)
    · refine ⟨1, zero_lt_one, fun {ε} _ _ i j ↦ ?_⟩
      have hij : (i, j) ∈ E := by
        by_contra hnot; exact hcompl ⟨(i, j), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩⟩
      rw [mem_tightEdgeSet_iff.mp hij]
      simp only [z₀, edgeIndicatorMatrix_apply, hij, ↓reduceIte, neg_zero, zero_div,
        Real.exp_zero, sub_self, abs_zero]
      positivity
  obtain ⟨ε₀, hε₀_pos, hε₀_bd⟩ := hε₀_exists
  have hI_univ : (Finset.univ : Finset (Fin I)).Nonempty := Finset.univ_nonempty
  have hJ_univ : (Finset.univ : Finset (Fin (J + 1))).Nonempty := Finset.univ_nonempty
  let μ_min : ℝ := Finset.univ.inf' hI_univ μ
  let ν_min : ℝ := Finset.univ.inf' hJ_univ ν
  have hμ_min_pos : 0 < μ_min := (Finset.lt_inf'_iff hI_univ).mpr fun i _ ↦ hμ.1 i
  have hν_min_pos : 0 < ν_min := (Finset.lt_inf'_iff hJ_univ).mpr fun j _ ↦ hν.1 j
  let η₀ : ℝ := min (ρ_IFT / 2) (min (μ_min / 2) (ν_min / 2))
  have hη₀_pos : 0 < η₀ :=
    lt_min (half_pos hρ_pos) (lt_min (half_pos hμ_min_pos) (half_pos hν_min_pos))
  refine ⟨ε₀, hε₀_pos, η₀, hη₀_pos, C₁, hC₁_pos, ?_⟩
  intro ε hε hε₀ n hn δ hδ₀ hδ₁ ht f g hpop fhat ghat hemp
  let Pμ := ProbabilityTheory.finiteWeightMeasure μ
  let Pν := ProbabilityTheory.finiteWeightMeasure ν
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ (hμ.1 i).le
  have hν_nn : ∀ j, 0 ≤ ν j := fun j ↦ (hν.1 j).le
  have : IsProbabilityMeasure Pμ :=
    ProbabilityTheory.isProbabilityMeasure_finiteWeightMeasure hμ_nn hμ.2
  have : IsProbabilityMeasure Pν :=
    ProbabilityTheory.isProbabilityMeasure_finiteWeightMeasure hν_nn hν.2
  let M : ℝ := (I : ℝ) + ((J : ℝ) + 1)
  have hM_ge_one : 1 ≤ M := by
    dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) I, Nat.cast_nonneg (α := ℝ) J]
  have hM_pos : 0 < M := by linarith
  let t : ℝ := √(Real.log (2 * M / δ) / (2 * (n : ℝ)))
  have ht_le_η₀ : t ≤ η₀ := ht
  have hlog_pos : 0 < Real.log (2 * M / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ₀]; linarith)
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  let zε : Fin I → Fin (J + 1) → ℝ := fun i j ↦ Real.exp (-cbar i j / ε)
  have hzε_dist : dist zε z₀ ≤ ρ_IFT / 2 :=
    (dist_pi_le_iff (half_pos hρ_pos).le).mpr fun i ↦
      (dist_pi_le_iff (half_pos hρ_pos).le).mpr fun j ↦ by
        simpa [Real.dist_eq] using hε₀_bd hε hε₀ i j
  have hp_pop_mem : (μ, ν, zε) ∈ Metric.ball (μ, ν, z₀) ρ_IFT := by
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    exact max_lt hρ_pos (max_lt hρ_pos (hzε_dist.trans_lt (half_lt_self hρ_pos)))
      |>.trans_le' (by simp)
  let θ_pop := ψ (μ, ν, zε)
  let f_IFT : C(Fin I, ℝ) := ⟨fun i ↦ a i + ε * θ_pop.1 i, continuous_of_discreteTopology⟩
  let g_IFT : C(Fin (J + 1), ℝ) :=
    ⟨fun j ↦ b j + ε * vExt θ_pop.2 j, continuous_of_discreteTopology⟩
  have hpop_IFT : IsSchrodingerPair (fun q : Fin I × Fin (J + 1) ↦ c q.1 q.2) ε
      Pμ Pν f_IFT g_IFT :=
    isSchrodingerPair_of_edgeMarginalMap_eq_zero
      (fun i ↦ ProbabilityTheory.finiteWeightMeasure_real_singleton i (hμ_nn i))
      (fun j ↦ ProbabilityTheory.finiteWeightMeasure_real_singleton j (hν_nn j))
      hμ.1 hν.1 hε (hψ_sol (μ, ν, zε) hp_pop_mem)
  have hmkQ_pop : Submodule.Quotient.mk (p := constSubmodule (Fin I)) f =
      Submodule.Quotient.mk (p := constSubmodule (Fin I)) f_IFT :=
    (unique_isSchrodingerPair Pμ Pν continuous_of_discreteTopology hε hpop hpop_IFT).1
  let PnX : Measure (Fin n → Fin I) := Measure.pi fun _ : Fin n ↦ Pμ
  let PnY : Measure (Fin n → Fin (J + 1)) := Measure.pi fun _ : Fin n ↦ Pν
  let Pn := PnX.prod PnY
  let BadX : Fin I → Set (Fin n → Fin I) :=
    fun i ↦ {x | t ≤ |(empiricalMeasure x).real {i} - μ i|}
  let BadY : Fin (J + 1) → Set (Fin n → Fin (J + 1)) :=
    fun j ↦ {y | t ≤ |(empiricalMeasure y).real {j} - ν j|}
  let Bad : Set ((Fin n → Fin I) × (Fin n → Fin (J + 1))) :=
    (⋃ i : Fin I, BadX i ×ˢ Set.univ) ∪ (⋃ j : Fin (J + 1), Set.univ ×ˢ BadY j)
  have hBad_meas : MeasurableSet Bad :=
    MeasurableSet.union
      (MeasurableSet.iUnion fun _ ↦ (isOpen_discrete _).measurableSet.prod MeasurableSet.univ)
      (MeasurableSet.iUnion fun _ ↦ MeasurableSet.univ.prod (isOpen_discrete _).measurableSet)
  have hexp_tail : 2 * Real.exp (-2 * (n : ℝ) * t ^ 2) = δ / M := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have htsq : t ^ 2 = Real.log (2 * M / δ) / (2 * (n : ℝ)) :=
      Real.sq_sqrt (div_nonneg hlog_pos.le (by positivity))
    have harg : -2 * (n : ℝ) * t ^ 2 = -Real.log (2 * M / δ) := by
      rw [htsq]; field_simp [hn_pos.ne']
    rw [harg, Real.exp_neg, Real.exp_log (div_pos (by positivity) hδ₀)]
    field_simp [hM_pos.ne', hδ₀.ne']
  have hBadX_le : ∀ i : Fin I, Pn.real (BadX i ×ˢ Set.univ) ≤ δ / M := fun i ↦ by
    rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul, measure_univ, ENNReal.toReal_one,
      mul_one]
    exact (measureReal_abs_empiricalMeasure_singleton_sub_ge_le hμ_nn hμ.2 hn i ht_nonneg).trans_eq
      hexp_tail
  have hBadY_le : ∀ j : Fin (J + 1), Pn.real (Set.univ ×ˢ BadY j) ≤ δ / M := fun j ↦ by
    rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul, measure_univ, ENNReal.toReal_one,
      one_mul]
    exact (measureReal_abs_empiricalMeasure_singleton_sub_ge_le hν_nn hν.2 hn j ht_nonneg).trans_eq
      hexp_tail
  have hBad_prob : Pn.real Bad ≤ δ := by
    calc Pn.real Bad
        ≤ Pn.real (⋃ i : Fin I, BadX i ×ˢ Set.univ) +
            Pn.real (⋃ j : Fin (J + 1), Set.univ ×ˢ BadY j) := measureReal_union_le _ _
      _ ≤ (∑ i : Fin I, Pn.real (BadX i ×ˢ Set.univ)) +
            ∑ j : Fin (J + 1), Pn.real (Set.univ ×ˢ BadY j) :=
          add_le_add (measureReal_iUnion_fintype_le _) (measureReal_iUnion_fintype_le _)
      _ ≤ (∑ _ : Fin I, δ / M) + ∑ _ : Fin (J + 1), δ / M :=
          add_le_add (Finset.sum_le_sum fun i _ ↦ hBadX_le i)
            (Finset.sum_le_sum fun j _ ↦ hBadY_le j)
      _ = δ := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          dsimp [M]; field_simp [hM_pos.ne']
  have hGood_prob : 1 - δ ≤ Pn.real Badᶜ := by
    rw [probReal_compl_eq_one_sub hBad_meas]; linarith
  refine hGood_prob.trans (measureReal_mono fun p hp ↦ ?_)
  have hx_lt : ∀ i : Fin I, |(empiricalMeasure p.1).real {i} - μ i| < t := fun i ↦ by
    by_contra hge; exact hp (Or.inl (Set.mem_iUnion.mpr ⟨i, not_lt.mp hge, trivial⟩))
  have hy_lt : ∀ j : Fin (J + 1), |(empiricalMeasure p.2).real {j} - ν j| < t := fun j ↦ by
    by_contra hge; exact hp (Or.inr (Set.mem_iUnion.mpr ⟨j, trivial, not_lt.mp hge⟩))
  let mhat : Fin I → ℝ := fun i ↦ (empiricalMeasure p.1).real {i}
  let nhat : Fin (J + 1) → ℝ := fun j ↦ (empiricalMeasure p.2).real {j}
  have : IsProbabilityMeasure (empiricalMeasure p.1) := isProbabilityMeasure_empiricalMeasure hn p.1
  have : IsProbabilityMeasure (empiricalMeasure p.2) := isProbabilityMeasure_empiricalMeasure hn p.2
  have hmhat_pos : ∀ i : Fin I, 0 < mhat i := fun i ↦ by
    have hle : |mhat i - μ i| ≤ μ_min / 2 :=
      (hx_lt i).le.trans (ht_le_η₀.trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith [(abs_le.mp hle).1, Finset.inf'_le μ (Finset.mem_univ i)]
  have hnhat_pos : ∀ j : Fin (J + 1), 0 < nhat j := fun j ↦ by
    have hle : |nhat j - ν j| ≤ ν_min / 2 :=
      (hy_lt j).le.trans (ht_le_η₀.trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith [(abs_le.mp hle).1, Finset.inf'_le ν (Finset.mem_univ j)]
  have hmhat_dist : dist mhat μ ≤ t := (dist_pi_le_iff ht_nonneg).mpr fun i ↦ (hx_lt i).le
  have hnhat_dist : dist nhat ν ≤ t := (dist_pi_le_iff ht_nonneg).mpr fun j ↦ (hy_lt j).le
  have hp_emp_mem : (mhat, nhat, zε) ∈ Metric.ball (μ, ν, z₀) ρ_IFT := by
    have ht_lt : t < ρ_IFT := ht_le_η₀.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hρ_pos))
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    exact max_lt (hmhat_dist.trans_lt ht_lt)
      (max_lt (hnhat_dist.trans_lt ht_lt) (hzε_dist.trans_lt (half_lt_self hρ_pos)))
  let θ_emp := ψ (mhat, nhat, zε)
  let fhat_IFT : C(Fin I, ℝ) := ⟨fun i ↦ a i + ε * θ_emp.1 i, continuous_of_discreteTopology⟩
  let ghat_IFT : C(Fin (J + 1), ℝ) :=
    ⟨fun j ↦ b j + ε * vExt θ_emp.2 j, continuous_of_discreteTopology⟩
  have hemp_IFT : IsSchrodingerPair (fun q : Fin I × Fin (J + 1) ↦ c q.1 q.2) ε
      (empiricalMeasure p.1) (empiricalMeasure p.2) fhat_IFT ghat_IFT :=
    isSchrodingerPair_of_edgeMarginalMap_eq_zero (fun _ ↦ rfl) (fun _ ↦ rfl)
      hmhat_pos hnhat_pos hε (hψ_sol (mhat, nhat, zε) hp_emp_mem)
  have hmkQ_emp : Submodule.Quotient.mk (p := constSubmodule (Fin I)) (fhat p.1 p.2) =
      Submodule.Quotient.mk (p := constSubmodule (Fin I)) fhat_IFT :=
    (unique_isSchrodingerPair (empiricalMeasure p.1) (empiricalMeasure p.2)
      continuous_of_discreteTopology hε (hemp p.1 p.2) hemp_IFT).1
  have hdiff_norm : ‖(mhat, nhat, zε) - (μ, ν, zε)‖ ≤ t := by
    have hsub : (mhat, nhat, zε) - (μ, ν, zε) = (mhat - μ, (nhat - ν, 0)) := by ext <;> simp
    rw [hsub, Prod.norm_mk, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _),
      ← dist_eq_norm, ← dist_eq_norm]
    exact max_le hmhat_dist hnhat_dist
  have hθ_lip : ‖θ_emp - θ_pop‖ ≤ C₁ * t :=
    (hψ_lip (mhat, nhat, zε) hp_emp_mem (μ, ν, zε) hp_pop_mem).trans
      (mul_le_mul_of_nonneg_left hdiff_norm hC₁_pos.le)
  have hf_norm : ‖fhat_IFT - f_IFT‖ ≤ C₁ * ε * t := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun i ↦ ?_
    have hcoord : ‖(θ_emp - θ_pop).1 i‖ ≤ ‖θ_emp - θ_pop‖ :=
      (norm_le_pi_norm (θ_emp - θ_pop).1 i).trans (le_max_left _ _)
    have heq : ‖(fhat_IFT - f_IFT) i‖ = ε * ‖(θ_emp - θ_pop).1 i‖ := by
      simp only [fhat_IFT, f_IFT, ContinuousMap.sub_apply, ContinuousMap.coe_mk, Prod.fst_sub,
        Pi.sub_apply, Real.norm_eq_abs]
      rw [show a i + ε * θ_emp.1 i - (a i + ε * θ_pop.1 i) = ε * (θ_emp.1 i - θ_pop.1 i) by ring,
        abs_mul, abs_of_pos hε]
    rw [heq]
    calc ε * ‖(θ_emp - θ_pop).1 i‖
        ≤ ε * ‖θ_emp - θ_pop‖ := mul_le_mul_of_nonneg_left hcoord hε.le
      _ ≤ ε * (C₁ * t) := mul_le_mul_of_nonneg_left hθ_lip hε.le
      _ = C₁ * ε * t := by ring
  have ht_le_rate : t ≤ √(Real.log (2 * M / δ) / (n : ℝ)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hlog_pos.le (Nat.cast_pos.mpr hn) (by linarith))
  change dist (Submodule.Quotient.mk (p := constSubmodule (Fin I)) (fhat p.1 p.2))
    (Submodule.Quotient.mk (p := constSubmodule (Fin I)) f) ≤
    C₁ * ε * √(Real.log (2 * M / δ) / (n : ℝ))
  rw [hmkQ_emp, hmkQ_pop]
  exact (dist_mkQ_le_norm fhat_IFT f_IFT).trans
    (hf_norm.trans (mul_le_mul_of_nonneg_left ht_le_rate (by positivity)))

/-- Concrete non-vacuity witness: the nonseparable cost `Matrix.of ![![0, 0], ![1, 0]]` on
`Fin 2 × Fin 2` with marginals `μ = ![2/3, 1/3]` and `ν = ![1/3, 2/3]` satisfies
`IsTightGraphModel`. -/
theorem exists_isTightGraphModel_fin2 :
    ∃ (μ : Fin 2 → ℝ) (ν : Fin 2 → ℝ) (c : Matrix (Fin 2) (Fin 2) ℝ),
      IsTightGraphModel μ ν c ∧
      ¬ ∃ (a : Fin 2 → ℝ) (b : Fin 2 → ℝ), ∀ i j, c i j = a i + b j := by
  let μ : Fin 2 → ℝ := ![2 / 3, 1 / 3]
  let ν : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  let c : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]
  refine ⟨μ, ν, c, ?_, ?_⟩
  · refine ⟨⟨fun i ↦ by fin_cases i <;> simp [μ], by rw [Fin.sum_univ_two]; norm_num [μ]⟩,
      ⟨fun j ↦ by fin_cases j <;> simp [ν], by rw [Fin.sum_univ_two]; norm_num [ν]⟩,
      0, 0, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [c],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [c] at hij ⊢, ⟨fun u v ↦ ?_⟩, ?_⟩
    · let G := (edgeIndicatorMatrix (tightEdgeSet
        (Matrix.of fun i j : Fin 2 ↦ c i j - (0 : Fin 2 → ℝ) i - (0 : Fin 2 → ℝ) j))).supportGraph
      have hadj00 : G.Adj (.inl 0) (.inr 0) := by rw [Matrix.supportGraph_adj_inl_inr]; simp [c]
      have hadj01 : G.Adj (.inl 0) (.inr 1) := by rw [Matrix.supportGraph_adj_inl_inr]; simp [c]
      have hadj11 : G.Adj (.inl 1) (.inr 1) := by rw [Matrix.supportGraph_adj_inl_inr]; simp [c]
      have hreach : ∀ x : Fin 2 ⊕ Fin 2, G.Reachable (.inl 0) x := by
        rintro (i | j)
        · fin_cases i
          · exact SimpleGraph.Reachable.refl _
          · exact hadj01.reachable.trans hadj11.symm.reachable
        · fin_cases j
          · exact hadj00.reachable
          · exact hadj01.reachable
      exact (hreach u).symm.trans (hreach v)
    · let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 3, 1 / 3], ![0, 1 / 3]]
      refine ⟨Q, ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Q],
        (Matrix.hasMarginals_def _ _ _).mpr
          ⟨fun i ↦ by fin_cases i <;> (rw [Fin.sum_univ_two]; norm_num [Q, μ]),
           fun j ↦ by fin_cases j <;> (rw [Fin.sum_univ_two]; norm_num [Q, ν])⟩,
        fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [c, Q] at hij ⊢⟩,
        fun ⟨i, j⟩ hp ↦ by fin_cases i <;> fin_cases j <;> simp [c, Q] at hp ⊢⟩
  · rintro ⟨a, b, hab⟩
    have h00 := hab 0 0; have h01 := hab 0 1; have h10 := hab 1 0; have h11 := hab 1 1
    simp [c] at h00 h01 h10 h11; linarith

end DiscretePolyRate

end Papers.arxiv_2608_29152

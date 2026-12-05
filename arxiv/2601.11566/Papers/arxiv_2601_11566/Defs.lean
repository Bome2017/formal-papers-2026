module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gurkirat Wadhwa, Priyank Sinha, "On
   Analyzing the Conditions for Stability of Opportunistic Supply Chains Under Network Growth",
   arXiv:2601.11566 (v1), https://arxiv.org/abs/2601.11566. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.BrownianMotion.Geometric.Basic

/-!
# Core Definitions for Opportunistic Supply Chains (`arXiv:2601.11566`, Sections 2 & 4.1, App. A)

This module defines the model primitives, canonical API lemmas (`_def`, `_apply`, `_iff`), and
resilience metrics of Gurkirat Wadhwa and Priyank Sinha, *"On Analyzing the Conditions for Stability
of Opportunistic Supply Chains Under Network Growth"* (`arXiv:2601.11566v1`):

1. **Network representation (Section 2.1)**: `edgeIndicator`, `outgoingLinks`,
   `IsSingleEdgeToggle`, and `IsUnilateralOutgoingMod`.
2. **Stochastic pricing via GBM (Section 2.2, Eqs. (1)–(2))**: `supplierPrice` on top of
   `TauCeti.Probability.geometricBrownianMotion`.
3. **Contracts, profit, and consumer utility (Section 2.3, Eqs. (3)–(8))**: `SupplierContract`,
   `supplierContractAt`, `effectiveUnitCost`, `totalProcurementCost`,
   `realizedDistributorProfit`, `expectedDistributorProfit`, `linearDemandPrice`,
   `optimalCustomerQuantity`, `customerWTP`, `customerExpenditure`, and `customerUtility`.
4. **Bayesian and smoothed trust beliefs (Section 2.4 & Appendix A, Eqs. (9), (13)–(16))**:
   `smoothedBeliefUpdate`, `bayesBeliefUpdate`, `recursiveTypeBeliefUpdate`, and `beliefOdds`.
5. **LOLOG network evolution (Section 2.5, Eq. (10))**: `lologLinearScore`, `lologPartitionFun`,
   `lologConfigProb`, and `lologToggleProb` (paired with `Real.sigmoid` in `ModelFormulation`).
6. **Resilience metrics (Section 4.1)**: `meanLinkSurvivalProb`, `nodeChurnRate`,
   `avgMeanLinkSurvivalProb`, and `avgNodeChurnRate`.

## Main declarations

- `Papers.arxiv_2601_11566.edgeIndicator`, `Papers.arxiv_2601_11566.outgoingLinks`,
  `Papers.arxiv_2601_11566.IsSingleEdgeToggle`,
  `Papers.arxiv_2601_11566.IsUnilateralOutgoingMod`.
- `Papers.arxiv_2601_11566.supplierPrice`, `Papers.arxiv_2601_11566.SupplierContract`,
  `Papers.arxiv_2601_11566.supplierContractAt`,
  `Papers.arxiv_2601_11566.effectiveUnitCost`,
  `Papers.arxiv_2601_11566.totalProcurementCost`,
  `Papers.arxiv_2601_11566.realizedDistributorProfit`,
  `Papers.arxiv_2601_11566.expectedDistributorProfit`.
- `Papers.arxiv_2601_11566.linearDemandPrice`,
  `Papers.arxiv_2601_11566.optimalCustomerQuantity`, `Papers.arxiv_2601_11566.customerWTP`,
  `Papers.arxiv_2601_11566.customerExpenditure`, `Papers.arxiv_2601_11566.customerUtility`.
- `Papers.arxiv_2601_11566.smoothedBeliefUpdate`, `Papers.arxiv_2601_11566.bayesBeliefUpdate`,
  `Papers.arxiv_2601_11566.recursiveTypeBeliefUpdate`, `Papers.arxiv_2601_11566.beliefOdds`.
- `Papers.arxiv_2601_11566.lologLinearScore`, `Papers.arxiv_2601_11566.lologPartitionFun`,
  `Papers.arxiv_2601_11566.lologConfigProb`, `Papers.arxiv_2601_11566.lologToggleProb`.
- `Papers.arxiv_2601_11566.meanLinkSurvivalProb`, `Papers.arxiv_2601_11566.nodeChurnRate`,
  `Papers.arxiv_2601_11566.avgMeanLinkSurvivalProb`,
  `Papers.arxiv_2601_11566.avgNodeChurnRate`.

## Source correspondence

Anchored to `output.tex`:
- Section 2.1 (lines 216–225): network configurations and link modification predicates.
- Section 2.2 (Eqs. (1)–(2)): GBM price.
- Section 2.3 (Eqs. (3)–(8)): contracts, profits, and consumer surplus.
- Section 2.4 (Eq. (9)) and Appendix A (Eqs. (13)–(16)): belief updating.
- Section 2.5 (Eq. (10)): LOLOG network probabilities.
- Section 4.1 (Resilience Metrics, lines 823–839): `MLSP(t)`, `NCR(t)`, and temporal averages.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped NNReal ENNReal

namespace Papers.arxiv_2601_11566

/-! ### Section 2.1: Network Representation -/

/-- Binary indicator `𝟙_{(i, j) ∈ G} ∈ {0, 1}` of a directed link `e = (i, j)` in a supply-chain
network configuration `G : Finset (V × V)`. -/
def edgeIndicator {V : Type*} [DecidableEq V] (G : Finset (V × V)) (e : V × V) : ℝ :=
  if e ∈ G then 1 else 0

/-- Definitional equation for `edgeIndicator`. -/
theorem edgeIndicator_def {V : Type*} [DecidableEq V] (G : Finset (V × V)) (e : V × V) :
    edgeIndicator G e = if e ∈ G then 1 else 0 := by
  rfl

@[simp, grind =]
theorem edgeIndicator_apply {V : Type*} [DecidableEq V] (G : Finset (V × V)) (e : V × V) :
    edgeIndicator G e = if e ∈ G then 1 else 0 := by
  rfl

/-- The finite set of active outgoing directed links from agent `i ∈ V` in network configuration
`G : Finset (V × V)`. -/
def outgoingLinks {V : Type*} [DecidableEq V] (G : Finset (V × V)) (i : V) : Finset (V × V) :=
  G.filter (fun e ↦ e.1 = i)

/-- Definitional equation for `outgoingLinks`. -/
theorem outgoingLinks_def {V : Type*} [DecidableEq V] (G : Finset (V × V)) (i : V) :
    outgoingLinks G i = G.filter (fun e ↦ e.1 = i) := by
  rfl

@[simp, grind =]
theorem mem_outgoingLinks_iff {V : Type*} [DecidableEq V] {G : Finset (V × V)} {i : V}
    {e : V × V} : e ∈ outgoingLinks G i ↔ e ∈ G ∧ e.1 = i := by
  rw [outgoingLinks_def]
  exact Finset.mem_filter

/-- Predicate stating that network configurations `G` and `G'` differ by toggling (adding or
removing) a single directed edge. -/
def IsSingleEdgeToggle {V : Type*} [DecidableEq V] (G G' : Finset (V × V)) : Prop :=
  (symmDiff G G').card = 1

/-- Definitional equivalence for `IsSingleEdgeToggle`. -/
theorem isSingleEdgeToggle_def {V : Type*} [DecidableEq V] (G G' : Finset (V × V)) :
    IsSingleEdgeToggle G G' ↔ (symmDiff G G').card = 1 := by
  rfl

@[simp, grind =]
theorem isSingleEdgeToggle_iff {V : Type*} [DecidableEq V] (G G' : Finset (V × V)) :
    IsSingleEdgeToggle G G' ↔ (symmDiff G G').card = 1 := by
  rfl

/-- Predicate stating that network configuration `G'` is obtained from `G` by agent `i ∈ V`
unilaterally modifying only its own set of outgoing links, leaving all links with source `≠ i`
unchanged. -/
def IsUnilateralOutgoingMod {V : Type*} (i : V) (G G' : Finset (V × V)) : Prop :=
  ∀ e : V × V, e.1 ≠ i → (e ∈ G' ↔ e ∈ G)

/-- Definitional equivalence for `IsUnilateralOutgoingMod`. -/
theorem isUnilateralOutgoingMod_def {V : Type*} (i : V) (G G' : Finset (V × V)) :
    IsUnilateralOutgoingMod i G G' ↔ ∀ e : V × V, e.1 ≠ i → (e ∈ G' ↔ e ∈ G) := by
  rfl

@[simp, grind =]
theorem isUnilateralOutgoingMod_iff {V : Type*} (i : V) (G G' : Finset (V × V)) :
    IsUnilateralOutgoingMod i G G' ↔ ∀ e : V × V, e.1 ≠ i → (e ∈ G' ↔ e ∈ G) := by
  rfl

/-! ### Section 2.2: Stochastic Pricing of Contracts — Geometric Brownian Motion -/

/-- The stochastic spot unit price `p_i(t, ω)` of upstream supplier `i ∈ V` at time `t : ℝ≥0`,
modeled as a Geometric Brownian Motion with initial price `p₀ i`, drift `μ`, volatility `σ`, and
driving Wiener process `W i`. -/
def supplierPrice {V Ω : Type*} (p₀ : V → ℝ) (μ σ : ℝ) (W : V → ℝ≥0 → Ω → ℝ)
    (i : V) (t : ℝ≥0) (ω : Ω) : ℝ :=
  geometricBrownianMotion (p₀ i) μ σ (W i) t ω

/-- Definitional equation for `supplierPrice`. -/
theorem supplierPrice_def {V Ω : Type*} (p₀ : V → ℝ) (μ σ : ℝ) (W : V → ℝ≥0 → Ω → ℝ)
    (i : V) (t : ℝ≥0) (ω : Ω) :
    supplierPrice p₀ μ σ W i t ω = geometricBrownianMotion (p₀ i) μ σ (W i) t ω := by
  rfl

@[simp]
theorem supplierPrice_apply {V Ω : Type*} (p₀ : V → ℝ) (μ σ : ℝ) (W : V → ℝ≥0 → Ω → ℝ)
    (i : V) (t : ℝ≥0) (ω : Ω) :
    supplierPrice p₀ μ σ W i t ω =
      p₀ i * Real.exp ((μ - σ ^ 2 / 2) * (t : ℝ) + σ * W i t ω) := by
  rw [supplierPrice_def]
  exact geometricBrownianMotion_def (p₀ i) μ σ (W i) t ω

/-! ### Section 2.3: Contract Structure, Distributor's Profit, and Customer's Utility -/

/-- A short-term contract `C_i^t = (p_i^t, q_i^{\max}, ϕ_i^t, β_i)` proposed by upstream supplier
`i` at time `t`, specifying unit price `unitPrice`, maximum available quantity `maxQuantity`,
product quality or reliability `quality`, and volume-based rebate function `rebate : ℝ → ℝ`. -/
@[ext]
structure SupplierContract where
  /-- Stochastic unit price `p_i^t`. -/
  unitPrice : ℝ
  /-- Supplier's maximum available quantity `q_i^{\max}`. -/
  maxQuantity : ℝ
  /-- Product quality or reliability parameter `ϕ_i^t`. -/
  quality : ℝ
  /-- Volume-based rebate or discount function `β_i(q)`. -/
  rebate : ℝ → ℝ

/-- Short-term contract `C_i^t(ω) = (p_i(t, ω), q_i^{\max}, ϕ_i(t), β_i)` offered by upstream
supplier `i` at time `t` and sample outcome `ω`, with unit price driven by `supplierPrice`. -/
def supplierContractAt {V Ω : Type*} (p₀ : V → ℝ) (μ σ : ℝ) (W : V → ℝ≥0 → Ω → ℝ)
    (q_max : V → ℝ) (φ : V → ℝ≥0 → ℝ) (β : V → ℝ → ℝ) (i : V) (t : ℝ≥0) (ω : Ω) :
    SupplierContract where
  unitPrice := supplierPrice p₀ μ σ W i t ω
  maxQuantity := q_max i
  quality := φ i t
  rebate := β i

/-- Definitional equation for `supplierContractAt`. -/
theorem supplierContractAt_def {V Ω : Type*} (p₀ : V → ℝ) (μ σ : ℝ) (W : V → ℝ≥0 → Ω → ℝ)
    (q_max : V → ℝ) (φ : V → ℝ≥0 → ℝ) (β : V → ℝ → ℝ) (i : V) (t : ℝ≥0) (ω : Ω) :
    supplierContractAt p₀ μ σ W q_max φ β i t ω =
      ⟨supplierPrice p₀ μ σ W i t ω, q_max i, φ i t, β i⟩ := by
  rfl

@[simp, grind =]
theorem supplierContractAt_unitPrice {V Ω : Type*} (p₀ : V → ℝ) (μ σ : ℝ)
    (W : V → ℝ≥0 → Ω → ℝ) (q_max : V → ℝ) (φ : V → ℝ≥0 → ℝ) (β : V → ℝ → ℝ)
    (i : V) (t : ℝ≥0) (ω : Ω) :
    (supplierContractAt p₀ μ σ W q_max φ β i t ω).unitPrice = supplierPrice p₀ μ σ W i t ω := by
  rfl

@[simp, grind =]
theorem supplierContractAt_maxQuantity {V Ω : Type*} (p₀ : V → ℝ) (μ σ : ℝ)
    (W : V → ℝ≥0 → Ω → ℝ) (q_max : V → ℝ) (φ : V → ℝ≥0 → ℝ) (β : V → ℝ → ℝ)
    (i : V) (t : ℝ≥0) (ω : Ω) :
    (supplierContractAt p₀ μ σ W q_max φ β i t ω).maxQuantity = q_max i := by
  rfl

@[simp, grind =]
theorem supplierContractAt_quality {V Ω : Type*} (p₀ : V → ℝ) (μ σ : ℝ)
    (W : V → ℝ≥0 → Ω → ℝ) (q_max : V → ℝ) (φ : V → ℝ≥0 → ℝ) (β : V → ℝ → ℝ)
    (i : V) (t : ℝ≥0) (ω : Ω) :
    (supplierContractAt p₀ μ σ W q_max φ β i t ω).quality = φ i t := by
  rfl

@[simp, grind =]
theorem supplierContractAt_rebate {V Ω : Type*} (p₀ : V → ℝ) (μ σ : ℝ)
    (W : V → ℝ≥0 → Ω → ℝ) (q_max : V → ℝ) (φ : V → ℝ≥0 → ℝ) (β : V → ℝ → ℝ)
    (i : V) (t : ℝ≥0) (ω : Ω) :
    (supplierContractAt p₀ μ σ W q_max φ β i t ω).rebate = β i := by
  rfl

/-- Effective unit procurement cost `c_i(q) = p_i^t - β_i(q)` after applying the volume-based
rebate `β_i(q)` to unit price `p_i^t`. -/
def effectiveUnitCost (p : ℝ) (β : ℝ → ℝ) (q : ℝ) : ℝ :=
  p - β q

/-- Definitional equation for `effectiveUnitCost`. -/
theorem effectiveUnitCost_def (p : ℝ) (β : ℝ → ℝ) (q : ℝ) :
    effectiveUnitCost p β q = p - β q := by
  rfl

@[simp, grind =]
theorem effectiveUnitCost_apply (p : ℝ) (β : ℝ → ℝ) (q : ℝ) :
    effectiveUnitCost p β q = p - β q := by
  rfl

/-- Effective unit procurement cost `C.unitPrice - C.rebate q` under short-term contract `C`. -/
def SupplierContract.effectiveUnitCost (C : SupplierContract) (q : ℝ) : ℝ :=
  Papers.arxiv_2601_11566.effectiveUnitCost C.unitPrice C.rebate q

/-- Definitional equation for `SupplierContract.effectiveUnitCost`. -/
theorem SupplierContract.effectiveUnitCost_def (C : SupplierContract) (q : ℝ) :
    C.effectiveUnitCost q =
      Papers.arxiv_2601_11566.effectiveUnitCost C.unitPrice C.rebate q := by
  rfl

@[simp, grind =]
theorem SupplierContract.effectiveUnitCost_apply (C : SupplierContract) (q : ℝ) :
    C.effectiveUnitCost q = C.unitPrice - C.rebate q := by
  rfl

/-- Total procurement cost `c_i(q_{ij}) * q_{ij} = (p_i^t - β_i(q_{ij})) * q_{ij}` paid by
downstream distributor `j` to supplier `i` for order quantity `q`. -/
def totalProcurementCost (p : ℝ) (β : ℝ → ℝ) (q : ℝ) : ℝ :=
  effectiveUnitCost p β q * q

/-- Definitional equation for `totalProcurementCost`. -/
theorem totalProcurementCost_def (p : ℝ) (β : ℝ → ℝ) (q : ℝ) :
    totalProcurementCost p β q = effectiveUnitCost p β q * q := by
  rfl

@[simp, grind =]
theorem totalProcurementCost_apply (p : ℝ) (β : ℝ → ℝ) (q : ℝ) :
    totalProcurementCost p β q = (p - β q) * q := by
  rw [totalProcurementCost_def, effectiveUnitCost_apply]

/-- Total procurement cost `(C.unitPrice - C.rebate q) * q` under short-term contract `C`. -/
def SupplierContract.totalProcurementCost (C : SupplierContract) (q : ℝ) : ℝ :=
  Papers.arxiv_2601_11566.totalProcurementCost C.unitPrice C.rebate q

/-- Definitional equation for `SupplierContract.totalProcurementCost`. -/
theorem SupplierContract.totalProcurementCost_def (C : SupplierContract) (q : ℝ) :
    C.totalProcurementCost q =
      Papers.arxiv_2601_11566.totalProcurementCost C.unitPrice C.rebate q := by
  rfl

@[simp, grind =]
theorem SupplierContract.totalProcurementCost_apply (C : SupplierContract) (q : ℝ) :
    C.totalProcurementCost q = (C.unitPrice - C.rebate q) * q := by
  rw [SupplierContract.totalProcurementCost_def,
    Papers.arxiv_2601_11566.totalProcurementCost_apply]

/-- Realized profit `π_j^t(i)(ω)` of distributor `j` procuring quantity `q_up` from supplier `i`
at unit price `p_i` with rebate `β_i` and reselling quantities `q_down k` to downstream customers
`k ∈ K_j` at stochastic resale prices `P_resale k (q_down k) ω` weighted by fulfillment beliefs
`B k`. -/
def realizedDistributorProfit {V Ω : Type*} (K_j : Finset V) (B : V → ℝ)
    (P_resale : V → ℝ → Ω → ℝ) (q_down : V → ℝ) (p_i : ℝ) (β_i : ℝ → ℝ) (q_up : ℝ) (ω : Ω) : ℝ :=
  (∑ k ∈ K_j, B k * P_resale k (q_down k) ω * q_down k) - totalProcurementCost p_i β_i q_up

/-- Definitional equation for `realizedDistributorProfit`. -/
theorem realizedDistributorProfit_def {V Ω : Type*} (K_j : Finset V) (B : V → ℝ)
    (P_resale : V → ℝ → Ω → ℝ) (q_down : V → ℝ) (p_i : ℝ) (β_i : ℝ → ℝ) (q_up : ℝ) (ω : Ω) :
    realizedDistributorProfit K_j B P_resale q_down p_i β_i q_up ω =
      (∑ k ∈ K_j, B k * P_resale k (q_down k) ω * q_down k) -
        totalProcurementCost p_i β_i q_up := by
  rfl

@[simp, grind =]
theorem realizedDistributorProfit_apply {V Ω : Type*} (K_j : Finset V) (B : V → ℝ)
    (P_resale : V → ℝ → Ω → ℝ) (q_down : V → ℝ) (p_i : ℝ) (β_i : ℝ → ℝ) (q_up : ℝ) (ω : Ω) :
    realizedDistributorProfit K_j B P_resale q_down p_i β_i q_up ω =
      (∑ k ∈ K_j, B k * P_resale k (q_down k) ω * q_down k) - (p_i - β_i q_up) * q_up := by
  rw [realizedDistributorProfit_def, totalProcurementCost_apply]

/-- Realized distributor profit when procuring quantity `q_up` under supplier contract `C`. -/
def SupplierContract.realizedProfit {V Ω : Type*} (C : SupplierContract) (K_j : Finset V)
    (B : V → ℝ) (P_resale : V → ℝ → Ω → ℝ) (q_down : V → ℝ) (q_up : ℝ) (ω : Ω) : ℝ :=
  realizedDistributorProfit K_j B P_resale q_down C.unitPrice C.rebate q_up ω

/-- Definitional equation for `SupplierContract.realizedProfit`. -/
theorem SupplierContract.realizedProfit_def {V Ω : Type*} (C : SupplierContract) (K_j : Finset V)
    (B : V → ℝ) (P_resale : V → ℝ → Ω → ℝ) (q_down : V → ℝ) (q_up : ℝ) (ω : Ω) :
    C.realizedProfit K_j B P_resale q_down q_up ω =
      realizedDistributorProfit K_j B P_resale q_down C.unitPrice C.rebate q_up ω := by
  rfl

@[simp, grind =]
theorem SupplierContract.realizedProfit_apply {V Ω : Type*} (C : SupplierContract)
    (K_j : Finset V) (B : V → ℝ) (P_resale : V → ℝ → Ω → ℝ) (q_down : V → ℝ) (q_up : ℝ)
    (ω : Ω) :
    C.realizedProfit K_j B P_resale q_down q_up ω =
      (∑ k ∈ K_j, B k * P_resale k (q_down k) ω * q_down k) -
        (C.unitPrice - C.rebate q_up) * q_up := by
  rw [SupplierContract.realizedProfit_def, realizedDistributorProfit_apply]

/-- Expected profit `𝔼[π_j^t(i)] = ∑_{k ∈ K_j} B_{jk}(t) 𝔼[P_{jk}(q_{jk}) q_{jk}] -
(p_i^t - β_i(q_{ij})) q_{ij}` of distributor `j` procuring quantity `q_up` from supplier `i`,
expressed in terms of the expected downstream resale revenues `E_rev k (q_down k)`. -/
def expectedDistributorProfit {V : Type*} (K_j : Finset V) (B : V → ℝ)
    (E_rev : V → ℝ → ℝ) (q_down : V → ℝ) (p_i : ℝ) (β_i : ℝ → ℝ) (q_up : ℝ) : ℝ :=
  (∑ k ∈ K_j, B k * E_rev k (q_down k)) - totalProcurementCost p_i β_i q_up

/-- Definitional equation for `expectedDistributorProfit`. -/
theorem expectedDistributorProfit_def {V : Type*} (K_j : Finset V) (B : V → ℝ)
    (E_rev : V → ℝ → ℝ) (q_down : V → ℝ) (p_i : ℝ) (β_i : ℝ → ℝ) (q_up : ℝ) :
    expectedDistributorProfit K_j B E_rev q_down p_i β_i q_up =
      (∑ k ∈ K_j, B k * E_rev k (q_down k)) - totalProcurementCost p_i β_i q_up := by
  rfl

@[simp, grind =]
theorem expectedDistributorProfit_apply {V : Type*} (K_j : Finset V) (B : V → ℝ)
    (E_rev : V → ℝ → ℝ) (q_down : V → ℝ) (p_i : ℝ) (β_i : ℝ → ℝ) (q_up : ℝ) :
    expectedDistributorProfit K_j B E_rev q_down p_i β_i q_up =
      (∑ k ∈ K_j, B k * E_rev k (q_down k)) - (p_i - β_i q_up) * q_up := by
  rw [expectedDistributorProfit_def, totalProcurementCost_apply]

/-- Expected distributor profit when procuring quantity `q_up` under supplier contract `C`. -/
def SupplierContract.expectedProfit {V : Type*} (C : SupplierContract) (K_j : Finset V)
    (B : V → ℝ) (E_rev : V → ℝ → ℝ) (q_down : V → ℝ) (q_up : ℝ) : ℝ :=
  expectedDistributorProfit K_j B E_rev q_down C.unitPrice C.rebate q_up

/-- Definitional equation for `SupplierContract.expectedProfit`. -/
theorem SupplierContract.expectedProfit_def {V : Type*} (C : SupplierContract) (K_j : Finset V)
    (B : V → ℝ) (E_rev : V → ℝ → ℝ) (q_down : V → ℝ) (q_up : ℝ) :
    C.expectedProfit K_j B E_rev q_down q_up =
      expectedDistributorProfit K_j B E_rev q_down C.unitPrice C.rebate q_up := by
  rfl

@[simp, grind =]
theorem SupplierContract.expectedProfit_apply {V : Type*} (C : SupplierContract) (K_j : Finset V)
    (B : V → ℝ) (E_rev : V → ℝ → ℝ) (q_down : V → ℝ) (q_up : ℝ) :
    C.expectedProfit K_j B E_rev q_down q_up =
      (∑ k ∈ K_j, B k * E_rev k (q_down k)) - (C.unitPrice - C.rebate q_up) * q_up := by
  rw [SupplierContract.expectedProfit_def, expectedDistributorProfit_apply]

/-- Linear inverse demand function `P(q) = α - β q` at the final customer echelon. -/
def linearDemandPrice (α β q : ℝ) : ℝ :=
  α - β * q

/-- Definitional equation for `linearDemandPrice`. -/
theorem linearDemandPrice_def (α β q : ℝ) :
    linearDemandPrice α β q = α - β * q := by
  rfl

@[simp, grind =]
theorem linearDemandPrice_apply (α β q : ℝ) :
    linearDemandPrice α β q = α - β * q := by
  rfl

/-- Optimal customer demand quantity `q_{jk}^* = (α - p_j^t) / β` corresponding to distributor
price `p_j^t` under linear inverse demand `P(q) = α - β q`. -/
def optimalCustomerQuantity (α β p_j : ℝ) : ℝ :=
  (α - p_j) / β

/-- Definitional equation for `optimalCustomerQuantity`. -/
theorem optimalCustomerQuantity_def (α β p_j : ℝ) :
    optimalCustomerQuantity α β p_j = (α - p_j) / β := by
  rfl

@[simp, grind =]
theorem optimalCustomerQuantity_apply (α β p_j : ℝ) :
    optimalCustomerQuantity α β p_j = (α - p_j) / β := by
  rfl

/-- Customer's total willingness-to-pay `WTP_{jk}^t = ∫_0^{q_{jk}^*} P(q) dq` obtained by
integrating the linear inverse demand function `P(q) = α - β q` from `0` to `q_star`. -/
def customerWTP (α β q_star : ℝ) : ℝ :=
  ∫ q in (0 : ℝ)..q_star, linearDemandPrice α β q

/-- Definitional equation for `customerWTP`. -/
theorem customerWTP_def (α β q_star : ℝ) :
    customerWTP α β q_star = ∫ q in (0 : ℝ)..q_star, linearDemandPrice α β q := by
  rfl

/-- Customer's actual expenditure `E_{jk}^t = (p_j^t - β_j(q_{jk}^*)) q_{jk}^*` under distributor
price `p_j` and distributor rebate function `β_j`. -/
def customerExpenditure (p_j : ℝ) (β_j : ℝ → ℝ) (q_star : ℝ) : ℝ :=
  effectiveUnitCost p_j β_j q_star * q_star

/-- Definitional equation for `customerExpenditure`. -/
theorem customerExpenditure_def (p_j : ℝ) (β_j : ℝ → ℝ) (q_star : ℝ) :
    customerExpenditure p_j β_j q_star = effectiveUnitCost p_j β_j q_star * q_star := by
  rfl

@[simp, grind =]
theorem customerExpenditure_apply (p_j : ℝ) (β_j : ℝ → ℝ) (q_star : ℝ) :
    customerExpenditure p_j β_j q_star = (p_j - β_j q_star) * q_star := by
  rw [customerExpenditure_def, effectiveUnitCost_apply]

/-- Customer's net utility (consumer surplus) `π_k^t(j) = WTP_{jk}^t - E_{jk}^t` when purchasing
quantity `q_star` from distributor `j`. -/
def customerUtility (α β p_j : ℝ) (β_j : ℝ → ℝ) (q_star : ℝ) : ℝ :=
  customerWTP α β q_star - customerExpenditure p_j β_j q_star

/-- Definitional equation for `customerUtility`. -/
theorem customerUtility_def (α β p_j : ℝ) (β_j : ℝ → ℝ) (q_star : ℝ) :
    customerUtility α β p_j β_j q_star =
      customerWTP α β q_star - customerExpenditure p_j β_j q_star := by
  rfl

/-! ### Section 2.4 & Appendix A: Bayesian and Smoothed Belief Updating -/

/-- Exponentially smoothed belief update
`B_{jk}(t + 1) = (1 - λ) B_{jk}(t) + λ s_{jk}(t + 1)` with learning rate `lam`, prior belief
`B`, and observed interaction outcome `s`. -/
def smoothedBeliefUpdate (lam B s : ℝ) : ℝ :=
  (1 - lam) * B + lam * s

/-- Definitional equation for `smoothedBeliefUpdate`. -/
theorem smoothedBeliefUpdate_def (lam B s : ℝ) :
    smoothedBeliefUpdate lam B s = (1 - lam) * B + lam * s := by
  rfl

@[simp, grind =]
theorem smoothedBeliefUpdate_apply (lam B s : ℝ) :
    smoothedBeliefUpdate lam B s = (1 - lam) * B + lam * s := by
  rfl

/-- Exact binary Bayes posterior update
`B_{ij}(t + 1) = (p₁ B_{ij}(t)) / (p₁ B_{ij}(t) + p₀ (1 - B_{ij}(t)))`, where `p₁` is the
likelihood of the observed interaction outcome under cooperative behavior and `p₀` is the
likelihood under non-cooperative behavior. -/
def bayesBeliefUpdate (p₁ p₀ B : ℝ) : ℝ :=
  (p₁ * B) / (p₁ * B + p₀ * (1 - B))

/-- Definitional equation for `bayesBeliefUpdate`. -/
theorem bayesBeliefUpdate_def (p₁ p₀ B : ℝ) :
    bayesBeliefUpdate p₁ p₀ B = (p₁ * B) / (p₁ * B + p₀ * (1 - B)) := by
  rfl

@[simp, grind =]
theorem bayesBeliefUpdate_apply (p₁ p₀ B : ℝ) :
    bayesBeliefUpdate p₁ p₀ B = (p₁ * B) / (p₁ * B + p₀ * (1 - B)) := by
  rfl

/-- Recursive Bayesian belief update across a finite latent behavioral type space `H`:
`B_{ij}^h(t + 1) = (L(h) B_{ij}^h(t)) / ∑_{h' ∈ H} L(h') B_{ij}^{h'}(t)`, where `L(h)` is the
likelihood of the observed outcome under latent type `h : H`. -/
def recursiveTypeBeliefUpdate {H : Type*} [Fintype H] (L B : H → ℝ) (h : H) : ℝ :=
  (L h * B h) / ∑ h' : H, L h' * B h'

/-- Definitional equation for `recursiveTypeBeliefUpdate`. -/
theorem recursiveTypeBeliefUpdate_def {H : Type*} [Fintype H] (L B : H → ℝ) (h : H) :
    recursiveTypeBeliefUpdate L B h = (L h * B h) / ∑ h' : H, L h' * B h' := by
  rfl

@[simp, grind =]
theorem recursiveTypeBeliefUpdate_apply {H : Type*} [Fintype H] (L B : H → ℝ) (h : H) :
    recursiveTypeBeliefUpdate L B h = (L h * B h) / ∑ h' : H, L h' * B h' := by
  rfl

/-- Belief odds ratio `τ_{ij}(t) = B_{ij}(t) / (1 - B_{ij}(t))` associated with trust belief
`B ∈ (0, 1)`. -/
def beliefOdds (B : ℝ) : ℝ :=
  B / (1 - B)

/-- Definitional equation for `beliefOdds`. -/
theorem beliefOdds_def (B : ℝ) :
    beliefOdds B = B / (1 - B) := by
  rfl

@[simp, grind =]
theorem beliefOdds_apply (B : ℝ) :
    beliefOdds B = B / (1 - B) := by
  rfl

/-! ### Section 2.5: Network Evolution via Latent-Order-Logistic (LOLOG) Model -/

/-- Linear score `θᵀ s(G) = ∑_{r=0}^{d-1} θ_r s_r(G)` pairing agent sensitivity vector
`θ : Fin d → ℝ` with the network statistic vector `sG : Fin d → ℝ`. -/
def lologLinearScore {d : ℕ} (θ sG : Fin d → ℝ) : ℝ :=
  ∑ r : Fin d, θ r * sG r

/-- Definitional equation for `lologLinearScore`. -/
theorem lologLinearScore_def {d : ℕ} (θ sG : Fin d → ℝ) :
    lologLinearScore θ sG = ∑ r : Fin d, θ r * sG r := by
  rfl

@[simp, grind =]
theorem lologLinearScore_apply {d : ℕ} (θ sG : Fin d → ℝ) :
    lologLinearScore θ sG = ∑ r : Fin d, θ r * sG r := by
  rfl

/-- Partition function (normalizing denominator) `∑_{G' ∈ 𝒢} exp (θᵀ s(G'))` of the LOLOG network
probability model over a candidate set of network configurations `𝒢`. -/
def lologPartitionFun {V : Type*} {d : ℕ} (𝒢 : Finset (Finset (V × V))) (θ : Fin d → ℝ)
    (s : Finset (V × V) → Fin d → ℝ) : ℝ :=
  ∑ G' ∈ 𝒢, Real.exp (lologLinearScore θ (s G'))

/-- Definitional equation for `lologPartitionFun`. -/
theorem lologPartitionFun_def {V : Type*} {d : ℕ} (𝒢 : Finset (Finset (V × V))) (θ : Fin d → ℝ)
    (s : Finset (V × V) → Fin d → ℝ) :
    lologPartitionFun 𝒢 θ s = ∑ G' ∈ 𝒢, Real.exp (lologLinearScore θ (s G')) := by
  rfl

@[simp, grind =]
theorem lologPartitionFun_apply {V : Type*} {d : ℕ} (𝒢 : Finset (Finset (V × V))) (θ : Fin d → ℝ)
    (s : Finset (V × V) → Fin d → ℝ) :
    lologPartitionFun 𝒢 θ s = ∑ G' ∈ 𝒢, Real.exp (lologLinearScore θ (s G')) := by
  rfl

/-- LOLOG configuration probability `P(G) = exp (θᵀ s(G)) / ∑_{G' ∈ 𝒢} exp (θᵀ s(G'))`. -/
def lologConfigProb {V : Type*} {d : ℕ} (𝒢 : Finset (Finset (V × V))) (θ : Fin d → ℝ)
    (s : Finset (V × V) → Fin d → ℝ) (G : Finset (V × V)) : ℝ :=
  Real.exp (lologLinearScore θ (s G)) / lologPartitionFun 𝒢 θ s

/-- Definitional equation for `lologConfigProb`. -/
theorem lologConfigProb_def {V : Type*} {d : ℕ} (𝒢 : Finset (Finset (V × V))) (θ : Fin d → ℝ)
    (s : Finset (V × V) → Fin d → ℝ) (G : Finset (V × V)) :
    lologConfigProb 𝒢 θ s G = Real.exp (lologLinearScore θ (s G)) / lologPartitionFun 𝒢 θ s := by
  rfl

@[simp, grind =]
theorem lologConfigProb_apply {V : Type*} {d : ℕ} (𝒢 : Finset (Finset (V × V))) (θ : Fin d → ℝ)
    (s : Finset (V × V) → Fin d → ℝ) (G : Finset (V × V)) :
    lologConfigProb 𝒢 θ s G = Real.exp (lologLinearScore θ (s G)) / lologPartitionFun 𝒢 θ s := by
  rfl

/-- LOLOG link-activation probability
`P(G_t + (i, j)) = exp (θᵀ s(G_t + (i, j))) / ∑_{G' ∈ 𝒢} exp (θᵀ s(G'))` for activating
potential directed link `e = (i, j)` from current network configuration `G_t`. -/
def lologToggleProb {V : Type*} [DecidableEq V] {d : ℕ} (𝒢 : Finset (Finset (V × V)))
    (θ : Fin d → ℝ) (s : Finset (V × V) → Fin d → ℝ) (G_t : Finset (V × V)) (e : V × V) : ℝ :=
  lologConfigProb 𝒢 θ s (insert e G_t)

/-- Definitional equation for `lologToggleProb`. -/
theorem lologToggleProb_def {V : Type*} [DecidableEq V] {d : ℕ} (𝒢 : Finset (Finset (V × V)))
    (θ : Fin d → ℝ) (s : Finset (V × V) → Fin d → ℝ) (G_t : Finset (V × V)) (e : V × V) :
    lologToggleProb 𝒢 θ s G_t e = lologConfigProb 𝒢 θ s (insert e G_t) := by
  rfl

@[simp, grind =]
theorem lologToggleProb_apply {V : Type*} [DecidableEq V] {d : ℕ} (𝒢 : Finset (Finset (V × V)))
    (θ : Fin d → ℝ) (s : Finset (V × V) → Fin d → ℝ) (G_t : Finset (V × V)) (e : V × V) :
    lologToggleProb 𝒢 θ s G_t e =
      Real.exp (lologLinearScore θ (s (insert e G_t))) / lologPartitionFun 𝒢 θ s := by
  rw [lologToggleProb_def, lologConfigProb_apply]

/-! ### Section 4.1: Resilience Metrics -/

/-- Period-level Mean Link Survival Probability `MLSP(t)` between successive link sets `E_prev`
and `E_curr`, equal to `|E_prev ∩ E_curr| / |E_prev|` when `E_prev` is nonempty and `0`
otherwise. -/
def meanLinkSurvivalProb {V : Type*} [DecidableEq V] (E_prev E_curr : Finset (V × V)) : ℝ :=
  if E_prev.card = 0 then 0 else ((E_prev ∩ E_curr).card : ℝ) / (E_prev.card : ℝ)

/-- Definitional equation for `meanLinkSurvivalProb`. -/
theorem meanLinkSurvivalProb_def {V : Type*} [DecidableEq V] (E_prev E_curr : Finset (V × V)) :
    meanLinkSurvivalProb E_prev E_curr =
      if E_prev.card = 0 then 0 else ((E_prev ∩ E_curr).card : ℝ) / (E_prev.card : ℝ) := by
  rfl

@[simp, grind =]
theorem meanLinkSurvivalProb_apply {V : Type*} [DecidableEq V] (E_prev E_curr : Finset (V × V)) :
    meanLinkSurvivalProb E_prev E_curr =
      if E_prev.card = 0 then 0 else ((E_prev ∩ E_curr).card : ℝ) / (E_prev.card : ℝ) := by
  rfl

/-- Period-level Node Churn Rate `NCR(t) = |V_{t-1} Δ V_t| / |V_{t-1}|` measuring agent turnover
via the symmetric difference of active node sets `V_prev` and `V_curr`. -/
def nodeChurnRate {V : Type*} [DecidableEq V] (V_prev V_curr : Finset V) : ℝ :=
  ((symmDiff V_prev V_curr).card : ℝ) / (V_prev.card : ℝ)

/-- Definitional equation for `nodeChurnRate`. -/
theorem nodeChurnRate_def {V : Type*} [DecidableEq V] (V_prev V_curr : Finset V) :
    nodeChurnRate V_prev V_curr = ((symmDiff V_prev V_curr).card : ℝ) / (V_prev.card : ℝ) := by
  rfl

@[simp, grind =]
theorem nodeChurnRate_apply {V : Type*} [DecidableEq V] (V_prev V_curr : Finset V) :
    nodeChurnRate V_prev V_curr = ((symmDiff V_prev V_curr).card : ℝ) / (V_prev.card : ℝ) := by
  rfl

/-- Temporal average Mean Link Survival Probability `(1 / T) ∑_{t=1}^T MLSP(t)` over a horizon of
`T` periods. -/
def avgMeanLinkSurvivalProb {V : Type*} [DecidableEq V] (E : ℕ → Finset (V × V)) (T : ℕ) : ℝ :=
  ((T : ℝ)⁻¹) * ∑ t ∈ Finset.range T, meanLinkSurvivalProb (E t) (E (t + 1))

/-- Definitional equation for `avgMeanLinkSurvivalProb`. -/
theorem avgMeanLinkSurvivalProb_def {V : Type*} [DecidableEq V] (E : ℕ → Finset (V × V))
    (T : ℕ) :
    avgMeanLinkSurvivalProb E T =
      ((T : ℝ)⁻¹) * ∑ t ∈ Finset.range T, meanLinkSurvivalProb (E t) (E (t + 1)) := by
  rfl

@[simp, grind =]
theorem avgMeanLinkSurvivalProb_apply {V : Type*} [DecidableEq V] (E : ℕ → Finset (V × V))
    (T : ℕ) :
    avgMeanLinkSurvivalProb E T =
      ((T : ℝ)⁻¹) * ∑ t ∈ Finset.range T, meanLinkSurvivalProb (E t) (E (t + 1)) := by
  rfl

/-- Temporal average Node Churn Rate `(1 / T) ∑_{t=1}^T NCR(t)` over a horizon of `T` periods. -/
def avgNodeChurnRate {V : Type*} [DecidableEq V] (nodes : ℕ → Finset V) (T : ℕ) : ℝ :=
  ((T : ℝ)⁻¹) * ∑ t ∈ Finset.range T, nodeChurnRate (nodes t) (nodes (t + 1))

/-- Definitional equation for `avgNodeChurnRate`. -/
theorem avgNodeChurnRate_def {V : Type*} [DecidableEq V] (nodes : ℕ → Finset V) (T : ℕ) :
    avgNodeChurnRate nodes T =
      ((T : ℝ)⁻¹) * ∑ t ∈ Finset.range T, nodeChurnRate (nodes t) (nodes (t + 1)) := by
  rfl

@[simp, grind =]
theorem avgNodeChurnRate_apply {V : Type*} [DecidableEq V] (nodes : ℕ → Finset V) (T : ℕ) :
    avgNodeChurnRate nodes T =
      ((T : ℝ)⁻¹) * ∑ t ∈ Finset.range T, nodeChurnRate (nodes t) (nodes (t + 1)) := by
  rfl

end Papers.arxiv_2601_11566

end

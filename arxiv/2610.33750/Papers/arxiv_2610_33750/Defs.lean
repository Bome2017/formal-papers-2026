module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gurkirat Wadhwa, "When Protection Hurts: A
   Cytokine Storm Theory of Supply Chain Overreaction", arXiv:2610.33750,
   https://arxiv.org/abs/2610.33750. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gurkirat Wadhwa,
"When Protection Hurts: A Cytokine Storm Theory of Supply Chain Overreaction",
arXiv:2610.33750 (v1), https://arxiv.org/abs/2610.33750.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2610_33750/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Supply-Chain Response Loss, Cytokine Storm Thresholds, and Network Contagion

This module defines the mathematical objects of the single-firm and multi-firm supply-chain
overreaction models: mitigated exogenous loss, quadratic response-induced loss, total loss, the
Cytokine Storm Index (CSI), the Supply Chain Cytokine Storm predicate, the optimal protective
response and critical response thresholds, proportional response heuristics, and multi-firm
network loss, network CSI, behavioral contagion equilibria, closed-form matrix-inverse
equilibria, and discrete-time response dynamics.

## Main declarations

* **Single-firm loss and storm thresholds**:
  - `SupplyChainStorm.mitigatedLoss`: realized exogenous loss $D e^{-\mu R}$ after protective
    response $R$, with `SupplyChainStorm.mitigatedLoss_strictAnti`.
  - `SupplyChainStorm.responseInducedLoss`: quadratic overreaction cost $\theta R^2$.
  - `SupplyChainStorm.totalLoss`: combined single-firm loss $D e^{-\mu R} + \theta R^2$.
  - `SupplyChainStorm.cytokineStormIndex`: benchmark-normalized ratio $\theta R^2 / D$.
  - `SupplyChainStorm.IsCytokineStorm`: storm regime $\mathrm{CSI}(R) > 1$, characterized on
    $D > 0$ by `SupplyChainStorm.isCytokineStorm_iff_lt_mul_sq`.
  - `SupplyChainStorm.optimalResponse`: optimal nonnegative response minimizing `totalLoss` on
    $[0, \infty)$, with `SupplyChainStorm.optimalResponse_eq_of_unique_minimizer`.
  - `SupplyChainStorm.criticalResponse`: closed-form critical response threshold
    $R_c = \sqrt{D / \theta}$, with `SupplyChainStorm.mul_sq_criticalResponse` and
    `SupplyChainStorm.cytokineStormIndex_criticalResponse`.
  - `SupplyChainStorm.proportionalResponse` and `SupplyChainStorm.criticalProportionalGain`:
    linear heuristic $R = \alpha D$ and critical gain $\alpha_c = 1 / \sqrt{D \theta}$, linked by
    `SupplyChainStorm.proportionalResponse_criticalProportionalGain`.
* **Multi-firm network loss, equilibria, and discrete-time dynamics**:
  - `SupplyChainStorm.networkLoss`, `SupplyChainStorm.networkCSI`, and
    `SupplyChainStorm.IsNetworkCytokineStorm`: aggregate multi-firm loss, aggregate network CSI,
    and network-level storm predicate, with single-node reductions
    `SupplyChainStorm.networkLoss_unique` and `SupplyChainStorm.networkCSI_unique`.
  - `SupplyChainStorm.baselineResponse`: firmwise proportional baseline vector $b_i = \alpha D_i$.
  - `SupplyChainStorm.IsNetworkEquilibrium` and `SupplyChainStorm.networkEquilibrium`: fixed-point
    relation $R = b + \beta A R$ and matrix-inverse formula $(I - \beta A)^{-1} b$, linked via
    `SupplyChainStorm.isNetworkEquilibrium_iff_forall` and
    `SupplyChainStorm.isNetworkEquilibrium_iff_one_sub_mulVec`.
  - `SupplyChainStorm.networkDynamics`: iterative contagion process $R^{(0)} = 0$,
    $R^{(t+1)} = b + \beta A R^{(t)}$.

## Source correspondence

Source file: `ValueTools_2026_Final_Submission-2.tex`
(`arXiv:2610.33750v1`):

* Section 3:  (`mitigatedLoss`),
   (`responseInducedLoss`),  (`totalLoss`),
   (`cytokineStormIndex`),  and
  (`IsCytokineStorm`), Section 3.2 (`optimalResponse`, `proportionalResponse`).
* Section 4:  (`optimalResponse`),
   (`criticalResponse`),  and
   (`criticalProportionalGain`).
* Section 5:  (`networkLoss`),
   (`networkCSI`, `IsNetworkCytokineStorm`), baseline $b_i = \alpha D_i$
  (`baselineResponse`),  (`IsNetworkEquilibrium`),
   and  (`networkEquilibrium`, `networkDynamics`).

## Formalization Notes

None.
-/

@[expose] public section

namespace SupplyChainStorm

open scoped Matrix

section SingleFirm

/-- Mitigated exogenous loss $L_D(R) = D e^{-\mu R}$ realized at protective response intensity
$R$ under disruption intensity $D$ and mitigation effectiveness $\mu$. -/
noncomputable def mitigatedLoss (D μ R : ℝ) : ℝ :=
  D * Real.exp (-μ * R)

theorem mitigatedLoss_def (D μ R : ℝ) : mitigatedLoss D μ R = D * Real.exp (-μ * R) :=
  rfl

@[simp, grind =]
theorem mitigatedLoss_zero_right (D μ : ℝ) : mitigatedLoss D μ 0 = D := by
  simp [mitigatedLoss]

@[simp, grind =]
theorem mitigatedLoss_zero_left (μ R : ℝ) : mitigatedLoss 0 μ R = 0 := by
  simp [mitigatedLoss]

@[simp, grind =]
theorem mitigatedLoss_zero_mu (D R : ℝ) : mitigatedLoss D 0 R = D := by
  simp [mitigatedLoss]

/-- Nonnegative disruption intensity yields nonnegative mitigated exogenous loss. -/
theorem mitigatedLoss_nonneg {D μ R : ℝ} (hD : 0 ≤ D) : 0 ≤ mitigatedLoss D μ R :=
  mul_nonneg hD (Real.exp_nonneg _)

/-- Strictly positive disruption intensity yields strictly positive mitigated exogenous loss. -/
theorem mitigatedLoss_pos {D μ R : ℝ} (hD : 0 < D) : 0 < mitigatedLoss D μ R :=
  mul_pos hD (Real.exp_pos _)

/-- For strictly positive disruption intensity $D$ and mitigation effectiveness $\mu$, mitigated
exogenous loss is strictly decreasing in the protective response $R$. -/
theorem mitigatedLoss_strictAnti {D μ : ℝ} (hD : 0 < D) (hμ : 0 < μ) :
    StrictAnti (mitigatedLoss D μ) := by
  intro x y hxy
  rw [mitigatedLoss_def, mitigatedLoss_def]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) hD

/-- Quadratic response-induced loss $L_R(R) = \theta R^2$ with overreaction cost coefficient
$\theta$ at protective response intensity $R$. -/
def responseInducedLoss (θ R : ℝ) : ℝ :=
  θ * R ^ 2

theorem responseInducedLoss_def (θ R : ℝ) : responseInducedLoss θ R = θ * R ^ 2 :=
  rfl

@[simp, grind =]
theorem responseInducedLoss_zero_right (θ : ℝ) : responseInducedLoss θ 0 = 0 := by
  simp [responseInducedLoss]

@[simp, grind =]
theorem responseInducedLoss_zero_left (R : ℝ) : responseInducedLoss 0 R = 0 := by
  simp [responseInducedLoss]

/-- Nonnegative overreaction cost coefficient yields nonnegative response-induced loss. -/
theorem responseInducedLoss_nonneg {θ R : ℝ} (hθ : 0 ≤ θ) : 0 ≤ responseInducedLoss θ R :=
  mul_nonneg hθ (sq_nonneg R)

/-- Positive overreaction cost coefficient and nonzero response yield strictly positive
response-induced loss. -/
theorem responseInducedLoss_pos {θ R : ℝ} (hθ : 0 < θ) (hR : R ≠ 0) :
    0 < responseInducedLoss θ R :=
  mul_pos hθ (sq_pos_of_ne_zero hR)

/-- Total single-firm loss $L(R) = L_D(R) + L_R(R) = D e^{-\mu R} + \theta R^2$, combining
mitigated exogenous loss and response-induced loss. -/
noncomputable def totalLoss (D μ θ R : ℝ) : ℝ :=
  mitigatedLoss D μ R + responseInducedLoss θ R

theorem totalLoss_def (D μ θ R : ℝ) :
    totalLoss D μ θ R = mitigatedLoss D μ R + responseInducedLoss θ R :=
  rfl

/-- Explicit expansion of single-firm total loss as $D e^{-\mu R} + \theta R^2$. -/
theorem totalLoss_eq (D μ θ R : ℝ) : totalLoss D μ θ R = D * Real.exp (-μ * R) + θ * R ^ 2 :=
  rfl

@[simp, grind =]
theorem totalLoss_zero_right (D μ θ : ℝ) : totalLoss D μ θ 0 = D := by
  simp [totalLoss]

/-- Total single-firm loss is nonnegative whenever $D \ge 0$ and $\theta \ge 0$. -/
theorem totalLoss_nonneg {D μ θ R : ℝ} (hD : 0 ≤ D) (hθ : 0 ≤ θ) : 0 ≤ totalLoss D μ θ R :=
  add_nonneg (mitigatedLoss_nonneg hD) (responseInducedLoss_nonneg hθ)

/-- Total single-firm loss is strictly positive whenever $D > 0$ and $\theta \ge 0$. -/
theorem totalLoss_pos {D μ θ R : ℝ} (hD : 0 < D) (hθ : 0 ≤ θ) : 0 < totalLoss D μ θ R :=
  add_pos_of_pos_of_nonneg (mitigatedLoss_pos hD) (responseInducedLoss_nonneg hθ)

/-- Single-firm Cytokine Storm Index $\mathrm{CSI}(R) = L_R(R) / D$, measuring response-induced
loss relative to the original disruption intensity $D$. -/
noncomputable def cytokineStormIndex (D θ R : ℝ) : ℝ :=
  responseInducedLoss θ R / D

theorem cytokineStormIndex_def (D θ R : ℝ) :
    cytokineStormIndex D θ R = responseInducedLoss θ R / D :=
  rfl

/-- Explicit formula $\mathrm{CSI}(R) = \theta R^2 / D$ for the single-firm Cytokine Storm
Index. -/
theorem cytokineStormIndex_eq (D θ R : ℝ) : cytokineStormIndex D θ R = θ * R ^ 2 / D :=
  rfl

@[simp, grind =]
theorem cytokineStormIndex_zero_right (D θ : ℝ) : cytokineStormIndex D θ 0 = 0 := by
  simp [cytokineStormIndex]

/-- The Cytokine Storm Index is nonnegative whenever $D \ge 0$ and $\theta \ge 0$. -/
theorem cytokineStormIndex_nonneg {D θ R : ℝ} (hD : 0 ≤ D) (hθ : 0 ≤ θ) :
    0 ≤ cytokineStormIndex D θ R :=
  div_nonneg (responseInducedLoss_nonneg hθ) hD

/-- Single-firm Supply Chain Cytokine Storm predicate $\mathrm{CSI}(R) > 1$, holding when
response-induced loss strictly exceeds the benchmark disruption intensity. -/
def IsCytokineStorm (D θ R : ℝ) : Prop :=
  1 < cytokineStormIndex D θ R

theorem isCytokineStorm_def (D θ R : ℝ) :
    IsCytokineStorm D θ R = (1 < cytokineStormIndex D θ R) :=
  rfl

@[simp, grind =]
theorem isCytokineStorm_iff {D θ R : ℝ} :
    IsCytokineStorm D θ R ↔ 1 < cytokineStormIndex D θ R :=
  Iff.rfl

/-- For strictly positive disruption intensity $D > 0$, a single-firm cytokine storm occurs if and
only if $D < \theta R^2$. -/
theorem isCytokineStorm_iff_lt_mul_sq {D θ R : ℝ} (hD : 0 < D) :
    IsCytokineStorm D θ R ↔ D < θ * R ^ 2 := by
  rw [isCytokineStorm_iff, cytokineStormIndex_eq, one_lt_div hD]

/-- Zero protective response never triggers a single-firm cytokine storm. -/
theorem not_isCytokineStorm_zero_right (D θ : ℝ) : ¬ IsCytokineStorm D θ 0 := by
  simp

/-- Optimal single-firm protective response $R^\star$, defined as the infimum of nonnegative
minimizers of `totalLoss D μ θ` on $[0, \infty)$. -/
noncomputable def optimalResponse (D μ θ : ℝ) : ℝ :=
  sInf {R : ℝ | 0 ≤ R ∧ IsMinOn (totalLoss D μ θ) (Set.Ici 0) R}

theorem optimalResponse_def (D μ θ : ℝ) :
    optimalResponse D μ θ = sInf {R : ℝ | 0 ≤ R ∧ IsMinOn (totalLoss D μ θ) (Set.Ici 0) R} :=
  rfl

/-- If $R_0 \ge 0$ is the unique minimizer of `totalLoss D μ θ` on $[0, \infty)$, then
`optimalResponse D μ θ = R₀`. -/
theorem optimalResponse_eq_of_unique_minimizer {D μ θ R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hmin : IsMinOn (totalLoss D μ θ) (Set.Ici 0) R₀)
    (huniq : ∀ R, 0 ≤ R → IsMinOn (totalLoss D μ θ) (Set.Ici 0) R → R = R₀) :
    optimalResponse D μ θ = R₀ := by
  have hset : {R : ℝ | 0 ≤ R ∧ IsMinOn (totalLoss D μ θ) (Set.Ici 0) R} = {R₀} := by
    ext R
    exact ⟨fun ⟨hR, hm⟩ ↦ huniq R hR hm, fun h ↦ h ▸ ⟨hR₀, hmin⟩⟩
  rw [optimalResponse_def, hset, csInf_singleton]

/-- Critical protective response threshold $R_c = \sqrt{D / \theta}$ separating proportionate
protection from a single-firm cytokine storm. -/
noncomputable def criticalResponse (D θ : ℝ) : ℝ :=
  Real.sqrt (D / θ)

theorem criticalResponse_def (D θ : ℝ) : criticalResponse D θ = Real.sqrt (D / θ) :=
  rfl

/-- The critical response threshold $\sqrt{D / \theta}$ is always nonnegative. -/
theorem criticalResponse_nonneg (D θ : ℝ) : 0 ≤ criticalResponse D θ :=
  Real.sqrt_nonneg _

/-- For $D > 0$ and $\theta > 0$, the critical response threshold $R_c$ is strictly positive. -/
theorem criticalResponse_pos {D θ : ℝ} (hD : 0 < D) (hθ : 0 < θ) : 0 < criticalResponse D θ :=
  Real.sqrt_pos.mpr (div_pos hD hθ)

/-- At the critical response $R_c = \sqrt{D / \theta}$ with $D \ge 0$ and $\theta > 0$,
response-induced loss $\theta R_c^2$ equals $D$. -/
theorem mul_sq_criticalResponse {D θ : ℝ} (hD : 0 ≤ D) (hθ : 0 < θ) :
    θ * criticalResponse D θ ^ 2 = D := by
  rw [criticalResponse_def, Real.sq_sqrt (div_nonneg hD hθ.le), mul_div_cancel₀ _ hθ.ne']

/-- For $D > 0$ and $\theta > 0$, the Cytokine Storm Index at the critical response $R_c$ equals
$1$. -/
theorem cytokineStormIndex_criticalResponse {D θ : ℝ} (hD : 0 < D) (hθ : 0 < θ) :
    cytokineStormIndex D θ (criticalResponse D θ) = 1 := by
  rw [cytokineStormIndex_eq, mul_sq_criticalResponse hD.le hθ, div_self hD.ne']

/-- Linear proportional response heuristic $R = \alpha D$ with responsiveness gain $\alpha$ and
observed disruption intensity $D$. -/
def proportionalResponse (α D : ℝ) : ℝ :=
  α * D

theorem proportionalResponse_def (α D : ℝ) : proportionalResponse α D = α * D :=
  rfl

/-- Nonnegative responsiveness gain and nonnegative disruption intensity yield a nonnegative
proportional response. -/
theorem proportionalResponse_nonneg {α D : ℝ} (hα : 0 ≤ α) (hD : 0 ≤ D) :
    0 ≤ proportionalResponse α D :=
  mul_nonneg hα hD

/-- Strictly positive responsiveness gain and strictly positive disruption intensity yield a
strictly positive proportional response. -/
theorem proportionalResponse_pos {α D : ℝ} (hα : 0 < α) (hD : 0 < D) :
    0 < proportionalResponse α D :=
  mul_pos hα hD

/-- Critical proportional responsiveness gain $\alpha_c = 1 / \sqrt{D \theta}$ above which the
proportional heuristic $R = \alpha D$ enters a cytokine storm. -/
noncomputable def criticalProportionalGain (D θ : ℝ) : ℝ :=
  1 / Real.sqrt (D * θ)

theorem criticalProportionalGain_def (D θ : ℝ) :
    criticalProportionalGain D θ = 1 / Real.sqrt (D * θ) :=
  rfl

/-- For $D > 0$ and $\theta > 0$, the critical proportional gain $\alpha_c$ is strictly
positive. -/
theorem criticalProportionalGain_pos {D θ : ℝ} (hD : 0 < D) (hθ : 0 < θ) :
    0 < criticalProportionalGain D θ :=
  one_div_pos.mpr (Real.sqrt_pos.mpr (mul_pos hD hθ))

/-- For $D > 0$ and $\theta > 0$, the proportional heuristic at the critical gain $\alpha_c$
coincides with the critical response threshold $R_c$. -/
theorem proportionalResponse_criticalProportionalGain {D θ : ℝ} (hD : 0 < D) (hθ : 0 < θ) :
    proportionalResponse (criticalProportionalGain D θ) D = criticalResponse D θ := by
  have hsqD : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hsqθ : Real.sqrt θ ≠ 0 := (Real.sqrt_pos.mpr hθ).ne'
  rw [proportionalResponse_def, criticalProportionalGain_def, criticalResponse_def,
    Real.sqrt_mul hD.le, Real.sqrt_div hD.le]
  field_simp
  exact (Real.sq_sqrt hD.le).symm

end SingleFirm

section Baseline

variable {ι : Type*}

/-- Baseline proportional response vector $b_i = \alpha D_i$ across firms $i \in \iota$. -/
def baselineResponse (α : ℝ) (D : ι → ℝ) : ι → ℝ :=
  fun i ↦ proportionalResponse α (D i)

theorem baselineResponse_def (α : ℝ) (D : ι → ℝ) :
    baselineResponse α D = fun i ↦ proportionalResponse α (D i) :=
  rfl

@[simp, grind =]
theorem baselineResponse_apply (α : ℝ) (D : ι → ℝ) (i : ι) :
    baselineResponse α D i = α * D i :=
  rfl

/-- Vector scalar-multiplication representation $\mathbf{b} = \alpha \mathbf{D}$ of the baseline
response. -/
theorem baselineResponse_eq_smul (α : ℝ) (D : ι → ℝ) : baselineResponse α D = α • D :=
  rfl

/-- Nonnegative gain $\alpha \ge 0$ and nonnegative disruption vector $D \ge 0$ yield a
nonnegative baseline response vector. -/
theorem baselineResponse_nonneg {α : ℝ} {D : ι → ℝ} (hα : 0 ≤ α) (hD : 0 ≤ D) :
    0 ≤ baselineResponse α D :=
  fun i ↦ proportionalResponse_nonneg hα (hD i)

/-- Nonzero gain $\alpha \ne 0$ and nonzero disruption vector $D \ne 0$ yield a nonzero baseline
response vector. -/
theorem baselineResponse_ne_zero {α : ℝ} {D : ι → ℝ} (hα : α ≠ 0) (hD : D ≠ 0) :
    baselineResponse α D ≠ 0 := by
  rw [baselineResponse_eq_smul]
  exact smul_ne_zero hα hD

end Baseline

section NetworkFintype

variable {ι : Type*} [Fintype ι]

/-- Aggregate multi-firm network loss $\sum_i (D_i e^{-\mu R_i} + \theta R_i^2)$. -/
noncomputable def networkLoss (D : ι → ℝ) (μ θ : ℝ) (R : ι → ℝ) : ℝ :=
  ∑ i, totalLoss (D i) μ θ (R i)

theorem networkLoss_def (D : ι → ℝ) (μ θ : ℝ) (R : ι → ℝ) :
    networkLoss D μ θ R = ∑ i, totalLoss (D i) μ θ (R i) :=
  rfl

/-- Explicit sum formula $\sum_i (D_i e^{-\mu R_i} + \theta R_i^2)$ for multi-firm network
loss. -/
theorem networkLoss_eq_sum (D : ι → ℝ) (μ θ : ℝ) (R : ι → ℝ) :
    networkLoss D μ θ R = ∑ i, (D i * Real.exp (-μ * R i) + θ * R i ^ 2) :=
  rfl

@[simp, grind =]
theorem networkLoss_zero_right (D : ι → ℝ) (μ θ : ℝ) : networkLoss D μ θ 0 = ∑ i, D i := by
  simp [networkLoss]

/-- Aggregate network loss is nonnegative when $D_i \ge 0$ for all $i$ and $\theta \ge 0$. -/
theorem networkLoss_nonneg {D : ι → ℝ} {μ θ : ℝ} {R : ι → ℝ} (hD : ∀ i, 0 ≤ D i) (hθ : 0 ≤ θ) :
    0 ≤ networkLoss D μ θ R :=
  Finset.sum_nonneg fun i _ ↦ totalLoss_nonneg (hD i) hθ

/-- Network-level Cytokine Storm Index
$\mathrm{CSI}(\mathbf{R}) = (\sum_i \theta R_i^2) / (\sum_i D_i)$, measuring aggregate
response-induced loss relative to aggregate disruption intensity. -/
noncomputable def networkCSI (D : ι → ℝ) (θ : ℝ) (R : ι → ℝ) : ℝ :=
  (∑ i, responseInducedLoss θ (R i)) / ∑ i, D i

theorem networkCSI_def (D : ι → ℝ) (θ : ℝ) (R : ι → ℝ) :
    networkCSI D θ R = (∑ i, responseInducedLoss θ (R i)) / ∑ i, D i :=
  rfl

/-- Explicit ratio $(\sum_i \theta R_i^2) / (\sum_i D_i)$ for the network Cytokine Storm Index. -/
theorem networkCSI_eq (D : ι → ℝ) (θ : ℝ) (R : ι → ℝ) :
    networkCSI D θ R = (∑ i, θ * R i ^ 2) / ∑ i, D i :=
  rfl

@[simp, grind =]
theorem networkCSI_zero_right (D : ι → ℝ) (θ : ℝ) : networkCSI D θ 0 = 0 := by
  simp [networkCSI]

/-- The network Cytokine Storm Index is nonnegative when $D_i \ge 0$ for all $i$ and
$\theta \ge 0$. -/
theorem networkCSI_nonneg {D : ι → ℝ} {θ : ℝ} {R : ι → ℝ} (hD : ∀ i, 0 ≤ D i) (hθ : 0 ≤ θ) :
    0 ≤ networkCSI D θ R :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ responseInducedLoss_nonneg hθ)
    (Finset.sum_nonneg fun i _ ↦ hD i)

/-- Network-level Supply Chain Cytokine Storm predicate $\mathrm{CSI}(\mathbf{R}) > 1$. -/
def IsNetworkCytokineStorm (D : ι → ℝ) (θ : ℝ) (R : ι → ℝ) : Prop :=
  1 < networkCSI D θ R

theorem isNetworkCytokineStorm_def (D : ι → ℝ) (θ : ℝ) (R : ι → ℝ) :
    IsNetworkCytokineStorm D θ R = (1 < networkCSI D θ R) :=
  rfl

@[simp, grind =]
theorem isNetworkCytokineStorm_iff {D : ι → ℝ} {θ : ℝ} {R : ι → ℝ} :
    IsNetworkCytokineStorm D θ R ↔ 1 < networkCSI D θ R :=
  Iff.rfl

/-- When aggregate disruption intensity $\sum_i D_i > 0$, a network cytokine storm occurs if and
only if $\sum_i D_i < \sum_i \theta R_i^2$. -/
theorem isNetworkCytokineStorm_iff_lt_sum {D : ι → ℝ} {θ : ℝ} {R : ι → ℝ}
    (hD : 0 < ∑ i, D i) :
    IsNetworkCytokineStorm D θ R ↔ ∑ i, D i < ∑ i, θ * R i ^ 2 := by
  rw [isNetworkCytokineStorm_iff, networkCSI_eq, one_lt_div hD]

/-- Network behavioral equilibrium predicate $\mathbf{R} = \mathbf{b} + \beta A \mathbf{R}$ under
weighted interaction matrix $A$, behavioral contagion parameter $\beta$, and baseline response
vector $\mathbf{b}$. -/
def IsNetworkEquilibrium (A : Matrix ι ι ℝ) (β : ℝ) (b R : ι → ℝ) : Prop :=
  R = b + β • (A *ᵥ R)

theorem isNetworkEquilibrium_def (A : Matrix ι ι ℝ) (β : ℝ) (b R : ι → ℝ) :
    IsNetworkEquilibrium A β b R = (R = b + β • (A *ᵥ R)) :=
  rfl

@[simp, grind =]
theorem isNetworkEquilibrium_iff {A : Matrix ι ι ℝ} {β : ℝ} {b R : ι → ℝ} :
    IsNetworkEquilibrium A β b R ↔ R = b + β • (A *ᵥ R) :=
  Iff.rfl

/-- Coordinatewise characterization $R_i = b_i + \beta \sum_j A_{ij} R_j$ of a network behavioral
equilibrium. -/
theorem isNetworkEquilibrium_iff_forall {A : Matrix ι ι ℝ} {β : ℝ} {b R : ι → ℝ} :
    IsNetworkEquilibrium A β b R ↔ ∀ i, R i = b i + β * ∑ j, A i j * R j := by
  rw [isNetworkEquilibrium_iff, funext_iff]
  simp [Matrix.mulVec, dotProduct]

/-- Discrete-time behavioral response contagion dynamics $\mathbf{R}^{(0)} = 0$,
$\mathbf{R}^{(t+1)} = \mathbf{b} + \beta A \mathbf{R}^{(t)}$. -/
def networkDynamics (A : Matrix ι ι ℝ) (β : ℝ) (b : ι → ℝ) : ℕ → ι → ℝ
  | 0 => 0
  | t + 1 => b + β • (A *ᵥ networkDynamics A β b t)

@[simp, grind =]
theorem networkDynamics_zero (A : Matrix ι ι ℝ) (β : ℝ) (b : ι → ℝ) :
    networkDynamics A β b 0 = 0 :=
  rfl

@[simp, grind =]
theorem networkDynamics_succ (A : Matrix ι ι ℝ) (β : ℝ) (b : ι → ℝ) (t : ℕ) :
    networkDynamics A β b (t + 1) = b + β • (A *ᵥ networkDynamics A β b t) :=
  rfl

/-- After one step from $\mathbf{R}^{(0)} = 0$, the network response equals the baseline vector
$\mathbf{b}$. -/
theorem networkDynamics_one (A : Matrix ι ι ℝ) (β : ℝ) (b : ι → ℝ) :
    networkDynamics A β b 1 = b := by
  simp

/-- Coordinatewise step formula
$R_i^{(t+1)} = b_i + \beta \sum_j A_{ij} R_j^{(t)}$ for the discrete-time network dynamics. -/
theorem networkDynamics_succ_apply (A : Matrix ι ι ℝ) (β : ℝ) (b : ι → ℝ) (t : ℕ) (i : ι) :
    networkDynamics A β b (t + 1) i = b i + β * ∑ j, A i j * networkDynamics A β b t j := by
  simp [Matrix.mulVec, dotProduct]

end NetworkFintype

section NetworkUnique

variable {ι : Type*} [Fintype ι] [Unique ι]

/-- On a single-firm network, `networkLoss` reduces to `totalLoss` at the unique firm. -/
theorem networkLoss_unique (D : ι → ℝ) (μ θ : ℝ) (R : ι → ℝ) :
    networkLoss D μ θ R = totalLoss (D default) μ θ (R default) :=
  Fintype.sum_unique _

/-- On a single-firm network, `networkCSI` reduces to `cytokineStormIndex` at the unique firm. -/
theorem networkCSI_unique (D : ι → ℝ) (θ : ℝ) (R : ι → ℝ) :
    networkCSI D θ R = cytokineStormIndex (D default) θ (R default) := by
  rw [networkCSI_def, Fintype.sum_unique, Fintype.sum_unique, cytokineStormIndex_def]

end NetworkUnique

section NetworkDecidable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Linear-system characterization $(I - \beta A) \mathbf{R} = \mathbf{b}$ of a network behavioral
equilibrium. -/
theorem isNetworkEquilibrium_iff_one_sub_mulVec {A : Matrix ι ι ℝ} {β : ℝ} {b R : ι → ℝ} :
    IsNetworkEquilibrium A β b R ↔ ((1 : Matrix ι ι ℝ) - β • A) *ᵥ R = b := by
  rw [isNetworkEquilibrium_iff, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    sub_eq_iff_eq_add, add_comm]

/-- Closed-form matrix-inverse network equilibrium vector
$\mathbf{R}^\star = (I - \beta A)^{-1} \mathbf{b}$. -/
noncomputable def networkEquilibrium (A : Matrix ι ι ℝ) (β : ℝ) (b : ι → ℝ) : ι → ℝ :=
  ((1 : Matrix ι ι ℝ) - β • A)⁻¹ *ᵥ b

theorem networkEquilibrium_def (A : Matrix ι ι ℝ) (β : ℝ) (b : ι → ℝ) :
    networkEquilibrium A β b = ((1 : Matrix ι ι ℝ) - β • A)⁻¹ *ᵥ b :=
  rfl

@[simp, grind =]
theorem networkEquilibrium_zero_beta (A : Matrix ι ι ℝ) (b : ι → ℝ) :
    networkEquilibrium A 0 b = b := by
  simp [networkEquilibrium]

@[simp, grind =]
theorem networkEquilibrium_zero_right (A : Matrix ι ι ℝ) (β : ℝ) :
    networkEquilibrium A β 0 = 0 := by
  simp [networkEquilibrium]

end NetworkDecidable

end SupplyChainStorm

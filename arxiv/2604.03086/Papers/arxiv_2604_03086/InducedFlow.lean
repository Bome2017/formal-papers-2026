module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santosh Mohan Rajkumar, Dibyasri Barman,
   Kumar Vikram Singh, Debdipta Goswami, "On Data-Driven Koopman Representations of Nonlinear
   Delay Differential Equations", arXiv:2604.03086 (v2), https://arxiv.org/abs/2604.03086v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import PaperLib.NumericalAnalysis.ScatteredData.C2KernelFeatures
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2604_03086.DiscretizationOperators

import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Induced Discretized Flow, Hessian Bounds, and Local Regression Design

This module formalizes Section II-C (Problem Setting, Assumption 2, Lemma 2, Dataset $\mathcal{T}$,
and Assumption 3) and Appendix V-A (Proof of Lemma 2) of `arXiv:2604.03086v2`:

1. **Sampled DDE dynamics and induced discretized map $\tilde{F}$**:
   * the discrete sampling step index set
     $\mathbb{T}_k := \{k \in \mathbb{N}_0 \mid (k + 1)\Delta \le t_f\}$ (`main.tex:516`) and
     the time-membership index set `sampledTimeIndices`,
   * the sampled history evolution $\phi_{k+1} = F(\phi_k)$ (Eq. (4)),
   * the exact discretized step $z_{k+1} = \mathcal{Q}(F(\phi_k))$ (Eq. (5)),
   * the induced transition map $\tilde{F} := \mathcal{Q} \circ F \circ \mathcal{R}$ on
     $\mathbb{R}^{nM}$ (Eq. (6)), satisfying
     $\tilde{F}(\mathcal{Q}(\phi)) = \mathcal{Q}(F(\mathcal{P}(\phi)))$
     and $\tilde{F}(\mathcal{Z}) \subseteq \mathcal{Z}$.
2. **Assumption 2, Lemma 2, and Appendix V-A**:
   * $C^2$ Fréchet regularity of $\tilde{F}$ on an open neighborhood $V \supseteq \mathcal{Z}$
     and uniqueness of $D^2\tilde{F}$ across $C^2$ extensions on
     $\mathcal{Z} = \overline{\mathrm{int}\,\mathcal{Z}}$
     (`eqOn_iteratedFDeriv_two_of_contDiffOn_open`, `main.tex:1321`),
   * chain-rule formulas for $D\tilde{F}(z)$ and the second Fréchet derivative
     $D^2\tilde{F}(z)[h_1, h_2] =
       \mathcal{Q}(D^2 F(\mathcal{R}(z))[\mathcal{R}(h_1), \mathcal{R}(h_2)])$,
   * operator norm bound $\|D^2\tilde{F}(z)\| \le D_F := \sqrt{M}\,\bar{D}_F$ for all
     $z \in \mathcal{Z}$,
   * sharp first-order Taylor remainder bound
     $\|\tilde{F}(z') - \tilde{F}(z) - D\tilde{F}(z)(z' - z)\| \le \frac{1}{2} D_F \|z' - z\|^2$
     on the convex domain $\mathcal{Z}$ via `ContDiffOn.norm_taylorRemainder_two_le_of_convex`.
3. **Dataset $\mathcal{T}$ (Eq. (7)), centers $\mathds{X}$, fill distance $h_{\mathds{X}}$, local
   transition matrices (Eq. (8)), and Assumption 3**:
   * transition dataset validity `IsValidTransitionDataset` and explicit trajectory dataset
     `trajectoryDataset` (Eq. (7), `main.tex:564–568`),
   * fill distance
     $h_{\mathds{X}} := \sup_{z \in \mathcal{Z}} \min_{z_\ell \in \mathds{X}} \|z - z_\ell\|$
     via `Metric.fillDistance` (`main.tex:584–585`),
   * maximum center norm $d_{\mathds{X}} := \max_{\ell \in [1:p]} \|z_\ell\|$ and the triangle bound
     $\mathrm{dist}(z, \mathds{X}) \le \|z\| + d_{\mathds{X}}$ (general geometric bound, cf.
     `main.tex:1058–1063`),
   * local transition matrices $\mathbf{Z}_\ell^+ \in \mathbb{R}^{nM \times d}$ and
     $\bar{\mathbf{Z}}_\ell \in \mathbb{R}^{(nM+1) \times d}$ (Eq. (8), `main.tex:589–592`), and
     Assumption 3 (`HasValidLocalDesign`, $\mathrm{rank}(\bar{\mathbf{Z}}_\ell) = nM + 1$,
     `main.tex:599–604`).

## Main declarations

* `Papers.arxiv_2604_03086.sampledTimeIndices`,
  `Papers.arxiv_2604_03086.sampledStepIndices`,
  `Papers.arxiv_2604_03086.sampledStepIndices_subset_sampledTimeIndices`,
  `Papers.arxiv_2604_03086.exactDiscretizedStep`, `Papers.arxiv_2604_03086.inducedFlow`
* `Papers.arxiv_2604_03086.HasRegularFlowMap`,
  `Papers.arxiv_2604_03086.inducedFlowHessianBound`
* `Papers.arxiv_2604_03086.contDiffOn_inducedFlow`,
  `Papers.arxiv_2604_03086.eqOn_iteratedFDeriv_two_of_contDiffOn_open`,
  `Papers.arxiv_2604_03086.fderiv_inducedFlow_apply`,
  `Papers.arxiv_2604_03086.iteratedFDeriv_two_inducedFlow_apply`,
  `Papers.arxiv_2604_03086.norm_iteratedFDeriv_two_inducedFlow_le`,
  `Papers.arxiv_2604_03086.norm_inducedFlow_taylorRemainder_le`
* `Papers.arxiv_2604_03086.IsValidTransitionDataset`,
  `Papers.arxiv_2604_03086.trajectoryDataset`,
  `Papers.arxiv_2604_03086.isValidTransitionDataset_trajectoryDataset`
* `Papers.arxiv_2604_03086.centerFillDistance`, `Papers.arxiv_2604_03086.maxCenterNorm`,
  `Papers.arxiv_2604_03086.infDist_centerSet_le_norm_add_maxCenterNorm`
* `Papers.arxiv_2604_03086.localSuccessorMatrix`,
  `Papers.arxiv_2604_03086.localDesignMatrix`, `Papers.arxiv_2604_03086.HasValidLocalDesign`

## Source correspondence

* Section II-C, sampling index set $\mathbb{T}_k$ (`main.tex:516`) and Eqs. (4)–(6)
  (`\label{eq:dde_samp}`, `main.tex:518–521`; `\label{eq:dde_disc}`, `main.tex:523–526`;
  `\label{eq:dde_ind}`, `main.tex:532–535`): `sampledTimeIndices`, `sampledStepIndices`,
  `sampledStepIndices_subset_sampledTimeIndices`, `exactDiscretizedStep`, `inducedFlow`,
  `inducedFlow_samplingCLM_apply`, `inducedFlow_mem_discretizedDomain`,
  `norm_exactDiscretizedStep_sub_inducedFlow_le`.
* Section II-C, Assumption 2 (`\label{assm2}`, `main.tex:542–548`): `HasRegularFlowMap`.
* Section II-C, Lemma 2 (`\label{lem:tildeF_hessian}`, `main.tex:552–554`) and Appendix V-A
  (`main.tex:1317–1324`), plus Taylor remainder (`\label{eq:r_lj}`, `main.tex:1435–1452`):
  `inducedFlowHessianBound`, `exists_open_contDiffOn_inducedFlow`, `contDiffOn_inducedFlow`,
  `eqOn_iteratedFDeriv_two_of_contDiffOn_open`, `fderiv_inducedFlow_apply`,
  `iteratedFDeriv_two_inducedFlow_apply`, `norm_iteratedFDeriv_two_inducedFlow_apply_le`,
  `norm_iteratedFDeriv_two_inducedFlow_le`, `norm_inducedFlow_taylorRemainder_le`.
* Section II-C, dataset $\mathcal{T}$ (Eq. (7), `main.tex:564–568`), center set $\mathds{X}$,
  fill distance $h_{\mathds{X}}$, local matrix $\bar{\mathbf{Z}}_\ell$ (Eq. (8),
  `main.tex:583–593`), and Assumption 3 (`\label{assm3}`, `main.tex:599–604`), plus general
  center-norm bound $d_{\mathds{X}}$ (cf. `main.tex:1058–1063`): `IsValidTransitionDataset`,
  `trajectoryDataset`, `isValidTransitionDataset_trajectoryDataset`, `centerSet`,
  `centerFillDistance`, `maxCenterNorm`, `infDist_centerSet_le_norm_add_maxCenterNorm`,
  `localSuccessorMatrix`, `localDesignMatrix`, `HasValidLocalDesign`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_03086

open Set Function Filter ContinuousMap ContinuousLinearMap
open scoped Topology InnerProductSpace

/-! ### 1. Sampled DDE Evolution and Induced Discretized Flow $\tilde{F}$ -/

/-- The discrete sampling time index set
$\{k \in \mathbb{N}_0 \mid k\Delta \in T\}$ for a sampling interval $\Delta$ and time set $T$
(`main.tex:516–517`). -/
def sampledTimeIndices (Δ : ℝ) (T : Set ℝ) : Set ℕ :=
  {k : ℕ | (k : ℝ) * Δ ∈ T}

@[simp, grind =]
theorem mem_sampledTimeIndices_iff {Δ : ℝ} {T : Set ℝ} {k : ℕ} :
    k ∈ sampledTimeIndices Δ T ↔ (k : ℝ) * Δ ∈ T := by exact Iff.rfl

/-- The discrete sampling step index set
$\mathbb{T}_k := \{k \in \mathbb{N}_0 \mid (k + 1)\Delta \le t_f\}$ (`main.tex:516`). -/
def sampledStepIndices (Δ tf : ℝ) : Set ℕ :=
  {k : ℕ | ((k + 1 : ℕ) : ℝ) * Δ ≤ tf}

/-- Definitional unfolding of `sampledStepIndices`. -/
theorem sampledStepIndices_def (Δ tf : ℝ) :
    sampledStepIndices Δ tf = {k : ℕ | ((k + 1 : ℕ) : ℝ) * Δ ≤ tf} := by
  rfl

@[simp, grind =]
theorem mem_sampledStepIndices_iff {Δ tf : ℝ} {k : ℕ} :
    k ∈ sampledStepIndices Δ tf ↔ ((k + 1 : ℕ) : ℝ) * Δ ≤ tf := by
  exact Iff.rfl

/-- Every sampling step index $k \in \mathbb{T}_k$ satisfies $k\Delta \in [0, t_f]$ whenever
$\Delta \ge 0$ (`main.tex:516–517`). -/
theorem sampledStepIndices_subset_sampledTimeIndices {Δ tf : ℝ} (hΔ : 0 ≤ Δ) :
    sampledStepIndices Δ tf ⊆ sampledTimeIndices Δ (Set.Icc 0 tf) := by
  intro k hk
  rw [mem_sampledStepIndices_iff] at hk
  rw [mem_sampledTimeIndices_iff]
  refine ⟨mul_nonneg (Nat.cast_nonneg k) hΔ, ?_⟩
  have hle : (k : ℝ) * Δ ≤ ((k + 1 : ℕ) : ℝ) * Δ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) hΔ
  exact hle.trans hk

/-- The exact discretized one-step evolution $z_{k+1} = \mathcal{Q}(F(\phi_k))$ from a continuous
history state $\phi_k \in \mathscr{C}$ (Eq. (5), `main.tex:523–526`). -/
noncomputable def exactDiscretizedStep (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M)
    (F : HistorySpace τd n → HistorySpace τd n) (φ : HistorySpace τd n) : DiscretizedSpace M n :=
  samplingCLM τd M n hτ hM (F φ)

/-- Definitional unfolding of `exactDiscretizedStep`. -/
theorem exactDiscretizedStep_def (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M)
    (F : HistorySpace τd n → HistorySpace τd n) (φ : HistorySpace τd n) :
    exactDiscretizedStep τd M n hτ hM F φ = samplingCLM τd M n hτ hM (F φ) := by rfl

/-- The induced transition map $\tilde{F} := \mathcal{Q} \circ F \circ \mathcal{R}$ on the
finite-dimensional discretized state space $\mathbb{R}^{nM}$
(Eq. (6), `main.tex:528–535`). -/
noncomputable def inducedFlow (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M)
    (F : HistorySpace τd n → HistorySpace τd n) :
    DiscretizedSpace M n → DiscretizedSpace M n :=
  samplingCLM τd M n hτ hM ∘ F ∘ reconstructionCLM τd M n hτ hM

/-- Definitional unfolding of `inducedFlow`. -/
theorem inducedFlow_def (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M)
    (F : HistorySpace τd n → HistorySpace τd n) :
    inducedFlow τd M n hτ hM F =
      samplingCLM τd M n hτ hM ∘ F ∘ reconstructionCLM τd M n hτ hM := by rfl

@[simp, grind =]
theorem inducedFlow_apply (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M)
    (F : HistorySpace τd n → HistorySpace τd n) (z : DiscretizedSpace M n) :
    inducedFlow τd M n hτ hM F z =
      samplingCLM τd M n hτ hM (F (reconstructionCLM τd M n hτ hM z)) := by rfl

/-- For a sampled discretized state $z_k = \mathcal{Q}(\phi_k)$, the induced map satisfies
$\tilde{F}(\mathcal{Q}(\phi_k)) = \mathcal{Q}(F(\mathcal{P}(\phi_k)))$ (`main.tex:530`). -/
theorem inducedFlow_samplingCLM_apply (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M)
    (F : HistorySpace τd n → HistorySpace τd n) (φ : HistorySpace τd n) :
    inducedFlow τd M n hτ hM F (samplingCLM τd M n hτ hM φ) =
      samplingCLM τd M n hτ hM (F (projectionCLM τd M n hτ hM φ)) := by
  rw [inducedFlow_apply, projectionCLM_apply]

/-- If $F(W) \subseteq W$, then $\tilde{F}(\mathcal{Z}) \subseteq \mathcal{Z}$
(`main.tex:530–535, 553, 1319`). -/
theorem inducedFlow_mem_discretizedDomain {τd : ℝ} {M n : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M)
    {γ Lθ : ℝ} {F : HistorySpace τd n → HistorySpace τd n}
    (hFW : Set.MapsTo F (operationalDomain τd n γ Lθ) (operationalDomain τd n γ Lθ))
    {z : DiscretizedSpace M n} (hz : z ∈ discretizedDomain τd M n γ Lθ) :
    inducedFlow τd M n hτ hM F z ∈ discretizedDomain τd M n γ Lθ :=
  samplingCLM_mem_discretizedDomain hτ hM
    (hFW (reconstructionCLM_mem_operationalDomain hτ hM hz))

/-- Single-step discretization discrepancy between the exact discretized evolution
$z^+ = \mathcal{Q}(F(\phi))$ and the induced approximate evolution
$\tilde{F}(\mathcal{Q}(\phi)) = \mathcal{Q}(F(\mathcal{P}(\phi)))$:
$\|z^+ - \tilde{F}(\mathcal{Q}(\phi))\| \le \sqrt{M}\,L_F\,L_\theta\,\delta(M)$ for all
$\phi \in W$ (`main.tex:528–535, 1430–1434`). -/
theorem norm_exactDiscretizedStep_sub_inducedFlow_le {τd : ℝ} {M n : ℕ} (hτ : 0 < τd)
    (hM : 2 ≤ M) {γ Lθ LF : ℝ} (hLθ : 0 ≤ Lθ) (hLF : 0 ≤ LF)
    {F : HistorySpace τd n → HistorySpace τd n}
    (hLip : ∀ η₁ ∈ operationalDomain τd n γ Lθ, ∀ η₂ ∈ operationalDomain τd n γ Lθ,
      ‖F η₁ - F η₂‖ ≤ LF * ‖η₁ - η₂‖)
    {φ : HistorySpace τd n} (hφ : φ ∈ operationalDomain τd n γ Lθ) :
    ‖exactDiscretizedStep τd M n hτ hM F φ -
        inducedFlow τd M n hτ hM F (samplingCLM τd M n hτ hM φ)‖ ≤
      Real.sqrt M * LF * Lθ * gridSpacing τd M := by
  rw [exactDiscretizedStep, inducedFlow_samplingCLM_apply, ← map_sub]
  have hPφ : projectionCLM τd M n hτ hM φ ∈ operationalDomain τd n γ Lθ :=
    projectionCLM_mem_operationalDomain hτ hM hφ
  calc
    ‖samplingCLM τd M n hτ hM (F φ - F (projectionCLM τd M n hτ hM φ))‖
      ≤ Real.sqrt M * ‖F φ - F (projectionCLM τd M n hτ hM φ)‖ :=
        norm_samplingCLM_apply_le τd M n hτ hM _
    _ ≤ Real.sqrt M * (LF * ‖φ - projectionCLM τd M n hτ hM φ‖) :=
        mul_le_mul_of_nonneg_left (hLip φ hφ _ hPφ) (Real.sqrt_nonneg M)
    _ ≤ Real.sqrt M * (LF * (Lθ * gridSpacing τd M)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_sub_projectionCLM_le hτ hM hLθ hφ) hLF)
          (Real.sqrt_nonneg M)
    _ = Real.sqrt M * LF * Lθ * gridSpacing τd M := by ring

/-! ### 2. Assumption 2, Lemma 2, and Quadratic Taylor Remainder -/

/-- **Assumption 2 (`\label{assm2}`, `main.tex:542–548`)**: Twice continuous Fréchet
differentiability of the time-$\Delta$ flow map $F := \Phi^\Delta$ on an open neighborhood $U$
of $W$, together with its Lipschitz bound $L_F > 0$ and second-derivative bound $\bar{D}_F > 0$
on $W$. -/
structure HasRegularFlowMap (τd : ℝ) (n : ℕ) (γ Lθ LF DbarF : ℝ)
    (F : HistorySpace τd n → HistorySpace τd n) : Prop where
  /-- Positivity of the Lipschitz constant $L_F > 0$. -/
  LF_pos : 0 < LF
  /-- Positivity of the second-derivative bound $\bar{D}_F > 0$. -/
  DbarF_pos : 0 < DbarF
  /-- Forward invariance $F(W) \subseteq W$. -/
  mapsTo : Set.MapsTo F (operationalDomain τd n γ Lθ) (operationalDomain τd n γ Lθ)
  /-- Existence of an open neighborhood $U \supseteq W$ on which $F$ is $C^2$ Fréchet
  differentiable (`main.tex:543, 1319`). -/
  exists_open_contDiffOn :
    ∃ U : Set (HistorySpace τd n),
      IsOpen U ∧ operationalDomain τd n γ Lθ ⊆ U ∧ ContDiffOn ℝ 2 F U
  /-- Lipschitz continuity $\|F(\eta_1) - F(\eta_2)\|_\infty \le L_F \|\eta_1 - \eta_2\|_\infty$
  on $W$ (`main.tex:544`). -/
  lipschitzOn :
    ∀ η₁ ∈ operationalDomain τd n γ Lθ, ∀ η₂ ∈ operationalDomain τd n γ Lθ,
      ‖F η₁ - F η₂‖ ≤ LF * ‖η₁ - η₂‖
  /-- Uniform second Fréchet derivative bound
  $\|D^2 F(\eta)\|_{\mathcal{L}^2(\mathscr{C}, \mathscr{C})} \le \bar{D}_F$ on $W$
  (`main.tex:546`). -/
  hessian_bound :
    ∀ η ∈ operationalDomain τd n γ Lθ, ‖iteratedFDeriv ℝ 2 F η‖ ≤ DbarF

/-- The Hessian bound constant $D_F := \sqrt{M}\,\bar{D}_F$ of Lemma 2
(`\label{lem:tildeF_hessian}`, `main.tex:553, 1323`). -/
noncomputable def inducedFlowHessianBound (M : ℕ) (DbarF : ℝ) : ℝ :=
  Real.sqrt M * DbarF

/-- Definitional unfolding of `inducedFlowHessianBound`. -/
theorem inducedFlowHessianBound_def (M : ℕ) (DbarF : ℝ) :
    inducedFlowHessianBound M DbarF = Real.sqrt M * DbarF := by
  rfl

/-- For $M \ge 1$ and $\bar{D}_F > 0$, the Hessian constant $D_F = \sqrt{M}\,\bar{D}_F$ is
strictly positive. -/
theorem inducedFlowHessianBound_pos {M : ℕ} [NeZero M] {DbarF : ℝ} (hD : 0 < DbarF) :
    0 < inducedFlowHessianBound M DbarF :=
  mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos M))) hD

/-- Under Assumption 2, there is an open neighborhood $V \supseteq \mathcal{Z}$ in
$\mathbb{R}^{nM}$ on which $\tilde{F} = \mathcal{Q} \circ F \circ \mathcal{R}$ is $C^2$
(`main.tex:553, 1319`). -/
theorem exists_open_contDiffOn_inducedFlow {τd : ℝ} {M n : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M)
    {γ Lθ LF DbarF : ℝ} {F : HistorySpace τd n → HistorySpace τd n}
    (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F) :
    ∃ V : Set (DiscretizedSpace M n),
      IsOpen V ∧ discretizedDomain τd M n γ Lθ ⊆ V ∧
        ContDiffOn ℝ 2 (inducedFlow τd M n hτ hM F) V := by
  obtain ⟨U, hUopen, hWU, hFU⟩ := hF.exists_open_contDiffOn
  refine ⟨reconstructionCLM τd M n hτ hM ⁻¹' U,
    hUopen.preimage (reconstructionCLM τd M n hτ hM).continuous,
    fun z hz ↦ hWU (reconstructionCLM_mem_operationalDomain hτ hM hz), ?_⟩
  exact (samplingCLM τd M n hτ hM).contDiff.comp_contDiffOn
    (hFU.comp_continuousLinearMap (reconstructionCLM τd M n hτ hM))

/-- **Lemma 2 (`\label{lem:tildeF_hessian}`, part 1, `main.tex:552–554, 1319`)**: The induced
map $\tilde{F}$ is twice continuously differentiable on $\mathcal{Z}$. -/
theorem contDiffOn_inducedFlow {τd : ℝ} {M n : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M)
    {γ Lθ LF DbarF : ℝ} {F : HistorySpace τd n → HistorySpace τd n}
    (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F) :
    ContDiffOn ℝ 2 (inducedFlow τd M n hτ hM F) (discretizedDomain τd M n γ Lθ) := by
  obtain ⟨V, _, hZV, hCV⟩ := exists_open_contDiffOn_inducedFlow hτ hM hF
  exact hCV.mono hZV

/-- Under Assumption 2, $\tilde{F}$ is $C^2$ at every point $z \in \mathcal{Z}$. -/
theorem contDiffAt_inducedFlow {τd : ℝ} {M n : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M)
    {γ Lθ LF DbarF : ℝ} {F : HistorySpace τd n → HistorySpace τd n}
    (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F)
    {z : DiscretizedSpace M n} (hz : z ∈ discretizedDomain τd M n γ Lθ) :
    ContDiffAt ℝ 2 (inducedFlow τd M n hτ hM F) z := by
  obtain ⟨V, hVopen, hZV, hCV⟩ := exists_open_contDiffOn_inducedFlow hτ hM hF
  exact hCV.contDiffAt (hVopen.mem_nhds (hZV hz))

/-- Uniqueness of the second Fréchet derivative of $C^2$ extensions on $\mathcal{Z}$
(Appendix V-A, `main.tex:1321`): since $\mathcal{Z} = \overline{\mathrm{int}\,\mathcal{Z}}$
(`closure_interior_discretizedDomain`), any two $C^2$ maps $G_1, G_2$ defined on open
neighborhoods $V_1, V_2 \supseteq \mathcal{Z}$ that agree on $\mathcal{Z}$ have identical second
Fréchet derivatives at every point $z \in \mathcal{Z}$. -/
theorem eqOn_iteratedFDeriv_two_of_contDiffOn_open {τd : ℝ} {M n : ℕ} (hτ : 0 < τd)
    (hM : 2 ≤ M) {γ Lθ : ℝ} (hγ : 0 < γ) (hL : 0 < Lθ)
    {V₁ V₂ : Set (DiscretizedSpace M n)} (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (hZV₁ : discretizedDomain τd M n γ Lθ ⊆ V₁)
    (hZV₂ : discretizedDomain τd M n γ Lθ ⊆ V₂)
    {G₁ G₂ : DiscretizedSpace M n → DiscretizedSpace M n}
    (hG₁ : ContDiffOn ℝ 2 G₁ V₁) (hG₂ : ContDiffOn ℝ 2 G₂ V₂)
    (hEq : Set.EqOn G₁ G₂ (discretizedDomain τd M n γ Lθ)) :
    ∀ z ∈ discretizedDomain τd M n γ Lθ,
      iteratedFDeriv ℝ 2 G₁ z = iteratedFDeriv ℝ 2 G₂ z := by
  let Z := discretizedDomain τd M n γ Lθ
  have hInt : Set.EqOn (iteratedFDeriv ℝ 2 G₁) (iteratedFDeriv ℝ 2 G₂) (interior Z) := by
    intro w hw
    have hnhds : G₁ =ᶠ[𝓝 w] G₂ :=
      Filter.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hw) hEq
    exact (hnhds.iteratedFDeriv ℝ 2).eq_of_nhds
  have hC₁ : ContinuousOn (iteratedFDeriv ℝ 2 G₁) Z :=
    ((hG₁.continuousOn_iteratedFDerivWithin le_rfl hV₁.uniqueDiffOn).congr
      fun w hw ↦ (iteratedFDerivWithin_of_isOpen 2 hV₁ hw).symm).mono hZV₁
  have hC₂ : ContinuousOn (iteratedFDeriv ℝ 2 G₂) Z :=
    ((hG₂.continuousOn_iteratedFDerivWithin le_rfl hV₂.uniqueDiffOn).congr
      fun w hw ↦ (iteratedFDerivWithin_of_isOpen 2 hV₂ hw).symm).mono hZV₂
  have hClosure : Z ⊆ closure (interior Z) := by
    rw [closure_interior_discretizedDomain hτ hM hγ hL]
  exact fun z hz ↦
    Set.EqOn.of_subset_closure hInt hC₁ hC₂ interior_subset hClosure hz

/-- Under Assumption 2, $\tilde{F}$ is Lipschitz on $\mathcal{Z}$ with constant $\sqrt{M}\,L_F$. -/
theorem norm_inducedFlow_sub_le {τd : ℝ} {M n : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M)
    {γ Lθ LF DbarF : ℝ} {F : HistorySpace τd n → HistorySpace τd n}
    (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F)
    {z₁ z₂ : DiscretizedSpace M n} (hz₁ : z₁ ∈ discretizedDomain τd M n γ Lθ)
    (hz₂ : z₂ ∈ discretizedDomain τd M n γ Lθ) :
    ‖inducedFlow τd M n hτ hM F z₁ - inducedFlow τd M n hτ hM F z₂‖ ≤
      Real.sqrt M * LF * ‖z₁ - z₂‖ := by
  simp only [inducedFlow_apply, ← map_sub]
  have hR₁ := reconstructionCLM_mem_operationalDomain hτ hM hz₁
  have hR₂ := reconstructionCLM_mem_operationalDomain hτ hM hz₂
  calc
    ‖samplingCLM τd M n hτ hM
        (F (reconstructionCLM τd M n hτ hM z₁) - F (reconstructionCLM τd M n hτ hM z₂))‖
      ≤ Real.sqrt M *
          ‖F (reconstructionCLM τd M n hτ hM z₁) - F (reconstructionCLM τd M n hτ hM z₂)‖ :=
        norm_samplingCLM_apply_le τd M n hτ hM _
    _ ≤ Real.sqrt M *
          (LF * ‖reconstructionCLM τd M n hτ hM z₁ - reconstructionCLM τd M n hτ hM z₂‖) :=
        mul_le_mul_of_nonneg_left (hF.lipschitzOn _ hR₁ _ hR₂) (Real.sqrt_nonneg M)
    _ ≤ Real.sqrt M * (LF * ‖z₁ - z₂‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            ((norm_reconstructionCLM_sub_le hτ hM z₁ z₂).trans (blockSupNorm_le_norm (z₁ - z₂)))
            hF.LF_pos.le)
          (Real.sqrt_nonneg M)
    _ = Real.sqrt M * LF * ‖z₁ - z₂‖ := by ring

/-- First Fréchet derivative chain-rule identity for
$\tilde{F} = \mathcal{Q} \circ F \circ \mathcal{R}$ at any $z \in \mathcal{Z}$:
$D\tilde{F}(z)(h) = \mathcal{Q}(DF(\mathcal{R}(z))(\mathcal{R}(h)))$. -/
theorem fderiv_inducedFlow_apply {τd : ℝ} {M n : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M)
    {γ Lθ LF DbarF : ℝ} {F : HistorySpace τd n → HistorySpace τd n}
    (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F)
    {z : DiscretizedSpace M n} (hz : z ∈ discretizedDomain τd M n γ Lθ)
    (h : DiscretizedSpace M n) :
    fderiv ℝ (inducedFlow τd M n hτ hM F) z h =
      samplingCLM τd M n hτ hM
        (fderiv ℝ F (reconstructionCLM τd M n hτ hM z) (reconstructionCLM τd M n hτ hM h)) := by
  obtain ⟨U, hUopen, hWU, hFU⟩ := hF.exists_open_contDiffOn
  have hRz : reconstructionCLM τd M n hτ hM z ∈ U :=
    hWU (reconstructionCLM_mem_operationalDomain hτ hM hz)
  have hFdiff : DifferentiableAt ℝ F (reconstructionCLM τd M n hτ hM z) :=
    (hFU.contDiffAt (hUopen.mem_nhds hRz)).differentiableAt (by decide)
  have hFR : HasFDerivAt (F ∘ reconstructionCLM τd M n hτ hM)
      ((fderiv ℝ F (reconstructionCLM τd M n hτ hM z)).comp (reconstructionCLM τd M n hτ hM)) z :=
    hFdiff.hasFDerivAt.comp z (reconstructionCLM τd M n hτ hM).hasFDerivAt
  have hQFR : HasFDerivAt (inducedFlow τd M n hτ hM F)
      ((samplingCLM τd M n hτ hM).comp
        ((fderiv ℝ F (reconstructionCLM τd M n hτ hM z)).comp
          (reconstructionCLM τd M n hτ hM))) z :=
    (samplingCLM τd M n hτ hM).hasFDerivAt.comp z hFR
  rw [hQFR.fderiv]
  rfl

/-- Second Fréchet derivative chain-rule identity for
$\tilde{F} = \mathcal{Q} \circ F \circ \mathcal{R}$ at $z \in \mathcal{Z}$
(Appendix V-A, `main.tex:1323`):
$D^2\tilde{F}(z)[h_1, h_2] =
  \mathcal{Q}(D^2 F(\mathcal{R}(z))[\mathcal{R}(h_1), \mathcal{R}(h_2)])$. -/
theorem iteratedFDeriv_two_inducedFlow_apply {τd : ℝ} {M n : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M)
    {γ Lθ LF DbarF : ℝ} {F : HistorySpace τd n → HistorySpace τd n}
    (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F)
    {z : DiscretizedSpace M n} (hz : z ∈ discretizedDomain τd M n γ Lθ)
    (m : Fin 2 → DiscretizedSpace M n) :
    iteratedFDeriv ℝ 2 (inducedFlow τd M n hτ hM F) z m =
      samplingCLM τd M n hτ hM
        (iteratedFDeriv ℝ 2 F (reconstructionCLM τd M n hτ hM z)
          (fun i ↦ reconstructionCLM τd M n hτ hM (m i))) := by
  obtain ⟨U, hUopen, hWU, hFU⟩ := hF.exists_open_contDiffOn
  let R := reconstructionCLM τd M n hτ hM
  let Q := samplingCLM τd M n hτ hM
  have hRz : R z ∈ U := hWU (reconstructionCLM_mem_operationalDomain hτ hM hz)
  have hVopen : IsOpen (R ⁻¹' U) := hUopen.preimage R.continuous
  have hzV : z ∈ R ⁻¹' U := hRz
  have hFR_at : ContDiffAt ℝ 2 (F ∘ R) z :=
    (hFU.comp_continuousLinearMap R).contDiffAt (hVopen.mem_nhds hzV)
  have hleft : iteratedFDeriv ℝ 2 (Q ∘ (F ∘ R)) z =
      Q.compContinuousMultilinearMap (iteratedFDeriv ℝ 2 (F ∘ R) z) :=
    Q.iteratedFDeriv_comp_left hFR_at le_rfl
  have hright_within : iteratedFDerivWithin ℝ 2 (F ∘ R) (R ⁻¹' U) z =
      (iteratedFDerivWithin ℝ 2 F U (R z)).compContinuousLinearMap fun _ ↦ R :=
    R.iteratedFDerivWithin_comp_right hFU hUopen.uniqueDiffOn hVopen.uniqueDiffOn hRz le_rfl
  rw [iteratedFDerivWithin_of_isOpen 2 hVopen hzV] at hright_within
  rw [iteratedFDerivWithin_of_isOpen 2 hUopen hRz] at hright_within
  change iteratedFDeriv ℝ 2 (Q ∘ (F ∘ R)) z m = _
  rw [hleft, hright_within]
  rfl

/-- Bilinear evaluation bound for the Hessian of $\tilde{F}$ (Appendix V-A, `main.tex:1323`):
$\|D^2\tilde{F}(z)[h_1, h_2]\| \le \sqrt{M}\,\bar{D}_F\,\|h_1\|\,\|h_2\|$ for all
$z \in \mathcal{Z}$ and $h_1, h_2 \in \mathbb{R}^{nM}$. -/
theorem norm_iteratedFDeriv_two_inducedFlow_apply_le {τd : ℝ} {M n : ℕ} (hτ : 0 < τd)
    (hM : 2 ≤ M) {γ Lθ LF DbarF : ℝ} {F : HistorySpace τd n → HistorySpace τd n}
    (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F)
    {z : DiscretizedSpace M n} (hz : z ∈ discretizedDomain τd M n γ Lθ)
    (m : Fin 2 → DiscretizedSpace M n) :
    ‖iteratedFDeriv ℝ 2 (inducedFlow τd M n hτ hM F) z m‖ ≤
      inducedFlowHessianBound M DbarF * ‖m 0‖ * ‖m 1‖ := by
  rw [iteratedFDeriv_two_inducedFlow_apply hτ hM hF hz m, inducedFlowHessianBound]
  have hRz : reconstructionCLM τd M n hτ hM z ∈ operationalDomain τd n γ Lθ :=
    reconstructionCLM_mem_operationalDomain hτ hM hz
  have hD2 : ‖iteratedFDeriv ℝ 2 F (reconstructionCLM τd M n hτ hM z)‖ ≤ DbarF :=
    hF.hessian_bound _ hRz
  have hR0 : ‖reconstructionCLM τd M n hτ hM (m 0)‖ ≤ ‖m 0‖ :=
    norm_reconstructionCLM_apply_le_norm hτ hM (m 0)
  have hR1 : ‖reconstructionCLM τd M n hτ hM (m 1)‖ ≤ ‖m 1‖ :=
    norm_reconstructionCLM_apply_le_norm hτ hM (m 1)
  calc
    ‖samplingCLM τd M n hτ hM
        (iteratedFDeriv ℝ 2 F (reconstructionCLM τd M n hτ hM z)
          (fun i ↦ reconstructionCLM τd M n hτ hM (m i)))‖
      ≤ Real.sqrt M *
          ‖iteratedFDeriv ℝ 2 F (reconstructionCLM τd M n hτ hM z)
            (fun i ↦ reconstructionCLM τd M n hτ hM (m i))‖ :=
        norm_samplingCLM_apply_le τd M n hτ hM _
    _ ≤ Real.sqrt M *
          (‖iteratedFDeriv ℝ 2 F (reconstructionCLM τd M n hτ hM z)‖ *
            ∏ i : Fin 2, ‖reconstructionCLM τd M n hτ hM (m i)‖) :=
        mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.le_opNorm _ _) (Real.sqrt_nonneg M)
    _ = Real.sqrt M *
          (‖iteratedFDeriv ℝ 2 F (reconstructionCLM τd M n hτ hM z)‖ *
            (‖reconstructionCLM τd M n hτ hM (m 0)‖ *
              ‖reconstructionCLM τd M n hτ hM (m 1)‖)) := by
        rw [Fin.prod_univ_two]
    _ ≤ Real.sqrt M * (DbarF * (‖m 0‖ * ‖m 1‖)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg M)
        exact mul_le_mul hD2 (mul_le_mul hR0 hR1 (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hF.DbarF_pos.le
    _ = Real.sqrt M * DbarF * ‖m 0‖ * ‖m 1‖ := by ring

/-- **Lemma 2 (`\label{lem:tildeF_hessian}`, `main.tex:552–554, 1323`)**: For every
$z \in \mathcal{Z}$, the second Fréchet derivative of $\tilde{F}$ satisfies
$\|D^2\tilde{F}(z)\| \le D_F = \sqrt{M}\,\bar{D}_F$. -/
theorem norm_iteratedFDeriv_two_inducedFlow_le {τd : ℝ} {M n : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M)
    {γ Lθ LF DbarF : ℝ} {F : HistorySpace τd n → HistorySpace τd n}
    (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F)
    {z : DiscretizedSpace M n} (hz : z ∈ discretizedDomain τd M n γ Lθ) :
    ‖iteratedFDeriv ℝ 2 (inducedFlow τd M n hτ hM F) z‖ ≤
      inducedFlowHessianBound M DbarF := by
  have hDF : 0 ≤ inducedFlowHessianBound M DbarF :=
    mul_nonneg (Real.sqrt_nonneg M) hF.DbarF_pos.le
  refine ContinuousMultilinearMap.opNorm_le_bound hDF fun m ↦ ?_
  rw [Fin.prod_univ_two, ← mul_assoc]
  exact norm_iteratedFDeriv_two_inducedFlow_apply_le hτ hM hF hz m

/-- First-order Taylor remainder estimate for $\tilde{F}$ on the convex domain $\mathcal{Z}$
(`\label{eq:r_lj}`, `main.tex:1435–1452`): for all $z, z' \in \mathcal{Z}$,
$\|\tilde{F}(z') - \tilde{F}(z) - D\tilde{F}(z)(z' - z)\| \le \frac{1}{2} D_F \|z' - z\|^2$. -/
theorem norm_inducedFlow_taylorRemainder_le {τd : ℝ} {M n : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M)
    {γ Lθ LF DbarF : ℝ} {F : HistorySpace τd n → HistorySpace τd n}
    (hF : HasRegularFlowMap τd n γ Lθ LF DbarF F)
    {z z' : DiscretizedSpace M n} (hz : z ∈ discretizedDomain τd M n γ Lθ)
    (hz' : z' ∈ discretizedDomain τd M n γ Lθ) :
    ‖inducedFlow τd M n hτ hM F z' - inducedFlow τd M n hτ hM F z -
        fderiv ℝ (inducedFlow τd M n hτ hM F) z (z' - z)‖ ≤
      (1 / 2 : ℝ) * inducedFlowHessianBound M DbarF * ‖z' - z‖ ^ 2 := by
  obtain ⟨V, hVopen, hZV, hCV⟩ := exists_open_contDiffOn_inducedFlow hτ hM hF
  exact ContDiffOn.norm_taylorRemainder_two_le_of_convex
    (convex_discretizedDomain τd M n γ Lθ) hVopen hZV hCV
    (fun w hw ↦ norm_iteratedFDeriv_two_inducedFlow_le hτ hM hF hw) hz hz'

/-! ### 3. Transition Dataset $\mathcal{T}$, Centers $\mathds{X}$, Fill Distance $h_{\mathds{X}}$,
  and Local Regression -/

/-- Predicate expressing that a dataset $\mathcal{T}$ of transition pairs $(z, z^+)$ arises
from true operational histories $\phi \in W$ via $z = \mathcal{Q}(\phi)$ and
$z^+ = \mathcal{Q}(F(\phi))$ (Section II-C, Eq. (7), `main.tex:564–568`). -/
def IsValidTransitionDataset (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M) (γ Lθ : ℝ)
    (F : HistorySpace τd n → HistorySpace τd n)
    (T : Set (DiscretizedSpace M n × DiscretizedSpace M n)) : Prop :=
  ∀ z zPlus : DiscretizedSpace M n, (z, zPlus) ∈ T →
    ∃ φ ∈ operationalDomain τd n γ Lθ,
      z = samplingCLM τd M n hτ hM φ ∧
        zPlus = exactDiscretizedStep τd M n hτ hM F φ

/-- Definitional unfolding of `IsValidTransitionDataset`. -/
theorem isValidTransitionDataset_def (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M) (γ Lθ : ℝ)
    (F : HistorySpace τd n → HistorySpace τd n)
    (T : Set (DiscretizedSpace M n × DiscretizedSpace M n)) :
    IsValidTransitionDataset τd M n hτ hM γ Lθ F T ↔
      ∀ z zPlus : DiscretizedSpace M n, (z, zPlus) ∈ T →
        ∃ φ ∈ operationalDomain τd n γ Lθ,
          z = samplingCLM τd M n hτ hM φ ∧
            zPlus = exactDiscretizedStep τd M n hτ hM F φ := by
  exact Iff.rfl

/-- Any subset of a valid transition dataset is also a valid transition dataset
(e.g., local neighbor clouds $\mathds{X}_\ell \subset \mathcal{T}$, `main.tex:586`). -/
theorem IsValidTransitionDataset.mono {τd : ℝ} {M n : ℕ} {hτ : 0 < τd} {hM : 2 ≤ M}
    {γ Lθ : ℝ} {F : HistorySpace τd n → HistorySpace τd n}
    {T₁ T₂ : Set (DiscretizedSpace M n × DiscretizedSpace M n)}
    (hsub : T₁ ⊆ T₂) (hT₂ : IsValidTransitionDataset τd M n hτ hM γ Lθ F T₂) :
    IsValidTransitionDataset τd M n hτ hM γ Lθ F T₁ :=
  fun z zPlus hz ↦ hT₂ z zPlus (hsub hz)

/-- Under forward invariance $F(W) \subseteq W$, every pair $(z, z^+)$ in a valid transition
dataset satisfies $z \in \mathcal{Z}$ and $z^+ \in \mathcal{Z}$. -/
theorem IsValidTransitionDataset.mem_discretizedDomain {τd : ℝ} {M n : ℕ} {hτ : 0 < τd}
    {hM : 2 ≤ M} {γ Lθ : ℝ} {F : HistorySpace τd n → HistorySpace τd n}
    {T : Set (DiscretizedSpace M n × DiscretizedSpace M n)}
    (hT : IsValidTransitionDataset τd M n hτ hM γ Lθ F T)
    (hFW : Set.MapsTo F (operationalDomain τd n γ Lθ) (operationalDomain τd n γ Lθ))
    {z zPlus : DiscretizedSpace M n} (hz : (z, zPlus) ∈ T) :
    z ∈ discretizedDomain τd M n γ Lθ ∧ zPlus ∈ discretizedDomain τd M n γ Lθ := by
  obtain ⟨φ, hφ, rfl, rfl⟩ := hT z zPlus hz
  exact ⟨samplingCLM_mem_discretizedDomain hτ hM hφ,
    samplingCLM_mem_discretizedDomain hτ hM (hFW hφ)⟩

/-- The finite trajectory transition dataset
$\mathcal{T} := \{(z_k^{(i)}, z_{k+1}^{(i)}) \mid i \in [1:N_{\mathrm{tr}}],\, k \in [0:N_t-1]\}$
of Eq. (7) (`main.tex:564–568`) generated from $N_{\mathrm{tr}}$ initial histories over $N_t$
time steps of size $\Delta$. -/
noncomputable def trajectoryDataset (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M)
    (Φ : ℝ → HistorySpace τd n → HistorySpace τd n) (Δ : ℝ) (Ntr Nt : ℕ)
    (φ₀ : Fin Ntr → HistorySpace τd n) :
    Set (DiscretizedSpace M n × DiscretizedSpace M n) :=
  {p | ∃ (i : Fin Ntr) (k : Fin Nt),
    p = (samplingCLM τd M n hτ hM ((Φ Δ)^[k.1] (φ₀ i)),
      samplingCLM τd M n hτ hM ((Φ Δ)^[k.1 + 1] (φ₀ i)))}

/-- Under Assumption 1 (`IsForwardInvariantSemiflow`) and $N_t \Delta \le t_f$ with
$\Delta \ge 0$, the trajectory dataset $\mathcal{T}$ of Eq. (7) (`main.tex:564–568`) is a valid
transition dataset for $F := \Phi^\Delta$. -/
theorem isValidTransitionDataset_trajectoryDataset {τd : ℝ} {M n : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M)
    {Ω : Set (HistorySpace τd n)} {γ Lθ tf tW : ℝ}
    {Φ : ℝ → HistorySpace τd n → HistorySpace τd n}
    (hΦ : IsForwardInvariantSemiflow Ω γ Lθ tf tW Φ) {Δ : ℝ} (hΔ : 0 ≤ Δ) {Ntr Nt : ℕ}
    (hNt : (Nt : ℝ) * Δ ≤ tf) {φ₀ : Fin Ntr → HistorySpace τd n}
    (hφ₀ : ∀ i : Fin Ntr, φ₀ i ∈ operationalDomain τd n γ Lθ) :
    IsValidTransitionDataset τd M n hτ hM γ Lθ (Φ Δ)
      (trajectoryDataset τd M n hτ hM Φ Δ Ntr Nt φ₀) := by
  intro z zPlus ⟨i, k, hp⟩
  have hΔtf : Δ ≤ tf := by
    have hk1 : (1 : ℝ) ≤ (Nt : ℝ) := by
      have : 1 ≤ Nt := Nat.succ_le_of_lt k.isLt.bot_lt
      exact_mod_cast this
    exact (le_mul_of_one_le_left hΔ hk1).trans hNt
  have hmem := (hΦ.iter_mem ⟨hΔ, hΔtf⟩ k.1 (hφ₀ i)).1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  exact ⟨(Φ Δ)^[k.1] (φ₀ i), hmem, rfl,
    by rw [Function.iterate_succ_apply', exactDiscretizedStep]⟩

/-- The finite set of $p$ center points $\mathds{X} = \{z_\ell\}_{\ell=1}^p \subset \mathcal{Z}$
(`main.tex:583–584`). -/
def centerSet {M n p : ℕ} (zCenter : Fin p → DiscretizedSpace M n) :
    Set (DiscretizedSpace M n) :=
  Set.range zCenter

/-- Definitional unfolding of `centerSet`. -/
theorem centerSet_def {M n p : ℕ} (zCenter : Fin p → DiscretizedSpace M n) :
    centerSet zCenter = Set.range zCenter := by
  rfl

/-- The fill distance
$h_{\mathds{X}} := \sup_{z \in \mathcal{Z}} \min_{z_\ell \in \mathds{X}} \|z - z_\ell\|$ of the
center set $\mathds{X}$ over $\mathcal{Z}$ (`main.tex:584–585`), expressed on the canonical
`Metric.fillDistance` carrier. -/
noncomputable def centerFillDistance (τd : ℝ) (M n p : ℕ) (γ Lθ : ℝ)
    (zCenter : Fin p → DiscretizedSpace M n) : ℝ :=
  Metric.fillDistance (centerSet zCenter) (discretizedDomain τd M n γ Lθ)

/-- Definitional unfolding of `centerFillDistance`. -/
theorem centerFillDistance_def (τd : ℝ) (M n p : ℕ) (γ Lθ : ℝ)
    (zCenter : Fin p → DiscretizedSpace M n) :
    centerFillDistance τd M n p γ Lθ zCenter =
      Metric.fillDistance (centerSet zCenter) (discretizedDomain τd M n γ Lθ) := by
  rfl

/-- The fill distance $h_{\mathds{X}}$ is nonnegative. -/
theorem centerFillDistance_nonneg (τd : ℝ) (M n p : ℕ) (γ Lθ : ℝ)
    (zCenter : Fin p → DiscretizedSpace M n) :
    0 ≤ centerFillDistance τd M n p γ Lθ zCenter :=
  Metric.fillDistance_nonneg _ _

/-- Every point $z \in \mathcal{Z}$ has distance to $\mathds{X}$ at most $h_{\mathds{X}}$
(`main.tex:584–585`). -/
theorem infDist_le_centerFillDistance {τd : ℝ} {M n p : ℕ} [NeZero M] {γ Lθ : ℝ}
    (zCenter : Fin p → DiscretizedSpace M n) {z : DiscretizedSpace M n}
    (hz : z ∈ discretizedDomain τd M n γ Lθ) :
    Metric.infDist z (centerSet zCenter) ≤ centerFillDistance τd M n p γ Lθ zCenter :=
  Metric.le_fillDistance_of_mem (isCompact_discretizedDomain τd M n γ Lθ).isBounded hz

/-- The maximum norm of the centers
$d_{\mathds{X}} := \max_{\ell \in [1:p]} \|z_\ell\| \ge 0$ (general geometric bound for center
sets, cf. `main.tex:1058–1063`). -/
noncomputable def maxCenterNorm {M n p : ℕ} (zCenter : Fin p → DiscretizedSpace M n) : ℝ :=
  sSup (Set.range fun ℓ : Fin p ↦ ‖zCenter ℓ‖)

/-- Definitional unfolding of `maxCenterNorm`. -/
theorem maxCenterNorm_def {M n p : ℕ} (zCenter : Fin p → DiscretizedSpace M n) :
    maxCenterNorm zCenter = sSup (Set.range fun ℓ : Fin p ↦ ‖zCenter ℓ‖) := by
  rfl

/-- The maximum center norm $d_{\mathds{X}}$ is nonnegative. -/
theorem maxCenterNorm_nonneg {M n p : ℕ} (zCenter : Fin p → DiscretizedSpace M n) :
    0 ≤ maxCenterNorm zCenter := by
  rw [maxCenterNorm]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨ℓ, rfl⟩
  exact norm_nonneg _

/-- Every center $z_\ell \in \mathds{X}$ satisfies $\|z_\ell\| \le d_{\mathds{X}}$. -/
theorem norm_center_le_maxCenterNorm {M n p : ℕ} (zCenter : Fin p → DiscretizedSpace M n)
    (ℓ : Fin p) : ‖zCenter ℓ‖ ≤ maxCenterNorm zCenter :=
  le_csSup (Set.toFinite _).bddAbove ⟨ℓ, rfl⟩

/-- If all centers lie in $\mathcal{Z}$ (with $\gamma \ge 0$), then
$d_{\mathds{X}} \le \sqrt{M}\,\gamma$. -/
theorem maxCenterNorm_le_sqrt_mul {τd : ℝ} {M n p : ℕ} {γ Lθ : ℝ} (hγ : 0 ≤ γ)
    {zCenter : Fin p → DiscretizedSpace M n}
    (hZ : ∀ ℓ : Fin p, zCenter ℓ ∈ discretizedDomain τd M n γ Lθ) :
    maxCenterNorm zCenter ≤ Real.sqrt M * γ := by
  rcases eq_zero_or_neZero p with rfl | hp
  · have hr : (Set.range fun ℓ : Fin 0 ↦ ‖zCenter ℓ‖) = ∅ := Set.range_eq_empty _
    rw [maxCenterNorm, hr, Real.sSup_empty]
    exact mul_nonneg (Real.sqrt_nonneg M) hγ
  · rw [maxCenterNorm]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨ℓ, rfl⟩
    exact norm_le_of_mem_discretizedDomain (hZ ℓ)

/-- Triangle inequality bound for the distance from any point $z \in \mathbb{R}^{nM}$ to a
nonempty center set $\mathds{X}$ (general geometric bound, cf. `main.tex:1058–1063`):
$\mathrm{dist}(z, \mathds{X}) \le \|z\| + d_{\mathds{X}}$. -/
theorem infDist_centerSet_le_norm_add_maxCenterNorm {M n p : ℕ} [NeZero p]
    (zCenter : Fin p → DiscretizedSpace M n) (z : DiscretizedSpace M n) :
    Metric.infDist z (centerSet zCenter) ≤ ‖z‖ + maxCenterNorm zCenter := by
  have hmem : zCenter 0 ∈ centerSet zCenter := ⟨0, rfl⟩
  calc
    Metric.infDist z (centerSet zCenter) ≤ dist z (zCenter 0) :=
      Metric.infDist_le_dist_of_mem hmem
    _ = ‖z - zCenter 0‖ := dist_eq_norm z (zCenter 0)
    _ ≤ ‖z‖ + ‖zCenter 0‖ := norm_sub_le z (zCenter 0)
    _ ≤ ‖z‖ + maxCenterNorm zCenter :=
      add_le_add_right (norm_center_le_maxCenterNorm zCenter 0) ‖z‖

/-- The local successor matrix
$\mathbf{Z}_\ell^+ = [z_{\ell,1}^+ \ \cdots \ z_{\ell,d}^+] \in \mathbb{R}^{nM \times d}$
associated with the $d$ transition pairs around center $z_\ell$ (`main.tex:589`). -/
def localSuccessorMatrix {M n d : ℕ} (zSucc : Fin d → DiscretizedSpace M n) :
    Matrix (Fin M × Fin n) (Fin d) ℝ :=
  fun idx j ↦ zSucc j idx

@[simp, grind =]
theorem localSuccessorMatrix_apply {M n d : ℕ} (zSucc : Fin d → DiscretizedSpace M n)
    (idx : Fin M × Fin n) (j : Fin d) :
    localSuccessorMatrix zSucc idx j = zSucc j idx := by
  rfl

/-- The augmented local design matrix
$\bar{\mathbf{Z}}_\ell = \begin{bmatrix} 1 & \cdots & 1 \\ z_{\ell,1} - z_\ell & \cdots &
z_{\ell,d} - z_\ell \end{bmatrix} \in \mathbb{R}^{(nM+1) \times d}$
(Eq. (8), `main.tex:590–592`). -/
def localDesignMatrix {M n d : ℕ} (zℓ : DiscretizedSpace M n)
    (zNbr : Fin d → DiscretizedSpace M n) :
    Matrix (Unit ⊕ (Fin M × Fin n)) (Fin d) ℝ :=
  fun row j ↦
    match row with
    | Sum.inl () => 1
    | Sum.inr idx => zNbr j idx - zℓ idx

@[simp, grind =]
theorem localDesignMatrix_inl {M n d : ℕ} (zℓ : DiscretizedSpace M n)
    (zNbr : Fin d → DiscretizedSpace M n) (j : Fin d) :
    localDesignMatrix zℓ zNbr (Sum.inl ()) j = 1 := by
  rfl

@[simp, grind =]
theorem localDesignMatrix_inr {M n d : ℕ} (zℓ : DiscretizedSpace M n)
    (zNbr : Fin d → DiscretizedSpace M n) (idx : Fin M × Fin n) (j : Fin d) :
    localDesignMatrix zℓ zNbr (Sum.inr idx) j = zNbr j idx - zℓ idx := by
  rfl

/-- **Assumption 3 (`\label{assm3}`, `main.tex:583–604`)**: Pairwise distinct centers
$\mathds{X} = \{z_\ell\}_{\ell=1}^p \subset \mathcal{Z}$, local neighborhood size
$d \ge nM + 1$ within radius $\rho > 0$ of each $z_\ell$, and full row rank
$\mathrm{rank}(\bar{\mathbf{Z}}_\ell) = nM + 1$. -/
structure HasValidLocalDesign (τd : ℝ) (M n p d : ℕ) (γ Lθ ρ : ℝ)
    (zCenter : Fin p → DiscretizedSpace M n)
    (zNbr : Fin p → Fin d → DiscretizedSpace M n) : Prop where
  /-- Positivity of the local neighborhood radius $\rho > 0$ (`main.tex:587`). -/
  ρ_pos : 0 < ρ
  /-- Every local collection has $d \ge nM + 1$ transition pairs (`main.tex:585`). -/
  dim_le_d : n * M + 1 ≤ d
  /-- The $p$ centers in $\mathds{X}$ are pairwise distinct (`main.tex:583–584`). -/
  centers_injective : Function.Injective zCenter
  /-- Every center $z_\ell$ belongs to $\mathcal{Z}$ (`main.tex:584`). -/
  centers_mem : ∀ ℓ : Fin p, zCenter ℓ ∈ discretizedDomain τd M n γ Lθ
  /-- Every local neighbor $z_{\ell,j}$ belongs to $\mathcal{Z}$ (`main.tex:586`). -/
  neighbors_mem : ∀ ℓ : Fin p, ∀ j : Fin d, zNbr ℓ j ∈ discretizedDomain τd M n γ Lθ
  /-- Every local neighbor $z_{\ell,j}$ lies within radius $\rho$ of $z_\ell$ (`main.tex:587`). -/
  neighbors_dist_le : ∀ ℓ : Fin p, ∀ j : Fin d, ‖zNbr ℓ j - zCenter ℓ‖ ≤ ρ
  /-- Full row rank $\mathrm{rank}(\bar{\mathbf{Z}}_\ell) = nM + 1$ for every $\ell \in [1:p]$
  (`main.tex:599–604`). -/
  full_row_rank :
    ∀ ℓ : Fin p, (localDesignMatrix (zCenter ℓ) (zNbr ℓ)).rank = M * n + 1

end Papers.arxiv_2604_03086

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Liu, Jan Kronqvist, Fabricio Oliveira,
   "Input convex neural networks as surrogates in mathematical optimisation", arXiv:2608.09707,
   https://arxiv.org/abs/2608.09707. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09707.Defs

/-!
# Big-$M$ MILP and LP Relaxations for FNNs and ICNNs

Exactness of the Big-$M$ MILP formulations for feedforward ReLU networks (FNNs) and fully input
convex neural networks (FICNNs), pointwise and epigraph-set exactness of the ICNN-MIP LP
relaxation under nonnegative weights, unconditional infimum equality and attainment under direct
output minimization, and strict underestimation witnesses showing the failure of LP exactness for
general FNNs and for ICNNs with negative weights.

## Main declarations

- **FNN Big-$M$ MILP exactness**: `Optimization.isFnnMipFeasible_subset_isFnnLpRelaxFeasible`,
  `Optimization.evalPrefix_eq_of_isFnnMipFeasible`, `Optimization.realize_eq_of_isFnnMipFeasible`,
  `Optimization.exists_isFnnMipFeasible_of_bounds`, `Optimization.exists_isFnnMipFeasible_iff`.
- **ICNN Big-$M$ MILP exactness**: `Optimization.Ficnn.isMipFeasible_subset_isLpRelaxFeasible`,
  `Optimization.Ficnn.evalHidden_eq_of_isMipFeasible`,
  `Optimization.Ficnn.evalScalar_eq_of_isMipFeasible`,
  `Optimization.Ficnn.exists_isMipFeasible_of_preActInBounds`,
  `Optimization.Ficnn.exists_isMipFeasible_iff_evalScalar`.
- **ICNN-MIP LP relaxation exactness**:
  `Optimization.Ficnn.isLpRelaxFeasible_to_isEpigraphHidden`,
  `Optimization.Ficnn.evalHidden_le_of_isLpRelaxFeasible`,
  `Optimization.Ficnn.evalScalar_le_of_isLpRelaxFeasible`,
  `Optimization.isLeast_lpRelaxOutput_of_preActInBounds`,
  `Optimization.isLeast_mipOutput_of_preActInBounds`, `Optimization.lpRelaxValue_eq_evalScalar`,
  `Optimization.lpRelaxValue_eq_sInf_mip_eq_evalScalar`,
  `Optimization.icnn_mip_lp_zero_gap_fixedInput`.
- **Epigraph connection**: `Optimization.Ficnn.isLeast_epigraphOutput`,
  `Optimization.Ficnn.isLeast_epigraphFeasible`,
  `Optimization.lpRelaxValue_eq_epigraphMin_eq_evalScalar`,
  `Optimization.epigraph_from_lpRelaxValue_eq`.
- **Direct output minimization exactness**: `Optimization.Ficnn.continuous_evalHidden_relu`,
  `Optimization.Ficnn.continuous_eval_relu`, `Optimization.Ficnn.continuous_evalScalar_relu`,
  `Optimization.directMin_weighted_sInf_eq`, `Optimization.directMin_sInf_eq`,
  `Optimization.directMin_exists_isLeast`.
- **FNN-MIP comparison and sharpness**: `Optimization.bddBelow_fnnLpRelax_outputs`,
  `Optimization.fnn_lpRelax_sInf_le_mip_sInf`,
  `Optimization.fnn_lpRelax_sInf_le_mip_sInf_fixedInput`,
  `Optimization.exists_fnn_lpRelax_strict_underestimation`,
  `Optimization.exists_ficnn_negWeight_lpRelax_underestimation`.

## Source correspondence

Anchored to `main.tex` (`\label{sec:pre}` and
`\label{sec:icnn_mip}`):

- `\label{eq:nn_mip}`: `isFnnMipFeasible_subset_isFnnLpRelaxFeasible`,
  `evalPrefix_eq_of_isFnnMipFeasible`, `realize_eq_of_isFnnMipFeasible`,
  `exists_isFnnMipFeasible_of_bounds`, `exists_isFnnMipFeasible_iff`.
- `\label{icnn_lp}`: `Ficnn.isLeast_epigraphOutput`, `Ficnn.isLeast_epigraphFeasible`.
- `\label{eq:icnn_mip}`: `Ficnn.isMipFeasible_subset_isLpRelaxFeasible`,
  `Ficnn.evalHidden_eq_of_isMipFeasible`, `Ficnn.evalScalar_eq_of_isMipFeasible`,
  `Ficnn.exists_isMipFeasible_of_preActInBounds`, `Ficnn.exists_isMipFeasible_iff_evalScalar`.
- `\label{prop:exactness}`: `Ficnn.isLpRelaxFeasible_to_isEpigraphHidden`,
  `Ficnn.evalHidden_le_of_isLpRelaxFeasible`, `Ficnn.evalScalar_le_of_isLpRelaxFeasible`,
  `isLeast_lpRelaxOutput_of_preActInBounds`, `isLeast_mipOutput_of_preActInBounds`,
  `lpRelaxValue_eq_evalScalar`, `lpRelaxValue_eq_sInf_mip_eq_evalScalar`,
  `icnn_mip_lp_zero_gap_fixedInput`.
- `\label{cor:epigraph_connection}`: `lpRelaxValue_eq_epigraphMin_eq_evalScalar`,
  `epigraph_from_lpRelaxValue_eq`.
- `\label{cor:direct_min_exactness}`: `Ficnn.continuous_evalHidden_relu`,
  `Ficnn.continuous_eval_relu`, `Ficnn.continuous_evalScalar_relu`,
  `directMin_weighted_sInf_eq`, `directMin_sInf_eq`, `directMin_exists_isLeast`.
- `\label{sec:icnn_fnn_mip_comparison}`: `bddBelow_fnnLpRelax_outputs`,
  `fnn_lpRelax_sInf_le_mip_sInf`, `fnn_lpRelax_sInf_le_mip_sInf_fixedInput`,
  `exists_fnn_lpRelax_strict_underestimation`, `exists_ficnn_negWeight_lpRelax_underestimation`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix

namespace Optimization

/-! ### 1. FNN Big-$M$ MILP Exactness -/

section FnnMipExactness

variable {k : ℕ} {A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)} {θ : A.Parameters}
  {l₀ u₀ : Fin (A.width 0) → ℝ}
  {lBound uBound : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ}
  {x : Fin (A.width 0) → ℝ} {h : (i : Fin (k + 1)) → Fin (A.width i.castSucc) → ℝ}
  {s z : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ}
  {y : Fin (A.width (Fin.last (k + 1))) → ℝ}

/-- Every FNN Big-$M$ MILP feasible tuple satisfies its continuous LP relaxation. -/
theorem isFnnMipFeasible_subset_isFnnLpRelaxFeasible
    (hfeas : IsFnnMipFeasible A θ l₀ u₀ lBound uBound x h s z y) :
    IsFnnLpRelaxFeasible A θ l₀ u₀ lBound uBound x h s z y := by
  rw [isFnnMipFeasible_iff] at hfeas
  rw [isFnnLpRelaxFeasible_iff]
  exact ⟨hfeas.1, hfeas.2.1, fun l j ↦ (hfeas.2.2.1 l j).toLp, hfeas.2.2.2⟩

private lemma isMlpBigMFeasible_of_isFnnMipFeasible
    (hfeas : IsFnnMipFeasible A θ l₀ u₀ lBound uBound x h s z y) :
    IsMlpBigMFeasible A θ lBound uBound y y x h s z y := by
  rw [isFnnMipFeasible_iff] at hfeas
  rw [isMlpBigMFeasible_iff]
  exact ⟨hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩

/-- Unconditional prefix soundness of the FNN Big-$M$ MILP formulation: every feasible tuple
reproduces `A.evalPrefix θ x` at every layer `0, …, k` when every hidden activation is
`Real.relu`. -/
theorem evalPrefix_eq_of_isFnnMipFeasible
    (hact : ∀ l : Fin k, A.activation l = Real.relu)
    (hfeas : IsFnnMipFeasible A θ l₀ u₀ lBound uBound x h s z y) (i : Fin (k + 1)) :
    h i = A.evalPrefix θ x i.castSucc :=
  evalPrefix_eq_of_isMlpBigMFeasible hact (isMlpBigMFeasible_of_isFnnMipFeasible hfeas) i

/-- Unconditional output soundness of the FNN Big-$M$ MILP formulation: every feasible tuple
yields the exact forward-pass network output `y = A.realize θ x` when every hidden activation is
`Real.relu`. -/
theorem realize_eq_of_isFnnMipFeasible
    (hact : ∀ l : Fin k, A.activation l = Real.relu)
    (hfeas : IsFnnMipFeasible A θ l₀ u₀ lBound uBound x h s z y) :
    y = A.realize θ x :=
  eq_realize_of_isMlpBigMFeasible hact (isMlpBigMFeasible_of_isFnnMipFeasible hfeas)

/-- Completeness of the FNN Big-$M$ MILP formulation: whenever `x ∈ boxSet l₀ u₀` and valid
pre-activation bounds `(lBound, uBound)` hold along `A.evalPrefix θ x`, there exist hidden
activations `h`, slacks `s`, and binary indicators `z` witnessing `IsFnnMipFeasible` at
`y = A.realize θ x`. -/
theorem exists_isFnnMipFeasible_of_bounds
    (hact : ∀ l : Fin k, A.activation l = Real.relu) (hx : x ∈ boxSet l₀ u₀)
    (hpre : ∀ (l : Fin k) (j : Fin (A.width l.castSucc.succ)),
      lBound l j ≤ ((θ l.castSucc).1 *ᵥ A.evalPrefix θ x l.castSucc.castSucc +
        (θ l.castSucc).2) j ∧
      ((θ l.castSucc).1 *ᵥ A.evalPrefix θ x l.castSucc.castSucc + (θ l.castSucc).2) j ≤
        uBound l j) :
    ∃ h s z, IsFnnMipFeasible A θ l₀ u₀ lBound uBound x h s z (A.realize θ x) := by
  obtain ⟨h, s, z, hmlp⟩ := exists_isMlpBigMFeasible_of_bounds hact hpre
    (lOut := A.realize θ x) (uOut := A.realize θ x) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
  rw [isMlpBigMFeasible_iff] at hmlp
  refine ⟨h, s, z, ?_⟩
  rw [isFnnMipFeasible_iff]
  exact ⟨hx, hmlp.1, hmlp.2.1, hmlp.2.2.1⟩

/-- Exact equivalence between existential FNN Big-$M$ MILP feasibility and exact ReLU network
evaluation on `boxSet l₀ u₀` under valid pre-activation bounds. -/
theorem exists_isFnnMipFeasible_iff
    (hact : ∀ l : Fin k, A.activation l = Real.relu)
    (hpre : ∀ (l : Fin k) (j : Fin (A.width l.castSucc.succ)),
      lBound l j ≤ ((θ l.castSucc).1 *ᵥ A.evalPrefix θ x l.castSucc.castSucc +
        (θ l.castSucc).2) j ∧
      ((θ l.castSucc).1 *ᵥ A.evalPrefix θ x l.castSucc.castSucc + (θ l.castSucc).2) j ≤
        uBound l j) :
    (∃ h s z, IsFnnMipFeasible A θ l₀ u₀ lBound uBound x h s z y) ↔
      x ∈ boxSet l₀ u₀ ∧ y = A.realize θ x := by
  refine ⟨fun ⟨_, _, _, hfeas⟩ ↦ ⟨?_, realize_eq_of_isFnnMipFeasible hact hfeas⟩,
    fun ⟨hx, hy⟩ ↦ hy ▸ exists_isFnnMipFeasible_of_bounds hact hx hpre⟩
  rw [isFnnMipFeasible_iff] at hfeas
  exact hfeas.1

end FnnMipExactness

/-! ### 2. ICNN Big-$M$ MILP Exactness and LP Relaxation Soundness -/

namespace Ficnn

section IcnnMipAndLp

variable {k nIn : ℕ} {width : Fin (k + 1) → ℕ} {l₀ u₀ : Fin nIn → ℝ}
  {lBound uBound : (l : Fin (k + 1)) → Fin (width l) → ℝ} {x : Fin nIn → ℝ}
  {h s z : HiddenState width} {y : ℝ}

/-- Every ICNN Big-$M$ MILP feasible tuple satisfies its continuous LP relaxation. -/
theorem isMipFeasible_subset_isLpRelaxFeasible (net : Ficnn nIn 1 width)
    (hfeas : net.IsMipFeasible l₀ u₀ lBound uBound x h s z y) :
    net.IsLpRelaxFeasible l₀ u₀ lBound uBound x h s z y := by
  rw [isMipFeasible_iff] at hfeas
  rw [isLpRelaxFeasible_iff]
  exact ⟨hfeas.1, fun i ↦ (hfeas.2.1 i).toLp, fun l i ↦ (hfeas.2.2.1 l i).toLp, hfeas.2.2.2⟩

/-- Unconditional hidden-layer soundness of the ICNN Big-$M$ MILP formulation: every feasible
hidden state equals the exact ReLU forward pass `net.evalHidden Real.relu x`. -/
theorem evalHidden_eq_of_isMipFeasible (net : Ficnn nIn 1 width)
    (hfeas : net.IsMipFeasible l₀ u₀ lBound uBound x h s z y) :
    h = net.evalHidden Real.relu x := by
  rw [isMipFeasible_iff] at hfeas
  funext l
  induction l using Fin.induction with
  | zero => funext i; rw [evalHidden_zero]; exact (hfeas.2.1 i).eq_relu
  | succ l ih => funext i; rw [evalHidden_succ, ← ih]; exact (hfeas.2.2.1 l i).eq_relu

/-- Unconditional output soundness of the ICNN Big-$M$ MILP formulation: every feasible tuple
recovers `y = net.evalScalar Real.relu x`. -/
theorem evalScalar_eq_of_isMipFeasible (net : Ficnn nIn 1 width)
    (hfeas : net.IsMipFeasible l₀ u₀ lBound uBound x h s z y) :
    y = net.evalScalar Real.relu x := by
  have hh := net.evalHidden_eq_of_isMipFeasible hfeas
  rw [isMipFeasible_iff] at hfeas
  rw [hfeas.2.2.2, hh, epigraphOutput_evalHidden, evalScalar_def]

/-- Completeness of the ICNN Big-$M$ MILP formulation: whenever `x ∈ boxSet l₀ u₀` and
`net.PreActInBounds x lBound uBound`, the exact ReLU forward pass extends to a feasible MILP
tuple. -/
theorem exists_isMipFeasible_of_preActInBounds (net : Ficnn nIn 1 width)
    (hx : x ∈ boxSet l₀ u₀) (hBnd : net.PreActInBounds x lBound uBound) :
    ∃ s z, net.IsMipFeasible l₀ u₀ lBound uBound x (net.evalHidden Real.relu x) s z
      (net.evalScalar Real.relu x) := by
  rw [preActInBounds_iff] at hBnd
  have hz : ∀ (l : Fin (k + 1)) (i : Fin (width l)),
      ∃ zVal, IsReluBigMNeuron (lBound l i) (uBound l i) (net.preAct Real.relu x l i)
        (Real.relu (net.preAct Real.relu x l i))
        (Real.relu (-(net.preAct Real.relu x l i))) zVal :=
    fun l i ↦ exists_isReluBigMNeuron_of_bounds (hBnd l i).1 (hBnd l i).2
  choose z hz using hz
  refine ⟨fun l i ↦ Real.relu (-(net.preAct Real.relu x l i)), z, ?_⟩
  rw [isMipFeasible_iff]
  refine ⟨hx, fun i ↦ ?_, fun l i ↦ ?_, ?_⟩
  · have hz0 := hz 0 i; rw [preAct_zero] at hz0; rwa [evalHidden_zero]
  · have hzs := hz l.succ i; rw [preAct_succ] at hzs; rwa [evalHidden_succ]
  · rw [evalScalar_def, epigraphOutput_evalHidden]

/-- Exact equivalence between existential ICNN Big-$M$ MILP feasibility and exact ReLU scalar
evaluation on `boxSet l₀ u₀` under valid pre-activation bounds. -/
theorem exists_isMipFeasible_iff_evalScalar (net : Ficnn nIn 1 width)
    (hBnd : net.PreActInBounds x lBound uBound) :
    (∃ h s z, net.IsMipFeasible l₀ u₀ lBound uBound x h s z y) ↔
      x ∈ boxSet l₀ u₀ ∧ y = net.evalScalar Real.relu x := by
  refine ⟨fun ⟨_, _, _, hfeas⟩ ↦ ⟨?_, net.evalScalar_eq_of_isMipFeasible hfeas⟩,
    fun ⟨hx, hy⟩ ↦ ?_⟩
  · rw [isMipFeasible_iff] at hfeas; exact hfeas.1
  · subst hy
    obtain ⟨s, z, hfeas⟩ := net.exists_isMipFeasible_of_preActInBounds hx hBnd
    exact ⟨net.evalHidden Real.relu x, s, z, hfeas⟩

/-- Every point feasible for the continuous LP relaxation of the ICNN-MIP satisfies the box
constraint, the hidden-layer epigraph inequalities `net.IsEpigraphHidden x h`, and
`y = net.epigraphOutput x h 0`. -/
theorem isLpRelaxFeasible_to_isEpigraphHidden (net : Ficnn nIn 1 width)
    (hfeas : net.IsLpRelaxFeasible l₀ u₀ lBound uBound x h s z y) :
    x ∈ boxSet l₀ u₀ ∧ net.IsEpigraphHidden x h ∧ y = net.epigraphOutput x h 0 := by
  rw [isLpRelaxFeasible_iff] at hfeas
  rcases hfeas with ⟨hx, h0, hsuc, hy⟩
  refine ⟨hx, ?_, hy⟩
  rw [isEpigraphHidden_iff]
  refine ⟨fun i ↦ ?_, fun l i ↦ ?_, fun l i ↦ ?_⟩
  · have hn := h0 i; rw [isReluBigMLpNeuron_iff] at hn; linarith
  · have hn := hsuc l i; rw [isReluBigMLpNeuron_iff] at hn; linarith
  · cases l using Fin.cases with
    | zero => have hn := h0 i; rw [isReluBigMLpNeuron_iff] at hn; exact hn.2.1
    | succ l => have hn := hsuc l i; rw [isReluBigMLpNeuron_iff] at hn; exact hn.2.1

/-- Under nonnegative inter-layer weights, every LP-relaxation-feasible hidden vector `h`
coordinatewise upper-bounds the exact ReLU forward pass `net.evalHidden Real.relu x`. -/
theorem evalHidden_le_of_isLpRelaxFeasible (net : Ficnn nIn 1 width)
    (hW : net.IsNonnegWeights) (hfeas : net.IsLpRelaxFeasible l₀ u₀ lBound uBound x h s z y)
    (l : Fin (k + 1)) (i : Fin (width l)) :
    net.evalHidden Real.relu x l i ≤ h l i :=
  net.evalHidden_le_of_isEpigraphHidden hW
    (net.isLpRelaxFeasible_to_isEpigraphHidden hfeas).2.1 l i

/-- Under nonnegative inter-layer and output weights, no LP-relaxation-feasible point can
underestimate the exact ICNN output `net.evalScalar Real.relu x`. -/
theorem evalScalar_le_of_isLpRelaxFeasible (net : Ficnn nIn 1 width)
    (hW : net.IsNonnegWeights) (hfeas : net.IsLpRelaxFeasible l₀ u₀ lBound uBound x h s z y) :
    net.evalScalar Real.relu x ≤ y := by
  obtain ⟨_, hh, hy⟩ := net.isLpRelaxFeasible_to_isEpigraphHidden hfeas
  rw [hy, evalScalar_def]
  exact net.eval_le_of_isEpigraphFeasible hW ⟨hh, rfl⟩ 0

/-- At any fixed input `xBar`, `net.evalScalar Real.relu xBar` is the least value of
`{y | ∃ h, net.IsEpigraphHidden xBar h ∧ net.epigraphOutput xBar h 0 ≤ y}` whenever
`net.IsNonnegWeights`. -/
theorem isLeast_epigraphOutput (net : Ficnn nIn 1 width)
    (hW : net.IsNonnegWeights) (xBar : Fin nIn → ℝ) :
    IsLeast {y | ∃ h, net.IsEpigraphHidden xBar h ∧ net.epigraphOutput xBar h 0 ≤ y}
      (net.evalScalar Real.relu xBar) := by
  refine ⟨⟨net.evalHidden Real.relu xBar, net.isEpigraphHidden_evalHidden xBar, ?_⟩, ?_⟩
  · rw [epigraphOutput_evalHidden, evalScalar_def]
  · rintro y ⟨h, hh, hy⟩
    have hle := net.eval_le_of_isEpigraphFeasible hW ⟨hh, rfl⟩ 0
    rw [← evalScalar_def] at hle
    exact hle.trans hy

/-- At any fixed input `xBar`, `net.evalScalar Real.relu xBar` is the least value of
`{y | ∃ h, net.IsEpigraphHidden xBar h ∧ y = net.epigraphOutput xBar h 0}` whenever
`net.IsNonnegWeights`. -/
theorem isLeast_epigraphFeasible (net : Ficnn nIn 1 width)
    (hW : net.IsNonnegWeights) (xBar : Fin nIn → ℝ) :
    IsLeast {y | ∃ h, net.IsEpigraphHidden xBar h ∧ y = net.epigraphOutput xBar h 0}
      (net.evalScalar Real.relu xBar) := by
  refine ⟨⟨net.evalHidden Real.relu xBar, net.isEpigraphHidden_evalHidden xBar, ?_⟩, ?_⟩
  · rw [epigraphOutput_evalHidden, evalScalar_def]
  · rintro y ⟨h, hh, rfl⟩
    rw [evalScalar_def]
    exact net.eval_le_of_isEpigraphFeasible hW ⟨hh, rfl⟩ 0

end IcnnMipAndLp

end Ficnn

/-! ### 3. Fixed-Input LP Exactness and Epigraph Equivalence -/

section FixedInputExactness

variable {k nIn : ℕ} {width : Fin (k + 1) → ℕ} {l₀ u₀ : Fin nIn → ℝ}
  {lBound uBound : (l : Fin (k + 1)) → Fin (width l) → ℝ} {xBar : Fin nIn → ℝ}

private lemma isLeast_mul_image {S : Set ℝ} {a γ : ℝ} (hγ : 0 ≤ γ) (hS : IsLeast S a) :
    IsLeast ((fun y ↦ γ * y) '' S) (γ * a) := by
  refine ⟨⟨a, hS.1, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact mul_le_mul_of_nonneg_left (hS.2 hy) hγ

/-- For a ReLU `Ficnn` with nonnegative weights, fixed `xBar ∈ boxSet l₀ u₀`, and valid
pre-activation bounds, `net.evalScalar Real.relu xBar` is the least feasible output of the ICNN-MIP
LP relaxation. -/
theorem isLeast_lpRelaxOutput_of_preActInBounds (net : Ficnn nIn 1 width)
    (hW : net.IsNonnegWeights) (hx : xBar ∈ boxSet l₀ u₀)
    (hBnd : net.PreActInBounds xBar lBound uBound) :
    IsLeast {y | ∃ h s z, net.IsLpRelaxFeasible l₀ u₀ lBound uBound xBar h s z y}
      (net.evalScalar Real.relu xBar) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨s, z, hfeas⟩ := net.exists_isMipFeasible_of_preActInBounds hx hBnd
    exact ⟨net.evalHidden Real.relu xBar, s, z, net.isMipFeasible_subset_isLpRelaxFeasible hfeas⟩
  · rintro y ⟨h, s, z, hfeas⟩
    exact net.evalScalar_le_of_isLpRelaxFeasible hW hfeas

/-- For fixed `xBar ∈ boxSet l₀ u₀` and valid pre-activation bounds, `net.evalScalar Real.relu xBar`
is the least (and unique) feasible output of the ICNN Big-$M$ MILP. -/
theorem isLeast_mipOutput_of_preActInBounds (net : Ficnn nIn 1 width)
    (hx : xBar ∈ boxSet l₀ u₀) (hBnd : net.PreActInBounds xBar lBound uBound) :
    IsLeast {y | ∃ h s z, net.IsMipFeasible l₀ u₀ lBound uBound xBar h s z y}
      (net.evalScalar Real.relu xBar) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨s, z, hfeas⟩ := net.exists_isMipFeasible_of_preActInBounds hx hBnd
    exact ⟨net.evalHidden Real.relu xBar, s, z, hfeas⟩
  · rintro y ⟨h, s, z, hfeas⟩
    exact (net.evalScalar_eq_of_isMipFeasible hfeas).symm.le

/-- Pointwise exactness of `lpRelaxValue`: under `net.IsNonnegWeights`, `xBar ∈ boxSet l₀ u₀`, and
`net.PreActInBounds xBar lBound uBound`, `lpRelaxValue` coincides with
`net.evalScalar Real.relu xBar`. -/
theorem lpRelaxValue_eq_evalScalar (net : Ficnn nIn 1 width)
    (hW : net.IsNonnegWeights) (hx : xBar ∈ boxSet l₀ u₀)
    (hBnd : net.PreActInBounds xBar lBound uBound) :
    lpRelaxValue net l₀ u₀ lBound uBound xBar = net.evalScalar Real.relu xBar := by
  rw [lpRelaxValue_def]
  exact (isLeast_lpRelaxOutput_of_preActInBounds net hW hx hBnd).csInf_eq

/-- Exactness of the ICNN-MIP LP relaxation at fixed input `xBar`: the LP relaxation infimum,
the MILP infimum, and `net.evalScalar Real.relu xBar` all coincide. -/
theorem lpRelaxValue_eq_sInf_mip_eq_evalScalar (net : Ficnn nIn 1 width)
    (hW : net.IsNonnegWeights) (hx : xBar ∈ boxSet l₀ u₀)
    (hBnd : net.PreActInBounds xBar lBound uBound) :
    lpRelaxValue net l₀ u₀ lBound uBound xBar =
        sInf {y | ∃ h s z, net.IsMipFeasible l₀ u₀ lBound uBound xBar h s z y} ∧
      sInf {y | ∃ h s z, net.IsMipFeasible l₀ u₀ lBound uBound xBar h s z y} =
        net.evalScalar Real.relu xBar := by
  have hlp := lpRelaxValue_eq_evalScalar net hW hx hBnd
  have hmip := (isLeast_mipOutput_of_preActInBounds net hx hBnd).csInf_eq
  exact ⟨hlp.trans hmip.symm, hmip⟩

/-- Zero integrality gap for the weighted objective `γ * y` (`0 ≤ γ`) at any fixed input
`xBar ∈ boxSet l₀ u₀` under nonnegative weights and valid pre-activation bounds. -/
theorem icnn_mip_lp_zero_gap_fixedInput (net : Ficnn nIn 1 width)
    (hW : net.IsNonnegWeights) (hx : xBar ∈ boxSet l₀ u₀)
    (hBnd : net.PreActInBounds xBar lBound uBound) {γ : ℝ} (hγ : 0 ≤ γ) :
    sInf ((fun y ↦ γ * y) ''
        {y | ∃ h s z, net.IsLpRelaxFeasible l₀ u₀ lBound uBound xBar h s z y}) =
      sInf ((fun y ↦ γ * y) ''
        {y | ∃ h s z, net.IsMipFeasible l₀ u₀ lBound uBound xBar h s z y}) ∧
    sInf ((fun y ↦ γ * y) ''
        {y | ∃ h s z, net.IsMipFeasible l₀ u₀ lBound uBound xBar h s z y}) =
      γ * net.evalScalar Real.relu xBar := by
  have hlp :=
    (isLeast_mul_image hγ (isLeast_lpRelaxOutput_of_preActInBounds net hW hx hBnd)).csInf_eq
  have hmip := (isLeast_mul_image hγ (isLeast_mipOutput_of_preActInBounds net hx hBnd)).csInf_eq
  exact ⟨hlp.trans hmip.symm, hmip⟩

/-- Pointwise equivalence between the ICNN-MIP LP relaxation value function, the LP epigraph
minimum, and the exact ReLU forward pass at fixed input `xBar`. -/
theorem lpRelaxValue_eq_epigraphMin_eq_evalScalar (net : Ficnn nIn 1 width)
    (hW : net.IsNonnegWeights) (hx : xBar ∈ boxSet l₀ u₀)
    (hBnd : net.PreActInBounds xBar lBound uBound) :
    lpRelaxValue net l₀ u₀ lBound uBound xBar =
        sInf {y | ∃ h, net.IsEpigraphHidden xBar h ∧ y = net.epigraphOutput xBar h 0} ∧
      sInf {y | ∃ h, net.IsEpigraphHidden xBar h ∧ y = net.epigraphOutput xBar h 0} =
        net.evalScalar Real.relu xBar := by
  have hlp := lpRelaxValue_eq_evalScalar net hW hx hBnd
  have hepi := (net.isLeast_epigraphFeasible hW xBar).csInf_eq
  exact ⟨hlp.trans hepi.symm, hepi⟩

/-- Collecting `lpRelaxValue` across the input box `boxSet l₀ u₀` yields the exact epigraph of
`net.evalScalar Real.relu` and coincides with the projection of the hidden-layer epigraph LP. -/
theorem epigraph_from_lpRelaxValue_eq (net : Ficnn nIn 1 width)
    (hW : net.IsNonnegWeights) {l₀ u₀ : Fin nIn → ℝ}
    {lBound uBound : (l : Fin (k + 1)) → Fin (width l) → ℝ}
    (hBnd : ∀ x ∈ boxSet l₀ u₀, net.PreActInBounds x lBound uBound) :
    {p : (Fin nIn → ℝ) × ℝ | p.1 ∈ boxSet l₀ u₀ ∧
        lpRelaxValue net l₀ u₀ lBound uBound p.1 ≤ p.2} =
        {p : (Fin nIn → ℝ) × ℝ | p.1 ∈ boxSet l₀ u₀ ∧ net.evalScalar Real.relu p.1 ≤ p.2} ∧
      {p : (Fin nIn → ℝ) × ℝ | p.1 ∈ boxSet l₀ u₀ ∧ net.evalScalar Real.relu p.1 ≤ p.2} =
        {p : (Fin nIn → ℝ) × ℝ | p.1 ∈ boxSet l₀ u₀ ∧
          ∃ h, net.IsEpigraphHidden p.1 h ∧ net.epigraphOutput p.1 h 0 ≤ p.2} := by
  constructor
  · ext p
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨hx, hp⟩ ↦ ?_, fun ⟨hx, hp⟩ ↦ ?_⟩
    · exact ⟨hx, (lpRelaxValue_eq_evalScalar net hW hx (hBnd p.1 hx)).symm.le.trans hp⟩
    · exact ⟨hx, (lpRelaxValue_eq_evalScalar net hW hx (hBnd p.1 hx)).le.trans hp⟩
  · ext p
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨hx, hp⟩ ↦ ?_, fun ⟨hx, h, hh, hp⟩ ↦ ?_⟩
    · refine ⟨hx, net.evalHidden Real.relu p.1, net.isEpigraphHidden_evalHidden p.1, ?_⟩
      rwa [Ficnn.epigraphOutput_evalHidden, ← Ficnn.evalScalar_def]
    · have hle := net.eval_le_of_isEpigraphFeasible hW ⟨hh, rfl⟩ 0
      rw [← Ficnn.evalScalar_def] at hle
      exact ⟨hx, hle.trans hp⟩

end FixedInputExactness

/-! ### 4. Direct Output Minimization Exactness and Attainment -/

private lemma continuous_mulVec {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) :
    Continuous (fun v : Fin d → ℝ ↦ M *ᵥ v) := by
  rw [continuous_pi_iff]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

namespace Ficnn

section Continuity

variable {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}

/-- Every hidden-layer evaluation map `x ↦ net.evalHidden Real.relu x l` of a ReLU `Ficnn` is
continuous. -/
theorem continuous_evalHidden_relu (net : Ficnn nIn nOut width) (l : Fin (k + 1)) :
    Continuous (fun x ↦ net.evalHidden Real.relu x l) := by
  induction l using Fin.induction with
  | zero =>
    rw [continuous_pi_iff]
    intro i
    have hfun : (fun x ↦ net.evalHidden Real.relu x 0 i) =
        fun x ↦ Real.relu ((net.firstSkip *ᵥ x + net.firstBias) i) := by
      ext x
      rw [evalHidden_zero]
    rw [hfun]
    exact Real.continuous_relu.comp
      ((continuous_apply i).comp ((continuous_mulVec net.firstSkip).add continuous_const))
  | succ l ih =>
    rw [continuous_pi_iff]
    intro i
    have hfun : (fun x ↦ net.evalHidden Real.relu x l.succ i) =
        fun x ↦ Real.relu ((net.interWeight l *ᵥ net.evalHidden Real.relu x l.castSucc +
          net.interSkip l *ᵥ x + net.interBias l) i) := by
      ext x
      rw [evalHidden_succ]
    rw [hfun]
    have hpre : Continuous (fun x ↦
        (net.interWeight l *ᵥ net.evalHidden Real.relu x l.castSucc +
          net.interSkip l *ᵥ x + net.interBias l) i) :=
      (continuous_apply i).comp
        ((((continuous_mulVec (net.interWeight l)).comp ih).add
          (continuous_mulVec (net.interSkip l))).add continuous_const)
    exact Real.continuous_relu.comp hpre

/-- The vector forward-pass map `net.eval Real.relu` of a ReLU `Ficnn` is continuous. -/
theorem continuous_eval_relu (net : Ficnn nIn nOut width) :
    Continuous (net.eval Real.relu) := by
  have hfun : net.eval Real.relu = fun x ↦
      net.outWeight *ᵥ net.evalHidden Real.relu x (Fin.last k) +
        net.outSkip *ᵥ x + net.outBias := by
    ext x j
    rw [eval_apply]
  rw [hfun]
  exact (((continuous_mulVec net.outWeight).comp
    (net.continuous_evalHidden_relu (Fin.last k))).add
      (continuous_mulVec net.outSkip)).add continuous_const

/-- The scalar forward-pass map `net.evalScalar Real.relu` of a single-output ReLU `Ficnn` is
continuous. -/
theorem continuous_evalScalar_relu (net : Ficnn nIn 1 width) :
    Continuous (net.evalScalar Real.relu) := by
  have hfun : net.evalScalar Real.relu = fun x ↦ net.eval Real.relu x 0 := by
    ext x
    rw [evalScalar_def]
  rw [hfun]
  exact (continuous_apply 0).comp net.continuous_eval_relu

end Continuity

end Ficnn

section DirectMinExactness

variable {k nIn : ℕ} {width : Fin (k + 1) → ℕ}

private lemma sInf_eq_of_subset_of_lower {A B : Set ℝ}
    (hsub : A ⊆ B) (hlb : ∀ b ∈ B, ∃ a ∈ A, a ≤ b) :
    sInf B = sInf A := by
  by_cases hA : A.Nonempty
  · have hB : B.Nonempty := hA.mono hsub
    by_cases hbdd : BddBelow A
    · have ⟨m, hm⟩ := hbdd
      have hbddB : BddBelow B := ⟨m, fun b hb ↦ by
        obtain ⟨a, ha, hab⟩ := hlb b hb
        exact (hm ha).trans hab⟩
      refine le_antisymm (csInf_le_csInf hbddB hA hsub) (le_csInf hB fun b hb ↦ ?_)
      obtain ⟨a, ha, hab⟩ := hlb b hb
      exact (csInf_le hbdd ha).trans hab
    · have hbddB : ¬ BddBelow B := fun h ↦ hbdd (h.mono hsub)
      rw [Real.sInf_of_not_bddBelow hbddB, Real.sInf_of_not_bddBelow hbdd]
  · have hA_empty : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hA
    have hB_empty : B = ∅ := Set.not_nonempty_iff_eq_empty.mp fun ⟨b, hb⟩ ↦ by
      obtain ⟨a, ha, _⟩ := hlb b hb
      exact hA ⟨a, ha⟩
    rw [hA_empty, hB_empty]

/-- Unconditional weighted (`0 ≤ γ`) infimum equality under direct output minimization over the
input box `boxSet l₀ u₀`, comparing the ICNN-MIP LP relaxation, the exact ICNN-MIP, and direct
network evaluation. -/
theorem directMin_weighted_sInf_eq (net : Ficnn nIn 1 width)
    (hW : net.IsNonnegWeights) {l₀ u₀ : Fin nIn → ℝ}
    {lBound uBound : (l : Fin (k + 1)) → Fin (width l) → ℝ}
    (hBnd : ∀ x ∈ boxSet l₀ u₀, net.PreActInBounds x lBound uBound)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    sInf ((fun y ↦ γ * y) ''
        {y | ∃ x h s z, net.IsLpRelaxFeasible l₀ u₀ lBound uBound x h s z y}) =
        sInf ((fun y ↦ γ * y) ''
          {y | ∃ x h s z, net.IsMipFeasible l₀ u₀ lBound uBound x h s z y}) ∧
      sInf ((fun y ↦ γ * y) ''
          {y | ∃ x h s z, net.IsMipFeasible l₀ u₀ lBound uBound x h s z y}) =
        sInf ((fun x ↦ γ * net.evalScalar Real.relu x) '' boxSet l₀ u₀) := by
  let sDir : Set ℝ := (fun x ↦ γ * net.evalScalar Real.relu x) '' boxSet l₀ u₀
  let sMip : Set ℝ := (fun y ↦ γ * y) ''
    {y | ∃ x h s z, net.IsMipFeasible l₀ u₀ lBound uBound x h s z y}
  let sLp : Set ℝ := (fun y ↦ γ * y) ''
    {y | ∃ x h s z, net.IsLpRelaxFeasible l₀ u₀ lBound uBound x h s z y}
  have hmip_eq_dir : sMip = sDir := by
    ext v
    constructor
    · rintro ⟨y, ⟨x, h, s, z, hfeas⟩, rfl⟩
      have hx : x ∈ boxSet l₀ u₀ := by
        rw [Ficnn.isMipFeasible_iff] at hfeas
        exact hfeas.1
      rw [net.evalScalar_eq_of_isMipFeasible hfeas]
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨s, z, hfeas⟩ := net.exists_isMipFeasible_of_preActInBounds hx (hBnd x hx)
      exact ⟨net.evalScalar Real.relu x, ⟨x, net.evalHidden Real.relu x, s, z, hfeas⟩, rfl⟩
  have hsub : sMip ⊆ sLp := by
    rintro v ⟨y, ⟨x, h, s, z, hfeas⟩, rfl⟩
    exact ⟨y, ⟨x, h, s, z, net.isMipFeasible_subset_isLpRelaxFeasible hfeas⟩, rfl⟩
  have hlb : ∀ v ∈ sLp, ∃ w ∈ sMip, w ≤ v := by
    rintro v ⟨y, ⟨x, h, s, z, hfeas⟩, rfl⟩
    have hx : x ∈ boxSet l₀ u₀ := (net.isLpRelaxFeasible_to_isEpigraphHidden hfeas).1
    have hle : γ * net.evalScalar Real.relu x ≤ γ * y :=
      mul_le_mul_of_nonneg_left (net.evalScalar_le_of_isLpRelaxFeasible hW hfeas) hγ
    refine ⟨γ * net.evalScalar Real.relu x, ?_, hle⟩
    rw [hmip_eq_dir]
    exact ⟨x, hx, rfl⟩
  exact ⟨sInf_eq_of_subset_of_lower hsub hlb, congrArg sInf hmip_eq_dir⟩

/-- Unconditional infimum equality under direct output minimization over `boxSet l₀ u₀`: the
ICNN-MIP LP relaxation infimum, the ICNN-MIP infimum, and the direct forward-pass infimum all
coincide. -/
theorem directMin_sInf_eq (net : Ficnn nIn 1 width)
    (hW : net.IsNonnegWeights) {l₀ u₀ : Fin nIn → ℝ}
    {lBound uBound : (l : Fin (k + 1)) → Fin (width l) → ℝ}
    (hBnd : ∀ x ∈ boxSet l₀ u₀, net.PreActInBounds x lBound uBound) :
    sInf {y | ∃ x h s z, net.IsLpRelaxFeasible l₀ u₀ lBound uBound x h s z y} =
        sInf {y | ∃ x h s z, net.IsMipFeasible l₀ u₀ lBound uBound x h s z y} ∧
      sInf {y | ∃ x h s z, net.IsMipFeasible l₀ u₀ lBound uBound x h s z y} =
        sInf ((net.evalScalar Real.relu) '' boxSet l₀ u₀) := by
  simpa only [one_mul, Set.image_id'] using directMin_weighted_sInf_eq net hW hBnd zero_le_one

/-- Attainment of the global minimum under direct output minimization on any nonempty coordinate
box `boxSet l₀ u₀`: there exists `xMin ∈ boxSet l₀ u₀` attaining the least value simultaneously
for the LP relaxation, the MILP, and direct evaluation. -/
theorem directMin_exists_isLeast (net : Ficnn nIn 1 width)
    (hW : net.IsNonnegWeights) {l₀ u₀ : Fin nIn → ℝ}
    (hlu : ∀ j, l₀ j ≤ u₀ j)
    {lBound uBound : (l : Fin (k + 1)) → Fin (width l) → ℝ}
    (hBnd : ∀ x ∈ boxSet l₀ u₀, net.PreActInBounds x lBound uBound) :
    ∃ xMin ∈ boxSet l₀ u₀,
      IsLeast {y | ∃ x h s z, net.IsLpRelaxFeasible l₀ u₀ lBound uBound x h s z y}
        (net.evalScalar Real.relu xMin) ∧
      IsLeast {y | ∃ x h s z, net.IsMipFeasible l₀ u₀ lBound uBound x h s z y}
        (net.evalScalar Real.relu xMin) ∧
      IsLeast ((net.evalScalar Real.relu) '' boxSet l₀ u₀)
        (net.evalScalar Real.relu xMin) := by
  have hne : (boxSet l₀ u₀).Nonempty := nonempty_boxSet_iff.mpr hlu
  obtain ⟨xMin, hxMin, hmin⟩ :=
    (isCompact_boxSet l₀ u₀).exists_isMinOn hne net.continuous_evalScalar_relu.continuousOn
  obtain ⟨sMin, zMin, hfeasMin⟩ :=
    net.exists_isMipFeasible_of_preActInBounds hxMin (hBnd xMin hxMin)
  refine ⟨xMin, hxMin, ?_, ?_, ?_⟩
  · refine ⟨⟨xMin, net.evalHidden Real.relu xMin, sMin, zMin,
        net.isMipFeasible_subset_isLpRelaxFeasible hfeasMin⟩, ?_⟩
    rintro y ⟨x, h, s, z, hfeas⟩
    have hx : x ∈ boxSet l₀ u₀ := (net.isLpRelaxFeasible_to_isEpigraphHidden hfeas).1
    exact (hmin hx).trans (net.evalScalar_le_of_isLpRelaxFeasible hW hfeas)
  · refine ⟨⟨xMin, net.evalHidden Real.relu xMin, sMin, zMin, hfeasMin⟩, ?_⟩
    rintro y ⟨x, h, s, z, hfeas⟩
    have hx : x ∈ boxSet l₀ u₀ := by
      rw [Ficnn.isMipFeasible_iff] at hfeas
      exact hfeas.1
    rw [net.evalScalar_eq_of_isMipFeasible hfeas]
    exact hmin hx
  · refine ⟨⟨xMin, hxMin, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hmin hx

end DirectMinExactness

/-! ### 5. Comparison with FNN-MIP and Strict Underestimation Witnesses -/

section FnnComparison

private lemma sum_mul_ge_neg_abs_mul {ι : Type*} [Fintype ι] (a v b : ι → ℝ)
    (hv : ∀ i, |v i| ≤ b i) : -(∑ i, |a i| * b i) ≤ ∑ i, a i * v i := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ ↦ neg_le_of_abs_le ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)

/-- Unconditional boundedness below of any coordinate output set of the FNN Big-$M$ LP
relaxation over a coordinate box `boxSet l₀ u₀`. -/
theorem bddBelow_fnnLpRelax_outputs {k : ℕ}
    (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)) (θ : A.Parameters)
    (l₀ u₀ : Fin (A.width 0) → ℝ)
    (lBound uBound : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
    (j : Fin (A.width (Fin.last (k + 1)))) :
    BddBelow {v : ℝ | ∃ x h s z y, IsFnnLpRelaxFeasible A θ l₀ u₀ lBound uBound x h s z y ∧
      v = y j} := by
  cases k with
  | zero =>
    refine ⟨(θ 0).2 j - ∑ i, |(θ 0).1 j i| * max |l₀ i| |u₀ i|, ?_⟩
    rintro _ ⟨x, h, s, z, y, hfeas, rfl⟩
    rw [isFnnLpRelaxFeasible_iff] at hfeas
    rcases hfeas with ⟨hx, h0, _, hy⟩
    have hsum := sum_mul_ge_neg_abs_mul ((θ 0).1 j) x (fun i ↦ max |l₀ i| |u₀ i|) fun i ↦ by
      have hxi := mem_boxSet_iff.mp hx i
      exact abs_le.mpr ⟨by linarith [neg_le_abs (l₀ i), le_max_left |l₀ i| |u₀ i|],
        by linarith [le_abs_self (u₀ i), le_max_right |l₀ i| |u₀ i|]⟩
    have hyj : y j = (∑ i, (θ 0).1 j i * x i) + (θ 0).2 j := by
      rw [hy, ← h0]
      simp [Fin.last, Matrix.mulVec, dotProduct]
    linarith
  | succ m =>
    let lLast : Fin (m + 1) := Fin.last m
    refine ⟨(θ (Fin.last (m + 1))).2 j -
        ∑ i, |(θ (Fin.last (m + 1))).1 j i| * max (uBound lLast i) 0, ?_⟩
    rintro _ ⟨x, h, s, z, y, hfeas, rfl⟩
    rw [isFnnLpRelaxFeasible_iff] at hfeas
    rcases hfeas with ⟨_, _, hneu, hy⟩
    have hsum := sum_mul_ge_neg_abs_mul ((θ (Fin.last (m + 1))).1 j) (h (Fin.last (m + 1)))
        (fun i ↦ max (uBound lLast i) 0) fun i ↦ by
      have hn := hneu lLast i
      rw [isReluBigMLpNeuron_iff] at hn
      rcases hn with ⟨_, hh0, hhU, _, _, hz0, hz1⟩
      have hsucc : h (Fin.last (m + 1)) i = h lLast.succ i := rfl
      rw [hsucc, abs_of_nonneg hh0]
      rcases le_total 0 (uBound lLast i) with hU | hU
      · exact (hhU.trans (mul_le_of_le_one_right hU hz1)).trans (le_max_left _ 0)
      · exact (hhU.trans (mul_nonpos_of_nonpos_of_nonneg hU hz0)).trans (le_max_right _ 0)
    have hyj : y j = (∑ i, (θ (Fin.last (m + 1))).1 j i * h (Fin.last (m + 1)) i) +
        (θ (Fin.last (m + 1))).2 j := by
      rw [hy]
      simp [Matrix.mulVec, dotProduct]
    linarith

/-- For a general ReLU FNN over a nonempty box `boxSet l₀ u₀` with valid pre-activation bounds,
the LP relaxation infimum lower-bounds the FNN-MIP infimum (which equals the direct evaluation
infimum). -/
theorem fnn_lpRelax_sInf_le_mip_sInf {k : ℕ}
    {A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)}
    (hact : ∀ l : Fin k, A.activation l = Real.relu) {θ : A.Parameters}
    {l₀ u₀ : Fin (A.width 0) → ℝ} (hlu : ∀ i, l₀ i ≤ u₀ i)
    {lBound uBound : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ}
    (hpre : ∀ x ∈ boxSet l₀ u₀, ∀ (l : Fin k) (i : Fin (A.width l.castSucc.succ)),
      lBound l i ≤ ((θ l.castSucc).1 *ᵥ A.evalPrefix θ x l.castSucc.castSucc +
        (θ l.castSucc).2) i ∧
      ((θ l.castSucc).1 *ᵥ A.evalPrefix θ x l.castSucc.castSucc + (θ l.castSucc).2) i ≤
        uBound l i)
    (j : Fin (A.width (Fin.last (k + 1)))) :
    sInf {v : ℝ | ∃ x h s z y, IsFnnLpRelaxFeasible A θ l₀ u₀ lBound uBound x h s z y ∧
        v = y j} ≤
      sInf {v : ℝ | ∃ x h s z y, IsFnnMipFeasible A θ l₀ u₀ lBound uBound x h s z y ∧
        v = y j} ∧
    sInf {v : ℝ | ∃ x h s z y, IsFnnMipFeasible A θ l₀ u₀ lBound uBound x h s z y ∧
        v = y j} =
      sInf ((fun x ↦ A.realize θ x j) '' boxSet l₀ u₀) := by
  obtain ⟨x₀, hx₀⟩ := nonempty_boxSet_iff.mpr hlu
  obtain ⟨h₀, s₀, z₀, hfeas₀⟩ := exists_isFnnMipFeasible_of_bounds hact hx₀ (hpre x₀ hx₀)
  have hne : ({v : ℝ | ∃ x h s z y, IsFnnMipFeasible A θ l₀ u₀ lBound uBound x h s z y ∧
      v = y j}).Nonempty :=
    ⟨A.realize θ x₀ j, x₀, h₀, s₀, z₀, A.realize θ x₀, hfeas₀, rfl⟩
  have hsub : {v : ℝ | ∃ x h s z y, IsFnnMipFeasible A θ l₀ u₀ lBound uBound x h s z y ∧
      v = y j} ⊆ {v : ℝ | ∃ x h s z y,
        IsFnnLpRelaxFeasible A θ l₀ u₀ lBound uBound x h s z y ∧ v = y j} := by
    rintro v ⟨x, h, s, z, y, hfeas, rfl⟩
    exact ⟨x, h, s, z, y, isFnnMipFeasible_subset_isFnnLpRelaxFeasible hfeas, rfl⟩
  have hmip_eq : {v : ℝ | ∃ x h s z y, IsFnnMipFeasible A θ l₀ u₀ lBound uBound x h s z y ∧
      v = y j} = (fun x ↦ A.realize θ x j) '' boxSet l₀ u₀ := by
    ext v
    constructor
    · rintro ⟨x, h, s, z, y, hfeas, rfl⟩
      rw [realize_eq_of_isFnnMipFeasible hact hfeas]
      rw [isFnnMipFeasible_iff] at hfeas
      exact ⟨x, hfeas.1, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨h, s, z, hfeas⟩ := exists_isFnnMipFeasible_of_bounds hact hx (hpre x hx)
      exact ⟨x, h, s, z, A.realize θ x, hfeas, rfl⟩
  exact ⟨csInf_le_csInf (bddBelow_fnnLpRelax_outputs A θ l₀ u₀ lBound uBound j) hne hsub,
    congrArg sInf hmip_eq⟩

/-- Fixed-input lower bound for a general ReLU FNN: at any `xBar ∈ boxSet l₀ u₀` with valid
pre-activation bounds, the FNN LP relaxation infimum lower-bounds `A.realize θ xBar j`. -/
theorem fnn_lpRelax_sInf_le_mip_sInf_fixedInput {k : ℕ}
    {A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)}
    (hact : ∀ l : Fin k, A.activation l = Real.relu) {θ : A.Parameters}
    {l₀ u₀ : Fin (A.width 0) → ℝ}
    {lBound uBound : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ}
    {xBar : Fin (A.width 0) → ℝ} (hx : xBar ∈ boxSet l₀ u₀)
    (hpre : ∀ (l : Fin k) (i : Fin (A.width l.castSucc.succ)),
      lBound l i ≤ ((θ l.castSucc).1 *ᵥ A.evalPrefix θ xBar l.castSucc.castSucc +
        (θ l.castSucc).2) i ∧
      ((θ l.castSucc).1 *ᵥ A.evalPrefix θ xBar l.castSucc.castSucc + (θ l.castSucc).2) i ≤
        uBound l i)
    (j : Fin (A.width (Fin.last (k + 1)))) :
    sInf {v : ℝ | ∃ h s z y, IsFnnLpRelaxFeasible A θ l₀ u₀ lBound uBound xBar h s z y ∧
        v = y j} ≤
      sInf {v : ℝ | ∃ h s z y, IsFnnMipFeasible A θ l₀ u₀ lBound uBound xBar h s z y ∧
        v = y j} ∧
    sInf {v : ℝ | ∃ h s z y, IsFnnMipFeasible A θ l₀ u₀ lBound uBound xBar h s z y ∧
        v = y j} = A.realize θ xBar j := by
  obtain ⟨h₀, s₀, z₀, hfeas₀⟩ := exists_isFnnMipFeasible_of_bounds hact hx hpre
  have hne : ({v : ℝ | ∃ h s z y, IsFnnMipFeasible A θ l₀ u₀ lBound uBound xBar h s z y ∧
      v = y j}).Nonempty := ⟨A.realize θ xBar j, h₀, s₀, z₀, A.realize θ xBar, hfeas₀, rfl⟩
  have hsub : {v : ℝ | ∃ h s z y, IsFnnMipFeasible A θ l₀ u₀ lBound uBound xBar h s z y ∧
      v = y j} ⊆ {v : ℝ | ∃ h s z y,
        IsFnnLpRelaxFeasible A θ l₀ u₀ lBound uBound xBar h s z y ∧ v = y j} := by
    rintro v ⟨h, s, z, y, hfeas, rfl⟩
    exact ⟨h, s, z, y, isFnnMipFeasible_subset_isFnnLpRelaxFeasible hfeas, rfl⟩
  have hbdd : BddBelow {v : ℝ | ∃ h s z y,
      IsFnnLpRelaxFeasible A θ l₀ u₀ lBound uBound xBar h s z y ∧ v = y j} :=
    (bddBelow_fnnLpRelax_outputs A θ l₀ u₀ lBound uBound j).mono <| by
      rintro _ ⟨h, s, z, y, hf, heq⟩
      exact ⟨xBar, h, s, z, y, hf, heq⟩
  have hmip_eq : {v : ℝ | ∃ h s z y, IsFnnMipFeasible A θ l₀ u₀ lBound uBound xBar h s z y ∧
      v = y j} = {A.realize θ xBar j} := by
    ext v
    constructor
    · rintro ⟨h, s, z, y, hfeas, rfl⟩
      rw [realize_eq_of_isFnnMipFeasible hact hfeas]
      rfl
    · rintro rfl
      exact ⟨h₀, s₀, z₀, A.realize θ xBar, hfeas₀, rfl⟩
  exact ⟨csInf_le_csInf hbdd hne hsub, by rw [hmip_eq, csInf_singleton]⟩

end FnnComparison

section Witnesses

/-- Strict underestimation witness for the FNN-MIP LP relaxation: an explicit 2-hidden-layer ReLU
FNN (`MLPSpec ℝ 3`) on `x ∈ [-1, 1]` with uniform valid pre-activation bounds over `[-1, 1]` admits
at `x = 0` an LP-relaxation point `(h, s, z, y)` with fractional activation indicators
`z l j = 1 / 2 ∈ (0, 1)` strictly underestimating `A.realize θ x 0`. -/
theorem exists_fnn_lpRelax_strict_underestimation :
    ∃ (A : TauCeti.Neuromanifold.MLPSpec ℝ 3) (θ : A.Parameters)
      (l₀ u₀ : Fin (A.width 0) → ℝ)
      (lBound uBound : (l : Fin 2) → Fin (A.width l.castSucc.succ) → ℝ)
      (x : Fin (A.width 0) → ℝ)
      (h : (i : Fin 3) → Fin (A.width i.castSucc) → ℝ)
      (s z : (l : Fin 2) → Fin (A.width l.castSucc.succ) → ℝ)
      (y : Fin (A.width (Fin.last 3)) → ℝ),
      A.width 0 = 1 ∧ A.width (Fin.last 3) = 1 ∧
      (∀ l : Fin 2, A.activation l = Real.relu) ∧
      (∀ i, l₀ i = -1 ∧ u₀ i = 1) ∧
      x = 0 ∧ x ∈ boxSet l₀ u₀ ∧
      (∀ x' ∈ boxSet l₀ u₀, ∀ (l : Fin 2) (j : Fin (A.width l.castSucc.succ)),
        lBound l j ≤
          ((θ l.castSucc).1 *ᵥ A.evalPrefix θ x' l.castSucc.castSucc +
            (θ l.castSucc).2) j ∧
        ((θ l.castSucc).1 *ᵥ A.evalPrefix θ x' l.castSucc.castSucc +
          (θ l.castSucc).2) j ≤ uBound l j) ∧
      IsFnnLpRelaxFeasible A θ l₀ u₀ lBound uBound x h s z y ∧
      (∃ l j, 0 < z l j ∧ z l j < 1) ∧
      (∀ l j, 0 < z l j ∧ z l j < 1) ∧
      (∃ j, y j < A.realize θ x j) ∧
      (∀ j, y j < A.realize θ x j) := by
  let A : TauCeti.Neuromanifold.MLPSpec ℝ 3 :=
    { width := fun _ ↦ 1
      activation := fun _ ↦ Real.relu }
  let M1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let Mm1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1
  let θ : A.Parameters := fun i ↦ if i = Fin.last 2 then (Mm1, 0) else (M1, 0)
  let l₀ : Fin (A.width 0) → ℝ := fun _ ↦ -1
  let u₀ : Fin (A.width 0) → ℝ := fun _ ↦ 1
  let lBound : (l : Fin 2) → Fin (A.width l.castSucc.succ) → ℝ :=
    fun l _ ↦ if l = 0 then -1 else 0
  let uBound : (l : Fin 2) → Fin (A.width l.castSucc.succ) → ℝ := fun _ _ ↦ 1
  let x : Fin (A.width 0) → ℝ := 0
  let h : (i : Fin 3) → Fin (A.width i.castSucc) → ℝ := fun i _ ↦ if i = 0 then 0 else 1 / 2
  let s : (l : Fin 2) → Fin (A.width l.castSucc.succ) → ℝ := fun l _ ↦ if l = 0 then 1 / 2 else 0
  let z : (l : Fin 2) → Fin (A.width l.castSucc.succ) → ℝ := fun _ _ ↦ 1 / 2
  let y : Fin (A.width (Fin.last 3)) → ℝ := fun _ ↦ -1 / 2
  have hact : ∀ l : Fin 2, A.activation l = Real.relu := fun _ ↦ rfl
  have hx_mem : x ∈ boxSet l₀ u₀ := by
    rw [mem_boxSet_iff]
    intro i
    simp [x, l₀, u₀]
  have hpre0 : ∀ x' : Fin (A.width 0) → ℝ,
      ((θ (0 : Fin 2).castSucc).1 *ᵥ A.evalPrefix θ x' (0 : Fin 2).castSucc.castSucc +
        (θ (0 : Fin 2).castSucc).2) 0 = x' 0 := fun x' ↦ by
    rw [show (0 : Fin 2).castSucc.castSucc = (0 : Fin 4) from rfl, A.evalPrefix_zero]
    simp [θ, M1, Matrix.mulVec, dotProduct]
  have hpre1 : ∀ x' : Fin (A.width 0) → ℝ,
      ((θ (1 : Fin 2).castSucc).1 *ᵥ A.evalPrefix θ x' (1 : Fin 2).castSucc.castSucc +
        (θ (1 : Fin 2).castSucc).2) 0 = Real.relu (x' 0) := fun x' ↦ by
    rw [show (1 : Fin 2).castSucc.castSucc = (0 : Fin 2).castSucc.succ from rfl,
      A.evalPrefix_succ, A.layerActivation_castSucc, hact 0,
      show (0 : Fin 2).castSucc.castSucc = (0 : Fin 4) from rfl, A.evalPrefix_zero]
    simp [θ, M1, Matrix.mulVec, dotProduct]
  have hpre : ∀ x' ∈ boxSet l₀ u₀, ∀ (l : Fin 2) (j : Fin (A.width l.castSucc.succ)),
      lBound l j ≤
        ((θ l.castSucc).1 *ᵥ A.evalPrefix θ x' l.castSucc.castSucc + (θ l.castSucc).2) j ∧
      ((θ l.castSucc).1 *ᵥ A.evalPrefix θ x' l.castSucc.castSucc + (θ l.castSucc).2) j ≤
        uBound l j := by
    intro x' hx' l j
    obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    have hx'0 := (mem_boxSet_iff.mp hx') 0
    cases l using Fin.cases with
    | zero =>
      rw [hpre0 x']
      simpa [lBound, uBound, l₀, u₀] using hx'0
    | succ l =>
      obtain rfl : l = 0 := Fin.ext (Nat.lt_one_iff.mp l.isLt)
      rw [show (0 : Fin 1).succ = (1 : Fin 2) from rfl, hpre1 x']
      change 0 ≤ Real.relu (x' 0) ∧ Real.relu (x' 0) ≤ 1
      exact ⟨Real.relu_nonneg _, (Real.relu_mono hx'0.2).trans_eq (Real.relu_of_nonneg zero_le_one)⟩
  have hfeas : IsFnnLpRelaxFeasible A θ l₀ u₀ lBound uBound x h s z y := by
    rw [isFnnLpRelaxFeasible_iff]
    refine ⟨hx_mem, ?_, fun l j ↦ ?_, ?_⟩
    · ext i
      simp [h, x]
    · rw [isReluBigMLpNeuron_iff]
      obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
      cases l using Fin.cases with
      | zero => simp [A, θ, M1, lBound, uBound, h, s, z, Matrix.mulVec, dotProduct]; norm_num
      | succ l =>
        obtain rfl : l = 0 := Fin.ext (Nat.lt_one_iff.mp l.isLt)
        simp [A, θ, M1, lBound, uBound, h, s, z, Matrix.mulVec, dotProduct]; norm_num
    · ext j
      obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
      simp [A, θ, Mm1, h, y, Matrix.mulVec, dotProduct]
      norm_num
  have hreal : A.realize θ x 0 = 0 := by
    rw [A.realize_succ, show (Fin.last 2).castSucc = (1 : Fin 2).castSucc.succ from rfl,
      A.evalPrefix_succ, A.layerActivation_castSucc, hact 1,
      show (1 : Fin 2).castSucc.castSucc = (0 : Fin 2).castSucc.succ from rfl,
      A.evalPrefix_succ, A.layerActivation_castSucc, hact 0,
      show (0 : Fin 2).castSucc.castSucc = (0 : Fin 4) from rfl, A.evalPrefix_zero]
    simp [A, θ, M1, Mm1, x, Matrix.mulVec, dotProduct]
  refine ⟨A, θ, l₀, u₀, lBound, uBound, x, h, s, z, y, rfl, rfl, hact,
    fun _ ↦ ⟨rfl, rfl⟩, rfl, hx_mem, hpre, hfeas, ⟨0, 0, by norm_num [z], by norm_num [z]⟩,
    fun _ _ ↦ by norm_num [z], ⟨0, by rw [hreal]; norm_num [y]⟩, fun j ↦ ?_⟩
  obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
  rw [hreal]
  norm_num [y]

/-- Sharpness witness for `Ficnn.IsNonnegWeights`: an explicit `Fin 2` `Ficnn` with negative
output weight `outWeight 0 0 = -1` and valid uniform pre-activation bounds on `[-1, 1]²` admits an
LP-relaxation feasible point at `x = 0` whose output and `lpRelaxValue` strictly underestimate
`net.evalScalar Real.relu x`. -/
theorem exists_ficnn_negWeight_lpRelax_underestimation :
    ∃ (net : Ficnn (k := 0) 2 1 (fun _ ↦ 2))
      (l₀ u₀ : Fin 2 → ℝ) (lBound uBound : (l : Fin 1) → Fin 2 → ℝ)
      (x : Fin 2 → ℝ) (h s z : Ficnn.HiddenState (k := 0) (fun _ ↦ 2)) (y : ℝ),
      ¬ net.IsNonnegWeights ∧
      (∀ x' ∈ boxSet l₀ u₀, net.PreActInBounds x' lBound uBound) ∧
      x ∈ boxSet l₀ u₀ ∧
      net.IsLpRelaxFeasible l₀ u₀ lBound uBound x h s z y ∧
      y < net.evalScalar Real.relu x ∧
      lpRelaxValue net l₀ u₀ lBound uBound x < net.evalScalar Real.relu x := by
  let I2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0
  let Wout : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then -1 else 0
  let net : Ficnn (k := 0) 2 1 (fun _ ↦ 2) :=
    { firstSkip := I2, firstBias := 0, interWeight := fun l ↦ Fin.elim0 l,
      interSkip := fun l ↦ Fin.elim0 l, interBias := fun l ↦ Fin.elim0 l,
      outWeight := Wout, outSkip := 0, outBias := 0 }
  let l₀ : Fin 2 → ℝ := fun _ ↦ -1
  let u₀ : Fin 2 → ℝ := fun _ ↦ 1
  let lBound : (l : Fin 1) → Fin 2 → ℝ := fun _ _ ↦ -1
  let uBound : (l : Fin 1) → Fin 2 → ℝ := fun _ _ ↦ 1
  let x : Fin 2 → ℝ := 0
  let h : Ficnn.HiddenState (k := 0) (fun _ ↦ 2) := fun _ i ↦ if i = 0 then 1 / 2 else 0
  let s : Ficnn.HiddenState (k := 0) (fun _ ↦ 2) := fun _ i ↦ if i = 0 then 1 / 2 else 0
  let z : Ficnn.HiddenState (k := 0) (fun _ ↦ 2) := fun _ i ↦ if i = 0 then 1 / 2 else 0
  let y : ℝ := -1 / 2
  have hnotW : ¬ net.IsNonnegWeights := fun hW ↦ by
    have h00 := ((Ficnn.isNonnegWeights_iff net).mp hW).2 0 0
    simp only [net, Wout, Matrix.of_apply, Fin.isValue, ↓reduceIte] at h00
    norm_num at h00
  have hBnd : ∀ x' ∈ boxSet l₀ u₀, net.PreActInBounds x' lBound uBound := by
    intro x' hx'
    rw [Ficnn.preActInBounds_iff]
    intro l i
    obtain rfl : l = 0 := Fin.ext (Nat.lt_one_iff.mp l.isLt)
    rw [Ficnn.preAct_zero]
    have hxi := mem_boxSet_iff.mp hx' i
    fin_cases i <;>
      simpa [net, I2, lBound, uBound, l₀, u₀, Matrix.mulVec, dotProduct] using hxi
  have hx_mem : x ∈ boxSet l₀ u₀ := by
    rw [mem_boxSet_iff]
    intro i
    simp [x, l₀, u₀]
  have hfeas : net.IsLpRelaxFeasible l₀ u₀ lBound uBound x h s z y := by
    rw [Ficnn.isLpRelaxFeasible_iff]
    refine ⟨hx_mem, fun i ↦ ?_, fun l ↦ Fin.elim0 l, ?_⟩
    · rw [isReluBigMLpNeuron_iff]
      fin_cases i
      · simp [net, I2, lBound, uBound, x, h, s, z]; norm_num
      · simp [net, I2, lBound, uBound, x, h, s, z]
    · rw [Ficnn.epigraphOutput_apply, show Fin.last 0 = (0 : Fin 1) from rfl]
      simp [net, Wout, h, x, y, Matrix.mulVec, dotProduct]
      norm_num
  have heval0 : net.evalScalar Real.relu x = 0 := by
    rw [Ficnn.evalScalar_def, Ficnn.eval_apply, show Fin.last 0 = (0 : Fin 1) from rfl,
      Ficnn.evalHidden_zero]
    simp [net, I2, Wout, x, Matrix.mulVec, dotProduct]
  have hbdd :
      BddBelow {y' | ∃ h' s' z', net.IsLpRelaxFeasible l₀ u₀ lBound uBound x h' s' z' y'} := by
    refine ⟨-1, ?_⟩
    rintro y' ⟨h', s', z', hf'⟩
    rw [Ficnn.isLpRelaxFeasible_iff] at hf'
    have hn := hf'.2.1 0
    rw [isReluBigMLpNeuron_iff] at hn
    have h01 : h' 0 0 ≤ 1 := hn.2.2.1.trans (by simpa [uBound] using hn.2.2.2.2.2.2)
    have hy' : y' = -(h' 0 0) := by
      rw [hf'.2.2.2, Ficnn.epigraphOutput_apply, show Fin.last 0 = (0 : Fin 1) from rfl]
      simp [net, Wout, x, Matrix.mulVec, dotProduct]
    linarith
  have hval_le : lpRelaxValue net l₀ u₀ lBound uBound x ≤ -1 / 2 := by
    rw [lpRelaxValue_def]
    exact csInf_le hbdd ⟨h, s, z, hfeas⟩
  exact ⟨net, l₀, u₀, lBound, uBound, x, h, s, z, y, hnotW, hBnd, hx_mem, hfeas,
    by rw [heval0]; norm_num [y], by rw [heval0]; linarith⟩

end Witnesses

end Optimization

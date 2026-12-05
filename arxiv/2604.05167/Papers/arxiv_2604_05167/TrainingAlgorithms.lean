module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owen Shen, Hung-po Chao, Haihao Lu, Patrick
   Jaillet, "End-to-End Learning of Correlated Operating Reserve Requirements in
   Security-Constrained Economic Dispatch", arXiv:2604.05167, https://arxiv.org/abs/2604.05167.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Exchangeability.Family
public import Papers.arxiv_2604_05167.ConformalCalibration
public import Papers.arxiv_2604_05167.Ellipsoids
public import Papers.arxiv_2604_05167.EnvelopeSensitivity
public import Papers.arxiv_2604_05167.Formulation
public import Papers.arxiv_2604_05167.SmoothedConsistency
public import Papers.arxiv_2604_05167.SmoothedQuantile
public import Papers.arxiv_2604_05167.ZonalSCED

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# Static and Contextual End-to-End Reserve-Learning Algorithms

This module formalizes the static projected profiled-gradient training algorithm and the secondary
context-dependent encoder training extension in Lean with standard axioms:

1. **Static shape training (`alg:main`)**: single-step projected profiled-gradient update
   (`staticTrainingStep`), `K`-iteration recursion (`staticTrainingIter`), full four-way split
   pipeline output `(θ_K, ρ̂_τ)` (`staticTrainingOutput`), feasibility invariance under parameter
   projections (`staticTrainingIter_mem_of_proj_mem`, `ellipsoidCholeskyProj`,
   `isTraceNormalizedCholesky_vecToMat_staticTrainingIter`), Borel measurability with respect to
   tuning data (`measurable_staticTrainingIter`), and finite-sample marginal coverage guarantee
   (`staticTrainingOutput_marginal_coverage`).
2. **Contextual encoder extension (`eq:contextual-objective`, `alg:contextual`)**: Frobenius inner
   product preservation under matrix vectorization (`inner_matToVec_eq_frobenius_inner`), the
   expected contextual robust dispatch objective (`contextualObjective`), the mini-batch task
   surrogate objective and exact adjoint-backpropagated parameter gradient (`contextualBatchLoss`,
   `contextualBatchGrad`, `hasGradientAt_contextualBatchLoss`), shared tuning-set smoothed
   quantile and sensitivity (`contextualSmoothedScoreCdf`, `contextualSmoothedQuantileRadius`,
   `contextualQuantileSensitivity`), the contextual training step, recursion, and pipeline output
   (`contextualTrainingStep`, `contextualTrainingIter`, `contextualTrainingOutput`), Borel
   measurability (`measurable_contextualSmoothedQuantileRadius_prod`,
   `measurable_contextualTrainingIter`), and marginal coverage under joint exchangeability of
   context-uncertainty pairs (`contextualTraining_marginal_coverage`,
   `contextualTrainingOutput_marginal_coverage`).

## Main declarations

- `Papers.arxiv_2604_05167.staticTrainingStep`,
  `Papers.arxiv_2604_05167.staticTrainingIter`,
  `Papers.arxiv_2604_05167.staticTrainingOutput`,
  `Papers.arxiv_2604_05167.staticTrainingIter_mem_of_proj_mem`,
  `Papers.arxiv_2604_05167.ellipsoidCholeskyProj`,
  `Papers.arxiv_2604_05167.isTraceNormalizedCholesky_vecToMat_staticTrainingIter`,
  `Papers.arxiv_2604_05167.measurable_staticTrainingIter`,
  `Papers.arxiv_2604_05167.staticTrainingOutput_marginal_coverage`
- `Papers.arxiv_2604_05167.inner_matToVec_eq_frobenius_inner`,
  `Papers.arxiv_2604_05167.contextualObjective`,
  `Papers.arxiv_2604_05167.contextualBatchLoss`,
  `Papers.arxiv_2604_05167.contextualBatchGrad`,
  `Papers.arxiv_2604_05167.hasGradientAt_contextualBatchLoss`,
  `Papers.arxiv_2604_05167.contextualSmoothedScoreCdf`,
  `Papers.arxiv_2604_05167.contextualSmoothedQuantileRadius`,
  `Papers.arxiv_2604_05167.contextualQuantileSensitivity`,
  `Papers.arxiv_2604_05167.contextualTrainingStep`,
  `Papers.arxiv_2604_05167.contextualTrainingIter`,
  `Papers.arxiv_2604_05167.contextualTrainingOutput`,
  `Papers.arxiv_2604_05167.measurable_contextualSmoothedQuantileRadius_prod`,
  `Papers.arxiv_2604_05167.measurable_contextualTrainingIter`,
  `Papers.arxiv_2604_05167.contextualTraining_marginal_coverage`,
  `Papers.arxiv_2604_05167.contextualTrainingOutput_marginal_coverage`

## Source correspondence

- `Pre-print-2.tex`:
  - Section IV.A (`\label{alg:main}`, lines 413–443): `staticTrainingStep`,
    `staticTrainingIter`, `staticTrainingOutput`, `staticTrainingIter_mem_of_proj_mem`,
    `ellipsoidCholeskyProj`, `isTraceNormalizedCholesky_vecToMat_staticTrainingIter`,
    `measurable_staticTrainingIter`, `staticTrainingOutput_marginal_coverage`.
  - Section IV.B (`\label{eq:contextual-objective}`, lines 445–489):
    `inner_matToVec_eq_frobenius_inner`, `contextualObjective`, `contextualBatchLoss`,
    `contextualBatchGrad`, `hasGradientAt_contextualBatchLoss`,
    `contextualSmoothedScoreCdf`, `contextualSmoothedQuantileRadius`,
    `contextualQuantileSensitivity`, `contextualTrainingStep`, `contextualTrainingIter`,
    `contextualTrainingOutput`, `measurable_contextualSmoothedQuantileRadius_prod`,
    `measurable_contextualTrainingIter`, `contextualTraining_marginal_coverage`,
    `contextualTrainingOutput_marginal_coverage`.

## Formalization Notes

- The sample-size condition `⌈(n_cal + 1)τ⌉ ≤ n_cal` (equivalently `τ ≤ n_cal / (n_cal + 1)`)
  inherited from Proposition `thm:conformal` and Corollary `cor:coverage-preserved` is included
  explicitly in `staticTrainingOutput_marginal_coverage`, `contextualTraining_marginal_coverage`,
  and `contextualTrainingOutput_marginal_coverage`.
-/

@[expose] public section

namespace Papers.arxiv_2604_05167

open Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix NNReal Pointwise RealInnerProductSpace

noncomputable section

/-! ### Section 1: Static Shape Training (`alg:main`) -/

section StaticTraining

/-- One projected profiled-gradient iteration of static shape training (`alg:main`, lines 3–12):
given current shape `θ`, tuning sample `u_tune`, step size `η`, dual multiplier selector `μStar`,
and parameter-set projection `proj`, computes the empirical smoothed quantile radius
`ρ̂_ε(θ)`, evaluates the approximate profiled gradient `ĝ_ε(θ)`, and applies
`proj (θ - η • ĝ_ε(θ))`. -/
def staticTrainingStep {d p m n_tune : ℕ}
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Φ : ℝ → ℝ) (ε τ : ℝ) (u_tune : Fin n_tune → EuclideanSpace ℝ (Fin d))
    (proj : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (μStar : EuclideanSpace ℝ (Fin p) → ℝ → Fin m → ℝ)
    (η : ℝ) (θ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  let ρhat := empSmoothedQuantileRadius s Φ ε τ u_tune θ
  let ghat := empProfiledGrad C w s Φ ε τ u_tune θ (μStar θ ρhat)
  proj (θ - η • ghat)

/-- Evaluation lemma for `staticTrainingStep`. -/
@[simp, grind =]
theorem staticTrainingStep_apply {d p m n_tune : ℕ}
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Φ : ℝ → ℝ) (ε τ : ℝ) (u_tune : Fin n_tune → EuclideanSpace ℝ (Fin d))
    (proj : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (μStar : EuclideanSpace ℝ (Fin p) → ℝ → Fin m → ℝ)
    (η : ℝ) (θ : EuclideanSpace ℝ (Fin p)) :
    staticTrainingStep C w s Φ ε τ u_tune proj μStar η θ =
      proj (θ - η • empProfiledGrad C w s Φ ε τ u_tune θ
        (μStar θ (empSmoothedQuantileRadius s Φ ε τ u_tune θ))) :=
  rfl

/-- `K`-iteration recursion of static shape training (`alg:main`, lines 2–13), starting at `θ₀`
with step-size schedule `η : ℕ → ℝ`. -/
def staticTrainingIter {d p m n_tune : ℕ}
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Φ : ℝ → ℝ) (ε τ : ℝ) (u_tune : Fin n_tune → EuclideanSpace ℝ (Fin d))
    (proj : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (μStar : EuclideanSpace ℝ (Fin p) → ℝ → Fin m → ℝ)
    (η : ℕ → ℝ) (K : ℕ) (θ₀ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  Nat.rec θ₀ (fun k θk ↦ staticTrainingStep C w s Φ ε τ u_tune proj μStar (η k) θk) K

/-- Zero-iteration base case of `staticTrainingIter`. -/
@[simp, grind =]
theorem staticTrainingIter_zero {d p m n_tune : ℕ}
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Φ : ℝ → ℝ) (ε τ : ℝ) (u_tune : Fin n_tune → EuclideanSpace ℝ (Fin d))
    (proj : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (μStar : EuclideanSpace ℝ (Fin p) → ℝ → Fin m → ℝ)
    (η : ℕ → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p)) :
    staticTrainingIter C w s Φ ε τ u_tune proj μStar η 0 θ₀ = θ₀ :=
  rfl

/-- Step recurrence of `staticTrainingIter`. -/
@[simp, grind =]
theorem staticTrainingIter_succ {d p m n_tune : ℕ}
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Φ : ℝ → ℝ) (ε τ : ℝ) (u_tune : Fin n_tune → EuclideanSpace ℝ (Fin d))
    (proj : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (μStar : EuclideanSpace ℝ (Fin p) → ℝ → Fin m → ℝ)
    (η : ℕ → ℝ) (K : ℕ) (θ₀ : EuclideanSpace ℝ (Fin p)) :
    staticTrainingIter C w s Φ ε τ u_tune proj μStar η (K + 1) θ₀ =
      staticTrainingStep C w s Φ ε τ u_tune proj μStar (η K)
        (staticTrainingIter C w s Φ ε τ u_tune proj μStar η K θ₀) :=
  rfl

/-- Full output `(θ̂, ρ̂_τ)` of static shape training followed by split-conformal radius
calibration on `u_cal` (`alg:main`, lines 14–16). -/
def staticTrainingOutput {d p m n_tune n_cal : ℕ}
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Φ : ℝ → ℝ) (ε τ : ℝ)
    (u_tune : Fin n_tune → EuclideanSpace ℝ (Fin d))
    (u_cal : Fin n_cal → EuclideanSpace ℝ (Fin d))
    (proj : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (μStar : EuclideanSpace ℝ (Fin p) → ℝ → Fin m → ℝ)
    (η : ℕ → ℝ) (K : ℕ) (θ₀ : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) × ℝ :=
  let θK := staticTrainingIter C w s Φ ε τ u_tune proj μStar η K θ₀
  (θK, conformalRadius (fun i : Fin n_cal ↦ s θK (u_cal i)) τ)

/-- First projection of `staticTrainingOutput`. -/
@[simp, grind =]
theorem staticTrainingOutput_fst {d p m n_tune n_cal : ℕ}
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Φ : ℝ → ℝ) (ε τ : ℝ)
    (u_tune : Fin n_tune → EuclideanSpace ℝ (Fin d))
    (u_cal : Fin n_cal → EuclideanSpace ℝ (Fin d))
    (proj : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (μStar : EuclideanSpace ℝ (Fin p) → ℝ → Fin m → ℝ)
    (η : ℕ → ℝ) (K : ℕ) (θ₀ : EuclideanSpace ℝ (Fin p)) :
    (staticTrainingOutput C w s Φ ε τ u_tune u_cal proj μStar η K θ₀).1 =
      staticTrainingIter C w s Φ ε τ u_tune proj μStar η K θ₀ :=
  rfl

/-- Second projection of `staticTrainingOutput`. -/
@[simp, grind =]
theorem staticTrainingOutput_snd {d p m n_tune n_cal : ℕ}
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Φ : ℝ → ℝ) (ε τ : ℝ)
    (u_tune : Fin n_tune → EuclideanSpace ℝ (Fin d))
    (u_cal : Fin n_cal → EuclideanSpace ℝ (Fin d))
    (proj : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (μStar : EuclideanSpace ℝ (Fin p) → ℝ → Fin m → ℝ)
    (η : ℕ → ℝ) (K : ℕ) (θ₀ : EuclideanSpace ℝ (Fin p)) :
    (staticTrainingOutput C w s Φ ε τ u_tune u_cal proj μStar η K θ₀).2 =
      conformalRadius
        (fun i : Fin n_cal ↦ s (staticTrainingIter C w s Φ ε τ u_tune proj μStar η K θ₀)
          (u_cal i)) τ :=
  rfl

/-- Feasibility invariance of `staticTrainingIter`: if `θ₀ ∈ Θ` and `proj` maps into `Θ`, every
iterate `θ_K` remains in `Θ`. -/
theorem staticTrainingIter_mem_of_proj_mem {d p m n_tune : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Φ : ℝ → ℝ) (ε τ : ℝ) (u_tune : Fin n_tune → EuclideanSpace ℝ (Fin d))
    {proj : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hproj : ∀ x, proj x ∈ Θ)
    (μStar : EuclideanSpace ℝ (Fin p) → ℝ → Fin m → ℝ)
    (η : ℕ → ℝ) (K : ℕ) {θ₀ : EuclideanSpace ℝ (Fin p)} (hθ₀ : θ₀ ∈ Θ) :
    staticTrainingIter C w s Φ ε τ u_tune proj μStar η K θ₀ ∈ Θ := by
  induction K with
  | zero => exact hθ₀
  | succ k _ => exact hproj _

/-- Vectorized trace-normalized lower-triangular Cholesky projection on
`EuclideanSpace ℝ (Fin (d * d))`. -/
def ellipsoidCholeskyProj (d : ℕ) (ε_diag : ℝ) (v : EuclideanSpace ℝ (Fin (d * d))) :
    EuclideanSpace ℝ (Fin (d * d)) :=
  matToVec (projectToCholesky ε_diag (vecToMat v))

/-- Definitional characterization of `ellipsoidCholeskyProj`. -/
theorem ellipsoidCholeskyProj_def (d : ℕ) (ε_diag : ℝ) (v : EuclideanSpace ℝ (Fin (d * d))) :
    ellipsoidCholeskyProj d ε_diag v = matToVec (projectToCholesky ε_diag (vecToMat v)) :=
  rfl

/-- In the ellipsoidal specialization (`0 < d`, `0 < ε_diag`), every iterate of
`staticTrainingIter` using `ellipsoidCholeskyProj d ε_diag` reshapes to a trace-normalized
lower-triangular Cholesky factor whenever the initial parameter `θ₀` does. -/
theorem isTraceNormalizedCholesky_vecToMat_staticTrainingIter {d m n_tune : ℕ} (hd : 0 < d)
    {ε_diag : ℝ} (hε_diag : 0 < ε_diag)
    (C : EuclideanSpace ℝ (Fin (d * d)) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin (d * d)) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Φ : ℝ → ℝ) (ε τ : ℝ) (u_tune : Fin n_tune → EuclideanSpace ℝ (Fin d))
    (μStar : EuclideanSpace ℝ (Fin (d * d)) → ℝ → Fin m → ℝ)
    (η : ℕ → ℝ) (K : ℕ) {θ₀ : EuclideanSpace ℝ (Fin (d * d))}
    (hθ₀ : IsTraceNormalizedCholesky (vecToMat θ₀)) :
    IsTraceNormalizedCholesky
      (vecToMat (staticTrainingIter C w s Φ ε τ u_tune (ellipsoidCholeskyProj d ε_diag)
        μStar η K θ₀)) := by
  have hmem := staticTrainingIter_mem_of_proj_mem
    (Θ := {v : EuclideanSpace ℝ (Fin (d * d)) | IsTraceNormalizedCholesky (vecToMat v)})
    C w s Φ ε τ u_tune (proj := ellipsoidCholeskyProj d ε_diag)
    (fun v ↦ by
      simp only [Set.mem_ofPred_eq, ellipsoidCholeskyProj_def, vecToMat_matToVec]
      exact projectToCholesky_isTraceNormalizedCholesky hd hε_diag (vecToMat v))
    μStar η K hθ₀
  simpa only [Set.mem_ofPred_eq] using hmem

/-- Helper lemma: finite sum of convergent functions converges to the sum of limits. -/
private lemma tendsto_finset_sum' {α β ι : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {g : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Helper lemma: finite sum of continuous functions is continuous. -/
private lemma continuous_finset_sum' {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
  continuous_iff_continuousAt.2 fun _ ↦ tendsto_finset_sum' s fun i hi ↦ (hf i hi).continuousAt

/-- Borel measurability of `empSmoothedQuantileRadius` jointly in `(u_tune, θ)`. -/
theorem measurable_empSmoothedQuantileRadius_prod {d p n : ℕ} (hn : 0 < n)
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) {ε τ : ℝ} (hε : 0 < ε) (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hs_meas : Measurable (Function.uncurry s)) :
    Measurable (fun q : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin p) ↦
      empSmoothedQuantileRadius s Φ ε τ q.1 q.2) := by
  refine measurable_of_Iic fun r₀ ↦ ?_
  have h_eq :
      {q : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin p) |
        empSmoothedQuantileRadius s Φ ε τ q.1 q.2 ≤ r₀} =
      {q : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin p) |
        τ ≤ empSmoothedScoreCdf s Φ ε q.1 q.2 r₀} := by
    ext ⟨u, θ⟩
    simp only [Set.mem_ofPred_eq]
    have hnonempty : {r : ℝ | τ ≤ empSmoothedScoreCdf s Φ ε u θ r}.Nonempty := by
      have h1 : (1 : ℝ) = (n : ℝ)⁻¹ * ∑ _ : Fin n, (1 : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        exact (inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn.ne')).symm
      have h_tendsto : Tendsto (fun r : ℝ ↦ empSmoothedScoreCdf s Φ ε u θ r) atTop (𝓝 1) := by
        rw [h1]
        exact tendsto_const_nhds.mul (tendsto_finset_sum' Finset.univ fun i _ ↦
          hΦ.tendsto_atTop.comp
            ((tendsto_id.atTop_add (tendsto_const_nhds (x := -s θ (u i)))).atTop_div_const hε))
      obtain ⟨R, hR⟩ := eventually_atTop.1 (h_tendsto (Ioi_mem_nhds hτ₁))
      exact ⟨R, (hR R le_rfl).le⟩
    have hbdd : BddBelow {r : ℝ | τ ≤ empSmoothedScoreCdf s Φ ε u θ r} := by
      have h_tendsto : Tendsto (fun r : ℝ ↦ empSmoothedScoreCdf s Φ ε u θ r) atBot (𝓝 0) := by
        rw [show (0 : ℝ) = (n : ℝ)⁻¹ * ∑ _ : Fin n, (0 : ℝ) by simp]
        exact tendsto_const_nhds.mul (tendsto_finset_sum' Finset.univ fun i _ ↦
          hΦ.tendsto_atBot.comp
            ((tendsto_id.atBot_add (tendsto_const_nhds (x := -s θ (u i)))).atBot_div_const hε))
      obtain ⟨L, hL⟩ := eventually_atBot.1 (h_tendsto (Iio_mem_nhds hτ₀))
      refine ⟨L, fun r hr ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      have h_mono : empSmoothedScoreCdf s Φ ε u θ r ≤ empSmoothedScoreCdf s Φ ε u θ L :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦
          hΦ.monotone (div_le_div_of_nonneg_right (sub_le_sub_right hlt.le _) hε.le))
          (by positivity)
      have hL_lt : empSmoothedScoreCdf s Φ ε u θ L < τ := hL L le_rfl
      change τ ≤ empSmoothedScoreCdf s Φ ε u θ r at hr
      linarith
    have hcont : Continuous (fun r : ℝ ↦ empSmoothedScoreCdf s Φ ε u θ r) :=
      continuous_const.mul (continuous_finset_sum' Finset.univ fun _ _ ↦
        hΦ.continuous.comp ((continuous_id.sub continuous_const).div_const ε))
    refine ⟨fun hle ↦ ?_, fun hq ↦ csInf_le hbdd hq⟩
    have h_mono :
        empSmoothedScoreCdf s Φ ε u θ (empSmoothedQuantileRadius s Φ ε τ u θ) ≤
          empSmoothedScoreCdf s Φ ε u θ r₀ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦
        hΦ.monotone (div_le_div_of_nonneg_right (sub_le_sub_right hle _) hε.le))
        (by positivity)
    exact (apply_sInf_eq_of_continuous hnonempty hbdd hcont.continuousAt).ge.trans h_mono
  change MeasurableSet {q : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin p) |
    empSmoothedQuantileRadius s Φ ε τ q.1 q.2 ≤ r₀}
  rw [h_eq]
  exact measurableSet_le measurable_const (measurable_const.mul
    (Finset.measurable_sum Finset.univ fun i _ ↦ hΦ.continuous.measurable.comp
      ((measurable_const.sub (hs_meas.comp (measurable_snd.prodMk
        ((measurable_pi_apply i).comp measurable_fst)))).div_const ε)))

private lemma measurable_euclid_sum {α ι : Type*} [MeasurableSpace α] {p : ℕ}
    (s : Finset ι) (f : ι → α → EuclideanSpace ℝ (Fin p)) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x ↦ ∑ i ∈ s, f i x) :=
  Finset.measurable_sum s hf

private lemma measurable_euclid_smul {α : Type*} [MeasurableSpace α] {p : ℕ}
    {c : α → ℝ} {v : α → EuclideanSpace ℝ (Fin p)} (hc : Measurable c) (hv : Measurable v) :
    Measurable (fun x ↦ c x • v x) :=
  hc.smul hv

/-- Helper lemma: Borel measurability of a single step of `staticTrainingStep`. -/
private lemma measurable_staticTrainingStep {α_train : Type*} [MeasurableSpace α_train]
    {d p m n_tune : ℕ} (hn : 0 < n_tune)
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) {ε τ : ℝ} (hε : 0 < ε) (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hs_meas : Measurable (Function.uncurry s))
    (hs_grad_meas : Measurable (fun q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) ↦
      gradient (fun θ' ↦ s θ' q.2) q.1))
    (hσ1_meas : ∀ j : Fin m, Measurable
      (fun θ : EuclideanSpace ℝ (Fin p) ↦ Convex.supportFun (uncertaintySet (C θ) 1) (w j)))
    (hσ_grad_meas : ∀ j : Fin m, Measurable
      (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦
        gradient (fun θ' ↦ Convex.supportFun (uncertaintySet (C θ') q.2) (w j)) q.1))
    {proj : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} (hproj : Measurable proj)
    {μStar : EuclideanSpace ℝ (Fin p) → ℝ → Fin m → ℝ}
    (hμ : Measurable (Function.uncurry μStar))
    {f_prev : α_train × (Fin n_tune → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin p)}
    (hf_prev : Measurable f_prev) (η : ℝ) :
    Measurable (fun D : α_train × (Fin n_tune → EuclideanSpace ℝ (Fin d)) ↦
      staticTrainingStep C w s Φ ε τ D.2 proj μStar η (f_prev D)) := by
  have hρ_meas := measurable_empSmoothedQuantileRadius_prod hn hΦ hε hτ₀ hτ₁ hs_meas
  have hφ_meas := hΦ.uniformContinuous_deriv.continuous.measurable
  simp only [staticTrainingStep_apply, empProfiledGrad_apply,
    empQuantileSensitivity_apply, empQuantileWeight_apply]
  have h_ρ := hρ_meas.comp (measurable_snd.prodMk hf_prev)
  have h_θρ := hf_prev.prodMk h_ρ
  have h_μ := hμ.comp h_θρ
  have h_arg : ∀ i : Fin n_tune, Measurable fun D ↦
      (empSmoothedQuantileRadius s Φ ε τ D.2 (f_prev D) - s (f_prev D) (D.2 i)) / ε :=
    fun i ↦
      ((h_ρ.sub (hs_meas.comp
        (hf_prev.prodMk ((measurable_pi_apply i).comp measurable_snd)))).div_const ε)
  refine hproj.comp (hf_prev.sub (measurable_euclid_smul measurable_const
    (Measurable.add ?_ (measurable_euclid_smul ?_
      (measurable_euclid_smul (Measurable.inv ?_) ?_)))))
  · simp only [envelopeShapeGrad_apply]
    exact measurable_euclid_sum Finset.univ _ fun j _ ↦
      measurable_euclid_smul ((measurable_pi_apply j).comp h_μ) ((hσ_grad_meas j).comp h_θρ)
  · simp only [envelopeRadiusGrad_apply]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_pi_apply j).comp h_μ).mul ((hσ1_meas j).comp hf_prev)
  · exact Finset.measurable_sum Finset.univ fun i _ ↦ hφ_meas.comp (h_arg i)
  · exact measurable_euclid_sum Finset.univ _ fun i _ ↦
      measurable_euclid_smul (hφ_meas.comp (h_arg i))
        (hs_grad_meas.comp (hf_prev.prodMk ((measurable_pi_apply i).comp measurable_snd)))

/-- Borel measurability of `staticTrainingIter` with respect to `(D_train, D_tune)` when the
initial parameter `θ₀(D_train)`, projection `proj`, dual multiplier solver `μStar`, score `s`,
score gradient, and support-function gradients are measurable. -/
theorem measurable_staticTrainingIter {α_train : Type*} [MeasurableSpace α_train]
    {d p m n_tune : ℕ} (hn : 0 < n_tune)
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) {ε τ : ℝ} (hε : 0 < ε) (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hs_meas : Measurable (Function.uncurry s))
    (hs_grad_meas : Measurable (fun q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) ↦
      gradient (fun θ' ↦ s θ' q.2) q.1))
    (hσ1_meas : ∀ j : Fin m, Measurable
      (fun θ : EuclideanSpace ℝ (Fin p) ↦ Convex.supportFun (uncertaintySet (C θ) 1) (w j)))
    (hσ_grad_meas : ∀ j : Fin m, Measurable
      (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦
        gradient (fun θ' ↦ Convex.supportFun (uncertaintySet (C θ') q.2) (w j)) q.1))
    {proj : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} (hproj : Measurable proj)
    {μStar : EuclideanSpace ℝ (Fin p) → ℝ → Fin m → ℝ}
    (hμ : Measurable (Function.uncurry μStar))
    {θ₀ : α_train → EuclideanSpace ℝ (Fin p)} (hθ₀ : Measurable θ₀)
    (η : ℕ → ℝ) (K : ℕ) :
    Measurable (fun D : α_train × (Fin n_tune → EuclideanSpace ℝ (Fin d)) ↦
      staticTrainingIter C w s Φ ε τ D.2 proj μStar η K (θ₀ D.1)) := by
  induction K with
  | zero => exact hθ₀.comp measurable_fst
  | succ k ih =>
    simpa only [staticTrainingIter_succ] using
      measurable_staticTrainingStep hn C w s hΦ hε hτ₀ hτ₁ hs_meas hs_grad_meas
        hσ1_meas hσ_grad_meas hproj hμ ih (η k)

/-- **Finite-sample marginal coverage guarantee for static shape training (`alg:main`)**:
when `(D_train, D_tune)` is independent of the exchangeable calibration-and-test sequence
`U : Fin (n_cal + 1) → Ω → EuclideanSpace ℝ (Fin d)` and `Nat.ceil ((n_cal + 1 : ℝ) * τ) ≤ n_cal`,
the learned uncertainty set `uncertaintySet (C θ̂) ρ̂_τ` produced by `staticTrainingOutput`
contains `U (Fin.last n_cal)` with probability at least `τ`. -/
theorem staticTrainingOutput_marginal_coverage
    {Ω α_train : Type*} [MeasurableSpace Ω] [MeasurableSpace α_train]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d p m n_tune n_cal : ℕ} (hn_tune : 0 < n_tune)
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hs_gauge : ∀ θ u, s θ u = unitGauge (C θ) u)
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) {ε τ : ℝ} (hε : 0 < ε) (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hs_nonneg : ∀ θ u, 0 ≤ s θ u)
    (hs_meas : Measurable (Function.uncurry s))
    (hs_grad_meas : Measurable (fun q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) ↦
      gradient (fun θ' ↦ s θ' q.2) q.1))
    (hσ1_meas : ∀ j : Fin m, Measurable
      (fun θ : EuclideanSpace ℝ (Fin p) ↦ Convex.supportFun (uncertaintySet (C θ) 1) (w j)))
    (hσ_grad_meas : ∀ j : Fin m, Measurable
      (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦
        gradient (fun θ' ↦ Convex.supportFun (uncertaintySet (C θ') q.2) (w j)) q.1))
    {proj : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} (hproj : Measurable proj)
    {μStar : EuclideanSpace ℝ (Fin p) → ℝ → Fin m → ℝ}
    (hμ : Measurable (Function.uncurry μStar))
    {θ₀ : α_train → EuclideanSpace ℝ (Fin p)} (hθ₀ : Measurable θ₀)
    (η : ℕ → ℝ) (K : ℕ)
    (D_train : Ω → α_train) (h_train : Measurable D_train)
    (D_tune : Ω → Fin n_tune → EuclideanSpace ℝ (Fin d)) (h_tune : Measurable D_tune)
    (U : Fin (n_cal + 1) → Ω → EuclideanSpace ℝ (Fin d))
    (hU : TauCeti.Probability.ExchangeableFamily μ U) (hU_meas : ∀ i, Measurable (U i))
    (h_indep : ProbabilityTheory.IndepFun
      (fun ω ↦ (D_train ω, D_tune ω)) (fun ω (i : Fin (n_cal + 1)) ↦ U i ω) μ)
    (hn_cal : Nat.ceil ((n_cal + 1 : ℝ) * τ) ≤ n_cal) :
    τ ≤ μ.real {ω |
      let out := staticTrainingOutput C w s Φ ε τ (D_tune ω)
        (fun i : Fin n_cal ↦ U i.castSucc ω) proj μStar η K (θ₀ (D_train ω))
      U (Fin.last n_cal) ω ∈ uncertaintySet (C out.1) out.2} := by
  have htrain_meas : Measurable (fun D : α_train × (Fin n_tune → EuclideanSpace ℝ (Fin d)) ↦
      staticTrainingIter C w s Φ ε τ D.2 proj μStar η K (θ₀ D.1)) :=
    measurable_staticTrainingIter hn_tune C w s hΦ hε hτ₀ hτ₁ hs_meas hs_grad_meas
      hσ1_meas hσ_grad_meas hproj hμ hθ₀ η K
  simpa only [staticTrainingOutput_fst, staticTrainingOutput_snd, mem_uncertaintySet_iff,
    ← hs_gauge] using
    coverage_preserved_under_tuned_training_comp μ D_train h_train D_tune h_tune
      (fun D ↦ staticTrainingIter C w s Φ ε τ D.2 proj μStar η K (θ₀ D.1)) htrain_meas
      U hU hU_meas h_indep s hs_nonneg hs_meas hτ₀ hn_cal

end StaticTraining

/-! ### Section 2: Contextual Encoder Extension (`eq:contextual-objective`, `alg:contextual`) -/

section ContextualTraining

open scoped Matrix.Norms.Frobenius

/-- Vectorization `matToVec` preserves the Frobenius / Euclidean inner product:
`⟪matToVec G, matToVec L⟫_ℝ = ⟪G, L⟫_F`. -/
theorem inner_matToVec_eq_frobenius_inner {d : ℕ} (G L : Matrix (Fin d) (Fin d) ℝ) :
    ⟪matToVec G, matToVec L⟫_ℝ = ⟪G, L⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [matToVec_def, ofLp_toEuclidean, dotProduct, star_trivial]
  let g : Fin d × Fin d → ℝ := fun p ↦ L p.1 p.2 * G p.1 p.2
  change ∑ i : Fin (d * d), g (finProdFinEquiv.symm i) = ∑ i : Fin d, ∑ j : Fin d, G i j * L i j
  rw [Equiv.sum_comp finProdFinEquiv.symm g]
  simp [g, Fintype.sum_prod_type, mul_comm]

/-- Expected contextual robust dispatch objective (`eq:contextual-objective`):
`𝔼_{ξ ∼ P_ξ}[V(C(L_φ(ξ)), ρ(φ))]`. -/
def contextualObjective {d p q n_x m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P_ξ : Measure Ξ)
    (X : Set (EuclideanSpace ℝ (Fin n_x)))
    (f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin d))
    (b : Fin m → ℝ)
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (enc : EuclideanSpace ℝ (Fin q) → Ξ → EuclideanSpace ℝ (Fin p))
    (ρ : EuclideanSpace ℝ (Fin q) → ℝ)
    (φ : EuclideanSpace ℝ (Fin q)) : ℝ :=
  ∫ ξ, (robustValue X f a w b (C (enc φ ξ)) (ρ φ)).toReal ∂P_ξ

/-- Surrogate mini-batch loss (`alg:contextual`, line 14):
`B⁻¹ * ∑ i, ⟪ĝ_i, L_φ(ξ_i)⟫`. -/
def contextualBatchLoss {p q B : ℕ} {Ξ : Type*}
    (enc : EuclideanSpace ℝ (Fin q) → Ξ → EuclideanSpace ℝ (Fin p))
    (ghat : Fin B → EuclideanSpace ℝ (Fin p))
    (ξ_batch : Fin B → Ξ)
    (φ : EuclideanSpace ℝ (Fin q)) : ℝ :=
  (B : ℝ)⁻¹ * ∑ i : Fin B, ⟪ghat i, enc φ (ξ_batch i)⟫_ℝ

/-- Adjoint-backpropagated mini-batch parameter gradient (`alg:contextual`, lines 13–14):
`B⁻¹ • ∑ i, (D_φ L_φ(ξ_i))^* (ĝ_i)`. -/
def contextualBatchGrad {p q B : ℕ} {Ξ : Type*}
    (enc : EuclideanSpace ℝ (Fin q) → Ξ → EuclideanSpace ℝ (Fin p))
    (ghat : Fin B → EuclideanSpace ℝ (Fin p))
    (ξ_batch : Fin B → Ξ)
    (φ : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) :=
  (B : ℝ)⁻¹ • ∑ i : Fin B, (fderiv ℝ (fun φ' ↦ enc φ' (ξ_batch i)) φ).adjoint (ghat i)

/-- Exact Fréchet gradient of `contextualBatchLoss` when `φ' ↦ enc φ' (ξ_i)` is differentiable
at `φ` for each batch element `i` (`alg:contextual`, line 14). -/
theorem hasGradientAt_contextualBatchLoss {p q B : ℕ} {Ξ : Type*}
    (enc : EuclideanSpace ℝ (Fin q) → Ξ → EuclideanSpace ℝ (Fin p))
    (ghat : Fin B → EuclideanSpace ℝ (Fin p))
    (ξ_batch : Fin B → Ξ)
    (φ : EuclideanSpace ℝ (Fin q))
    (henc : ∀ i : Fin B, DifferentiableAt ℝ (fun φ' ↦ enc φ' (ξ_batch i)) φ) :
    HasGradientAt (contextualBatchLoss enc ghat ξ_batch)
      (contextualBatchGrad enc ghat ξ_batch φ) φ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum : HasFDerivAt
      (fun φ' : EuclideanSpace ℝ (Fin q) ↦ ∑ i : Fin B, ⟪ghat i, enc φ' (ξ_batch i)⟫_ℝ)
      (∑ i : Fin B, (innerSL ℝ (ghat i)).comp (fderiv ℝ (fun φ' ↦ enc φ' (ξ_batch i)) φ)) φ := by
    have hsum' := HasFDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin B))) ↦
      (innerSL ℝ (ghat i)).hasFDerivAt.comp φ (henc i).hasFDerivAt
    convert hsum' using 1
    ext φ'
    exact (Finset.sum_apply φ' Finset.univ
      (fun i (ψ : EuclideanSpace ℝ (Fin q)) ↦ ⟪ghat i, enc ψ (ξ_batch i)⟫_ℝ)).symm
  have hmul : HasFDerivAt (contextualBatchLoss enc ghat ξ_batch)
      ((B : ℝ)⁻¹ •
        ∑ i : Fin B, (innerSL ℝ (ghat i)).comp (fderiv ℝ (fun φ' ↦ enc φ' (ξ_batch i)) φ)) φ := by
    change HasFDerivAt
      (fun φ' : EuclideanSpace ℝ (Fin q) ↦ (B : ℝ)⁻¹ * ∑ i : Fin B, ⟪ghat i, enc φ' (ξ_batch i)⟫_ℝ)
      _ φ
    exact hsum.const_mul (B : ℝ)⁻¹
  refine hmul.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [contextualBatchGrad, innerSL_apply_apply, smul_apply, sum_apply,
    ContinuousLinearMap.comp_apply]
  change (B : ℝ)⁻¹ * ∑ i : Fin B, ⟪ghat i, (fderiv ℝ (fun φ' ↦ enc φ' (ξ_batch i)) φ) v⟫_ℝ =
    ⟪(B : ℝ)⁻¹ • ∑ i : Fin B, (fderiv ℝ (fun φ' ↦ enc φ' (ξ_batch i)) φ).adjoint (ghat i), v⟫_ℝ
  simp only [inner_smul_left, RCLike.conj_to_real, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]

/-- Contextual score function `s̃(φ, (ξ, u)) = s(enc φ ξ, u)` on joint context-uncertainty
pairs. -/
def contextualPairScore {d p q : ℕ} {Ξ : Type*}
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (enc : EuclideanSpace ℝ (Fin q) → Ξ → EuclideanSpace ℝ (Fin p))
    (φ : EuclideanSpace ℝ (Fin q)) (ξu : Ξ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  s (enc φ ξu.1) ξu.2

/-- Empirical smoothed score CDF of `contextualPairScore` on tuning context-uncertainty pairs
`tune_pairs : Fin n_tune → Ξ × EuclideanSpace ℝ (Fin d)`. -/
def contextualSmoothedScoreCdf {d p q n_tune : ℕ} {Ξ : Type*}
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (enc : EuclideanSpace ℝ (Fin q) → Ξ → EuclideanSpace ℝ (Fin p))
    (Φ : ℝ → ℝ) (ε : ℝ)
    (tune_pairs : Fin n_tune → Ξ × EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin q)) (r : ℝ) : ℝ :=
  (n_tune : ℝ)⁻¹ * ∑ t : Fin n_tune,
    Φ ((r - contextualPairScore s enc φ (tune_pairs t)) / ε)

/-- Evaluation lemma for `contextualSmoothedScoreCdf`. -/
@[simp, grind =]
theorem contextualSmoothedScoreCdf_apply {d p q n_tune : ℕ} {Ξ : Type*}
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (enc : EuclideanSpace ℝ (Fin q) → Ξ → EuclideanSpace ℝ (Fin p))
    (Φ : ℝ → ℝ) (ε : ℝ)
    (tune_pairs : Fin n_tune → Ξ × EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin q)) (r : ℝ) :
    contextualSmoothedScoreCdf s enc Φ ε tune_pairs φ r =
      (n_tune : ℝ)⁻¹ * ∑ t : Fin n_tune,
        Φ ((r - contextualPairScore s enc φ (tune_pairs t)) / ε) :=
  rfl

/-- Empirical smoothed `τ`-quantile radius on contextual tuning pairs (`alg:contextual`,
lines 6–7): `ρ̂_ε(φ) = inf {r : ℝ | τ ≤ contextualSmoothedScoreCdf s enc Φ ε tune_pairs φ r}`. -/
def contextualSmoothedQuantileRadius {d p q n_tune : ℕ} {Ξ : Type*}
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (enc : EuclideanSpace ℝ (Fin q) → Ξ → EuclideanSpace ℝ (Fin p))
    (Φ : ℝ → ℝ) (ε τ : ℝ)
    (tune_pairs : Fin n_tune → Ξ × EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin q)) : ℝ :=
  sInf {r : ℝ | τ ≤ contextualSmoothedScoreCdf s enc Φ ε tune_pairs φ r}

/-- Definitional characterization of `contextualSmoothedQuantileRadius`. -/
theorem contextualSmoothedQuantileRadius_def {d p q n_tune : ℕ} {Ξ : Type*}
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (enc : EuclideanSpace ℝ (Fin q) → Ξ → EuclideanSpace ℝ (Fin p))
    (Φ : ℝ → ℝ) (ε τ : ℝ)
    (tune_pairs : Fin n_tune → Ξ × EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin q)) :
    contextualSmoothedQuantileRadius s enc Φ ε τ tune_pairs φ =
      sInf {r : ℝ | τ ≤ contextualSmoothedScoreCdf s enc Φ ε tune_pairs φ r} :=
  rfl

/-- Shared tuning-set quantile sensitivity estimator (`alg:contextual`, lines 6–7,
`Pre-print-2.tex` line 488): weighted average of `∇_θ s(enc φ ξ_t, u_t)` across tuning pairs
`(ξ_t, u_t)` using smoothing kernel weights at `contextualSmoothedQuantileRadius`. -/
def contextualQuantileSensitivity {d p q n_tune : ℕ} {Ξ : Type*}
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (enc : EuclideanSpace ℝ (Fin q) → Ξ → EuclideanSpace ℝ (Fin p))
    (Φ : ℝ → ℝ) (ε τ : ℝ)
    (tune_pairs : Fin n_tune → Ξ × EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin p) :=
  let ρhat := contextualSmoothedQuantileRadius s enc Φ ε τ tune_pairs φ
  let ω : Fin n_tune → ℝ := fun t ↦
    deriv Φ ((ρhat - contextualPairScore s enc φ (tune_pairs t)) / ε)
  (∑ t : Fin n_tune, ω t)⁻¹ •
    ∑ t : Fin n_tune,
      ω t • gradient (fun θ' ↦ s θ' (tune_pairs t).2) (enc φ (tune_pairs t).1)

/-- Evaluation lemma for `contextualQuantileSensitivity`. -/
@[simp, grind =]
theorem contextualQuantileSensitivity_apply {d p q n_tune : ℕ} {Ξ : Type*}
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (enc : EuclideanSpace ℝ (Fin q) → Ξ → EuclideanSpace ℝ (Fin p))
    (Φ : ℝ → ℝ) (ε τ : ℝ)
    (tune_pairs : Fin n_tune → Ξ × EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin q)) :
    contextualQuantileSensitivity s enc Φ ε τ tune_pairs φ =
      (∑ t : Fin n_tune,
          deriv Φ ((contextualSmoothedQuantileRadius s enc Φ ε τ tune_pairs φ -
            contextualPairScore s enc φ (tune_pairs t)) / ε))⁻¹ •
        ∑ t : Fin n_tune,
          deriv Φ ((contextualSmoothedQuantileRadius s enc Φ ε τ tune_pairs φ -
            contextualPairScore s enc φ (tune_pairs t)) / ε) •
            gradient (fun θ' ↦ s θ' (tune_pairs t).2) (enc φ (tune_pairs t).1) :=
  rfl

/-- Evaluative single step of contextual profiled-gradient training (`alg:contextual`, lines 3–14):
given mini-batch contexts `ξ_batch`, tuning context-uncertainty pairs `tune_pairs`, dual solver
`μStar`, and step size `η`, computes the shared tuning smoothed quantile radius `ρ̂_ε` and shared
quantile sensitivity `contextualQuantileSensitivity`, evaluates per-sample task gradients `ĝ_i`,
and updates `φ - η • contextualBatchGrad enc ghat ξ_batch φ`. -/
def contextualTrainingStep {d p q m n_tune B : ℕ} {Ξ : Type*}
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (enc : EuclideanSpace ℝ (Fin q) → Ξ → EuclideanSpace ℝ (Fin p))
    (Φ : ℝ → ℝ) (ε τ : ℝ)
    (tune_pairs : Fin n_tune → Ξ × EuclideanSpace ℝ (Fin d))
    (ξ_batch : Fin B → Ξ)
    (μStar : EuclideanSpace ℝ (Fin p) → ℝ → Fin m → ℝ)
    (η : ℝ) (φ : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) :=
  let ρhat := contextualSmoothedQuantileRadius s enc Φ ε τ tune_pairs φ
  let qSens := contextualQuantileSensitivity s enc Φ ε τ tune_pairs φ
  let ghat : Fin B → EuclideanSpace ℝ (Fin p) := fun i ↦
    let θi := enc φ (ξ_batch i)
    envelopeShapeGrad C w θi ρhat (μStar θi ρhat) +
      envelopeRadiusGrad C w θi (μStar θi ρhat) • qSens
  φ - η • contextualBatchGrad enc ghat ξ_batch φ

/-- Evaluation lemma for `contextualTrainingStep`. -/
@[simp, grind =]
theorem contextualTrainingStep_apply {d p q m n_tune B : ℕ} {Ξ : Type*}
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (enc : EuclideanSpace ℝ (Fin q) → Ξ → EuclideanSpace ℝ (Fin p))
    (Φ : ℝ → ℝ) (ε τ : ℝ)
    (tune_pairs : Fin n_tune → Ξ × EuclideanSpace ℝ (Fin d))
    (ξ_batch : Fin B → Ξ)
    (μStar : EuclideanSpace ℝ (Fin p) → ℝ → Fin m → ℝ)
    (η : ℝ) (φ : EuclideanSpace ℝ (Fin q)) :
    contextualTrainingStep C w s enc Φ ε τ tune_pairs ξ_batch μStar η φ =
      let ρhat := contextualSmoothedQuantileRadius s enc Φ ε τ tune_pairs φ
      let qSens := contextualQuantileSensitivity s enc Φ ε τ tune_pairs φ
      let ghat : Fin B → EuclideanSpace ℝ (Fin p) := fun i ↦
        let θi := enc φ (ξ_batch i)
        envelopeShapeGrad C w θi ρhat (μStar θi ρhat) +
          envelopeRadiusGrad C w θi (μStar θi ρhat) • qSens
      φ - η • contextualBatchGrad enc ghat ξ_batch φ :=
  rfl

/-- `K`-iteration recursion of contextual profiled-gradient training (`alg:contextual`,
lines 2–15), starting at `φ₀` with mini-batch context schedule `ξ_batches` and step-size
schedule `η`. -/
def contextualTrainingIter {d p q m n_tune B : ℕ} {Ξ : Type*}
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (enc : EuclideanSpace ℝ (Fin q) → Ξ → EuclideanSpace ℝ (Fin p))
    (Φ : ℝ → ℝ) (ε τ : ℝ)
    (tune_pairs : Fin n_tune → Ξ × EuclideanSpace ℝ (Fin d))
    (ξ_batches : ℕ → Fin B → Ξ)
    (μStar : EuclideanSpace ℝ (Fin p) → ℝ → Fin m → ℝ)
    (η : ℕ → ℝ) (K : ℕ) (φ₀ : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) :=
  Nat.rec φ₀
    (fun k φk ↦ contextualTrainingStep C w s enc Φ ε τ tune_pairs (ξ_batches k) μStar (η k) φk)
    K

/-- Zero-iteration base case of `contextualTrainingIter`. -/
@[simp, grind =]
theorem contextualTrainingIter_zero {d p q m n_tune B : ℕ} {Ξ : Type*}
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (enc : EuclideanSpace ℝ (Fin q) → Ξ → EuclideanSpace ℝ (Fin p))
    (Φ : ℝ → ℝ) (ε τ : ℝ)
    (tune_pairs : Fin n_tune → Ξ × EuclideanSpace ℝ (Fin d))
    (ξ_batches : ℕ → Fin B → Ξ)
    (μStar : EuclideanSpace ℝ (Fin p) → ℝ → Fin m → ℝ)
    (η : ℕ → ℝ) (φ₀ : EuclideanSpace ℝ (Fin q)) :
    contextualTrainingIter C w s enc Φ ε τ tune_pairs ξ_batches μStar η 0 φ₀ = φ₀ :=
  rfl

/-- Step recurrence of `contextualTrainingIter`. -/
@[simp, grind =]
theorem contextualTrainingIter_succ {d p q m n_tune B : ℕ} {Ξ : Type*}
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (enc : EuclideanSpace ℝ (Fin q) → Ξ → EuclideanSpace ℝ (Fin p))
    (Φ : ℝ → ℝ) (ε τ : ℝ)
    (tune_pairs : Fin n_tune → Ξ × EuclideanSpace ℝ (Fin d))
    (ξ_batches : ℕ → Fin B → Ξ)
    (μStar : EuclideanSpace ℝ (Fin p) → ℝ → Fin m → ℝ)
    (η : ℕ → ℝ) (K : ℕ) (φ₀ : EuclideanSpace ℝ (Fin q)) :
    contextualTrainingIter C w s enc Φ ε τ tune_pairs ξ_batches μStar η (K + 1) φ₀ =
      contextualTrainingStep C w s enc Φ ε τ tune_pairs (ξ_batches K) μStar (η K)
        (contextualTrainingIter C w s enc Φ ε τ tune_pairs ξ_batches μStar η K φ₀) :=
  rfl

/-- Full output `(φ_K, ρ̂_τ)` of contextual profiled-gradient training followed by split-conformal
radius calibration on held-out context-uncertainty pairs `cal_pairs` (`alg:contextual`,
lines 16–17). -/
def contextualTrainingOutput {d p q m n_tune n_cal B : ℕ} {Ξ : Type*}
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (enc : EuclideanSpace ℝ (Fin q) → Ξ → EuclideanSpace ℝ (Fin p))
    (Φ : ℝ → ℝ) (ε τ : ℝ)
    (tune_pairs : Fin n_tune → Ξ × EuclideanSpace ℝ (Fin d))
    (cal_pairs : Fin n_cal → Ξ × EuclideanSpace ℝ (Fin d))
    (ξ_batches : ℕ → Fin B → Ξ)
    (μStar : EuclideanSpace ℝ (Fin p) → ℝ → Fin m → ℝ)
    (η : ℕ → ℝ) (K : ℕ) (φ₀ : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin q) × ℝ :=
  let φK := contextualTrainingIter C w s enc Φ ε τ tune_pairs ξ_batches μStar η K φ₀
  (φK, conformalRadius (fun i : Fin n_cal ↦ contextualPairScore s enc φK (cal_pairs i)) τ)

/-- First projection of `contextualTrainingOutput`. -/
@[simp, grind =]
theorem contextualTrainingOutput_fst {d p q m n_tune n_cal B : ℕ} {Ξ : Type*}
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (enc : EuclideanSpace ℝ (Fin q) → Ξ → EuclideanSpace ℝ (Fin p))
    (Φ : ℝ → ℝ) (ε τ : ℝ)
    (tune_pairs : Fin n_tune → Ξ × EuclideanSpace ℝ (Fin d))
    (cal_pairs : Fin n_cal → Ξ × EuclideanSpace ℝ (Fin d))
    (ξ_batches : ℕ → Fin B → Ξ)
    (μStar : EuclideanSpace ℝ (Fin p) → ℝ → Fin m → ℝ)
    (η : ℕ → ℝ) (K : ℕ) (φ₀ : EuclideanSpace ℝ (Fin q)) :
    (contextualTrainingOutput C w s enc Φ ε τ tune_pairs cal_pairs ξ_batches μStar η K φ₀).1 =
      contextualTrainingIter C w s enc Φ ε τ tune_pairs ξ_batches μStar η K φ₀ :=
  rfl

/-- Second projection of `contextualTrainingOutput`. -/
@[simp, grind =]
theorem contextualTrainingOutput_snd {d p q m n_tune n_cal B : ℕ} {Ξ : Type*}
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (enc : EuclideanSpace ℝ (Fin q) → Ξ → EuclideanSpace ℝ (Fin p))
    (Φ : ℝ → ℝ) (ε τ : ℝ)
    (tune_pairs : Fin n_tune → Ξ × EuclideanSpace ℝ (Fin d))
    (cal_pairs : Fin n_cal → Ξ × EuclideanSpace ℝ (Fin d))
    (ξ_batches : ℕ → Fin B → Ξ)
    (μStar : EuclideanSpace ℝ (Fin p) → ℝ → Fin m → ℝ)
    (η : ℕ → ℝ) (K : ℕ) (φ₀ : EuclideanSpace ℝ (Fin q)) :
    (contextualTrainingOutput C w s enc Φ ε τ tune_pairs cal_pairs ξ_batches μStar η K φ₀).2 =
      conformalRadius
        (fun i : Fin n_cal ↦
          contextualPairScore s enc
            (contextualTrainingIter C w s enc Φ ε τ tune_pairs ξ_batches μStar η K φ₀)
            (cal_pairs i)) τ :=
  rfl

/-- Borel measurability of `contextualSmoothedQuantileRadius` jointly in `(tune_pairs, φ)`. -/
theorem measurable_contextualSmoothedQuantileRadius_prod {d p q n_tune : ℕ}
    {Ξ : Type*} [MeasurableSpace Ξ] (hn : 0 < n_tune)
    {s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {enc : EuclideanSpace ℝ (Fin q) → Ξ → EuclideanSpace ℝ (Fin p)}
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) {ε τ : ℝ} (hε : 0 < ε) (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hs_meas : Measurable (Function.uncurry s))
    (henc_meas : Measurable (Function.uncurry enc)) :
    Measurable (fun qp :
        (Fin n_tune → Ξ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin q) ↦
      contextualSmoothedQuantileRadius s enc Φ ε τ qp.1 qp.2) := by
  refine measurable_of_Iic fun r₀ ↦ ?_
  have h_eq :
      {qp : (Fin n_tune → Ξ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin q) |
        contextualSmoothedQuantileRadius s enc Φ ε τ qp.1 qp.2 ≤ r₀} =
      {qp : (Fin n_tune → Ξ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin q) |
        τ ≤ contextualSmoothedScoreCdf s enc Φ ε qp.1 qp.2 r₀} := by
    ext ⟨tp, φ⟩
    simp only [Set.mem_ofPred_eq]
    have hmono : ∀ {r₁ r₂ : ℝ}, r₁ ≤ r₂ →
        contextualSmoothedScoreCdf s enc Φ ε tp φ r₁ ≤
          contextualSmoothedScoreCdf s enc Φ ε tp φ r₂ := fun hr ↦
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦
        hΦ.monotone (div_le_div_of_nonneg_right (sub_le_sub_right hr _) hε.le)) (by positivity)
    have hnonempty :
        {r : ℝ | τ ≤ contextualSmoothedScoreCdf s enc Φ ε tp φ r}.Nonempty := by
      have h1 : (1 : ℝ) = (n_tune : ℝ)⁻¹ * ∑ _ : Fin n_tune, (1 : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        exact (inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn.ne')).symm
      have h_tendsto :
          Tendsto (fun r : ℝ ↦ contextualSmoothedScoreCdf s enc Φ ε tp φ r) atTop (𝓝 1) := by
        rw [h1]
        exact tendsto_const_nhds.mul (tendsto_finset_sum' Finset.univ fun t _ ↦
          hΦ.tendsto_atTop.comp
            ((tendsto_id.atTop_add (tendsto_const_nhds
              (x := -contextualPairScore s enc φ (tp t)))).atTop_div_const hε))
      obtain ⟨R, hR⟩ := eventually_atTop.1 (h_tendsto (Ioi_mem_nhds hτ₁))
      exact ⟨R, (hR R le_rfl).le⟩
    have hbdd :
        BddBelow {r : ℝ | τ ≤ contextualSmoothedScoreCdf s enc Φ ε tp φ r} := by
      have h_tendsto :
          Tendsto (fun r : ℝ ↦ contextualSmoothedScoreCdf s enc Φ ε tp φ r) atBot (𝓝 0) := by
        rw [show (0 : ℝ) = (n_tune : ℝ)⁻¹ * ∑ _ : Fin n_tune, (0 : ℝ) by simp]
        exact tendsto_const_nhds.mul (tendsto_finset_sum' Finset.univ fun t _ ↦
          hΦ.tendsto_atBot.comp
            ((tendsto_id.atBot_add (tendsto_const_nhds
              (x := -contextualPairScore s enc φ (tp t)))).atBot_div_const hε))
      obtain ⟨L, hL⟩ := eventually_atBot.1 (h_tendsto (Iio_mem_nhds hτ₀))
      refine ⟨L, fun r hr ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      have hL_lt : contextualSmoothedScoreCdf s enc Φ ε tp φ L < τ := hL L le_rfl
      have h_mono := hmono hlt.le
      change τ ≤ contextualSmoothedScoreCdf s enc Φ ε tp φ r at hr
      linarith
    have hcont : Continuous (fun r : ℝ ↦ contextualSmoothedScoreCdf s enc Φ ε tp φ r) :=
      continuous_const.mul (continuous_finset_sum' Finset.univ fun _ _ ↦
        hΦ.continuous.comp ((continuous_id.sub continuous_const).div_const ε))
    refine ⟨fun hle ↦ ?_, fun hq ↦ csInf_le hbdd hq⟩
    exact (apply_sInf_eq_of_continuous hnonempty hbdd hcont.continuousAt).ge.trans (hmono hle)
  change MeasurableSet
    {qp : (Fin n_tune → Ξ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin q) |
      contextualSmoothedQuantileRadius s enc Φ ε τ qp.1 qp.2 ≤ r₀}
  rw [h_eq]
  refine measurableSet_le measurable_const (measurable_const.mul
    (Finset.measurable_sum Finset.univ fun t _ ↦ hΦ.continuous.measurable.comp
      ((measurable_const.sub ?_).div_const ε)))
  exact hs_meas.comp ((henc_meas.comp (measurable_snd.prodMk
    (measurable_fst.comp ((measurable_pi_apply t).comp measurable_fst)))).prodMk
    (measurable_snd.comp ((measurable_pi_apply t).comp measurable_fst)))

private lemma measurable_fderiv_adjoint {α Ξ : Type*} [MeasurableSpace α] [MeasurableSpace Ξ]
    {p q : ℕ} {enc : EuclideanSpace ℝ (Fin q) → Ξ → EuclideanSpace ℝ (Fin p)}
    (henc_meas : Measurable (Function.uncurry enc))
    (henc_diff : ∀ ξ, Differentiable ℝ (fun φ' ↦ enc φ' ξ))
    {φ : α → EuclideanSpace ℝ (Fin q)} (hφ : Measurable φ)
    {ξ : α → Ξ} (hξ : Measurable ξ)
    {g : α → EuclideanSpace ℝ (Fin p)} (hg : Measurable g) :
    Measurable (fun x ↦ (fderiv ℝ (fun φ' ↦ enc φ' (ξ x)) (φ x)).adjoint (g x)) := by
  let e : Fin q → EuclideanSpace ℝ (Fin q) := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  have he_norm : ∀ j : Fin q, ‖e j‖ = 1 := fun j ↦ by simp [e]
  have h_dir : ∀ j : Fin q, Measurable (fun x : α ↦
      fderiv ℝ (fun φ' ↦ enc φ' (ξ x)) (φ x) (e j)) := by
    intro j
    let seq : ℕ → α → EuclideanSpace ℝ (Fin p) := fun k x ↦
      ((k : ℝ) + 1) • (enc (φ x + ((k : ℝ) + 1)⁻¹ • e j) (ξ x) - enc (φ x) (ξ x))
    have hseq_meas : ∀ k : ℕ, Measurable (seq k) := fun k ↦
      measurable_euclid_smul measurable_const
        ((henc_meas.comp ((hφ.add measurable_const).prodMk hξ)).sub
          (henc_meas.comp (hφ.prodMk hξ)))
    refine measurable_of_tendsto_metrizable hseq_meas (tendsto_pi_nhds.2 fun x ↦ ?_)
    rw [Metric.tendsto_nhds]
    intro eps heps
    have hL := Metric.tendsto_nhds.1
      (hasFDerivAt_iff_tendsto.1 (henc_diff (ξ x) (φ x)).hasFDerivAt) eps heps
    rw [Metric.eventually_nhds_iff] at hL
    obtain ⟨δ, hδ_pos, hδ⟩ := hL
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine Filter.eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩
    set t : ℝ := ((k : ℝ) + 1)⁻¹
    have ht_pos : 0 < t := by positivity
    have ht_lt : t < δ := by
      have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk
      have h1 : 1 / δ < (k : ℝ) + 1 := hN.trans_le (by linarith)
      have h2 : 1 < ((k : ℝ) + 1) * δ := (div_lt_iff₀ hδ_pos).1 h1
      rw [show t = ((k : ℝ) + 1)⁻¹ from rfl, inv_eq_one_div, div_lt_iff₀ (by positivity)]
      linarith
    let y : EuclideanSpace ℝ (Fin q) := φ x + t • e j
    have hy_sub : y - φ x = t • e j := by simp [y]
    have hy_dist : dist y (φ x) < δ := by
      rw [dist_eq_norm, hy_sub, norm_smul, Real.norm_of_nonneg ht_pos.le, he_norm j, mul_one]
      exact ht_lt
    have hbound := hδ hy_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.2 (norm_nonneg _))
      (norm_nonneg _)), hy_sub, norm_smul, Real.norm_of_nonneg ht_pos.le, he_norm j,
      mul_one] at hbound
    rw [dist_eq_norm]
    have hdiff_eq : seq k x - fderiv ℝ (fun φ' ↦ enc φ' (ξ x)) (φ x) (e j) =
        t⁻¹ • (enc y (ξ x) - enc (φ x) (ξ x) -
          fderiv ℝ (fun φ' ↦ enc φ' (ξ x)) (φ x) (t • e j)) := by
      have ht_inv : ((k : ℝ) + 1) = t⁻¹ := by simp [t]
      have hseq_eq : seq k x = t⁻¹ • (enc y (ξ x) - enc (φ x) (ξ x)) := by
        dsimp only [seq]
        rw [show ((k : ℝ) + 1)⁻¹ = t from rfl, ht_inv]
      rw [hseq_eq, map_smul]
      symm
      rw [smul_sub, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
    rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_pos.2 ht_pos).le]
    exact hbound
  have h_adj_eq : (fun x : α ↦ (fderiv ℝ (fun φ' ↦ enc φ' (ξ x)) (φ x)).adjoint (g x)) =
      fun x : α ↦ WithLp.toLp 2 (fun j : Fin q ↦
        ⟪fderiv ℝ (fun φ' ↦ enc φ' (ξ x)) (φ x) (e j), g x⟫_ℝ) := by
    ext x j
    have h1 : ((fderiv ℝ (fun φ' ↦ enc φ' (ξ x)) (φ x)).adjoint (g x)).ofLp j =
        ⟪e j, (fderiv ℝ (fun φ' ↦ enc φ' (ξ x)) (φ x)).adjoint (g x)⟫_ℝ := by
      simp [e, EuclideanSpace.inner_single_left]
    rw [h1, ContinuousLinearMap.adjoint_inner_right]
  rw [h_adj_eq]
  exact (WithLp.measurable_toLp 2 (Fin q → ℝ)).comp (Measurable.of_eval fun j ↦
    continuous_inner.measurable.comp ((h_dir j).prodMk hg))

private lemma measurable_contextualBatchGrad {α Ξ : Type*} [MeasurableSpace α] [MeasurableSpace Ξ]
    {p q B : ℕ} {enc : EuclideanSpace ℝ (Fin q) → Ξ → EuclideanSpace ℝ (Fin p)}
    (henc_meas : Measurable (Function.uncurry enc))
    (henc_diff : ∀ ξ, Differentiable ℝ (fun φ' ↦ enc φ' ξ))
    {ghat : α → Fin B → EuclideanSpace ℝ (Fin p)}
    (hghat : ∀ i, Measurable (fun x ↦ ghat x i))
    {ξ_batch : α → Fin B → Ξ} (hbatch : ∀ i, Measurable (fun x ↦ ξ_batch x i))
    {φ : α → EuclideanSpace ℝ (Fin q)} (hφ : Measurable φ) :
    Measurable (fun x ↦ contextualBatchGrad enc (ghat x) (ξ_batch x) (φ x)) := by
  simp only [contextualBatchGrad]
  exact measurable_euclid_smul measurable_const
    (measurable_euclid_sum Finset.univ _ fun i _ ↦
      measurable_fderiv_adjoint henc_meas henc_diff hφ (hbatch i) (hghat i))

private lemma measurable_contextualQuantileSensitivity {α Ξ : Type*}
    [MeasurableSpace α] [MeasurableSpace Ξ] {d p q n_tune : ℕ} (hn : 0 < n_tune)
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (enc : EuclideanSpace ℝ (Fin q) → Ξ → EuclideanSpace ℝ (Fin p))
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) {ε τ : ℝ} (hε : 0 < ε) (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hs_meas : Measurable (Function.uncurry s))
    (hs_grad_meas : Measurable (fun r : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) ↦
      gradient (fun θ' ↦ s θ' r.2) r.1))
    (henc_meas : Measurable (Function.uncurry enc))
    {tp : α → Fin n_tune → Ξ × EuclideanSpace ℝ (Fin d)} (htp : Measurable tp)
    {φ : α → EuclideanSpace ℝ (Fin q)} (hφ : Measurable φ) :
    Measurable (fun x ↦ contextualQuantileSensitivity s enc Φ ε τ (tp x) (φ x)) := by
  have hρ := (measurable_contextualSmoothedQuantileRadius_prod hn hΦ hε hτ₀ hτ₁
    hs_meas henc_meas).comp (htp.prodMk hφ)
  have hφ_meas := hΦ.uniformContinuous_deriv.continuous.measurable
  have h_tune_ξ : ∀ t : Fin n_tune, Measurable fun x ↦ (tp x t).1 :=
    fun t ↦ measurable_fst.comp ((measurable_pi_apply t).comp htp)
  have h_tune_u : ∀ t : Fin n_tune, Measurable fun x ↦ (tp x t).2 :=
    fun t ↦ measurable_snd.comp ((measurable_pi_apply t).comp htp)
  have h_enc_tune : ∀ t : Fin n_tune, Measurable fun x ↦ enc (φ x) (tp x t).1 :=
    fun t ↦ henc_meas.comp (hφ.prodMk (h_tune_ξ t))
  have h_score_tune : ∀ t : Fin n_tune,
      Measurable fun x ↦ contextualPairScore s enc (φ x) (tp x t) :=
    fun t ↦ hs_meas.comp ((h_enc_tune t).prodMk (h_tune_u t))
  have h_wt_tune : ∀ t : Fin n_tune, Measurable fun x ↦
      deriv Φ ((contextualSmoothedQuantileRadius s enc Φ ε τ (tp x) (φ x) -
        contextualPairScore s enc (φ x) (tp x t)) / ε) :=
    fun t ↦ hφ_meas.comp ((hρ.sub (h_score_tune t)).div_const ε)
  simp only [contextualQuantileSensitivity_apply]
  refine measurable_euclid_smul (Finset.measurable_sum Finset.univ fun t _ ↦ h_wt_tune t).inv ?_
  exact measurable_euclid_sum Finset.univ _ fun t _ ↦
    measurable_euclid_smul (h_wt_tune t)
      (hs_grad_meas.comp ((h_enc_tune t).prodMk (h_tune_u t)))

private lemma measurable_contextualTrainingStep {α_train : Type*} [MeasurableSpace α_train]
    {d p q m n_tune B : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (hn : 0 < n_tune)
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (enc : EuclideanSpace ℝ (Fin q) → Ξ → EuclideanSpace ℝ (Fin p))
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) {ε τ : ℝ} (hε : 0 < ε) (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hs_meas : Measurable (Function.uncurry s))
    (hs_grad_meas : Measurable (fun r : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) ↦
      gradient (fun θ' ↦ s θ' r.2) r.1))
    (hσ1_meas : ∀ j : Fin m, Measurable
      (fun θ : EuclideanSpace ℝ (Fin p) ↦ Convex.supportFun (uncertaintySet (C θ) 1) (w j)))
    (hσ_grad_meas : ∀ j : Fin m, Measurable
      (fun r : EuclideanSpace ℝ (Fin p) × ℝ ↦
        gradient (fun θ' ↦ Convex.supportFun (uncertaintySet (C θ') r.2) (w j)) r.1))
    {μStar : EuclideanSpace ℝ (Fin p) → ℝ → Fin m → ℝ}
    (hμ : Measurable (Function.uncurry μStar))
    (henc_meas : Measurable (Function.uncurry enc))
    (henc_diff : ∀ ξ, Differentiable ℝ (fun φ' ↦ enc φ' ξ))
    {ξ_batch : α_train → Fin B → Ξ} (h_batch : Measurable ξ_batch)
    {f_prev : α_train × (Fin n_tune → Ξ × EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin q)}
    (hf_prev : Measurable f_prev) (η : ℝ) :
    Measurable (fun D : α_train × (Fin n_tune → Ξ × EuclideanSpace ℝ (Fin d)) ↦
      contextualTrainingStep C w s enc Φ ε τ D.2 (ξ_batch D.1) μStar η (f_prev D)) := by
  have h_ρ := (measurable_contextualSmoothedQuantileRadius_prod hn hΦ hε hτ₀ hτ₁
    hs_meas henc_meas).comp (measurable_snd.prodMk hf_prev)
  dsimp only [Function.comp_def] at h_ρ
  have h_qSens :
      Measurable fun D : α_train × (Fin n_tune → Ξ × EuclideanSpace ℝ (Fin d)) ↦
        contextualQuantileSensitivity s enc Φ ε τ D.2 (f_prev D) :=
    measurable_contextualQuantileSensitivity hn s enc hΦ hε hτ₀ hτ₁ hs_meas hs_grad_meas
      henc_meas measurable_snd hf_prev
  have h_batch_i : ∀ i : Fin B,
      Measurable fun D : α_train × (Fin n_tune → Ξ × EuclideanSpace ℝ (Fin d)) ↦
        ξ_batch D.1 i :=
    fun i ↦ (measurable_pi_apply i).comp (h_batch.comp measurable_fst)
  let ghat : α_train × (Fin n_tune → Ξ × EuclideanSpace ℝ (Fin d)) →
      Fin B → EuclideanSpace ℝ (Fin p) := fun D i ↦
    let θi := enc (f_prev D) (ξ_batch D.1 i)
    let ρhat := contextualSmoothedQuantileRadius s enc Φ ε τ D.2 (f_prev D)
    envelopeShapeGrad C w θi ρhat (μStar θi ρhat) +
      envelopeRadiusGrad C w θi (μStar θi ρhat) •
        contextualQuantileSensitivity s enc Φ ε τ D.2 (f_prev D)
  have h_ghat : ∀ i : Fin B, Measurable fun D ↦ ghat D i := by
    intro i
    dsimp only [ghat]
    have h_θi := henc_meas.comp (hf_prev.prodMk (h_batch_i i))
    have h_θρ := h_θi.prodMk h_ρ
    have h_μ := hμ.comp h_θρ
    refine Measurable.add ?_ (measurable_euclid_smul ?_ h_qSens)
    · simp only [envelopeShapeGrad_apply]
      exact measurable_euclid_sum Finset.univ _ fun j _ ↦
        measurable_euclid_smul ((measurable_pi_apply j).comp h_μ) ((hσ_grad_meas j).comp h_θρ)
    · simp only [envelopeRadiusGrad_apply]
      exact Finset.measurable_sum Finset.univ fun j _ ↦
        ((measurable_pi_apply j).comp h_μ).mul ((hσ1_meas j).comp h_θi)
  have h_eq :
      (fun D : α_train × (Fin n_tune → Ξ × EuclideanSpace ℝ (Fin d)) ↦
        contextualTrainingStep C w s enc Φ ε τ D.2 (ξ_batch D.1) μStar η (f_prev D)) =
      (fun D ↦ f_prev D - η • contextualBatchGrad enc (ghat D) (ξ_batch D.1) (f_prev D)) := by
    funext D
    simp only [contextualTrainingStep_apply]
    rfl
  rw [h_eq]
  exact hf_prev.sub (measurable_euclid_smul measurable_const
    (measurable_contextualBatchGrad henc_meas henc_diff h_ghat h_batch_i hf_prev))

/-- Borel measurability of `contextualTrainingIter` with respect to `(D_train, D_tune)` when
`φ₀`, the mini-batch schedule `batches`, the dual solver `μStar`, the score and support-function
gradients, and the differentiable encoder `enc` are measurable. -/
theorem measurable_contextualTrainingIter {α_train : Type*} [MeasurableSpace α_train]
    {d p q m n_tune B : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (hn : 0 < n_tune)
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (enc : EuclideanSpace ℝ (Fin q) → Ξ → EuclideanSpace ℝ (Fin p))
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) {ε τ : ℝ} (hε : 0 < ε) (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hs_meas : Measurable (Function.uncurry s))
    (hs_grad_meas : Measurable (fun r : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) ↦
      gradient (fun θ' ↦ s θ' r.2) r.1))
    (hσ1_meas : ∀ j : Fin m, Measurable
      (fun θ : EuclideanSpace ℝ (Fin p) ↦ Convex.supportFun (uncertaintySet (C θ) 1) (w j)))
    (hσ_grad_meas : ∀ j : Fin m, Measurable
      (fun r : EuclideanSpace ℝ (Fin p) × ℝ ↦
        gradient (fun θ' ↦ Convex.supportFun (uncertaintySet (C θ') r.2) (w j)) r.1))
    {μStar : EuclideanSpace ℝ (Fin p) → ℝ → Fin m → ℝ}
    (hμ : Measurable (Function.uncurry μStar))
    (henc_meas : Measurable (Function.uncurry enc))
    (henc_diff : ∀ ξ, Differentiable ℝ (fun φ' ↦ enc φ' ξ))
    {batches : α_train → ℕ → Fin B → Ξ} (hbatches : ∀ k, Measurable (fun a ↦ batches a k))
    {φ₀ : α_train → EuclideanSpace ℝ (Fin q)} (hφ₀ : Measurable φ₀)
    (η : ℕ → ℝ) (K : ℕ) :
    Measurable (fun D : α_train × (Fin n_tune → Ξ × EuclideanSpace ℝ (Fin d)) ↦
      contextualTrainingIter C w s enc Φ ε τ D.2 (batches D.1) μStar η K (φ₀ D.1)) := by
  induction K with
  | zero => exact hφ₀.comp measurable_fst
  | succ k ih =>
    simpa only [contextualTrainingIter_succ] using
      measurable_contextualTrainingStep hn C w s enc hΦ hε hτ₀ hτ₁ hs_meas hs_grad_meas
        hσ1_meas hσ_grad_meas hμ henc_meas henc_diff (hbatches k) ih (η k)

/-- Helper set for joint contextual calibration coverage in
`contextualTraining_marginal_coverage`. -/
private def contextualCovEvent {d p q n_cal : ℕ} {Ξ : Type*}
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (enc : EuclideanSpace ℝ (Fin q) → Ξ → EuclideanSpace ℝ (Fin p))
    (τ : ℝ) :
    Set (EuclideanSpace ℝ (Fin q) × (Fin (n_cal + 1) → Ξ × EuclideanSpace ℝ (Fin d))) :=
  {pz | contextualPairScore s enc pz.1 (pz.2 (Fin.last n_cal)) ≤
    conformalRadius (fun i : Fin n_cal ↦ contextualPairScore s enc pz.1 (pz.2 i.castSucc)) τ}

private lemma mem_contextualCovEvent_iff {d p q n_cal : ℕ} {Ξ : Type*}
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (enc : EuclideanSpace ℝ (Fin q) → Ξ → EuclideanSpace ℝ (Fin p))
    (τ : ℝ)
    (pz : EuclideanSpace ℝ (Fin q) × (Fin (n_cal + 1) → Ξ × EuclideanSpace ℝ (Fin d))) :
    pz ∈ contextualCovEvent s enc τ ↔
      contextualPairScore s enc pz.1 (pz.2 (Fin.last n_cal)) ≤
        conformalRadius (fun i : Fin n_cal ↦ contextualPairScore s enc pz.1 (pz.2 i.castSucc)) τ :=
  Iff.rfl

private lemma prod_measure_lower_bound_of_indep {Ω Θ Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ] [MeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Θ) (hX : Measurable X)
    (W : Ω → Y) (hW : Measurable W)
    (h_indep : ProbabilityTheory.IndepFun X W μ)
    (E : Set (Θ × Y)) (hE : MeasurableSet E)
    {τ : ℝ} (h_fiber : ∀ θ : Θ, ENNReal.ofReal τ ≤ (μ.map W) (Prod.mk θ ⁻¹' E)) :
    τ ≤ μ.real ((fun ω ↦ (X ω, W ω)) ⁻¹' E) := by
  have h_isProb_X : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have h_joint : μ.map (fun ω ↦ (X ω, W ω)) = (μ.map X).prod (μ.map W) :=
    h_indep.map_prod_eq_prod_map_map hX.aemeasurable hW.aemeasurable
  have h_prod : ENNReal.ofReal τ ≤ ((μ.map X).prod (μ.map W)) E := by
    rw [Measure.prod_apply hE]
    have hconst : ENNReal.ofReal τ = ∫⁻ _, ENNReal.ofReal τ ∂(μ.map X) := by simp
    rw [hconst]
    exact lintegral_mono h_fiber
  have h_meas_eq : μ ((fun ω ↦ (X ω, W ω)) ⁻¹' E) = ((μ.map X).prod (μ.map W)) E := by
    rw [← Measure.map_apply (hX.prodMk hW) hE, h_joint]
  rw [measureReal_def, h_meas_eq]
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp h_prod

/-- **Marginal conformal coverage guarantee for contextual training (`alg:contextual`, line 16)**:
when `(D_train, D_tune)` is independent of the exchangeable calibration-and-test sequence of
context-uncertainty pairs `Z : Fin (n_cal + 1) → Ω → Ξ × EuclideanSpace ℝ (Fin d)` and
`Nat.ceil ((n_cal + 1 : ℝ) * τ) ≤ n_cal`, calibrating `ρ̂_τ` on `Z` yields marginal coverage at
least `τ` over the joint distribution of `(ξ_new, U_new)`. -/
theorem contextualTraining_marginal_coverage
    {Ω α_train α_tune Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α_train] [MeasurableSpace α_tune] [MeasurableSpace Ξ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d p q n_cal : ℕ}
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hs_gauge : ∀ θ u, s θ u = unitGauge (C θ) u)
    (hs_nonneg : ∀ θ u, 0 ≤ s θ u)
    (hs_meas : Measurable (Function.uncurry s))
    (enc : EuclideanSpace ℝ (Fin q) → Ξ → EuclideanSpace ℝ (Fin p))
    (henc_meas : Measurable (Function.uncurry enc))
    (D_train : Ω → α_train) (h_train : Measurable D_train)
    (D_tune : Ω → α_tune) (h_tune : Measurable D_tune)
    (φhat : α_train × α_tune → EuclideanSpace ℝ (Fin q)) (hφhat : Measurable φhat)
    (Z : Fin (n_cal + 1) → Ω → Ξ × EuclideanSpace ℝ (Fin d))
    (hZ : TauCeti.Probability.ExchangeableFamily μ Z) (hZ_meas : ∀ i, Measurable (Z i))
    (h_indep : ProbabilityTheory.IndepFun
      (fun ω ↦ (D_train ω, D_tune ω)) (fun ω (i : Fin (n_cal + 1)) ↦ Z i ω) μ)
    {τ : ℝ} (hτ : 0 < τ) (hn_cal : Nat.ceil ((n_cal + 1 : ℝ) * τ) ≤ n_cal) :
    τ ≤ μ.real {ω |
      let φ := φhat (D_train ω, D_tune ω)
      let ρhat := conformalRadius
        (fun i : Fin n_cal ↦ contextualPairScore s enc φ (Z i.castSucc ω)) τ
      (Z (Fin.last n_cal) ω).2 ∈ uncertaintySet (C (enc φ (Z (Fin.last n_cal) ω).1)) ρhat} := by
  have h_score_meas : ∀ j : Fin (n_cal + 1),
      Measurable fun pz : EuclideanSpace ℝ (Fin q) ×
        (Fin (n_cal + 1) → Ξ × EuclideanSpace ℝ (Fin d)) ↦
        contextualPairScore s enc pz.1 (pz.2 j) := fun j ↦
    hs_meas.comp ((henc_meas.comp (measurable_fst.prodMk
      (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)))).prodMk
      (measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd)))
  have hZ_pi : Measurable fun ω (i : Fin (n_cal + 1)) ↦ Z i ω := Measurable.of_eval hZ_meas
  let φ_rv : Ω → EuclideanSpace ℝ (Fin q) := fun ω ↦ φhat (D_train ω, D_tune ω)
  have hφ_rv : Measurable φ_rv := hφhat.comp (h_train.prodMk h_tune)
  have h_indep_φ : ProbabilityTheory.IndepFun φ_rv (fun ω (i : Fin (n_cal + 1)) ↦ Z i ω) μ := by
    rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul] at h_indep ⊢
    intro A B hA hB
    exact h_indep (φhat ⁻¹' A) B (hφhat hA) hB
  let f_scores : Fin n_cal → EuclideanSpace ℝ (Fin q) ×
      (Fin (n_cal + 1) → Ξ × EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun i pz ↦ contextualPairScore s enc pz.1 (pz.2 i.castSucc)
  have h_rad : Measurable fun pz ↦ conformalRadius (fun i ↦ f_scores i pz) τ :=
    measurable_conformalRadius f_scores (fun i ↦ h_score_meas i.castSucc) hτ hn_cal
  have hE : MeasurableSet (contextualCovEvent s enc τ) :=
    measurableSet_le (h_score_meas (Fin.last n_cal)) h_rad
  have h_fiber : ∀ φ : EuclideanSpace ℝ (Fin q),
      ENNReal.ofReal τ ≤
        (μ.map fun ω (i : Fin (n_cal + 1)) ↦ Z i ω) (Prod.mk φ ⁻¹' contextualCovEvent s enc τ) := by
    intro φ
    have h_pair_meas : Measurable (contextualPairScore s enc φ) :=
      hs_meas.comp ((henc_meas.comp (measurable_const.prodMk measurable_fst)).prodMk
        measurable_snd)
    let U1 : Fin (n_cal + 1) → Ω → EuclideanSpace ℝ (Fin 1) :=
      fun i ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ contextualPairScore s enc φ (Z i ω))
    have hU1_meas : ∀ i, Measurable (U1 i) := fun i ↦
      (WithLp.measurable_toLp 2 (Fin 1 → ℝ)).comp
        (Measurable.of_eval fun _ ↦ h_pair_meas.comp (hZ_meas i))
    have h_exch_s : TauCeti.Probability.ExchangeableFamily μ U1 := by
      refine TauCeti.Probability.ExchangeableFamily.intro fun m k l hk hl ↦ ?_
      rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.blockLaw_def]
      have hmap : ∀ g : Fin m → Fin (n_cal + 1),
          μ.map (fun ω (i : Fin m) ↦ U1 (g i) ω) =
            (TauCeti.Probability.blockLaw μ Z g).map
              (fun y (i : Fin m) ↦
                WithLp.toLp 2 (fun _ : Fin 1 ↦ contextualPairScore s enc φ (y i))) := by
        intro g
        rw [TauCeti.Probability.blockLaw_def, Measure.map_map]
        · rfl
        · exact Measurable.of_eval fun i ↦
            (WithLp.measurable_toLp 2 (Fin 1 → ℝ)).comp
              (Measurable.of_eval fun _ ↦ h_pair_meas.comp (measurable_pi_apply i))
        · exact Measurable.of_eval fun i ↦ hZ_meas (g i)
      rw [hmap k, hmap l, hZ.blockLaw_eq k l hk hl]
    have hfix := conformal_calibration_fixed μ U1 h_exch_s hU1_meas
      (fun v : EuclideanSpace ℝ (Fin 1) ↦ |v.ofLp 0|) (fun _ ↦ abs_nonneg _)
      (((measurable_pi_apply (0 : Fin 1)).comp
        (WithLp.measurable_ofLp 2 (Fin 1 → ℝ))).norm) hτ hn_cal
    have hset_eq :
        {ω | contextualPairScore s enc φ (Z (Fin.last n_cal) ω) ≤
          conformalRadius
            (fun i : Fin n_cal ↦ contextualPairScore s enc φ (Z i.castSucc ω)) τ} =
        {ω | |(U1 (Fin.last n_cal) ω).ofLp 0| ≤
          conformalRadius (fun i : Fin n_cal ↦ |(U1 i.castSucc ω).ofLp 0|) τ} := by
      ext ω
      have hval : ∀ j : Fin (n_cal + 1), |(U1 j ω).ofLp 0| = contextualPairScore s enc φ (Z j ω) :=
        fun j ↦ abs_of_nonneg (hs_nonneg _ _)
      simp only [Set.mem_ofPred_eq, hval]
    have hfix' : τ ≤ μ.real {ω | contextualPairScore s enc φ (Z (Fin.last n_cal) ω) ≤
        conformalRadius
          (fun i : Fin n_cal ↦ contextualPairScore s enc φ (Z i.castSucc ω)) τ} := by
      rw [hset_eq]
      exact hfix
    have h_pre_eq :
        (μ.map fun ω (i : Fin (n_cal + 1)) ↦ Z i ω) (Prod.mk φ ⁻¹' contextualCovEvent s enc τ) =
          μ {ω | contextualPairScore s enc φ (Z (Fin.last n_cal) ω) ≤
            conformalRadius
              (fun i : Fin n_cal ↦ contextualPairScore s enc φ (Z i.castSucc ω)) τ} := by
      rw [Measure.map_apply hZ_pi (measurable_prodMk_left hE)]
      congr 1
    rw [h_pre_eq]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr hfix'
  have h_bound := prod_measure_lower_bound_of_indep μ φ_rv hφ_rv
    (fun ω (i : Fin (n_cal + 1)) ↦ Z i ω) hZ_pi h_indep_φ (contextualCovEvent s enc τ) hE h_fiber
  have hpre : (fun ω ↦ (φ_rv ω, fun i : Fin (n_cal + 1) ↦ Z i ω)) ⁻¹'
      contextualCovEvent s enc τ =
      {ω |
        let φ := φhat (D_train ω, D_tune ω)
        let ρhat := conformalRadius
          (fun i : Fin n_cal ↦ contextualPairScore s enc φ (Z i.castSucc ω)) τ
        (Z (Fin.last n_cal) ω).2 ∈ uncertaintySet (C (enc φ (Z (Fin.last n_cal) ω).1)) ρhat} := by
    ext ω
    simp only [Set.mem_preimage, mem_contextualCovEvent_iff, Set.mem_ofPred_eq, φ_rv,
      mem_uncertaintySet_iff, ← hs_gauge, contextualPairScore]
  rwa [hpre] at h_bound

/-- **End-to-end marginal coverage guarantee for `contextualTrainingOutput` (`alg:contextual`)**:
when `(D_train, D_tune)` is independent of the exchangeable calibration-and-test context-uncertainty
pairs `Z` and `Nat.ceil ((n_cal + 1 : ℝ) * τ) ≤ n_cal`, the uncertainty set produced by
`contextualTrainingOutput` achieves marginal coverage at least `τ`. -/
theorem contextualTrainingOutput_marginal_coverage
    {Ω α_train Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α_train] [MeasurableSpace Ξ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d p q m n_tune n_cal B : ℕ} (hn_tune : 0 < n_tune)
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hs_gauge : ∀ θ u, s θ u = unitGauge (C θ) u)
    (hs_nonneg : ∀ θ u, 0 ≤ s θ u)
    (hs_meas : Measurable (Function.uncurry s))
    (hs_grad_meas : Measurable (fun r : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) ↦
      gradient (fun θ' ↦ s θ' r.2) r.1))
    (hσ1_meas : ∀ j : Fin m, Measurable
      (fun θ : EuclideanSpace ℝ (Fin p) ↦ Convex.supportFun (uncertaintySet (C θ) 1) (w j)))
    (hσ_grad_meas : ∀ j : Fin m, Measurable
      (fun r : EuclideanSpace ℝ (Fin p) × ℝ ↦
        gradient (fun θ' ↦ Convex.supportFun (uncertaintySet (C θ') r.2) (w j)) r.1))
    {μStar : EuclideanSpace ℝ (Fin p) → ℝ → Fin m → ℝ}
    (hμ : Measurable (Function.uncurry μStar))
    (enc : EuclideanSpace ℝ (Fin q) → Ξ → EuclideanSpace ℝ (Fin p))
    (henc_meas : Measurable (Function.uncurry enc))
    (henc_diff : ∀ ξ, Differentiable ℝ (fun φ' ↦ enc φ' ξ))
    {Φ : ℝ → ℝ} (hΦ : IsSmoothingKernel Φ) {ε τ : ℝ} (hε : 0 < ε) (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    {batches : α_train → ℕ → Fin B → Ξ} (hbatches : ∀ k, Measurable (fun a ↦ batches a k))
    {φ₀ : α_train → EuclideanSpace ℝ (Fin q)} (hφ₀ : Measurable φ₀)
    (η : ℕ → ℝ) (K : ℕ)
    (D_train : Ω → α_train) (h_train : Measurable D_train)
    (D_tune : Ω → Fin n_tune → Ξ × EuclideanSpace ℝ (Fin d)) (h_tune : Measurable D_tune)
    (Z : Fin (n_cal + 1) → Ω → Ξ × EuclideanSpace ℝ (Fin d))
    (hZ : TauCeti.Probability.ExchangeableFamily μ Z) (hZ_meas : ∀ i, Measurable (Z i))
    (h_indep : ProbabilityTheory.IndepFun
      (fun ω ↦ (D_train ω, D_tune ω)) (fun ω (i : Fin (n_cal + 1)) ↦ Z i ω) μ)
    (hn_cal : Nat.ceil ((n_cal + 1 : ℝ) * τ) ≤ n_cal) :
    τ ≤ μ.real {ω |
      let out := contextualTrainingOutput C w s enc Φ ε τ (D_tune ω)
        (fun i : Fin n_cal ↦ Z i.castSucc ω) (batches (D_train ω)) μStar η K (φ₀ (D_train ω))
      (Z (Fin.last n_cal) ω).2 ∈
        uncertaintySet (C (enc out.1 (Z (Fin.last n_cal) ω).1)) out.2} := by
  have htrain_meas : Measurable
      (fun D : α_train × (Fin n_tune → Ξ × EuclideanSpace ℝ (Fin d)) ↦
        contextualTrainingIter C w s enc Φ ε τ D.2 (batches D.1) μStar η K (φ₀ D.1)) :=
    measurable_contextualTrainingIter hn_tune C w s enc hΦ hε hτ₀ hτ₁ hs_meas hs_grad_meas
      hσ1_meas hσ_grad_meas hμ henc_meas henc_diff hbatches hφ₀ η K
  simpa only [contextualTrainingOutput_fst, contextualTrainingOutput_snd] using
    contextualTraining_marginal_coverage μ C s hs_gauge hs_nonneg hs_meas enc henc_meas
      D_train h_train D_tune h_tune
      (fun D ↦ contextualTrainingIter C w s enc Φ ε τ D.2 (batches D.1) μStar η K (φ₀ D.1))
      htrain_meas Z hZ hZ_meas h_indep hτ₀ hn_cal

end ContextualTraining

end

end Papers.arxiv_2604_05167

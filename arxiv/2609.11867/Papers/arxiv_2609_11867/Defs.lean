module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Caldas, Ruben Belo, Cláudia
   Soares, "AdamX: Cosine similarity meets gradient descent", arXiv:2609.11867 (v1),
   https://arxiv.org/abs/2609.11867. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConvexProjection
public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# AdamX: Definitions, Algorithms, Weighted Diagonal Metrics, and OCO Setting

Core definitions and canonical constructions for Caldas–Belo–Soares,
*AdamX: Cosine similarity meets gradient descent* (`arXiv:2609.11867v1`):

1. **Stabilized cosine similarity and bounded alignment controller** (Section 2, eqs. (4)–(5)):
   `stabilizedCosine`, `alignmentMultiplier`, and bounds in `[-1, 1]` and `[e^{-λ}, e^λ]`.
2. **Full AdamX optimizer (`Algorithm 1`, )**:
   `AdamXParams`, `AdamXParams.IsAdmissible`, `AdamXState`, `AdamXState.init`, `adamXStep`,
   and `adamXRun`, with coordinate-wise momentum/second-moment EMAs, bias correction,
   AMSGrad-style monotone second-moment envelope, and AMSGrad reduction at `λ = 0`.
3. **Diagonal weighted inner products, norms, and variable-metric convex projection**
   (Section 3, eqs. (8)–(10)): `diagWeightedInner`, `diagWeightedNormSq`, `diagInvVec`,
   `diagPosPart`, `diagSqrtEquiv`, and `diagWeightedProj` built on `Optimization.convexProj`,
   proving equivalence of the weighted-distance and composite-linear-quadratic projections
   together with the first-order variational optimality condition.
4. **AdamX for Online Convex Optimization (`Algorithm 2`, )**:
   `AdamXOCOParams`, `AdamXOCOParams.IsAdmissible`, second-moment sequences (`ocoSecondMoment`,
   `ocoSecondMomentHat`, `ocoSecondMomentMax`), alignment multiplier `ocoAlignment`,
   non-increasing step-size envelope `ocoStepEnvelope`, diagonal metrics `ocoMetricDiagH` and
   `ocoMetricDiagA`, iterates `ocoIterate`, regret `ocoRegret`, subgradient sequences
   `IsSubgradientSequence`, and `BoundedDomainAndGradients`.

## Main declarations

- `Papers.arxiv_2609_11867.stabilizedCosine`,
  `Papers.arxiv_2609_11867.alignmentMultiplier`.
- `Papers.arxiv_2609_11867.AdamXParams`, `Papers.arxiv_2609_11867.AdamXState`,
  `Papers.arxiv_2609_11867.adamXStep`, `Papers.arxiv_2609_11867.adamXRun`.
- `Papers.arxiv_2609_11867.diagWeightedInner`,
  `Papers.arxiv_2609_11867.diagWeightedNormSq`,
  `Papers.arxiv_2609_11867.diagInvVec`, `Papers.arxiv_2609_11867.diagPosPart`,
  `Papers.arxiv_2609_11867.diagWeightedProj`.
- `Papers.arxiv_2609_11867.AdamXOCOParams`, `Papers.arxiv_2609_11867.ocoIterate`,
  `Papers.arxiv_2609_11867.ocoRegret`, `Papers.arxiv_2609_11867.IsSubgradientSequence`,
  `Papers.arxiv_2609_11867.BoundedDomainAndGradients`.

## Source correspondence

- `samplepaper.tex:123-183` and `samplepaper.tex:186-209`:
  `stabilizedCosine`, `alignmentMultiplier`, `AdamXParams`, `AdamXState`, `adamXStep`, `adamXRun`.
- `samplepaper.tex:296-326`:
  `diagWeightedInner`, `diagWeightedNormSq`, `diagWeightedProj`, `AdamXOCOParams`,
  `ocoSecondMoment`, `ocoSecondMomentHat`, `ocoSecondMomentMax`, `ocoAlignment`,
  `ocoStepEnvelope`, `ocoMetricDiagH`, `ocoMetricDiagA`, `ocoIterate`.
- `samplepaper.tex:328-339`:
  `ocoRegret`, `IsSubgradientSequence`, `BoundedDomainAndGradients`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2609_11867

/-! ### 1. Stabilized Cosine Similarity and Bounded Alignment Controller -/

section CosineController

variable {d : ℕ}

/-- Stabilized cosine similarity `c_t = ⟪g, gPrev⟫ / max (‖g‖ * ‖gPrev‖) δ` between two vectors
in `EuclideanSpace ℝ (Fin d)` (`samplepaper.tex:139-148`; taking `δ = 0` yields the unstabilized
ratio `⟪g, gPrev⟫ / (‖g‖ * ‖gPrev‖)` of `samplepaper.tex:309`). -/
noncomputable def stabilizedCosine (δ : ℝ) (g gPrev : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪g, gPrev⟫_ℝ / max (‖g‖ * ‖gPrev‖) δ

/-- Definitional unfolding of `stabilizedCosine`. -/
theorem stabilizedCosine_def (δ : ℝ) (g gPrev : EuclideanSpace ℝ (Fin d)) :
    stabilizedCosine δ g gPrev = ⟪g, gPrev⟫_ℝ / max (‖g‖ * ‖gPrev‖) δ := rfl

/-- Boundedness of `stabilizedCosine δ g gPrev` in `[-1, 1]` for every `δ ≥ 0` and all
`g, gPrev : EuclideanSpace ℝ (Fin d)` (`samplepaper.tex:152`). -/
theorem stabilizedCosine_mem_Icc {δ : ℝ} (hδ : 0 ≤ δ) (g gPrev : EuclideanSpace ℝ (Fin d)) :
    stabilizedCosine δ g gPrev ∈ Icc (-1 : ℝ) 1 := by
  rw [stabilizedCosine_def, mem_Icc, ← abs_le]
  have hden_nonneg : 0 ≤ max (‖g‖ * ‖gPrev‖) δ := le_max_of_le_right hδ
  by_cases hden : max (‖g‖ * ‖gPrev‖) δ = 0
  · simp [hden]
  · have hden_pos : 0 < max (‖g‖ * ‖gPrev‖) δ := lt_of_le_of_ne hden_nonneg (Ne.symm hden)
    rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
    exact (abs_real_inner_le_norm g gPrev).trans (le_max_left _ _)

/-- Multiplicative cosine-similarity alignment controller `γ_t = exp (λ * c_t)`
(`samplepaper.tex:150`). -/
noncomputable def alignmentMultiplier (lam δ : ℝ) (g gPrev : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (lam * stabilizedCosine δ g gPrev)

/-- Definitional unfolding of `alignmentMultiplier`. -/
theorem alignmentMultiplier_def (lam δ : ℝ) (g gPrev : EuclideanSpace ℝ (Fin d)) :
    alignmentMultiplier lam δ g gPrev = Real.exp (lam * stabilizedCosine δ g gPrev) := rfl

/-- When `λ = 0`, the alignment multiplier equals `1` (`samplepaper.tex:158`). -/
@[simp, grind =]
theorem alignmentMultiplier_zero_left (δ : ℝ) (g gPrev : EuclideanSpace ℝ (Fin d)) :
    alignmentMultiplier 0 δ g gPrev = 1 := by
  simp [alignmentMultiplier_def]

/-- Two-sided bound `exp (-λ) ≤ alignmentMultiplier lam δ g gPrev ≤ exp λ` whenever `0 ≤ λ` and
`0 ≤ δ` (`samplepaper.tex:153-155`, `samplepaper.tex:342-344`). -/
theorem alignmentMultiplier_mem_Icc {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 ≤ δ)
    (g gPrev : EuclideanSpace ℝ (Fin d)) :
    alignmentMultiplier lam δ g gPrev ∈ Icc (Real.exp (-lam)) (Real.exp lam) := by
  obtain ⟨hc_lo, hc_hi⟩ := stabilizedCosine_mem_Icc hδ g gPrev
  rw [alignmentMultiplier_def, mem_Icc]
  refine ⟨Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr ?_⟩
  · nlinarith
  · nlinarith

/-- Strict positivity of `alignmentMultiplier lam δ g gPrev`. -/
theorem alignmentMultiplier_pos (lam δ : ℝ) (g gPrev : EuclideanSpace ℝ (Fin d)) :
    0 < alignmentMultiplier lam δ g gPrev :=
  Real.exp_pos _

end CosineController

/-! ### 2. Full AdamX Optimizer (`Algorithm 1`, ) -/

section FullAdamX

/-- Hyperparameters of the full AdamX optimizer (, `samplepaper.tex:190-191`):
learning rate `lr` (`η`), decay rates `beta1` (`β₁`) and `beta2` (`β₂`), denominator offset
`eps` (`ε`), alignment strength `lam` (`λ`), and cosine stabilizer `delta` (`δ`). -/
@[ext]
structure AdamXParams where
  /-- Base learning rate `η`. -/
  lr : ℝ
  /-- Exponential moving-average decay rate `β₁` for the first moment. -/
  beta1 : ℝ
  /-- Exponential moving-average decay rate `β₂` for the second moment. -/
  beta2 : ℝ
  /-- Denominator stabilization offset `ε`. -/
  eps : ℝ
  /-- Alignment scaling parameter `λ`. -/
  lam : ℝ
  /-- Cosine-similarity denominator stabilizer `δ`. -/
  delta : ℝ

/-- Standing admissibility conditions on `AdamXParams` (`samplepaper.tex:128,152,170`). -/
def AdamXParams.IsAdmissible (cfg : AdamXParams) : Prop :=
  0 < cfg.lr ∧ 0 ≤ cfg.beta1 ∧ cfg.beta1 < 1 ∧ 0 ≤ cfg.beta2 ∧ cfg.beta2 < 1 ∧
    0 < cfg.eps ∧ 0 ≤ cfg.lam ∧ 0 < cfg.delta

/-- Definitional unfolding of `AdamXParams.IsAdmissible`. -/
theorem AdamXParams.isAdmissible_iff (cfg : AdamXParams) :
    cfg.IsAdmissible ↔
      0 < cfg.lr ∧ 0 ≤ cfg.beta1 ∧ cfg.beta1 < 1 ∧ 0 ≤ cfg.beta2 ∧ cfg.beta2 < 1 ∧
        0 < cfg.eps ∧ 0 ≤ cfg.lam ∧ 0 < cfg.delta :=
  Iff.rfl

/-- Internal state of Algorithm 1 (, `samplepaper.tex:192-206`) on
`EuclideanSpace ℝ (Fin d)`. -/
@[ext]
structure AdamXState (d : ℕ) where
  /-- Completed iteration counter `t ≥ 0`. -/
  step : ℕ
  /-- Parameter vector `θ_t`. -/
  params : EuclideanSpace ℝ (Fin d)
  /-- First-moment moving average `m_t`. -/
  firstMoment : EuclideanSpace ℝ (Fin d)
  /-- Second-moment moving average `v_t`. -/
  secondMoment : EuclideanSpace ℝ (Fin d)
  /-- Monotone second-moment envelope `ṽ_t` (`samplepaper.tex:161-167`). -/
  secondMomentMax : EuclideanSpace ℝ (Fin d)
  /-- Current alignment multiplier `γ_t` (`γ_1 = 1` initially). -/
  gamma : ℝ
  /-- Previous stochastic gradient `g_{prev}` (initialized to `1` per `samplepaper.tex:193`). -/
  prevGrad : EuclideanSpace ℝ (Fin d)

/-- Initial AdamX state at `t = 0` (`samplepaper.tex:192-193`): `m_0 = 0`, `v_0 = 0`, `ṽ_0 = 0`,
`γ_1 = 1`, and `g_{prev} = 1`. -/
noncomputable def AdamXState.init {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) : AdamXState d where
  step := 0
  params := θ₀
  firstMoment := 0
  secondMoment := 0
  secondMomentMax := 0
  gamma := 1
  prevGrad := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))

@[simp, grind =] theorem AdamXState.init_step {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) :
    (AdamXState.init θ₀).step = 0 := rfl

@[simp, grind =] theorem AdamXState.init_params {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) :
    (AdamXState.init θ₀).params = θ₀ := rfl

@[simp, grind =] theorem AdamXState.init_firstMoment {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) :
    (AdamXState.init θ₀).firstMoment = 0 := rfl

@[simp, grind =] theorem AdamXState.init_secondMoment {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) :
    (AdamXState.init θ₀).secondMoment = 0 := rfl

@[simp, grind =] theorem AdamXState.init_secondMomentMax {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) :
    (AdamXState.init θ₀).secondMomentMax = 0 := rfl

@[simp, grind =] theorem AdamXState.init_gamma {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) :
    (AdamXState.init θ₀).gamma = 1 := rfl

/-- Single iteration of Algorithm 1 (, `samplepaper.tex:195-205`) advancing
step `t - 1` to step `t` under observed gradient `g`. At `t = 1` (`st.step = 0`), `γ_1 = 1`;
for `t > 1`, `γ_t = alignmentMultiplier cfg.lam cfg.delta g st.prevGrad`. -/
noncomputable def adamXStep {d : ℕ} (cfg : AdamXParams) (st : AdamXState d)
    (g : EuclideanSpace ℝ (Fin d)) : AdamXState d :=
  let t := st.step + 1
  let m : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i ↦ cfg.beta1 * st.firstMoment i + (1 - cfg.beta1) * g i)
  let v : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i ↦ cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (g i) ^ 2)
  let mHat : Fin d → ℝ := fun i ↦ m i / (1 - cfg.beta1 ^ t)
  let vHat : Fin d → ℝ := fun i ↦ v i / (1 - cfg.beta2 ^ t)
  let gammaNew : ℝ :=
    if st.step = 0 then 1 else alignmentMultiplier cfg.lam cfg.delta g st.prevGrad
  let vTilde : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i ↦ max (st.secondMomentMax i) (vHat i))
  let paramsNew : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i ↦
      st.params i - cfg.lr * gammaNew * (mHat i / (Real.sqrt (vTilde i) + cfg.eps)))
  { step := t
    params := paramsNew
    firstMoment := m
    secondMoment := v
    secondMomentMax := vTilde
    gamma := gammaNew
    prevGrad := g }

@[simp, grind =] theorem adamXStep_step {d : ℕ} (cfg : AdamXParams) (st : AdamXState d)
    (g : EuclideanSpace ℝ (Fin d)) :
    (adamXStep cfg st g).step = st.step + 1 := rfl

@[simp, grind =] theorem adamXStep_firstMoment_apply {d : ℕ} (cfg : AdamXParams)
    (st : AdamXState d) (g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (adamXStep cfg st g).firstMoment i = cfg.beta1 * st.firstMoment i + (1 - cfg.beta1) * g i :=
  rfl

@[simp, grind =] theorem adamXStep_secondMoment_apply {d : ℕ} (cfg : AdamXParams)
    (st : AdamXState d) (g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (adamXStep cfg st g).secondMoment i =
      cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (g i) ^ 2 :=
  rfl

@[simp, grind =] theorem adamXStep_secondMomentMax_apply {d : ℕ} (cfg : AdamXParams)
    (st : AdamXState d) (g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (adamXStep cfg st g).secondMomentMax i =
      max (st.secondMomentMax i)
        ((cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (g i) ^ 2) /
          (1 - cfg.beta2 ^ (st.step + 1))) :=
  rfl

@[simp, grind =] theorem adamXStep_gamma {d : ℕ} (cfg : AdamXParams) (st : AdamXState d)
    (g : EuclideanSpace ℝ (Fin d)) :
    (adamXStep cfg st g).gamma =
      if st.step = 0 then 1 else alignmentMultiplier cfg.lam cfg.delta g st.prevGrad :=
  rfl

@[simp, grind =] theorem adamXStep_prevGrad {d : ℕ} (cfg : AdamXParams) (st : AdamXState d)
    (g : EuclideanSpace ℝ (Fin d)) :
    (adamXStep cfg st g).prevGrad = g := rfl

/-- When `λ = 0`, `adamXStep` always sets `γ = 1` and reduces to the AMSGrad update rule
(`samplepaper.tex:158`). -/
theorem adamXStep_gamma_of_lam_zero {d : ℕ} (cfg : AdamXParams) (hlam : cfg.lam = 0)
    (st : AdamXState d) (g : EuclideanSpace ℝ (Fin d)) :
    (adamXStep cfg st g).gamma = 1 := by
  simp [hlam]

/-- `T`-step trajectory of Algorithm 1 under stochastic gradient oracle
`grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` (where `grad t θ_{t-1}` is
evaluated at 1-based iteration `t = n + 1`). -/
noncomputable def adamXRun {d : ℕ} (cfg : AdamXParams)
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) → AdamXState d
  | 0, θ₀ => AdamXState.init θ₀
  | n + 1, θ₀ =>
    let s := adamXRun cfg grad n θ₀
    adamXStep cfg s (grad (n + 1) s.params)

@[simp, grind =] theorem adamXRun_zero {d : ℕ} (cfg : AdamXParams)
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    adamXRun cfg grad 0 θ₀ = AdamXState.init θ₀ := rfl

@[simp, grind =] theorem adamXRun_succ {d : ℕ} (cfg : AdamXParams)
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    adamXRun cfg grad (n + 1) θ₀ =
      adamXStep cfg (adamXRun cfg grad n θ₀) (grad (n + 1) (adamXRun cfg grad n θ₀).params) :=
  rfl

@[simp, grind =] theorem adamXRun_step {d : ℕ} (cfg : AdamXParams)
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    (adamXRun cfg grad n θ₀).step = n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- Coordinate-wise monotonicity of the variance envelope `ṽ_t` along `adamXRun`
(`samplepaper.tex:168`). -/
theorem adamXRun_secondMomentMax_mono {d : ℕ} (cfg : AdamXParams)
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (θ₀ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (adamXRun cfg grad n θ₀).secondMomentMax i ≤
      (adamXRun cfg grad (n + 1) θ₀).secondMomentMax i := by
  rw [adamXRun_succ, adamXStep_secondMomentMax_apply]
  exact le_max_left _ _

/-- Two-sided bound `exp (-λ) ≤ γ_t ≤ exp λ` along every step of `adamXRun` under admissible
hyperparameters (`samplepaper.tex:153-155`). -/
theorem adamXRun_gamma_mem_Icc {d : ℕ} {cfg : AdamXParams} (hcfg : cfg.IsAdmissible)
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    (adamXRun cfg grad n θ₀).gamma ∈ Icc (Real.exp (-cfg.lam)) (Real.exp cfg.lam) := by
  obtain ⟨_, _, _, _, _, _, hlam, hδ⟩ := hcfg
  cases n with
  | zero =>
    simp only [adamXRun_zero, AdamXState.init_gamma, mem_Icc]
    exact ⟨Real.exp_le_one_iff.mpr (by linarith), Real.one_le_exp hlam⟩
  | succ k =>
    simp only [adamXRun_succ, adamXStep_gamma, adamXRun_step]
    split_ifs with hk
    · simp only [mem_Icc]
      exact ⟨Real.exp_le_one_iff.mpr (by linarith), Real.one_le_exp hlam⟩
    · exact alignmentMultiplier_mem_Icc hlam hδ.le _ _

end FullAdamX

/-! ### 3. Diagonal Weighted Metrics and Adaptive Projected Gradient Step -/

section DiagonalMetric

variable {d : ℕ}

/-- Weighted inner product `⟪x, diag(w) y⟫ = ∑ i, w i * x i * y i` on
`EuclideanSpace ℝ (Fin d)` (`samplepaper.tex:319,359`). -/
noncomputable def diagWeightedInner (w : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, w i * x i * y i

/-- Definitional unfolding of `diagWeightedInner`. -/
theorem diagWeightedInner_def (w : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    diagWeightedInner w x y = ∑ i : Fin d, w i * x i * y i := rfl

/-- Weighted squared norm `‖x‖_{diag(w)}^2 = ∑ i, w i * (x i)^2` (`samplepaper.tex:319`). -/
noncomputable def diagWeightedNormSq (w : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, w i * (x i) ^ 2

/-- Definitional unfolding of `diagWeightedNormSq`. -/
theorem diagWeightedNormSq_def (w : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    diagWeightedNormSq w x = ∑ i : Fin d, w i * (x i) ^ 2 := rfl

theorem diagWeightedInner_self (w : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    diagWeightedInner w x x = diagWeightedNormSq w x := by
  simp only [diagWeightedInner_def, diagWeightedNormSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem diagWeightedInner_comm (w : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    diagWeightedInner w x y = diagWeightedInner w y x := by
  simp only [diagWeightedInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem diagWeightedInner_sub_left (w : Fin d → ℝ) (x y z : EuclideanSpace ℝ (Fin d)) :
    diagWeightedInner w (x - y) z = diagWeightedInner w x z - diagWeightedInner w y z := by
  simp only [diagWeightedInner_def, PiLp.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem diagWeightedInner_sub_right (w : Fin d → ℝ) (x y z : EuclideanSpace ℝ (Fin d)) :
    diagWeightedInner w x (y - z) = diagWeightedInner w x y - diagWeightedInner w x z := by
  simp only [diagWeightedInner_def, PiLp.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem diagWeightedNormSq_nonneg {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ diagWeightedNormSq w x :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)

/-- Coordinate-wise inverse scaling `diag(w)⁻¹ g` (`fun i ↦ g i / w i`). -/
noncomputable def diagInvVec (w : Fin d → ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ g i / w i)

@[simp, grind =]
theorem diagInvVec_apply (w : Fin d → ℝ) (g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    diagInvVec w g i = g i / w i := rfl

/-- Positive part `(w)_+` of a diagonal matrix `diag(w)` (`samplepaper.tex:603-607`). -/
def diagPosPart (w : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ max (w i) 0

@[simp, grind =] theorem diagPosPart_apply (w : Fin d → ℝ) (i : Fin d) :
    diagPosPart w i = max (w i) 0 := rfl

theorem diagPosPart_nonneg (w : Fin d → ℝ) (i : Fin d) : 0 ≤ diagPosPart w i :=
  le_max_right _ _

/-- Continuous linear equivalence `x ↦ (√(w i) * x i)_i` induced by strictly positive diagonal
weights `w : Fin d → ℝ`. -/
noncomputable def diagSqrtEquiv (w : Fin d → ℝ) (hw : ∀ i, 0 < w i) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ Real.sqrt (w i) * x i)
      invFun := fun y ↦ WithLp.toLp 2 (fun i ↦ y i / Real.sqrt (w i))
      left_inv := fun x ↦ by
        ext i
        have hpos : Real.sqrt (w i) ≠ 0 := (Real.sqrt_pos.mpr (hw i)).ne'
        change (Real.sqrt (w i) * x.ofLp i) / Real.sqrt (w i) = x.ofLp i
        exact mul_div_cancel_left₀ (x.ofLp i) hpos
      right_inv := fun y ↦ by
        ext i
        have hpos : Real.sqrt (w i) ≠ 0 := (Real.sqrt_pos.mpr (hw i)).ne'
        change Real.sqrt (w i) * (y.ofLp i / Real.sqrt (w i)) = y.ofLp i
        exact mul_div_cancel₀ (y.ofLp i) hpos
      map_add' := fun x y ↦ by
        ext i
        simp [mul_add]
      map_smul' := fun c x ↦ by
        ext i
        simp [mul_left_comm] }

@[simp, grind =] theorem diagSqrtEquiv_apply (w : Fin d → ℝ) (hw : ∀ i, 0 < w i)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    diagSqrtEquiv w hw x i = Real.sqrt (w i) * x i := rfl

@[simp, grind =] theorem diagSqrtEquiv_symm_apply (w : Fin d → ℝ) (hw : ∀ i, 0 < w i)
    (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (diagSqrtEquiv w hw).symm y i = y i / Real.sqrt (w i) := rfl

theorem inner_diagSqrtEquiv (w : Fin d → ℝ) (hw : ∀ i, 0 < w i)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪diagSqrtEquiv w hw x, diagSqrtEquiv w hw y⟫_ℝ = diagWeightedInner w x y := by
  rw [PiLp.inner_apply, diagWeightedInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [diagSqrtEquiv_apply, RCLike.inner_apply, conj_trivial]
  calc
    Real.sqrt (w i) * y i * (Real.sqrt (w i) * x i) =
        (Real.sqrt (w i) * Real.sqrt (w i)) * x i * y i := by ring
    _ = w i * x i * y i := by rw [Real.mul_self_sqrt (hw i).le]

theorem norm_sq_diagSqrtEquiv (w : Fin d → ℝ) (hw : ∀ i, 0 < w i)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖diagSqrtEquiv w hw x‖ ^ 2 = diagWeightedNormSq w x := by
  rw [← real_inner_self_eq_norm_sq, inner_diagSqrtEquiv, diagWeightedInner_self]

/-- Variable-metric convex projection `argmin_{θ ∈ K} ‖θ - y‖_{diag(w)}^2` defined via
`Optimization.convexProj` in the `diagSqrtEquiv w hw`-transformed Euclidean space
(`samplepaper.tex:314,324`). -/
noncomputable def diagWeightedProj (w : Fin d → ℝ) (hw : ∀ i, 0 < w i)
    (K : Set (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (diagSqrtEquiv w hw).symm
    (PaperLib.Optimization.convexProj (diagSqrtEquiv w hw '' K) (diagSqrtEquiv w hw y))

/-- Definitional unfolding of `diagWeightedProj`. -/
theorem diagWeightedProj_def (w : Fin d → ℝ) (hw : ∀ i, 0 < w i)
    (K : Set (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d)) :
    diagWeightedProj w hw K y =
      (diagSqrtEquiv w hw).symm
        (PaperLib.Optimization.convexProj (diagSqrtEquiv w hw '' K) (diagSqrtEquiv w hw y)) := rfl

/-- Feasibility of `diagWeightedProj w hw K y` on any nonempty compact convex set `K`. -/
theorem diagWeightedProj_mem {w : Fin d → ℝ} (hw : ∀ i, 0 < w i)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKne : K.Nonempty) (hKcp : IsCompact K)
    (hKcv : Convex ℝ K) (y : EuclideanSpace ℝ (Fin d)) :
    diagWeightedProj w hw K y ∈ K := by
  let S := diagSqrtEquiv w hw
  have hmem : PaperLib.Optimization.convexProj (S '' K) (S y) ∈ S '' K :=
    PaperLib.Optimization.convexProj_mem (hKne.image S) (hKcp.image S.continuous).isClosed
      (hKcv.linear_image S.toLinearMap) (S y)
  rcases hmem with ⟨p, hpK, hp_eq⟩
  rw [diagWeightedProj_def]
  change S.symm (PaperLib.Optimization.convexProj (S '' K) (S y)) ∈ K
  rw [← hp_eq, ContinuousLinearEquiv.symm_apply_apply]
  exact hpK

/-- Variational inequality characterization of `diagWeightedProj` (`samplepaper.tex:359`). -/
theorem eq_diagWeightedProj_iff {w : Fin d → ℝ} (hw : ∀ i, 0 < w i)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKne : K.Nonempty) (hKcp : IsCompact K)
    (hKcv : Convex ℝ K) {y p : EuclideanSpace ℝ (Fin d)} :
    p = diagWeightedProj w hw K y ↔
      p ∈ K ∧ ∀ u ∈ K, diagWeightedInner w (y - p) (u - p) ≤ 0 := by
  let S := diagSqrtEquiv w hw
  have hS_ne : (S '' K).Nonempty := hKne.image S
  have hS_cl : IsClosed (S '' K) := (hKcp.image S.continuous).isClosed
  have hS_cv : Convex ℝ (S '' K) := hKcv.linear_image S.toLinearMap
  constructor
  · intro hp
    refine ⟨hp ▸ diagWeightedProj_mem hw hKne hKcp hKcv y, fun u hu ↦ ?_⟩
    have hSp : S p = PaperLib.Optimization.convexProj (S '' K) (S y) := by
      rw [hp, diagWeightedProj_def]
      exact S.apply_symm_apply _
    have hvi := PaperLib.Optimization.inner_sub_convexProj_le_zero hS_ne hS_cl hS_cv (S y)
      (mem_image_of_mem S hu)
    rw [← hSp, ← map_sub S, ← map_sub S, inner_diagSqrtEquiv] at hvi
    exact hvi
  · rintro ⟨hpK, hvi⟩
    have hSp : S p = PaperLib.Optimization.convexProj (S '' K) (S y) := by
      rw [PaperLib.Optimization.eq_convexProj_iff_inner_le_zero hS_ne hS_cl hS_cv]
      refine ⟨mem_image_of_mem S hpK, ?_⟩
      rintro z ⟨u, huK, rfl⟩
      rw [← map_sub S, ← map_sub S, inner_diagSqrtEquiv]
      exact hvi u huK
    rw [diagWeightedProj_def]
    change p = S.symm (PaperLib.Optimization.convexProj (S '' K) (S y))
    rw [← hSp, ContinuousLinearEquiv.symm_apply_apply]

/-- First-order optimality condition (`samplepaper.tex:359`) for the adaptive projected-gradient
update `p = diagWeightedProj w hw K (θ - diagInvVec w g)`:
`0 ≤ ⟪g, u - p⟫ + diagWeightedInner w (p - θ) (u - p)` for all `u ∈ K`. -/
theorem diagWeightedProj_subgrad_optimality {w : Fin d → ℝ} (hw : ∀ i, 0 < w i)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKne : K.Nonempty) (hKcp : IsCompact K)
    (hKcv : Convex ℝ K) (θ g : EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ K) :
    0 ≤ ⟪g, u - diagWeightedProj w hw K (θ - diagInvVec w g)⟫_ℝ +
      diagWeightedInner w (diagWeightedProj w hw K (θ - diagInvVec w g) - θ)
        (u - diagWeightedProj w hw K (θ - diagInvVec w g)) := by
  set p := diagWeightedProj w hw K (θ - diagInvVec w g)
  have hvi :=
    ((eq_diagWeightedProj_iff (w := w) (y := θ - diagInvVec w g) hw hKne hKcp hKcv).mp rfl).2 u hu
  have hid :
      diagWeightedInner w ((θ - diagInvVec w g) - p) (u - p) =
        -(⟪g, u - p⟫_ℝ + diagWeightedInner w (p - θ) (u - p)) := by
    rw [diagWeightedInner_def, diagWeightedInner_def, PiLp.inner_apply,
      ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.sub_apply, diagInvVec_apply, RCLike.inner_apply, conj_trivial]
    have hwi : w i ≠ 0 := (hw i).ne'
    field_simp [hwi]
    ring
  linarith

/-- Equivalence of the weighted-distance projection (`samplepaper.tex:314`) and composite
linear-quadratic minimization (`samplepaper.tex:324`):
`p = diagWeightedProj w hw K (θ - diagInvVec w g)` minimizes
`z ↦ ⟪g, z⟫ + (1 / 2) * diagWeightedNormSq w (z - θ)` over `K`. -/
theorem diagWeightedProj_isMinOn_composite {w : Fin d → ℝ} (hw : ∀ i, 0 < w i)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKne : K.Nonempty) (hKcp : IsCompact K)
    (hKcv : Convex ℝ K) (θ g : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (fun z ↦ ⟪g, z⟫_ℝ + (1 / 2) * diagWeightedNormSq w (z - θ)) K
      (diagWeightedProj w hw K (θ - diagInvVec w g)) := by
  set p := diagWeightedProj w hw K (θ - diagInvVec w g)
  intro u hu
  change ⟪g, p⟫_ℝ + (1 / 2) * diagWeightedNormSq w (p - θ) ≤
    ⟪g, u⟫_ℝ + (1 / 2) * diagWeightedNormSq w (u - θ)
  have hopt : 0 ≤ ⟪g, u - p⟫_ℝ + diagWeightedInner w (p - θ) (u - p) :=
    diagWeightedProj_subgrad_optimality hw hKne hKcp hKcv θ g hu
  have hquad :
      diagWeightedNormSq w (u - θ) - diagWeightedNormSq w (p - θ) =
        2 * diagWeightedInner w (p - θ) (u - p) + diagWeightedNormSq w (u - p) := by
    simp only [diagWeightedNormSq_def, diagWeightedInner_def, PiLp.sub_apply,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hlin : ⟪g, u⟫_ℝ - ⟪g, p⟫_ℝ = ⟪g, u - p⟫_ℝ := by
    rw [← inner_sub_right]
  have hnn : 0 ≤ diagWeightedNormSq w (u - p) :=
    diagWeightedNormSq_nonneg (fun i ↦ (hw i).le) (u - p)
  linarith

end DiagonalMetric

/-! ### 4. AdamX for Online Convex Optimization (`Algorithm 2`, ) -/

section AdamXOCO

/-- Hyperparameters of AdamX for Online Convex Optimization (,
`samplepaper.tex:300`): base step-size sequence `alpha` (`α_t`), second-moment decay `beta2`
(`β₂`), denominator offset `eps` (`ε`), alignment strength `lam` (`λ`), parameter `rho` (`ρ`),
and cosine stabilizer `delta` (`δ`, defaulting to `0` in `samplepaper.tex:309`). -/
structure AdamXOCOParams where
  /-- Base step-size schedule `α_t > 0` for `t ≥ 1`. -/
  alpha : ℕ → ℝ
  /-- Second-moment exponential decay rate `β₂ ∈ [0, 1)`. -/
  beta2 : ℝ
  /-- Denominator stabilization offset `ε > 0`. -/
  eps : ℝ
  /-- Alignment scaling parameter `λ ≥ 0`. -/
  lam : ℝ
  /-- Parameter `ρ ∈ [0, 1]` from . -/
  rho : ℝ
  /-- Cosine denominator stabilizer `δ ≥ 0` (`δ = 0` gives  line 8). -/
  delta : ℝ

/-- Standing admissibility conditions on `AdamXOCOParams` (`samplepaper.tex:300`). -/
def AdamXOCOParams.IsAdmissible (cfg : AdamXOCOParams) : Prop :=
  (∀ t : ℕ, 1 ≤ t → 0 < cfg.alpha t) ∧
    0 ≤ cfg.beta2 ∧ cfg.beta2 < 1 ∧ 0 < cfg.eps ∧ 0 ≤ cfg.lam ∧
    0 ≤ cfg.rho ∧ cfg.rho ≤ 1 ∧ 0 ≤ cfg.delta

/-- Definitional unfolding of `AdamXOCOParams.IsAdmissible`. -/
theorem AdamXOCOParams.isAdmissible_iff (cfg : AdamXOCOParams) :
    cfg.IsAdmissible ↔
      (∀ t : ℕ, 1 ≤ t → 0 < cfg.alpha t) ∧
        0 ≤ cfg.beta2 ∧ cfg.beta2 < 1 ∧ 0 < cfg.eps ∧ 0 ≤ cfg.lam ∧
        0 ≤ cfg.rho ∧ cfg.rho ≤ 1 ∧ 0 ≤ cfg.delta :=
  Iff.rfl

section OCOSequences

variable {d : ℕ} (cfg : AdamXOCOParams) (g : ℕ → EuclideanSpace ℝ (Fin d))

/-- Uncorrected second-moment accumulator `v_t` (`v_0 = 0`, `v_t = β₂ v_{t-1} + (1 - β₂) g_t^2`,
`samplepaper.tex:302,305`). -/
noncomputable def ocoSecondMoment : ℕ → Fin d → ℝ
  | 0, _ => 0
  | t + 1, i => cfg.beta2 * ocoSecondMoment t i + (1 - cfg.beta2) * (g (t + 1) i) ^ 2

@[simp, grind =] theorem ocoSecondMoment_zero (i : Fin d) :
    ocoSecondMoment cfg g 0 i = 0 := rfl

@[simp, grind =] theorem ocoSecondMoment_succ (t : ℕ) (i : Fin d) :
    ocoSecondMoment cfg g (t + 1) i =
      cfg.beta2 * ocoSecondMoment cfg g t i + (1 - cfg.beta2) * (g (t + 1) i) ^ 2 := rfl

/-- Bias-corrected second-moment estimate `v̂_t = v_t / (1 - β₂ ^ t)` (`samplepaper.tex:306`). -/
noncomputable def ocoSecondMomentHat (t : ℕ) (i : Fin d) : ℝ :=
  ocoSecondMoment cfg g t i / (1 - cfg.beta2 ^ t)

/-- Definitional unfolding of `ocoSecondMomentHat`. -/
theorem ocoSecondMomentHat_def (t : ℕ) (i : Fin d) :
    ocoSecondMomentHat cfg g t i = ocoSecondMoment cfg g t i / (1 - cfg.beta2 ^ t) := rfl

/-- Monotone AMSGrad-style second-moment envelope `ṽ_t = max ṽ_{t-1} v̂_t` with `ṽ_0 = 0`
(`samplepaper.tex:302,307`). -/
noncomputable def ocoSecondMomentMax : ℕ → Fin d → ℝ
  | 0, _ => 0
  | t + 1, i => max (ocoSecondMomentMax t i) (ocoSecondMomentHat cfg g (t + 1) i)

@[simp, grind =] theorem ocoSecondMomentMax_zero (i : Fin d) :
    ocoSecondMomentMax cfg g 0 i = 0 := rfl

@[simp, grind =] theorem ocoSecondMomentMax_succ (t : ℕ) (i : Fin d) :
    ocoSecondMomentMax cfg g (t + 1) i =
      max (ocoSecondMomentMax cfg g t i) (ocoSecondMomentHat cfg g (t + 1) i) := rfl

/-- Alignment multiplier `γ_t` in Algorithm 2 (`γ_1 = 1` and `γ_t = exp(λ c_t)` for `t ≥ 2`,
`samplepaper.tex:302,308-311`). -/
noncomputable def ocoAlignment : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n + 2 => alignmentMultiplier cfg.lam cfg.delta (g (n + 2)) (g (n + 1))

@[simp, grind =] theorem ocoAlignment_zero : ocoAlignment cfg g 0 = 1 := rfl

@[simp, grind =] theorem ocoAlignment_one : ocoAlignment cfg g 1 = 1 := rfl

@[simp, grind =] theorem ocoAlignment_succ_succ (n : ℕ) :
    ocoAlignment cfg g (n + 2) =
      alignmentMultiplier cfg.lam cfg.delta (g (n + 2)) (g (n + 1)) := rfl

/-- Non-increasing step-size envelope `q_t` (`q_1 = α_1 γ_1`, `q_{t+1} = min q_t (α_{t+1} γ_{t+1})`,
`samplepaper.tex:302,312`). -/
noncomputable def ocoStepEnvelope : ℕ → ℝ
  | 0 => cfg.alpha 1 * ocoAlignment cfg g 1
  | 1 => cfg.alpha 1 * ocoAlignment cfg g 1
  | n + 2 => min (ocoStepEnvelope (n + 1)) (cfg.alpha (n + 2) * ocoAlignment cfg g (n + 2))

@[simp, grind =] theorem ocoStepEnvelope_one :
    ocoStepEnvelope cfg g 1 = cfg.alpha 1 * ocoAlignment cfg g 1 := rfl

@[simp, grind =] theorem ocoStepEnvelope_succ_succ (n : ℕ) :
    ocoStepEnvelope cfg g (n + 2) =
      min (ocoStepEnvelope cfg g (n + 1))
        (cfg.alpha (n + 2) * ocoAlignment cfg g (n + 2)) := rfl

/-- Diagonal adaptive preconditioner `H_{t,i} = √(ṽ_{t,i}) + ε` (`samplepaper.tex:313`). -/
noncomputable def ocoMetricDiagH (t : ℕ) (i : Fin d) : ℝ :=
  Real.sqrt (ocoSecondMomentMax cfg g t i) + cfg.eps

/-- Definitional unfolding of `ocoMetricDiagH`. -/
theorem ocoMetricDiagH_def (t : ℕ) (i : Fin d) :
    ocoMetricDiagH cfg g t i = Real.sqrt (ocoSecondMomentMax cfg g t i) + cfg.eps := rfl

/-- Effective diagonal adaptive metric `A_{t,i} = H_{t,i} / q_t` (`samplepaper.tex:321`). -/
noncomputable def ocoMetricDiagA (t : ℕ) (i : Fin d) : ℝ :=
  ocoMetricDiagH cfg g t i / ocoStepEnvelope cfg g t

/-- Definitional unfolding of `ocoMetricDiagA`. -/
theorem ocoMetricDiagA_def (t : ℕ) (i : Fin d) :
    ocoMetricDiagA cfg g t i = ocoMetricDiagH cfg g t i / ocoStepEnvelope cfg g t := rfl

/-- Strict positivity of `ocoStepEnvelope cfg g t` for every `t ≥ 1` under admissible
hyperparameters (`samplepaper.tex:312`). -/
theorem ocoStepEnvelope_pos_of_admissible (hcfg : cfg.IsAdmissible) :
    ∀ t : ℕ, 1 ≤ t → 0 < ocoStepEnvelope cfg g t
  | 0, h => by omega
  | 1, _ => by
    rw [ocoStepEnvelope_one, ocoAlignment_one, mul_one]
    exact hcfg.1 1 le_rfl
  | n + 2, _ => by
    rw [ocoStepEnvelope_succ_succ]
    refine lt_min (ocoStepEnvelope_pos_of_admissible hcfg (n + 1) (by omega)) ?_
    exact mul_pos (hcfg.1 (n + 2) (by omega)) (alignmentMultiplier_pos _ _ _ _)

/-- Strict positivity of `ocoMetricDiagH cfg g t i` when `0 < cfg.eps` (`samplepaper.tex:313`). -/
theorem ocoMetricDiagH_pos (heps : 0 < cfg.eps) (t : ℕ) (i : Fin d) :
    0 < ocoMetricDiagH cfg g t i := by
  rw [ocoMetricDiagH_def]
  have hnn : 0 ≤ Real.sqrt (ocoSecondMomentMax cfg g t i) := Real.sqrt_nonneg _
  linarith

/-- Strict positivity of `ocoMetricDiagA cfg g t i` for `t ≥ 1` under admissible hyperparameters
(`samplepaper.tex:321`). -/
theorem ocoMetricDiagA_pos (hcfg : cfg.IsAdmissible) {t : ℕ} (ht : 1 ≤ t) (i : Fin d) :
    0 < ocoMetricDiagA cfg g t i :=
  div_pos (ocoMetricDiagH_pos cfg g hcfg.2.2.2.1 t i)
    (ocoStepEnvelope_pos_of_admissible cfg g hcfg t ht)

/-- Iterate sequence `θ_t` generated by Algorithm 2 (,
`samplepaper.tex:301,314`), starting at `θ_1 = θ₁` (`θ_0 = θ₁` for `0`-padding) and projecting
`θ_t - A_t⁻¹ g_t` onto `K` in the `A_t`-weighted norm. -/
noncomputable def ocoIterate (hcfg : cfg.IsAdmissible) (K : Set (EuclideanSpace ℝ (Fin d)))
    (θ₁ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => θ₁
  | 1 => θ₁
  | n + 2 =>
    let t := n + 1
    let a := ocoMetricDiagA cfg g t
    have ha : ∀ i, 0 < a i := ocoMetricDiagA_pos cfg g hcfg (by omega)
    let θt := ocoIterate hcfg K θ₁ t
    diagWeightedProj a ha K (θt - diagInvVec a (g t))

@[simp, grind =] theorem ocoIterate_one (hcfg : cfg.IsAdmissible)
    (K : Set (EuclideanSpace ℝ (Fin d))) (θ₁ : EuclideanSpace ℝ (Fin d)) :
    ocoIterate cfg g hcfg K θ₁ 1 = θ₁ := rfl

@[simp, grind =] theorem ocoIterate_succ_succ (hcfg : cfg.IsAdmissible)
    (K : Set (EuclideanSpace ℝ (Fin d))) (θ₁ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ocoIterate cfg g hcfg K θ₁ (n + 2) =
      diagWeightedProj (ocoMetricDiagA cfg g (n + 1))
        (ocoMetricDiagA_pos cfg g hcfg (by omega)) K
        (ocoIterate cfg g hcfg K θ₁ (n + 1) -
          diagInvVec (ocoMetricDiagA cfg g (n + 1)) (g (n + 1))) :=
  rfl

end OCOSequences

end AdamXOCO

/-! ### 5. Regret, Subgradient Condition, and Standing Boundedness Assumption -/

section RegretAndAssumptions

variable {d : ℕ}

/-- Online convex optimization regret `R_T(u) = ∑_{t=1}^T (f_t(θ_t) - f_t(u))` against a
comparator `u` (`samplepaper.tex:329`). -/
noncomputable def ocoRegret (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, (f t (θ t) - f t u)

/-- Definitional unfolding of `ocoRegret`. -/
theorem ocoRegret_def (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    ocoRegret f θ T u = ∑ t ∈ Finset.Icc 1 T, (f t (θ t) - f t u) := rfl

/-- Subgradient sequence property `g_t ∈ ∂_K f_t(θ_t)` (`samplepaper.tex:304,330-332`): for every
round `1 ≤ t ≤ T` and every `u ∈ K`, `f_t(θ_t) - f_t(u) ≤ ⟪g_t, θ_t - u⟫`. -/
def IsSubgradientSequence (K : Set (EuclideanSpace ℝ (Fin d)))
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (θ g : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) : Prop :=
  ∀ t ∈ Finset.Icc 1 T, ∀ u ∈ K, f t (θ t) - f t u ≤ ⟪g t, θ t - u⟫_ℝ

/-- Definitional unfolding of `IsSubgradientSequence`. -/
theorem isSubgradientSequence_iff (K : Set (EuclideanSpace ℝ (Fin d)))
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (θ g : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    IsSubgradientSequence K f θ g T ↔
      ∀ t ∈ Finset.Icc 1 T, ∀ u ∈ K, f t (θ t) - f t u ≤ ⟪g t, θ t - u⟫_ℝ :=
  Iff.rfl

/-- Bridge from `Optimization.subdiffOn`
(`PaperLib.Optimization.FirstOrder.ProjectedSubgradient`) to `IsSubgradientSequence`: if
`θ_t ∈ K` and `g_t ∈ Optimization.subdiffOn K (f_t) (θ_t)` for all `1 ≤ t ≤ T`, then
`IsSubgradientSequence K f θ g T` holds. -/
theorem isSubgradientSequence_of_mem_subdiffOn
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {θ g : ℕ → EuclideanSpace ℝ (Fin d)} {T : ℕ}
    (hθ : ∀ t ∈ Finset.Icc 1 T, θ t ∈ K)
    (hg : ∀ t ∈ Finset.Icc 1 T, g t ∈ Optimization.subdiffOn K (f t) (θ t)) :
    IsSubgradientSequence K f θ g T := by
  intro t ht u hu
  have hsub := (Optimization.mem_subdiffOn_iff (hθ t ht)).mp (hg t ht) u hu
  have hneg : ⟪g t, θ t - u⟫_ℝ = -⟪g t, u - θ t⟫_ℝ := by
    rw [show θ t - u = -(u - θ t) by abel, inner_neg_right]
  linarith

/-- Convexity regret upper bound `R_T(u) ≤ ∑_{t=1}^T ⟪g_t, θ_t - u⟫` (`samplepaper.tex:330-333`). -/
theorem ocoRegret_le_sum_inner {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {θ g : ℕ → EuclideanSpace ℝ (Fin d)} {T : ℕ}
    (hsub : IsSubgradientSequence K f θ g T) {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ K) :
    ocoRegret f θ T u ≤ ∑ t ∈ Finset.Icc 1 T, ⟪g t, θ t - u⟫_ℝ :=
  Finset.sum_le_sum fun t ht ↦ hsub t ht u hu

/-- Coordinate-wise `ℓ_∞` norm `‖x‖_∞ = ‖WithLp.ofLp x‖` on `EuclideanSpace ℝ (Fin d)`
(`samplepaper.tex:337`). -/
noncomputable def lInfNorm (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖WithLp.ofLp x‖

/-- Definitional unfolding of `lInfNorm`. -/
theorem lInfNorm_def (x : EuclideanSpace ℝ (Fin d)) :
    lInfNorm x = ‖WithLp.ofLp x‖ := rfl

theorem abs_apply_le_lInfNorm (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i| ≤ lInfNorm x := by
  rw [lInfNorm_def, ← Real.norm_eq_abs]
  exact norm_le_pi_norm (WithLp.ofLp x) i

theorem lInfNorm_le_iff {x : EuclideanSpace ℝ (Fin d)} {B : ℝ} (hB : 0 ≤ B) :
    lInfNorm x ≤ B ↔ ∀ i : Fin d, |x i| ≤ B := by
  rw [lInfNorm_def, pi_norm_le_iff_of_nonneg hB]
  simp only [Real.norm_eq_abs]

/-- Coordinate-wise `ℓ_1` norm `‖x‖_1 = ∑ i, |x i|` on `EuclideanSpace ℝ (Fin d)`
(`samplepaper.tex:630`). -/
noncomputable def l1Norm (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, |x i|

/-- Definitional unfolding of `l1Norm`. -/
theorem l1Norm_def (x : EuclideanSpace ℝ (Fin d)) :
    l1Norm x = ∑ i : Fin d, |x i| := rfl

/-- Assumption 1 (, `samplepaper.tex:334-339`): bounded domain in `ℓ_∞`
diameter (`‖θ - u‖_∞ ≤ D_∞` for all `θ, u ∈ K`) and bounded gradients (`‖g_t‖_∞ ≤ G_∞` for all
rounds `1 ≤ t ≤ T`), with `D_∞ > 0` and `G_∞ > 0`. -/
def BoundedDomainAndGradients (K : Set (EuclideanSpace ℝ (Fin d)))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (D_inf G_inf : ℝ) : Prop :=
  0 < D_inf ∧ 0 < G_inf ∧
    (∀ θ ∈ K, ∀ u ∈ K, lInfNorm (θ - u) ≤ D_inf) ∧
    (∀ t ∈ Finset.Icc 1 T, lInfNorm (g t) ≤ G_inf)

/-- Definitional unfolding of `BoundedDomainAndGradients`. -/
theorem boundedDomainAndGradients_iff (K : Set (EuclideanSpace ℝ (Fin d)))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (D_inf G_inf : ℝ) :
    BoundedDomainAndGradients K g T D_inf G_inf ↔
      0 < D_inf ∧ 0 < G_inf ∧
        (∀ θ ∈ K, ∀ u ∈ K, lInfNorm (θ - u) ≤ D_inf) ∧
        (∀ t ∈ Finset.Icc 1 T, lInfNorm (g t) ≤ G_inf) :=
  Iff.rfl

end RegretAndAssumptions

end Papers.arxiv_2609_11867

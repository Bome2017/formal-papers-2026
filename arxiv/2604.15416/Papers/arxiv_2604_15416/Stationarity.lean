module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingzhi Yu, Rui Pan, Yuxing Liu, Difan Zou,
   Tong Zhang, "StoSignSGD: Unbiased Structural Stochasticity Fixes SignSGD for Training Large
   Language Models", arXiv:2604.15416 (v2), https://arxiv.org/abs/2604.15416. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15416.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Stationarity Measures and Reduction Lemmas

Formalization of the `(δ, ε)`-`ℓ_{p,q}` stationarity measure, uniform Goldstein stationarity
measure, Version-2 distributional Goldstein stationarity measure, norm-conversion Lipschitz
gradient bounds, and the reduction from `ℓ_{p,q}`-stationarity to Version-2 Goldstein
stationarity (`arXiv:2604.15416v2`).

## Main declarations

- `IsFeasibleLpStationary`, `lpStationarityMeasure`, `IsLpStationaryPoint`:
  `(δ, ε)`-`ℓ_{p,q}`-stationarity (`def:stationary-point`).
- `IsFeasibleGoldsteinUniform`, `goldsteinMeasure`, `IsGoldsteinStationaryPoint`:
  uniform finite-support `(δ, ε)`-`ℓ_{p,q}`-Goldstein stationarity (`def:stationary-point-as`).
- `IsFeasibleGoldsteinV2`, `goldsteinMeasureV2`, `IsGoldsteinStationaryPointV2`,
  `goldsteinMeasureV2_le_goldsteinMeasure`: distributional Goldstein stationarity
  (`def:stationary-point-as-v2`) and its monotonicity relative to `goldsteinMeasure`.
- `normRatioConst`, `IsLpLipschitz`, `lpNorm_gradient_le_of_isLpLipschitz`:
  `ℓ_p / ℓ_{r_*}` conversion constant `C_{p, r_*}` and dual-norm gradient bound for
  `ℓ_r`-Lipschitz differentiable functions.
- `lem_reduction`, `cor_reduction_l1_linf_delta`: reduction from `ℓ_{p,q}`-stationarity to
  nearby Version-2 Goldstein stationarity (`lem:reduction`) and its `(p, q, r) = (1, ∞, ∞)`
  specialization (`cor:reduction-l1-linf-delta`).

## Source correspondence

Corresponds to `arxiv.tex` (`arXiv:2604.15416v2`):
- Section 2.4 (`arxiv.tex:205-210`): `\label{def:stationary-point}`.
- Appendix D (`arxiv.tex:1496-1501`): `\label{def:stationary-point-as}`.
- Appendix D.2 (`arxiv.tex:1591-1682`): `\label{def:stationary-point-as-v2}`,
  `\label{lem:reduction}`, `\label{cor:reduction-l1-linf-delta}`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2604_15416

/-! ### Stationarity measures (`def:stationary-point`, `def:stationary-point-as`,
`def:stationary-point-as-v2`) -/

section StationarityMeasures

/-- Feasibility predicate for the `(δ, ε)`-`ℓ_{p,q}`-stationarity measure at `x`. -/
def IsFeasibleLpStationary {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin d)) (P : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure P ∧ Integrable id P ∧ (∫ y, y ∂P = x) ∧
    (∀ᵐ y ∂P, DifferentiableAt ℝ f y) ∧ Integrable (fun y ↦ gradient f y) P ∧
    Integrable (fun y ↦ Convex.lpNorm q (y - x) ^ 2) P

theorem isFeasibleLpStationary_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin d)) (P : Measure (EuclideanSpace ℝ (Fin d))) :
    IsFeasibleLpStationary f q x P = (IsProbabilityMeasure P ∧ Integrable id P ∧
      (∫ y, y ∂P = x) ∧ (∀ᵐ y ∂P, DifferentiableAt ℝ f y) ∧
      Integrable (fun y ↦ gradient f y) P ∧
      Integrable (fun y ↦ Convex.lpNorm q (y - x) ^ 2) P) := by
  rfl

@[simp]
theorem isFeasibleLpStationary_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {q : ℝ≥0∞}
    {x : EuclideanSpace ℝ (Fin d)} {P : Measure (EuclideanSpace ℝ (Fin d))} :
    IsFeasibleLpStationary f q x P ↔ IsProbabilityMeasure P ∧ Integrable id P ∧
      (∫ y, y ∂P = x) ∧ (∀ᵐ y ∂P, DifferentiableAt ℝ f y) ∧
      Integrable (fun y ↦ gradient f y) P ∧
      Integrable (fun y ↦ Convex.lpNorm q (y - x) ^ 2) P := by
  rfl

/-- The `(δ, ε)`-`ℓ_{p,q}`-stationarity measure `‖∇f(x)‖_{p,q}^{[δ]}` (`def:stationary-point`).
-/
def lpStationarityMeasure {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (p q : ℝ≥0∞)
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf {r : ℝ | ∃ P : Measure (EuclideanSpace ℝ (Fin d)), IsFeasibleLpStationary f q x P ∧
    r = Convex.lpNorm p (∫ y, gradient f y ∂P) + δ * ∫ y, Convex.lpNorm q (y - x) ^ 2 ∂P}

theorem lpStationarityMeasure_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (p q : ℝ≥0∞)
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    lpStationarityMeasure f p q δ x =
      sInf {r : ℝ | ∃ P : Measure (EuclideanSpace ℝ (Fin d)), IsFeasibleLpStationary f q x P ∧
        r = Convex.lpNorm p (∫ y, gradient f y ∂P) +
          δ * ∫ y, Convex.lpNorm q (y - x) ^ 2 ∂P} := by
  rfl

/-- `x` is a `(δ, ε)`-`ℓ_{p,q}`-stationary point of `f` (`def:stationary-point`). -/
def IsLpStationaryPoint {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (p q : ℝ≥0∞)
    (δ eps : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  lpStationarityMeasure f p q δ x ≤ eps

theorem isLpStationaryPoint_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (p q : ℝ≥0∞)
    (δ eps : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsLpStationaryPoint f p q δ eps x = (lpStationarityMeasure f p q δ x ≤ eps) := by rfl

@[simp]
theorem isLpStationaryPoint_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {p q : ℝ≥0∞}
    {δ eps : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    IsLpStationaryPoint f p q δ eps x ↔ lpStationarityMeasure f p q δ x ≤ eps := by rfl

private lemma lpStationarityObj_nonneg {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (p q : ℝ≥0∞) {δ : ℝ} (hδ : 0 ≤ δ)
    (x : EuclideanSpace ℝ (Fin d)) (P : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ Convex.lpNorm p (∫ y, gradient f y ∂P) + δ * ∫ y, Convex.lpNorm q (y - x) ^ 2 ∂P :=
  add_nonneg (Convex.lpNorm_nonneg p _) (mul_nonneg hδ (integral_nonneg fun _ ↦ sq_nonneg _))

theorem lpStationarityMeasure_nonneg {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {p q : ℝ≥0∞} {δ : ℝ} (hδ : 0 ≤ δ) {x : EuclideanSpace ℝ (Fin d)} :
    0 ≤ lpStationarityMeasure f p q δ x := by
  rw [lpStationarityMeasure_def]
  exact Real.sInf_nonneg fun _ ⟨P, _, h⟩ ↦ h ▸ lpStationarityObj_nonneg f p q hδ x P

theorem lpStationarityMeasure_le_of_feasible {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {p q : ℝ≥0∞} {δ : ℝ} (hδ : 0 ≤ δ)
    {x : EuclideanSpace ℝ (Fin d)} {P : Measure (EuclideanSpace ℝ (Fin d))}
    (hP : IsFeasibleLpStationary f q x P) :
    lpStationarityMeasure f p q δ x ≤
      Convex.lpNorm p (∫ y, gradient f y ∂P) + δ * ∫ y, Convex.lpNorm q (y - x) ^ 2 ∂P := by
  rw [lpStationarityMeasure_def]
  exact csInf_le ⟨0, fun _ ⟨Q, _, h⟩ ↦ h ▸ lpStationarityObj_nonneg f p q hδ x Q⟩ ⟨P, hP, rfl⟩

theorem isFeasibleLpStationary_dirac {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (q : ℝ≥0∞) {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) :
    IsFeasibleLpStationary f q x (Measure.dirac x) := by
  refine ⟨inferInstance, integrable_dirac eNorm_lt_top, by simp, ?_,
    integrable_dirac eNorm_lt_top, integrable_dirac eNorm_lt_top⟩
  rw [ae_iff, Measure.dirac_apply, Set.indicator_of_notMem (by simp [hf])]

/-- Feasibility predicate for uniform finite-support Goldstein stationarity
(`def:stationary-point-as`). -/
def IsFeasibleGoldsteinUniform {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ≥0∞)
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (m : ℕ) (y : Fin m → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < m ∧ (∀ j : Fin m, y j ∈ lpBall q x δ) ∧
    ((m : ℝ)⁻¹ • ∑ j : Fin m, y j = x) ∧ (∀ j : Fin m, DifferentiableAt ℝ f (y j))

theorem isFeasibleGoldsteinUniform_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ≥0∞)
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (m : ℕ) (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    IsFeasibleGoldsteinUniform f q δ x m y = (0 < m ∧ (∀ j : Fin m, y j ∈ lpBall q x δ) ∧
      ((m : ℝ)⁻¹ • ∑ j : Fin m, y j = x) ∧ (∀ j : Fin m, DifferentiableAt ℝ f (y j))) := by rfl

@[simp]
theorem isFeasibleGoldsteinUniform_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {q : ℝ≥0∞}
    {δ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {m : ℕ} {y : Fin m → EuclideanSpace ℝ (Fin d)} :
    IsFeasibleGoldsteinUniform f q δ x m y ↔ 0 < m ∧ (∀ j : Fin m, y j ∈ lpBall q x δ) ∧
      ((m : ℝ)⁻¹ • ∑ j : Fin m, y j = x) ∧ (∀ j : Fin m, DifferentiableAt ℝ f (y j)) := by rfl

/-- Uniform finite-support `(δ, ε)`-`ℓ_{p,q}`-Goldstein stationarity measure
`‖∇f(x)‖_{p,q}^{[δ]_{Gs}}` (`def:stationary-point-as`). -/
def goldsteinMeasure {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (p q : ℝ≥0∞)
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf {r : ℝ | ∃ (m : ℕ) (y : Fin m → EuclideanSpace ℝ (Fin d)),
    IsFeasibleGoldsteinUniform f q δ x m y ∧
    r = Convex.lpNorm p ((m : ℝ)⁻¹ • ∑ j : Fin m, gradient f (y j))}

theorem goldsteinMeasure_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (p q : ℝ≥0∞)
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    goldsteinMeasure f p q δ x = sInf {r : ℝ | ∃ (m : ℕ) (y : Fin m → EuclideanSpace ℝ (Fin d)),
      IsFeasibleGoldsteinUniform f q δ x m y ∧
      r = Convex.lpNorm p ((m : ℝ)⁻¹ • ∑ j : Fin m, gradient f (y j))} := by rfl

/-- `x` is a `(δ, ε)`-`ℓ_{p,q}`-Goldstein stationary point of `f` (`def:stationary-point-as`). -/
def IsGoldsteinStationaryPoint {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (p q : ℝ≥0∞)
    (δ eps : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  goldsteinMeasure f p q δ x ≤ eps

theorem isGoldsteinStationaryPoint_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (p q : ℝ≥0∞)
    (δ eps : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsGoldsteinStationaryPoint f p q δ eps x = (goldsteinMeasure f p q δ x ≤ eps) := by rfl

@[simp]
theorem isGoldsteinStationaryPoint_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {p q : ℝ≥0∞}
    {δ eps : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    IsGoldsteinStationaryPoint f p q δ eps x ↔ goldsteinMeasure f p q δ x ≤ eps := by rfl

theorem goldsteinMeasure_nonneg {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {p q : ℝ≥0∞} {δ : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    0 ≤ goldsteinMeasure f p q δ x := by
  rw [goldsteinMeasure_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, _, h⟩ ↦ h ▸ Convex.lpNorm_nonneg p _

theorem goldsteinMeasure_le_of_feasible {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {p q : ℝ≥0∞} {δ : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {m : ℕ} {y : Fin m → EuclideanSpace ℝ (Fin d)}
    (h : IsFeasibleGoldsteinUniform f q δ x m y) :
    goldsteinMeasure f p q δ x ≤
      Convex.lpNorm p ((m : ℝ)⁻¹ • ∑ j : Fin m, gradient f (y j)) := by
  rw [goldsteinMeasure_def]
  exact csInf_le ⟨0, fun _ ⟨_, _, _, h'⟩ ↦ h' ▸ Convex.lpNorm_nonneg p _⟩ ⟨m, y, h, rfl⟩

theorem isFeasibleGoldsteinUniform_singleton {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (q : ℝ≥0∞) {δ : ℝ} (hδ : 0 ≤ δ)
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) :
    IsFeasibleGoldsteinUniform f q δ x 1 (fun _ ↦ x) :=
  ⟨Nat.one_pos, fun _ ↦ by simpa using hδ, by simp, fun _ ↦ hf⟩

/-- Feasibility predicate for Version-2 (distributional) Goldstein stationarity
(`def:stationary-point-as-v2`). -/
def IsFeasibleGoldsteinV2 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ≥0∞)
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (P : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure P ∧ P (lpBall q x δ) = 1 ∧ (∫ y, y ∂P = x) ∧
    (∀ᵐ y ∂P, DifferentiableAt ℝ f y) ∧ Integrable (fun y ↦ gradient f y) P

theorem isFeasibleGoldsteinV2_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ≥0∞)
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (P : Measure (EuclideanSpace ℝ (Fin d))) :
    IsFeasibleGoldsteinV2 f q δ x P = (IsProbabilityMeasure P ∧ P (lpBall q x δ) = 1 ∧
      (∫ y, y ∂P = x) ∧ (∀ᵐ y ∂P, DifferentiableAt ℝ f y) ∧
      Integrable (fun y ↦ gradient f y) P) := by rfl

@[simp]
theorem isFeasibleGoldsteinV2_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {q : ℝ≥0∞}
    {δ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {P : Measure (EuclideanSpace ℝ (Fin d))} :
    IsFeasibleGoldsteinV2 f q δ x P ↔ IsProbabilityMeasure P ∧ P (lpBall q x δ) = 1 ∧
      (∫ y, y ∂P = x) ∧ (∀ᵐ y ∂P, DifferentiableAt ℝ f y) ∧
      Integrable (fun y ↦ gradient f y) P := by rfl

/-- Version-2 `(δ, ε)`-`ℓ_{p,q}`-Goldstein stationarity measure
`‖∇f(x)‖_{p,q}^{[δ]_{Gs-v2}}` (`def:stationary-point-as-v2`). -/
def goldsteinMeasureV2 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (p q : ℝ≥0∞)
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf {r : ℝ | ∃ P : Measure (EuclideanSpace ℝ (Fin d)),
    IsFeasibleGoldsteinV2 f q δ x P ∧ r = Convex.lpNorm p (∫ y, gradient f y ∂P)}

theorem goldsteinMeasureV2_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (p q : ℝ≥0∞)
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    goldsteinMeasureV2 f p q δ x = sInf {r : ℝ | ∃ P : Measure (EuclideanSpace ℝ (Fin d)),
      IsFeasibleGoldsteinV2 f q δ x P ∧ r = Convex.lpNorm p (∫ y, gradient f y ∂P)} := by rfl

/-- `x` is a Version-2 `(δ, ε)`-`ℓ_{p,q}`-Goldstein stationary point of `f`
(`def:stationary-point-as-v2`). -/
def IsGoldsteinStationaryPointV2 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (p q : ℝ≥0∞)
    (δ eps : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  goldsteinMeasureV2 f p q δ x ≤ eps

theorem isGoldsteinStationaryPointV2_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (p q : ℝ≥0∞) (δ eps : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsGoldsteinStationaryPointV2 f p q δ eps x = (goldsteinMeasureV2 f p q δ x ≤ eps) := by rfl

@[simp]
theorem isGoldsteinStationaryPointV2_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {p q : ℝ≥0∞} {δ eps : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    IsGoldsteinStationaryPointV2 f p q δ eps x ↔ goldsteinMeasureV2 f p q δ x ≤ eps := by rfl

theorem goldsteinMeasureV2_nonneg {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {p q : ℝ≥0∞} {δ : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    0 ≤ goldsteinMeasureV2 f p q δ x := by
  rw [goldsteinMeasureV2_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ Convex.lpNorm_nonneg p _

theorem goldsteinMeasureV2_le_of_feasible {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {p q : ℝ≥0∞} {δ : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {P : Measure (EuclideanSpace ℝ (Fin d))}
    (h : IsFeasibleGoldsteinV2 f q δ x P) :
    goldsteinMeasureV2 f p q δ x ≤ Convex.lpNorm p (∫ y, gradient f y ∂P) := by
  rw [goldsteinMeasureV2_def]
  exact csInf_le ⟨0, fun _ ⟨_, _, h'⟩ ↦ h' ▸ Convex.lpNorm_nonneg p _⟩ ⟨P, h, rfl⟩

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) : (∑ j ∈ s, μ j) A = ∑ j ∈ s, μ j A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih => rw [Finset.sum_insert has, add_apply, ih, Finset.sum_insert has]

private lemma integrable_finset_sum_measure {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {s : Finset ι} {μ : ι → Measure α} {g : α → E}
    (hg : ∀ j ∈ s, Integrable g (μ j)) : Integrable g (∑ j ∈ s, μ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
      rw [Finset.sum_insert has]
      exact (hg a (Finset.mem_insert_self a s)).add_measure
        (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_measure {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Finset ι} {μ : ι → Measure α}
    {g : α → E} (hg : ∀ j ∈ s, Integrable g (μ j)) :
    ∫ z, g z ∂(∑ j ∈ s, μ j) = ∑ j ∈ s, ∫ z, g z ∂(μ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has,
        integral_add_measure (hg a (Finset.mem_insert_self a s))
          (integrable_finset_sum_measure fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)),
        ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

theorem isFeasibleGoldsteinV2_empirical {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {q : ℝ≥0∞} {δ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {m : ℕ} {y : Fin m → EuclideanSpace ℝ (Fin d)}
    (h : IsFeasibleGoldsteinUniform f q δ x m y) :
    let P : Measure (EuclideanSpace ℝ (Fin d)) :=
      (m : ℝ≥0∞)⁻¹ • ∑ j : Fin m, Measure.dirac (y j)
    IsFeasibleGoldsteinV2 f q δ x P ∧
      ∫ z, gradient f z ∂P = (m : ℝ)⁻¹ • ∑ j : Fin m, gradient f (y j) := by
  rcases (isFeasibleGoldsteinUniform_iff.1 h) with ⟨hm_pos, hy_ball, hy_mean, hy_diff⟩
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hmT : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
  let P : Measure (EuclideanSpace ℝ (Fin d)) := (m : ℝ≥0∞)⁻¹ • ∑ j : Fin m, Measure.dirac (y j)
  have hprob : IsProbabilityMeasure P := ⟨by simp [P, ENNReal.inv_mul_cancel hm0 hmT]⟩
  have hball : P (lpBall q x δ) = 1 := by
    have hsum : (∑ j : Fin m, Measure.dirac (y j)) (lpBall q x δ) = m := by
      rw [finset_sum_measure_apply]
      calc ∑ j : Fin m, Measure.dirac (y j) (lpBall q x δ)
          = ∑ _j : Fin m, (1 : ℝ≥0∞) := Finset.sum_congr rfl fun j _ ↦
              Measure.dirac_apply_of_mem (hy_ball j)
        _ = m := by simp
    simp [P, hsum, ENNReal.inv_mul_cancel hm0 hmT]
  have htoReal : ((m : ℝ≥0∞)⁻¹).toReal = (m : ℝ)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hmean : ∫ z, z ∂P = x := by
    rw [show P = (m : ℝ≥0∞)⁻¹ • ∑ j : Fin m, Measure.dirac (y j) from rfl,
      integral_smul_measure,
      integral_finset_sum_measure (fun _ _ ↦ integrable_dirac eNorm_lt_top), htoReal]
    simpa [integral_dirac] using hy_mean
  have hae_diff : ∀ᵐ z ∂P, DifferentiableAt ℝ f z := by
    rw [ae_iff]; simp [P, Measure.dirac_apply, hy_diff]
  have hint_grad : Integrable (fun z ↦ gradient f z) P :=
    (integrable_finset_sum_measure fun _ _ ↦ integrable_dirac eNorm_lt_top).smul_measure
      (ENNReal.inv_ne_top.mpr hm0)
  have hgrad_int : ∫ z, gradient f z ∂P = (m : ℝ)⁻¹ • ∑ j : Fin m, gradient f (y j) := by
    rw [show P = (m : ℝ≥0∞)⁻¹ • ∑ j : Fin m, Measure.dirac (y j) from rfl,
      integral_smul_measure,
      integral_finset_sum_measure (fun _ _ ↦ integrable_dirac eNorm_lt_top), htoReal]
    simp_rw [integral_dirac]
  exact ⟨⟨hprob, hball, hmean, hae_diff, hint_grad⟩, hgrad_int⟩

theorem goldsteinMeasureV2_le_goldsteinMeasure {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (p q : ℝ≥0∞) {δ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hne : ∃ (m : ℕ) (y : Fin m → EuclideanSpace ℝ (Fin d)),
      IsFeasibleGoldsteinUniform f q δ x m y) :
    goldsteinMeasureV2 f p q δ x ≤ goldsteinMeasure f p q δ x := by
  rw [goldsteinMeasure_def]
  obtain ⟨m₀, y₀, hm₀⟩ := hne
  refine le_csInf ⟨_, ⟨m₀, y₀, hm₀, rfl⟩⟩ ?_
  rintro r ⟨m, y, hmy, rfl⟩
  obtain ⟨hV2, hgrad⟩ := isFeasibleGoldsteinV2_empirical hmy
  rw [← hgrad]
  exact goldsteinMeasureV2_le_of_feasible hV2

theorem goldsteinMeasureV2_le_goldsteinMeasure_of_differentiableAt {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (p q : ℝ≥0∞)
    {δ : ℝ} (hδ : 0 ≤ δ) {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) :
    goldsteinMeasureV2 f p q δ x ≤ goldsteinMeasure f p q δ x :=
  goldsteinMeasureV2_le_goldsteinMeasure p q ⟨1, fun _ ↦ x,
    isFeasibleGoldsteinUniform_singleton q hδ hf⟩

end StationarityMeasures

/-! ### Norm conversion constant `C_{p, r_*}` and Lipschitz gradient bound -/

section LipschitzGradient

/-- Norm conversion constant `C_{p, r_*} = sup_{‖z‖_{r_*} ≤ 1} ‖z‖_p` (`lem:reduction`). -/
def normRatioConst {d : ℕ} (p rStar : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ rStar)] : ℝ :=
  ‖PiLp.idCLM ℝ (Fin d) rStar p‖

theorem normRatioConst_def {d : ℕ} (p rStar : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ rStar)] :
    normRatioConst (d := d) p rStar = ‖PiLp.idCLM ℝ (Fin d) rStar p‖ := by rfl

theorem normRatioConst_nonneg {d : ℕ} (p rStar : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ rStar)] :
    0 ≤ normRatioConst (d := d) p rStar := by
  rw [normRatioConst_def]; exact norm_nonneg _

theorem lpNorm_le_normRatioConst_mul {d : ℕ} (p rStar : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ rStar)] (z : EuclideanSpace ℝ (Fin d)) :
    Convex.lpNorm p z ≤ normRatioConst (d := d) p rStar * Convex.lpNorm rStar z := by
  rw [normRatioConst_def]; exact lpNorm_le_opNorm_mul_lpNorm rStar p z

theorem normRatioConst_one_one {d : ℕ} : normRatioConst (d := d) 1 1 ≤ 1 := by
  rw [normRatioConst_def, PiLp.idCLM_self]; exact ContinuousLinearMap.norm_id_le

theorem normRatioConst_one_one_eq {d : ℕ} (hd : 0 < d) :
    normRatioConst (d := d) 1 1 = 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [normRatioConst_def]; exact PiLp.norm_idCLM_of_le (le_refl (1 : ℝ≥0∞))

/-- `f` is `G`-Lipschitz with respect to `Convex.lpNorm r`. -/
def IsLpLipschitz {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (r : ℝ≥0∞) (G : ℝ) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin d), |f x - f y| ≤ G * Convex.lpNorm r (x - y)

theorem isLpLipschitz_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (r : ℝ≥0∞) (G : ℝ) :
    IsLpLipschitz f r G =
      (∀ x y : EuclideanSpace ℝ (Fin d), |f x - f y| ≤ G * Convex.lpNorm r (x - y)) := by
  rfl

@[simp]
theorem isLpLipschitz_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {r : ℝ≥0∞} {G : ℝ} :
    IsLpLipschitz f r G ↔
      ∀ x y : EuclideanSpace ℝ (Fin d), |f x - f y| ≤ G * Convex.lpNorm r (x - y) := by
  rfl

theorem lpNorm_gradient_le_of_isLpLipschitz {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {r rStar : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ rStar)] (hr : r.HolderConjugate rStar)
    {G : ℝ} (hG : 0 ≤ G) (hlip : IsLpLipschitz f r G) {z : EuclideanSpace ℝ (Fin d)}
    (hfz : DifferentiableAt ℝ f z) : Convex.lpNorm rStar (gradient f z) ≤ G := by
  refine dual_lpNorm_attain hr hG fun v ↦ ?_
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hfderiv : HasFDerivAt f (InnerProductSpace.toDual ℝ _ (gradient f z))
      ((fun t : ℝ ↦ z + t • v) 0) := by simpa using hfz.hasGradientAt.hasFDerivAt
  have htend := continuous_abs.continuousAt.tendsto.comp
    (hfderiv.comp_hasDerivAt 0 hline).tendsto_slope_zero_right
  have hbd : |InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient f z) v| ≤
      G * Convex.lpNorm r v := by
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    have hdiff : (z + t • v) - z = t • v := by abel
    simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul]
    calc |t⁻¹ * (f (z + t • v) - f z)|
        = t⁻¹ * |f (z + t • v) - f z| := by rw [abs_mul, abs_of_pos (inv_pos.mpr ht_pos)]
      _ ≤ t⁻¹ * (G * Convex.lpNorm r ((z + t • v) - z)) := by
            gcongr; exact (isLpLipschitz_iff.1 hlip) _ _
      _ = t⁻¹ * (G * (t * Convex.lpNorm r v)) := by
            rw [hdiff, Convex.lpNorm_smul (Fact.out : 1 ≤ r), abs_of_pos ht_pos]
      _ = G * Convex.lpNorm r v := by field_simp [ht_pos.ne']
  simpa only [InnerProductSpace.toDual_apply_apply] using hbd

end LipschitzGradient

/-! ### Reduction lemma and `(1, ∞)` specialization (`lem:reduction`,
`cor:reduction-l1-linf-delta`) -/

section Reduction

private lemma measurable_gradient_of_differentiable {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f) : Measurable (gradient f) := by
  have hcoord : ∀ i : Fin d, Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ gradient f y i) := by
    intro i
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
    let approx : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n y ↦
      ((n : ℝ) + 1) * (f (y + ((n : ℝ) + 1)⁻¹ • e) - f y)
    have hmeas : ∀ n : ℕ, Measurable (approx n) := fun n ↦ (continuous_const.mul
      ((hf.continuous.comp (continuous_id.add continuous_const)).sub hf.continuous)).measurable
    have htend : Tendsto approx atTop (𝓝 (fun y ↦ gradient f y i)) := by
      rw [tendsto_pi_nhds]
      intro y
      have hline : HasDerivAt (fun t : ℝ ↦ y + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
      have hfderiv : HasFDerivAt f (InnerProductSpace.toDual ℝ _ (gradient f y))
          ((fun t : ℝ ↦ y + t • e) 0) := by simpa using (hf y).hasGradientAt.hasFDerivAt
      have hslope := (hfderiv.comp_hasDerivAt 0 hline).tendsto_slope_zero_right
      have hinner : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient f y)) e =
          gradient f y i := by
        rw [InnerProductSpace.toDual_apply_apply]
        dsimp only [e]
        rw [EuclideanSpace.inner_single_right]
        simp
      rw [hinner] at hslope
      have hinv_nat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          (Eventually.of_forall fun n ↦ inv_pos.mpr (by positivity))
      exact (hslope.comp hinv_nat).congr fun n ↦ by simp [approx]
    exact measurable_of_tendsto_metrizable hmeas htend
  have hfun : gradient f = fun y ↦ WithLp.toLp 2 (fun i : Fin d ↦ gradient f y i) := by
    ext y i; rfl
  rw [hfun]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp (Measurable.of_eval hcoord)

private lemma integrable_gradient_of_isLpLipschitz {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {r rStar : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ rStar)] (hr : r.HolderConjugate rStar)
    (hf : Differentiable ℝ f) {G : ℝ} (hG : 0 ≤ G) (hlip : IsLpLipschitz f r G)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] :
    Integrable (gradient f) μ := by
  refine Integrable.of_bound (measurable_gradient_of_differentiable hf).aestronglyMeasurable
    (normRatioConst (d := d) 2 rStar * G) (ae_of_all μ fun y ↦ ?_)
  rw [← Convex.lpNorm_two_eq]
  exact (lpNorm_le_normRatioConst_mul 2 rStar _).trans (mul_le_mul_of_nonneg_left
    (lpNorm_gradient_le_of_isLpLipschitz hr hG hlip (hf y)) (normRatioConst_nonneg 2 rStar))

private def clipBall {d : ℕ} (q : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin d))
    (ρ : ℝ) (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + min 1 (ρ / Convex.lpNorm q (y - x)) • (y - x)

private lemma measurable_clipBall {d : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (x : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) : Measurable (clipBall q x ρ) :=
  measurable_const.add ((measurable_const.min (measurable_const.div
    ((measurable_lpNorm q).comp (measurable_id.sub measurable_const)))).smul
    (measurable_id.sub measurable_const))

private lemma lpNorm_clipBall_sub_le {d : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (x : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 ≤ ρ) (y : EuclideanSpace ℝ (Fin d)) :
    Convex.lpNorm q (clipBall q x ρ y - x) ≤ ρ := by
  have hsub : clipBall q x ρ y - x = min 1 (ρ / Convex.lpNorm q (y - x)) • (y - x) := by
    simp [clipBall]
  rw [hsub, Convex.lpNorm_smul (Fact.out : 1 ≤ q)]
  by_cases hy : Convex.lpNorm q (y - x) = 0
  · simp [hy, hρ]
  · have hy_pos : 0 < Convex.lpNorm q (y - x) :=
      lt_of_le_of_ne (Convex.lpNorm_nonneg q _) (Ne.symm hy)
    rw [abs_of_nonneg (le_min zero_le_one (div_nonneg hρ hy_pos.le))]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hy_pos.le).trans
      (le_of_eq (div_mul_cancel₀ ρ hy_pos.ne'))

private lemma clipBall_eq_self_of_le {d : ℕ} {q : ℝ≥0∞}
    {x : EuclideanSpace ℝ (Fin d)} {ρ : ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hy : Convex.lpNorm q (y - x) ≤ ρ) : clipBall q x ρ y = y := by
  by_cases h0 : Convex.lpNorm q (y - x) = 0
  · have hy_eq : y = x := sub_eq_zero.1 ((Convex.lpNorm_eq_zero_iff q (y - x)).1 h0)
    subst hy_eq; simp [clipBall]
  · have hy_pos : 0 < Convex.lpNorm q (y - x) :=
      lt_of_le_of_ne (Convex.lpNorm_nonneg q _) (Ne.symm h0)
    simp [clipBall, min_eq_left ((one_le_div hy_pos).2 hy)]

private lemma integrable_clipBall {d : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (x : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] :
    Integrable (clipBall q x ρ) P := by
  refine Integrable.of_bound (measurable_clipBall q x ρ).aestronglyMeasurable
    (‖x‖ + normRatioConst (d := d) 2 q * ρ) (ae_of_all P fun y ↦ ?_)
  calc ‖clipBall q x ρ y‖
      = ‖x + (clipBall q x ρ y - x)‖ := by congr 1; abel
    _ ≤ ‖x‖ + Convex.lpNorm 2 (clipBall q x ρ y - x) := by
          rw [Convex.lpNorm_two_eq]; exact norm_add_le _ _
    _ ≤ ‖x‖ + normRatioConst (d := d) 2 q * Convex.lpNorm q (clipBall q x ρ y - x) :=
          add_le_add le_rfl (lpNorm_le_normRatioConst_mul 2 q _)
    _ ≤ ‖x‖ + normRatioConst (d := d) 2 q * ρ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (lpNorm_clipBall_sub_le q x hρ y)
            (normRatioConst_nonneg 2 q))

private lemma lpNorm_integral_le_integral_lpNorm {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {P : Measure (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    Convex.lpNorm p (∫ y, g y ∂P) ≤ ∫ y, Convex.lpNorm p (g y) ∂P := by
  let L := PiLp.idCLE ℝ (Fin d) 2 p
  have heq : ∀ u : EuclideanSpace ℝ (Fin d), WithLp.toLp p u.ofLp = L u := fun u ↦ by
    ext i
    simp [L, PiLp.idCLE_apply]
  rw [Convex.lpNorm_def, heq, ← L.integral_comp_comm]
  refine (norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (ae_of_all P fun y ↦ ?_))
  dsimp only
  rw [Convex.lpNorm_def, heq]

private lemma lpNorm_grad_clipBall_diff_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] {r rStar : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ rStar)]
    (hr : r.HolderConjugate rStar) (hf : Differentiable ℝ f) {G : ℝ} (hG : 0 ≤ G)
    (hlip : IsLpLipschitz f r G) (x : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ)
    (y : EuclideanSpace ℝ (Fin d)) :
    Convex.lpNorm p (gradient f (clipBall q x ρ y) - gradient f y) ≤
      (2 * normRatioConst (d := d) p rStar * G / ρ ^ 2) * Convex.lpNorm q (y - x) ^ 2 := by
  have hC := normRatioConst_nonneg (d := d) p rStar
  have hfac : 0 ≤ 2 * normRatioConst (d := d) p rStar * G / ρ ^ 2 := by positivity
  by_cases hy : Convex.lpNorm q (y - x) ≤ ρ
  · rw [clipBall_eq_self_of_le hy, sub_self, Convex.lpNorm_zero]
    exact mul_nonneg hfac (sq_nonneg _)
  · have hsq_le : ρ ^ 2 ≤ Convex.lpNorm q (y - x) ^ 2 :=
      sq_le_sq' (by linarith) (lt_of_not_ge hy).le
    have hbd : ∀ z, Convex.lpNorm p (gradient f z) ≤ normRatioConst (d := d) p rStar * G :=
      fun z ↦ (lpNorm_le_normRatioConst_mul p rStar _).trans
        (mul_le_mul_of_nonneg_left (lpNorm_gradient_le_of_isLpLipschitz hr hG hlip (hf z)) hC)
    calc Convex.lpNorm p (gradient f (clipBall q x ρ y) - gradient f y)
        = Convex.lpNorm p (gradient f (clipBall q x ρ y) + (-gradient f y)) := by
            rw [sub_eq_add_neg]
      _ ≤ Convex.lpNorm p (gradient f (clipBall q x ρ y)) + Convex.lpNorm p (gradient f y) := by
            simpa [Convex.lpNorm_neg] using
              Convex.lpNorm_add_le (Fact.out : 1 ≤ p) _ (-gradient f y)
      _ ≤ 2 * normRatioConst (d := d) p rStar * G := by
            linarith [hbd (clipBall q x ρ y), hbd y]
      _ = (2 * normRatioConst (d := d) p rStar * G / ρ ^ 2) * ρ ^ 2 := by field_simp [hρ.ne']
      _ ≤ (2 * normRatioConst (d := d) p rStar * G / ρ ^ 2) * Convex.lpNorm q (y - x) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le hfac

private lemma exists_feasible_lpStationary_lt {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {p q : ℝ≥0∞} {lam eps : ℝ}
    (hf : Differentiable ℝ f) {x : EuclideanSpace ℝ (Fin d)}
    (hx : lpStationarityMeasure f p q lam x ≤ eps) (k : ℕ) :
    ∃ P : Measure (EuclideanSpace ℝ (Fin d)), IsFeasibleLpStationary f q x P ∧
      Convex.lpNorm p (∫ y, gradient f y ∂P) + lam * ∫ y, Convex.lpNorm q (y - x) ^ 2 ∂P ≤
        eps + 1 / ((k : ℝ) + 1) := by
  let S : Set ℝ := {r : ℝ | ∃ P : Measure (EuclideanSpace ℝ (Fin d)),
    IsFeasibleLpStationary f q x P ∧
    r = Convex.lpNorm p (∫ y, gradient f y ∂P) + lam * ∫ y, Convex.lpNorm q (y - x) ^ 2 ∂P}
  have hS_ne : S.Nonempty := ⟨_, ⟨Measure.dirac x, isFeasibleLpStationary_dirac q (hf x), rfl⟩⟩
  obtain ⟨r, ⟨P, hP, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt hS_ne
    (lt_of_le_of_lt hx (lt_add_of_pos_right eps (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))))
  exact ⟨P, hP, hr_lt.le⟩

/-- **Reduction Lemma (`lem:reduction`)**: an `(λ, ε)`-`ℓ_{p,q}`-stationary point `x` of a
differentiable `G`-`ℓ_r`-Lipschitz function `f` yields, for any `ρ > 0`, a nearby point `xt`
with `‖xt - x‖_q ≤ ρ` and Version-2 `2ρ`-Goldstein stationarity bounded by
`ε * (1 + 2 C_{p, r_*} G / (λ ρ^2))`. -/
theorem lem_reduction {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {p q r rStar : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] [Fact (1 ≤ rStar)]
    (hr : r.HolderConjugate rStar) (hf : Differentiable ℝ f) {G : ℝ} (hG : 0 ≤ G)
    (hlip : IsLpLipschitz f r G) {lam ρ eps : ℝ} (hlam : 0 < lam) (hρ : 0 < ρ)
    (heps : 0 ≤ eps) {x : EuclideanSpace ℝ (Fin d)}
    (hx : lpStationarityMeasure f p q lam x ≤ eps) :
    ∃ xt : EuclideanSpace ℝ (Fin d), Convex.lpNorm q (xt - x) ≤ ρ ∧
      goldsteinMeasureV2 f p q (2 * ρ) xt ≤
        eps * (1 + 2 * normRatioConst (d := d) p rStar * G / (lam * ρ ^ 2)) := by
  choose P hP hP_bound using fun k : ℕ ↦ exists_feasible_lpStationary_lt hf hx k
  let Ptilde : ℕ → Measure (EuclideanSpace ℝ (Fin d)) := fun k ↦
    Measure.map (clipBall q x ρ) (P k)
  let xtSeq : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ ∫ y, clipBall q x ρ y ∂(P k)
  have hP_prob : ∀ k, IsProbabilityMeasure (P k) := fun k ↦ (hP k).1
  have hPtilde_prob : ∀ k, IsProbabilityMeasure (Ptilde k) := fun k ↦
    have : IsProbabilityMeasure (P k) := hP_prob k
    (Measure.isProbabilityMeasure_map_iff (measurable_clipBall q x ρ).aemeasurable).2 (hP_prob k)
  have hxt_ball : ∀ k, xtSeq k ∈ lpBall q x ρ := fun k ↦ by
    have : IsProbabilityMeasure (P k) := hP_prob k
    rw [mem_lpBall_iff]
    have hsub : xtSeq k - x = ∫ y, (clipBall q x ρ y - x) ∂(P k) := by
      rw [integral_sub (integrable_clipBall q x hρ.le (P k)) (integrable_const x),
        integral_const, probReal_univ, one_smul]
    have hint_norm : Integrable (fun y ↦ Convex.lpNorm q (clipBall q x ρ y - x)) (P k) :=
      Integrable.of_bound ((measurable_lpNorm q).comp ((measurable_clipBall q x ρ).sub
        measurable_const)).aestronglyMeasurable ρ (ae_of_all (P k) fun y ↦ by
          rw [Real.norm_of_nonneg (Convex.lpNorm_nonneg q _)]
          exact lpNorm_clipBall_sub_le q x hρ.le y)
    rw [hsub]
    calc Convex.lpNorm q (∫ y, (clipBall q x ρ y - x) ∂(P k))
        ≤ ∫ y, Convex.lpNorm q (clipBall q x ρ y - x) ∂(P k) :=
            lpNorm_integral_le_integral_lpNorm q
      _ ≤ ∫ _y, ρ ∂(P k) :=
          integral_mono hint_norm (integrable_const ρ) fun y ↦ lpNorm_clipBall_sub_le q x hρ.le y
      _ = ρ := by simp [probReal_univ]
  have hPtilde_bound : ∀ k, Convex.lpNorm p (∫ y, gradient f y ∂(Ptilde k)) ≤
      (eps + 1 / ((k : ℝ) + 1)) *
        (1 + 2 * normRatioConst (d := d) p rStar * G / (lam * ρ ^ 2)) := fun k ↦ by
    have : IsProbabilityMeasure (P k) := hP_prob k
    have hint_grad : Integrable (fun y ↦ gradient f y) (P k) := (hP k).2.2.2.2.1
    have hint_sq : Integrable (fun y ↦ Convex.lpNorm q (y - x) ^ 2) (P k) := (hP k).2.2.2.2.2
    have hmap_grad : ∫ y, gradient f y ∂(Ptilde k) =
        ∫ y, gradient f (clipBall q x ρ y) ∂(P k) :=
      integral_map (measurable_clipBall q x ρ).aemeasurable
        (measurable_gradient_of_differentiable hf).aestronglyMeasurable
    have hint_comp : Integrable (fun y ↦ gradient f (clipBall q x ρ y)) (P k) :=
      (integrable_map_measure (measurable_gradient_of_differentiable hf).aestronglyMeasurable
        (measurable_clipBall q x ρ).aemeasurable).1
        (integrable_gradient_of_isLpLipschitz hr hf hG hlip (Ptilde k))
    have hC := normRatioConst_nonneg (d := d) p rStar
    have hfac : 0 ≤ 2 * normRatioConst (d := d) p rStar * G / ρ ^ 2 := by positivity
    have hint_diff_norm : Integrable
        (fun y ↦ Convex.lpNorm p (gradient f (clipBall q x ρ y) - gradient f y)) (P k) := by
      have hmeas : Measurable
          (fun y ↦ Convex.lpNorm p (gradient f (clipBall q x ρ y) - gradient f y)) :=
        (measurable_lpNorm p).comp (((measurable_gradient_of_differentiable hf).comp
          (measurable_clipBall q x ρ)).sub (measurable_gradient_of_differentiable hf))
      exact (hint_sq.const_mul (2 * normRatioConst (d := d) p rStar * G / ρ ^ 2)).mono
        hmeas.aestronglyMeasurable (ae_of_all (P k) fun y ↦ by
          rw [Real.norm_of_nonneg (Convex.lpNorm_nonneg p _),
            Real.norm_of_nonneg (mul_nonneg hfac (sq_nonneg _))]
          exact lpNorm_grad_clipBall_diff_le p q hr hf hG hlip x hρ y)
    have hdecomp : ∫ y, gradient f (clipBall q x ρ y) ∂(P k) =
        (∫ y, gradient f y ∂(P k)) +
          ∫ y, (gradient f (clipBall q x ρ y) - gradient f y) ∂(P k) := by
      rw [integral_sub hint_comp hint_grad, add_sub_cancel]
    have hJ_div : ∫ y, Convex.lpNorm q (y - x) ^ 2 ∂(P k) ≤ (eps + 1 / ((k : ℝ) + 1)) / lam :=
      (le_div_iff₀ hlam).2
        (by linarith [hP_bound k, Convex.lpNorm_nonneg p (∫ y, gradient f y ∂(P k))])
    have hg_le : Convex.lpNorm p (∫ y, gradient f y ∂(P k)) ≤ eps + 1 / ((k : ℝ) + 1) := by
      have h2 : 0 ≤ lam * ∫ y, Convex.lpNorm q (y - x) ^ 2 ∂(P k) :=
        mul_nonneg hlam.le (integral_nonneg fun _ ↦ sq_nonneg _)
      linarith [hP_bound k]
    calc Convex.lpNorm p (∫ y, gradient f y ∂(Ptilde k))
        = Convex.lpNorm p ((∫ y, gradient f y ∂(P k)) +
            ∫ y, (gradient f (clipBall q x ρ y) - gradient f y) ∂(P k)) := by
            rw [hmap_grad, hdecomp]
      _ ≤ Convex.lpNorm p (∫ y, gradient f y ∂(P k)) +
            Convex.lpNorm p (∫ y, (gradient f (clipBall q x ρ y) - gradient f y) ∂(P k)) :=
            Convex.lpNorm_add_le (Fact.out : 1 ≤ p) _ _
      _ ≤ (eps + 1 / ((k : ℝ) + 1)) +
            ∫ y, Convex.lpNorm p (gradient f (clipBall q x ρ y) - gradient f y) ∂(P k) :=
            add_le_add hg_le (lpNorm_integral_le_integral_lpNorm p)
      _ ≤ (eps + 1 / ((k : ℝ) + 1)) + (2 * normRatioConst (d := d) p rStar * G / ρ ^ 2) *
              ∫ y, Convex.lpNorm q (y - x) ^ 2 ∂(P k) := by
            rw [← integral_const_mul]
            exact add_le_add le_rfl (integral_mono hint_diff_norm (hint_sq.const_mul _)
              (lpNorm_grad_clipBall_diff_le p q hr hf hG hlip x hρ))
      _ ≤ (eps + 1 / ((k : ℝ) + 1)) + (2 * normRatioConst (d := d) p rStar * G / ρ ^ 2) *
              ((eps + 1 / ((k : ℝ) + 1)) / lam) := by gcongr
      _ = (eps + 1 / ((k : ℝ) + 1)) *
            (1 + 2 * normRatioConst (d := d) p rStar * G / (lam * ρ ^ 2)) := by
            field_simp [hlam.ne', hρ.ne']
  obtain ⟨xStar, hxStar, φ, hφ_mono, hxStar_tend⟩ :=
    (isCompact_lpBall q x ρ).tendsto_subseq hxt_ball
  let rSeq : ℕ → ℝ := fun k ↦ Convex.lpNorm q (xStar - xtSeq (φ k))
  let alpha : ℕ → ℝ := fun k ↦ rSeq k / (rSeq k + 2 * ρ)
  let zSeq : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦
    if rSeq k = 0 then xStar else xStar + (2 * ρ / rSeq k) • (xStar - xtSeq (φ k))
  let Q : ℕ → Measure (EuclideanSpace ℝ (Fin d)) := fun k ↦
    ENNReal.ofReal (1 - alpha k) • Ptilde (φ k) +
      ENNReal.ofReal (alpha k) • Measure.dirac (zSeq k)
  have hr_nonneg : ∀ k, 0 ≤ rSeq k := fun k ↦ Convex.lpNorm_nonneg q _
  have hden_pos : ∀ k, 0 < rSeq k + 2 * ρ := fun k ↦ by linarith [hr_nonneg k]
  have halpha_nonneg : ∀ k, 0 ≤ alpha k := fun k ↦ div_nonneg (hr_nonneg k) (hden_pos k).le
  have halpha_le_one : ∀ k, alpha k ≤ 1 := fun k ↦ (div_le_one (hden_pos k)).2 (by linarith)
  have hQ_feasible : ∀ k, IsFeasibleGoldsteinV2 f q (2 * ρ) xStar (Q k) := fun k ↦ by
    have : IsProbabilityMeasure (P (φ k)) := hP_prob (φ k)
    have : IsProbabilityMeasure (Ptilde (φ k)) := hPtilde_prob (φ k)
    have h1a : 0 ≤ 1 - alpha k := sub_nonneg.2 (halpha_le_one k)
    have hsum : (1 - alpha k) + alpha k = 1 := by ring
    have hQ_prob : IsProbabilityMeasure (Q k) := ⟨by
      simp [Q, measure_univ, ← ENNReal.ofReal_add h1a (halpha_nonneg k), hsum]⟩
    have hPtilde_ball : Ptilde (φ k) (lpBall q xStar (2 * ρ)) = 1 := by
      have hx_ball : Ptilde (φ k) (lpBall q x ρ) = 1 := by
        rw [show Ptilde (φ k) = Measure.map (clipBall q x ρ) (P (φ k)) from rfl,
          Measure.map_apply (measurable_clipBall q x ρ) (measurableSet_lpBall q x ρ)]
        have hpre : clipBall q x ρ ⁻¹' lpBall q x ρ = Set.univ := by
          ext y; simp [mem_lpBall_iff, lpNorm_clipBall_sub_le q x hρ.le y]
        rw [hpre, measure_univ]
      have hsub : lpBall q x ρ ⊆ lpBall q xStar (2 * ρ) := fun y hy ↦ by
        rw [mem_lpBall_iff] at hy hxStar ⊢
        have hsw : Convex.lpNorm q (x - xStar) = Convex.lpNorm q (xStar - x) :=
          Convex.lpNorm_sub_comm q x xStar
        linarith [lpNorm_sub_le q y x xStar]
      exact le_antisymm prob_le_one (hx_ball.symm.trans_le (measure_mono hsub))
    have hz_ball : zSeq k ∈ lpBall q xStar (2 * ρ) := by
      rw [mem_lpBall_iff]
      by_cases hr0 : rSeq k = 0
      · simp [zSeq, hr0, hρ.le]
      · have hr_pos : 0 < rSeq k := lt_of_le_of_ne (hr_nonneg k) (Ne.symm hr0)
        simp only [zSeq, hr0, ↓reduceIte, add_sub_cancel_left]
        rw [Convex.lpNorm_smul (Fact.out : 1 ≤ q),
          abs_of_nonneg (div_nonneg (by positivity) hr_pos.le)]
        exact le_of_eq (div_mul_cancel₀ _ hr_pos.ne')
    have hQ_ball : Q k (lpBall q xStar (2 * ρ)) = 1 := by
      simp [Q, hPtilde_ball, Measure.dirac_apply_of_mem hz_ball,
        ← ENNReal.ofReal_add h1a (halpha_nonneg k), hsum]
    have hQ_mean : ∫ y, y ∂(Q k) = xStar := by
      have hint1 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ y)
          (ENNReal.ofReal (1 - alpha k) • Ptilde (φ k)) :=
        ((integrable_map_measure measurable_id.aestronglyMeasurable
          (measurable_clipBall q x ρ).aemeasurable).2
          (integrable_clipBall q x hρ.le (P (φ k)))).smul_measure ENNReal.ofReal_ne_top
      have hint2 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ y)
          (ENNReal.ofReal (alpha k) • Measure.dirac (zSeq k)) :=
        (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
      have hmean_Ptilde : ∫ y, y ∂(Ptilde (φ k)) = xtSeq (φ k) :=
        integral_map (measurable_clipBall q x ρ).aemeasurable measurable_id.aestronglyMeasurable
      rw [show Q k = ENNReal.ofReal (1 - alpha k) • Ptilde (φ k) +
          ENNReal.ofReal (alpha k) • Measure.dirac (zSeq k) from rfl,
        integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal h1a, ENNReal.toReal_ofReal (halpha_nonneg k),
        hmean_Ptilde, integral_dirac]
      by_cases hr0 : rSeq k = 0
      · have hx_eq : xStar = xtSeq (φ k) :=
          sub_eq_zero.1 ((Convex.lpNorm_eq_zero_iff q _).1 hr0)
        simp [alpha, zSeq, hr0, hx_eq]
      · have hr_pos : 0 < rSeq k := lt_of_le_of_ne (hr_nonneg k) (Ne.symm hr0)
        have hmul_eq : alpha k * (2 * ρ / rSeq k) = 1 - alpha k := by
          dsimp only [alpha]; field_simp [hr_pos.ne', (hden_pos k).ne']; ring
        simp only [zSeq, hr0, ↓reduceIte, smul_add, smul_smul, hmul_eq]
        calc (1 - alpha k) • xtSeq (φ k) +
              (alpha k • xStar + (1 - alpha k) • (xStar - xtSeq (φ k)))
            = ((1 - alpha k) + alpha k) • xStar := by rw [smul_sub, add_smul]; abel
          _ = xStar := by rw [hsum, one_smul]
    exact ⟨hQ_prob, hQ_ball, hQ_mean, ae_of_all _ fun y ↦ hf y,
      integrable_gradient_of_isLpLipschitz hr hf hG hlip (Q k)⟩
  have hQ_bound : ∀ k, goldsteinMeasureV2 f p q (2 * ρ) xStar ≤
      (eps + 1 / ((φ k : ℝ) + 1)) *
        (1 + 2 * normRatioConst (d := d) p rStar * G / (lam * ρ ^ 2)) +
        alpha k * (normRatioConst (d := d) p rStar * G) := fun k ↦ by
    have : IsProbabilityMeasure (Ptilde (φ k)) := hPtilde_prob (φ k)
    have h1a : 0 ≤ 1 - alpha k := sub_nonneg.2 (halpha_le_one k)
    have hint1 := (integrable_gradient_of_isLpLipschitz hr hf hG hlip
      (Ptilde (φ k))).smul_measure (ENNReal.ofReal_ne_top : ENNReal.ofReal (1 - alpha k) ≠ ⊤)
    have hint2 := (integrable_dirac eNorm_lt_top (a := zSeq k) (f := gradient f)).smul_measure
      (ENNReal.ofReal_ne_top : ENNReal.ofReal (alpha k) ≠ ⊤)
    have hgrad_int : ∫ y, gradient f y ∂(Q k) =
        (1 - alpha k) • ∫ y, gradient f y ∂(Ptilde (φ k)) + alpha k • gradient f (zSeq k) := by
      rw [show Q k = ENNReal.ofReal (1 - alpha k) • Ptilde (φ k) +
          ENNReal.ofReal (alpha k) • Measure.dirac (zSeq k) from rfl,
        integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal h1a, ENNReal.toReal_ofReal (halpha_nonneg k), integral_dirac]
    have hgrad_z : Convex.lpNorm p (gradient f (zSeq k)) ≤ normRatioConst (d := d) p rStar * G :=
      (lpNorm_le_normRatioConst_mul p rStar _).trans (mul_le_mul_of_nonneg_left
        (lpNorm_gradient_le_of_isLpLipschitz hr hG hlip (hf _)) (normRatioConst_nonneg p rStar))
    calc goldsteinMeasureV2 f p q (2 * ρ) xStar
        ≤ Convex.lpNorm p (∫ y, gradient f y ∂(Q k)) :=
            goldsteinMeasureV2_le_of_feasible (hQ_feasible k)
      _ = Convex.lpNorm p ((1 - alpha k) • ∫ y, gradient f y ∂(Ptilde (φ k)) +
            alpha k • gradient f (zSeq k)) := by rw [hgrad_int]
      _ ≤ (1 - alpha k) * Convex.lpNorm p (∫ y, gradient f y ∂(Ptilde (φ k))) +
            alpha k * Convex.lpNorm p (gradient f (zSeq k)) := by
            simpa [Convex.lpNorm_smul (Fact.out : 1 ≤ p), abs_of_nonneg h1a,
              abs_of_nonneg (halpha_nonneg k)] using
              Convex.lpNorm_add_le (Fact.out : 1 ≤ p)
                ((1 - alpha k) • ∫ y, gradient f y ∂(Ptilde (φ k)))
                (alpha k • gradient f (zSeq k))
      _ ≤ 1 * Convex.lpNorm p (∫ y, gradient f y ∂(Ptilde (φ k))) +
            alpha k * (normRatioConst (d := d) p rStar * G) :=
            add_le_add (mul_le_mul_of_nonneg_right (sub_le_self 1 (halpha_nonneg k))
              (Convex.lpNorm_nonneg p _)) (mul_le_mul_of_nonneg_left hgrad_z (halpha_nonneg k))
      _ ≤ (eps + 1 / ((φ k : ℝ) + 1)) *
            (1 + 2 * normRatioConst (d := d) p rStar * G / (lam * ρ ^ 2)) +
            alpha k * (normRatioConst (d := d) p rStar * G) := by
            rw [one_mul]; exact add_le_add (hPtilde_bound (φ k)) le_rfl
  have hinv_tend : Tendsto (fun k : ℕ ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) := by
    have hnat : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    simpa only [one_div] using hnat
  have hr_tend : Tendsto rSeq atTop (𝓝 0) := by
    have hsub : Tendsto (fun k ↦ xStar - xtSeq (φ k)) atTop (𝓝 (xStar - xStar)) :=
      tendsto_const_nhds.sub hxStar_tend
    rw [sub_self] at hsub
    change Tendsto (fun k ↦ Convex.lpNorm q (xStar - xtSeq (φ k))) atTop (𝓝 0)
    rw [← Convex.lpNorm_zero q]
    exact (continuous_lpNorm q).continuousAt.tendsto.comp hsub
  have halpha_tend : Tendsto alpha atTop (𝓝 0) := by
    have hdiv : Tendsto (fun k ↦ rSeq k / (rSeq k + 2 * ρ)) atTop (𝓝 (0 / (0 + 2 * ρ))) :=
      hr_tend.div (hr_tend.add tendsto_const_nhds) (by positivity)
    rw [zero_div] at hdiv
    exact hdiv
  have hrhs_tend : Tendsto (fun k : ℕ ↦
      (eps + 1 / ((φ k : ℝ) + 1)) *
        (1 + 2 * normRatioConst (d := d) p rStar * G / (lam * ρ ^ 2)) +
        alpha k * (normRatioConst (d := d) p rStar * G)) atTop
      (𝓝 (eps * (1 + 2 * normRatioConst (d := d) p rStar * G / (lam * ρ ^ 2)))) := by
    simpa using ((tendsto_const_nhds.add hinv_tend).mul_const
      (1 + 2 * normRatioConst (d := d) p rStar * G / (lam * ρ ^ 2))).add
      (halpha_tend.mul_const (normRatioConst (d := d) p rStar * G))
  exact ⟨xStar, mem_lpBall_iff.1 hxStar, ge_of_tendsto hrhs_tend (Eventually.of_forall hQ_bound)⟩

/-- **Corollary (`cor:reduction-l1-linf-delta`)**: specialization of `lem_reduction` to
`p = 1`, `q = ∞`, `r = ∞` (dual `r_* = 1`, `C_{1,1} ≤ 1`), and `ρ = δ / 2`. -/
theorem cor_reduction_l1_linf_delta {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) {G : ℝ} (hG : 0 ≤ G) (hlip : IsLpLipschitz f ⊤ G)
    {lam δ eps : ℝ} (hlam : 0 < lam) (hδ : 0 < δ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : lpStationarityMeasure f 1 ⊤ lam x ≤ eps) :
    ∃ xt : EuclideanSpace ℝ (Fin d), Convex.lpNorm ⊤ (xt - x) ≤ δ / 2 ∧
      goldsteinMeasureV2 f 1 ⊤ δ xt ≤ eps * (1 + 8 * G / (lam * δ ^ 2)) := by
  have heps : 0 ≤ eps := (lpStationarityMeasure_nonneg hlam.le).trans hx
  obtain ⟨xt, hxt_dist, hxt_stat⟩ := lem_reduction ENNReal.HolderConjugate.top_one hf hG hlip
    hlam (half_pos hδ) heps hx
  rw [show 2 * (δ / 2) = δ by ring] at hxt_stat
  have hC : normRatioConst (d := d) 1 1 ≤ 1 := normRatioConst_one_one
  have hden : 0 < lam * (δ / 2) ^ 2 := by positivity
  have hmul : 1 + 2 * normRatioConst (d := d) 1 1 * G / (lam * (δ / 2) ^ 2) ≤
      1 + 8 * G / (lam * δ ^ 2) := by
    calc 1 + 2 * normRatioConst (d := d) 1 1 * G / (lam * (δ / 2) ^ 2)
        ≤ 1 + 2 * 1 * G / (lam * (δ / 2) ^ 2) := by gcongr
      _ = 1 + 8 * G / (lam * δ ^ 2) := by ring
  exact ⟨xt, hxt_dist, hxt_stat.trans (mul_le_mul_of_nonneg_left hmul heps)⟩

end Reduction

end Papers.arxiv_2604_15416

end

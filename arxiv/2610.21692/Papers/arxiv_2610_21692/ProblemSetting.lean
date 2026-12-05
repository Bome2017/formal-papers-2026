module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanpeng Liang and Luo Luo,
   "On the Complexity of Finding Stationary Points in Stochastic (L_0, L_1)-Smooth Nonconvex
   Optimization", arXiv:2610.21692 (v1), https://arxiv.org/abs/2610.21692.
   Original paper copyright (c) 2026 Yanpeng Liang, Luo Luo (retained under license), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode (Sec. 5 disclaimer of warranties;
   provided without warranties). Modifications: mathematical statements and proofs translated
   and formalized in Lean 4; no endorsement by the original authors or licensor is implied.
   See README.md. -/

public import PaperLib.Optimization.FirstOrder.NormalizedSGD
public import PaperLib.Optimization.FirstOrder.ZeroChainExt

import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Problem Setting: Function Class, $p$-BCM Oracles, and Distributional SFO Complexity

Formalization of Section 2 (`\label{sec:Preliminaries}`) of Yanpeng Liang and Luo Luo, *On the
Complexity of Finding Stationary Points in Stochastic $(L_0, L_1)$-Smooth Nonconvex Optimization*
(`arXiv:2610.21692v1`), under standard Lean axioms:

1. **Vector support and $(L_0, L_1)$-smooth function class**: Euclidean support `vecSupp`, bridge to
   coordinate progress `Optimization.coordProg`, and the $(L_0, L_1)$-smooth bounded-gap function
   class `funcClass d L₀ L₁ Δ` (`\eqref{eq:function-class}`), together with the infimum-free
   characterization `mem_funcClass_iff_forall_sub_le` and parameter monotonicity.
2. **Distributional stochastic first-order problem instances**: `DistributionalSFO d L₀ L₁ Δ σ p`
   packaging a random function distribution $P_f$ supported on `funcClass d L₀ L₁ Δ` and a
   $(p, \sigma)$-BCM stochastic first-order oracle family (`Optimization.IsPBCMOracle`), with
   point-mass embedding `DistributionalSFO.ofSingle` and parameter monotonicity.
3. **Algorithm rollout, stationarity achievement, and minimax distributional complexity**: finite
   rollout measure `rolloutMeasure` and query evaluation `rolloutQuery`
   (`\eqref{eq:algorithm-protocol}`), extended-nonnegative Lebesgue-integral stationarity
   predicate `AchievesStationarity` (with exact equivalence
   `achievesStationarity_iff_integrable_integral_le` to Bochner integrability and
   expectation $\le \varepsilon$, plus the Markov lower-bound criterion
   `not_achievesStationarity_of_prob_ge`), per-instance complexity `algComplexity`, dimension-fixed
   minimax complexity `distComplexityDim`, dimension-free distributional complexity `distComplexity`
   (`\eqref{eq:distributional-complexity}`), monotonicity in $L_1$, and minimax hard-function
   witness extraction.

## Main declarations

- **Support & function class**: `vecSupp`, `mem_vecSupp_iff`, `le_coordProg_zero_of_mem_vecSupp`,
  `coordProg_zero_eq_sup_vecSupp`, `funcClass`, `mem_funcClass_iff`,
  `mem_funcClass_iff_forall_sub_le`, `funcClass_mono`, `funcClass_mono_L1`.
- **Distributional SFO instances**: `DistributionalSFO`, `DistributionalSFO.mono`,
  `DistributionalSFO.mono_L1`, `DistributionalSFO.ofSingle`, `nonempty_distributionalSFO`.
- **Rollout & stationarity**: `rolloutMeasure`, `rolloutQuery`, `measurable_rolloutQuery`,
  `measurable_norm_grad_rolloutQuery`, `AchievesStationarity`,
  `achievesStationarity_iff_integrable_integral_le`, `not_achievesStationarity_of_prob_ge`.
- **Distributional complexity**: `algComplexity`, `distComplexityDim`, `distComplexity`,
  `le_distComplexity_of_dim`, `lt_distComplexityDim_of_forall_alg`,
  `lt_distComplexity_of_forall_alg`, `distComplexityDim_le_of_exists_alg`,
  `distComplexityDim_mono_L1`, `distComplexity_mono_L1`,
  `exists_hard_instance_of_lt_distComplexity`.

## Source correspondence

- Section 2.1 (`\label{sec:Preliminaries}`): `vecSupp`, `le_coordProg_zero_of_mem_vecSupp`,
  `coordProg_zero_eq_sup_vecSupp`.
- `\eqref{eq:function-class}`: `funcClass`, `mem_funcClass_iff`, `mem_funcClass_iff_forall_sub_le`.
- `\eqref{eq:algorithm-protocol}`: `DistributionalSFO`, `rolloutMeasure`, `rolloutQuery`.
- `\eqref{eq:distributional-complexity}` and minimax note (lines 224–226): `AchievesStationarity`,
  `achievesStationarity_iff_integrable_integral_le`, `algComplexity`, `distComplexityDim`,
  `distComplexity`, `exists_hard_instance_of_lt_distComplexity`.
-/

public section

namespace Papers.arxiv_2610_21692

open Finset MeasureTheory Optimization Set
open scoped ENNReal Gradient RealInnerProductSpace

/-! ### 1. Euclidean support and the $(L_0, L_1)$-smooth function class -/

/-- Coordinate support $\{i \in [d] : x_i \ne 0\}$ of a vector $x \in \mathbb{R}^d$. -/
noncomputable def vecSupp {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Finset (Fin d) :=
  have := Classical.decPred (fun i : Fin d ↦ x i ≠ 0)
  Finset.univ.filter (fun i : Fin d ↦ x i ≠ 0)

/-- Definitional unfolding of `vecSupp`. -/
theorem vecSupp_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    vecSupp x = (have := Classical.decPred (fun i : Fin d ↦ x i ≠ 0)
      Finset.univ.filter (fun i : Fin d ↦ x i ≠ 0)) := by
  rfl

/-- Membership in `vecSupp x` holds if and only if the $i$-th coordinate of $x$ is nonzero. -/
@[simp, grind =]
theorem mem_vecSupp_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {i : Fin d} :
    i ∈ vecSupp x ↔ x i ≠ 0 := by
  rw [vecSupp_def]
  simp

/-- The zero vector in $\mathbb{R}^d$ has empty coordinate support. -/
@[simp, grind =]
theorem vecSupp_zero (d : ℕ) : vecSupp (0 : EuclideanSpace ℝ (Fin d)) = ∅ := by
  ext i
  simp

/-- Every nonzero coordinate index `i ∈ vecSupp x` satisfies `i.val + 1 ≤ coordProg 0 x`. -/
theorem le_coordProg_zero_of_mem_vecSupp {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hi : i ∈ vecSupp x) :
    i.val + 1 ≤ coordProg 0 x :=
  Nat.succ_le_of_lt (lt_coordProg_of_lt_abs (abs_pos.mpr (mem_vecSupp_iff.mp hi)))

/-- Threshold-$0$ coordinate progress `coordProg 0 x` equals the supremum of `i.val + 1` over
`vecSupp x`. -/
theorem coordProg_zero_eq_sup_vecSupp {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    coordProg 0 x = (vecSupp x).sup (fun i ↦ i.val + 1) := by
  rw [coordProg_def]
  congr 1
  ext i
  simp [abs_pos]

/-- The $(L_0, L_1)$-smooth function class $\mathcal{F}(L_0, L_1, \Delta)$ on $\mathbb{R}^d$,
consisting of locally $(L_0, L_1)$-smooth objectives $f : \mathbb{R}^d \to \mathbb{R}$ that are
bounded below and satisfy $f(0) - \inf_{x \in \mathbb{R}^d} f(x) \le \Delta$. -/
def funcClass (d : ℕ) (L₀ L₁ Δ : ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | IsLocalL0L1Smooth L₀ L₁ f ∧ BddBelow (Set.range f) ∧ f 0 - sInf (Set.range f) ≤ Δ}

/-- Definitional unfolding of `funcClass`. -/
theorem funcClass_def (d : ℕ) (L₀ L₁ Δ : ℝ) :
    funcClass d L₀ L₁ Δ =
      {f | IsLocalL0L1Smooth L₀ L₁ f ∧ BddBelow (Set.range f) ∧ f 0 - sInf (Set.range f) ≤ Δ} := by
  rfl

/-- Membership characterization for `funcClass d L₀ L₁ Δ`. -/
@[simp, grind =]
theorem mem_funcClass_iff {d : ℕ} {L₀ L₁ Δ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ funcClass d L₀ L₁ Δ ↔
      IsLocalL0L1Smooth L₀ L₁ f ∧ BddBelow (Set.range f) ∧ f 0 - sInf (Set.range f) ≤ Δ := by
  rfl

/-- Infimum-free characterization of `funcClass d L₀ L₁ Δ`: $f \in \mathcal{F}(L_0, L_1, \Delta)$
if and only if $f$ is locally $(L_0, L_1)$-smooth and $f(0) - f(x) \le \Delta$ for all
$x \in \mathbb{R}^d$. -/
theorem mem_funcClass_iff_forall_sub_le {d : ℕ} {L₀ L₁ Δ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ funcClass d L₀ L₁ Δ ↔ IsLocalL0L1Smooth L₀ L₁ f ∧ ∀ x, f 0 - f x ≤ Δ := by
  rw [mem_funcClass_iff]
  refine ⟨fun ⟨hf, hbdd, hgap⟩ ↦ ⟨hf, fun x ↦ ?_⟩, fun ⟨hf, hsub⟩ ↦ ⟨hf, ?_, ?_⟩⟩
  · have hle : sInf (Set.range f) ≤ f x := csInf_le hbdd (Set.mem_range_self x)
    linarith
  · exact ⟨f 0 - Δ, fun y ⟨x, hx⟩ ↦ by linarith [hsub x]⟩
  · have hle : f 0 - Δ ≤ sInf (Set.range f) :=
      le_csInf (Set.range_nonempty f) fun y ⟨x, hx⟩ ↦ by linarith [hsub x]
    linarith

/-- Any inhabited `funcClass d L₀ L₁ Δ` forces `0 ≤ Δ` by evaluating at the origin. -/
theorem nonneg_gap_of_mem_funcClass {d : ℕ} {L₀ L₁ Δ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ funcClass d L₀ L₁ Δ) :
    0 ≤ Δ := by
  have h0 := (mem_funcClass_iff_forall_sub_le.mp hf).2 0
  linarith

/-- Monotonicity of `funcClass d L₀ L₁ Δ` in all three parameters $(L_0, L_1, \Delta)$. -/
theorem funcClass_mono {d : ℕ} {L₀ L₀' L₁ L₁' Δ Δ' : ℝ}
    (hL₀ : L₀ ≤ L₀') (hL₁ : L₁ ≤ L₁') (hΔ : Δ ≤ Δ') :
    funcClass d L₀ L₁ Δ ⊆ funcClass d L₀' L₁' Δ' := by
  intro f hf
  rw [mem_funcClass_iff] at hf ⊢
  exact ⟨hf.1.mono hL₀ hL₁, hf.2.1, hf.2.2.trans hΔ⟩

/-- Monotonicity of `funcClass d L₀ L₁ Δ` with respect to the $L_1$-smoothness parameter. -/
theorem funcClass_mono_L1 {d : ℕ} {L₀ L₁ L₁' Δ : ℝ} (hL₁ : L₁ ≤ L₁') :
    funcClass d L₀ L₁ Δ ⊆ funcClass d L₀ L₁' Δ :=
  funcClass_mono le_rfl hL₁ le_rfl

/-- The constant zero objective belongs to `funcClass d L₀ L₁ Δ` whenever `0 ≤ L₀`, `0 ≤ L₁`, and
`0 ≤ Δ`. -/
theorem zero_mem_funcClass {d : ℕ} {L₀ L₁ Δ : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hΔ : 0 ≤ Δ) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ funcClass d L₀ L₁ Δ := by
  rw [mem_funcClass_iff_forall_sub_le, isLocalL0L1Smooth_iff]
  refine ⟨⟨hL₀, hL₁, differentiable_const 0, fun x y _ ↦ ?_⟩, fun x ↦ by simp [hΔ]⟩
  have hgx : gradient (0 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
    change gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x = 0
    simp
  have hgy : gradient (0 : EuclideanSpace ℝ (Fin d) → ℝ) y = 0 := by
    change gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) y = 0
    simp
  rw [hgx, hgy]
  simp only [sub_self, norm_zero, mul_zero, add_zero]
  exact mul_nonneg hL₀ (norm_nonneg _)

/-! ### 2. Distributional stochastic first-order problem instances -/

/-- A distributional stochastic first-order problem instance $(\mathsf{O}, P_f) \in
\mathcal{O}(\sigma, p) \times \mathcal{P}[\mathcal{F}(L_0, L_1, \Delta)]$ on $\mathbb{R}^d$,
consisting of a probability space $(\mathrm{Idx}, P_f)$ indexing random objectives
$f_\theta \in \mathcal{F}(L_0, L_1, \Delta)$ and a $(p, \sigma)$-BCM stochastic first-order oracle
family $\mathsf{O}_{f_\theta}$ over an oracle sample probability space
$(\mathrm{Sample}, \mathcal{D})$. -/
structure DistributionalSFO (d : ℕ) (L₀ L₁ Δ σ p : ℝ) : Type 1 where
  /-- Index carrier of the function distribution $P_f$. -/
  Idx : Type
  /-- Measurable space instance on `Idx`. -/
  [measurableIdx : MeasurableSpace Idx]
  /-- Probability measure $P_f$ on `Idx`. -/
  idxMeasure : Measure Idx
  /-- `idxMeasure` is a probability measure. -/
  [isProbIdx : IsProbabilityMeasure idxMeasure]
  /-- Oracle sample carrier $\mathcal{Z}$. -/
  Sample : Type
  /-- Measurable space instance on `Sample`. -/
  [measurableSample : MeasurableSpace Sample]
  /-- Oracle noise probability distribution $\mathcal{D}$ on `Sample`. -/
  sampleMeasure : Measure Sample
  /-- `sampleMeasure` is a probability measure. -/
  [isProbSample : IsProbabilityMeasure sampleMeasure]
  /-- Random objective family $\theta \mapsto f_\theta$. -/
  obj : Idx → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Support condition $f_\theta \in \mathcal{F}(L_0, L_1, \Delta)$ for every $\theta$. -/
  obj_mem : ∀ θ : Idx, obj θ ∈ funcClass d L₀ L₁ Δ
  /-- Joint Borel measurability of $(\theta, x) \mapsto \nabla f_\theta(x)$. -/
  measurable_grad :
    Measurable (fun q : Idx × EuclideanSpace ℝ (Fin d) ↦ gradient (obj q.1) q.2)
  /-- Stochastic first-order oracle $(\theta, x, z) \mapsto \mathsf{O}_{f_\theta}(x; z)$. -/
  oracle : Idx → EuclideanSpace ℝ (Fin d) → Sample → EuclideanSpace ℝ (Fin d)
  /-- Joint measurability of $(\theta, x, z) \mapsto \mathsf{O}_{f_\theta}(x; z)$. -/
  measurable_oracle :
    Measurable (fun q : Idx × EuclideanSpace ℝ (Fin d) × Sample ↦
      oracle q.1 q.2.1 q.2.2)
  /-- $(p, \sigma)$-BCM condition for every $\theta \in \mathrm{Idx}$. -/
  isPBCM : ∀ θ : Idx, IsPBCMOracle p σ sampleMeasure (obj θ) (oracle θ)

attribute [scoped instance] DistributionalSFO.measurableIdx DistributionalSFO.isProbIdx
  DistributionalSFO.measurableSample DistributionalSFO.isProbSample

/-- Covariant relaxation of parameters $(L_0, L_1, \Delta, \sigma)$ on `DistributionalSFO`. -/
@[expose]
def DistributionalSFO.mono {d : ℕ} {L₀ L₀' L₁ L₁' Δ Δ' σ σ' p : ℝ}
    (hL₀ : L₀ ≤ L₀') (hL₁ : L₁ ≤ L₁') (hΔ : Δ ≤ Δ') (hσ : σ ≤ σ')
    (prob : DistributionalSFO d L₀ L₁ Δ σ p) :
    DistributionalSFO d L₀' L₁' Δ' σ' p where
  Idx := prob.Idx
  idxMeasure := prob.idxMeasure
  Sample := prob.Sample
  sampleMeasure := prob.sampleMeasure
  obj := prob.obj
  obj_mem θ := funcClass_mono hL₀ hL₁ hΔ (prob.obj_mem θ)
  measurable_grad := prob.measurable_grad
  oracle := prob.oracle
  measurable_oracle := prob.measurable_oracle
  isPBCM θ := (prob.isPBCM θ).mono_sigma hσ

/-- Relaxation of the $L_1$-smoothness parameter on `DistributionalSFO`. -/
@[expose]
def DistributionalSFO.mono_L1 {d : ℕ} {L₀ L₁ L₁' Δ σ p : ℝ} (hL₁ : L₁ ≤ L₁')
    (prob : DistributionalSFO d L₀ L₁ Δ σ p) :
    DistributionalSFO d L₀ L₁' Δ σ p :=
  prob.mono le_rfl hL₁ le_rfl le_rfl

/-- Point-mass `DistributionalSFO` constructed from a single objective `f ∈ funcClass d L₀ L₁ Δ`
and a $(p, \sigma)$-BCM oracle `g` on `(Z, D)`. -/
@[expose]
noncomputable def DistributionalSFO.ofSingle {d : ℕ} {L₀ L₁ Δ σ p : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ funcClass d L₀ L₁ Δ)
    {Z : Type} [MeasurableSpace Z] (D : Measure Z) [IsProbabilityMeasure D]
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hg : IsPBCMOracle p σ D f g) :
    DistributionalSFO d L₀ L₁ Δ σ p where
  Idx := Unit
  idxMeasure := Measure.dirac ()
  Sample := Z
  sampleMeasure := D
  obj _ := f
  obj_mem _ := hf
  measurable_grad := (mem_funcClass_iff.mp hf).1.continuous_gradient.measurable.comp measurable_snd
  oracle _ := g
  measurable_oracle := hg.measurable_uncurry.comp measurable_snd
  isPBCM _ := hg

/-- `DistributionalSFO d L₀ L₁ Δ σ p` is nonempty whenever the parameters lie in the valid regime
`0 ≤ L₀`, `0 ≤ L₁`, `0 ≤ Δ`, `0 ≤ σ`, and `1 < p ≤ 2`. -/
theorem nonempty_distributionalSFO (d : ℕ) {L₀ L₁ Δ σ p : ℝ}
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hΔ : 0 ≤ Δ) (hσ : 0 ≤ σ) (hp₁ : 1 < p) (hp₂ : p ≤ 2) :
    Nonempty (DistributionalSFO d L₀ L₁ Δ σ p) := by
  have hf : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ funcClass d L₀ L₁ Δ :=
    zero_mem_funcClass hL₀ hL₁ hΔ
  exact ⟨DistributionalSFO.ofSingle hf (Measure.dirac ())
    ((mem_funcClass_iff.mp hf).1.isPBCMOracle_const_gradient (Measure.dirac ()) hp₁ hp₂ hσ)⟩

/-! ### 3. Algorithm rollout, stationarity achievement, and distributional complexity -/

/-- Joint probability measure $P_f \otimes (P_r \otimes \mathcal{D}^{\otimes T})$ governing a
$T$-query rollout of `alg` on `prob`. -/
noncomputable def rolloutMeasure {d : ℕ} {L₀ L₁ Δ σ p : ℝ}
    (prob : DistributionalSFO d L₀ L₁ Δ σ p)
    (alg : RandFirstOrderAlg (EuclideanSpace ℝ (Fin d))) (T : ℕ) :
    Measure (prob.Idx × alg.Seed × (Fin T → prob.Sample)) :=
  prob.idxMeasure.prod (alg.seedMeasure.prod (Measure.pi fun _ : Fin T ↦ prob.sampleMeasure))

/-- Definitional unfolding of `rolloutMeasure`. -/
theorem rolloutMeasure_def {d : ℕ} {L₀ L₁ Δ σ p : ℝ}
    (prob : DistributionalSFO d L₀ L₁ Δ σ p)
    (alg : RandFirstOrderAlg (EuclideanSpace ℝ (Fin d))) (T : ℕ) :
    rolloutMeasure prob alg T =
      prob.idxMeasure.prod
        (alg.seedMeasure.prod (Measure.pi fun _ : Fin T ↦ prob.sampleMeasure)) := by
  rfl

/-- `rolloutMeasure prob alg T` is a probability measure for every `T : ℕ`. -/
scoped instance isProbabilityMeasure_rolloutMeasure {d : ℕ} {L₀ L₁ Δ σ p : ℝ}
    (prob : DistributionalSFO d L₀ L₁ Δ σ p)
    (alg : RandFirstOrderAlg (EuclideanSpace ℝ (Fin d))) (T : ℕ) :
    IsProbabilityMeasure (rolloutMeasure prob alg T) := by
  rw [rolloutMeasure_def]
  infer_instance

/-- Evaluation of the 1-indexed $T$-th query $x_{\mathsf{A}[\mathsf{O}_{f_\theta}]}^{(T)}$ (`1 ≤ T`)
on a joint draw $\omega = (\theta, r, \xi)$. -/
def rolloutQuery {d : ℕ} {L₀ L₁ Δ σ p : ℝ}
    (prob : DistributionalSFO d L₀ L₁ Δ σ p)
    (alg : RandFirstOrderAlg (EuclideanSpace ℝ (Fin d)))
    (T : ℕ) (hT : 1 ≤ T)
    (ω : prob.Idx × alg.Seed × (Fin T → prob.Sample)) :
    EuclideanSpace ℝ (Fin d) :=
  algQueryFin alg (prob.oracle ω.1) ω.2.1 ω.2.2 ⟨T - 1, Nat.sub_lt hT zero_lt_one⟩

/-- Definitional unfolding of `rolloutQuery`. -/
theorem rolloutQuery_def {d : ℕ} {L₀ L₁ Δ σ p : ℝ}
    (prob : DistributionalSFO d L₀ L₁ Δ σ p)
    (alg : RandFirstOrderAlg (EuclideanSpace ℝ (Fin d)))
    (T : ℕ) (hT : 1 ≤ T) :
    rolloutQuery prob alg T hT = fun ω ↦
      algQueryFin alg (prob.oracle ω.1) ω.2.1 ω.2.2 ⟨T - 1, Nat.sub_lt hT zero_lt_one⟩ := by
  rfl

/-- Pointwise evaluation of `rolloutQuery`. -/
@[simp, grind =]
theorem rolloutQuery_apply {d : ℕ} {L₀ L₁ Δ σ p : ℝ}
    (prob : DistributionalSFO d L₀ L₁ Δ σ p)
    (alg : RandFirstOrderAlg (EuclideanSpace ℝ (Fin d)))
    (T : ℕ) (hT : 1 ≤ T)
    (ω : prob.Idx × alg.Seed × (Fin T → prob.Sample)) :
    rolloutQuery prob alg T hT ω =
      algQueryFin alg (prob.oracle ω.1) ω.2.1 ω.2.2 ⟨T - 1, Nat.sub_lt hT zero_lt_one⟩ := by
  rfl

/-- Joint Borel measurability of the $T$-th rollout query `rolloutQuery prob alg T hT`. -/
theorem measurable_rolloutQuery {d : ℕ} {L₀ L₁ Δ σ p : ℝ}
    (prob : DistributionalSFO d L₀ L₁ Δ σ p)
    (alg : RandFirstOrderAlg (EuclideanSpace ℝ (Fin d)))
    (T : ℕ) (hT : 1 ≤ T) :
    Measurable (rolloutQuery prob alg T hT) := by
  rw [rolloutQuery_def]
  have horacle :
      Measurable (fun q : (prob.Idx × alg.Seed × (Fin T → prob.Sample)) ×
          EuclideanSpace ℝ (Fin d) × prob.Sample ↦ prob.oracle q.1.1 q.2.1 q.2.2) :=
    prob.measurable_oracle.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact (measurable_pi_apply ⟨T - 1, Nat.sub_lt hT zero_lt_one⟩).comp
    (measurable_algQueryFin_comp (oracle := fun ω ↦ prob.oracle ω.1) alg horacle
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd))

/-- Joint Borel measurability of `ω ↦ ‖gradient (prob.obj ω.1) (rolloutQuery prob alg T hT ω)‖`. -/
theorem measurable_norm_grad_rolloutQuery {d : ℕ} {L₀ L₁ Δ σ p : ℝ}
    (prob : DistributionalSFO d L₀ L₁ Δ σ p)
    (alg : RandFirstOrderAlg (EuclideanSpace ℝ (Fin d)))
    (T : ℕ) (hT : 1 ≤ T) :
    Measurable (fun ω ↦ ‖gradient (prob.obj ω.1) (rolloutQuery prob alg T hT ω)‖) :=
  continuous_norm.measurable.comp
    (prob.measurable_grad.comp (measurable_fst.prodMk (measurable_rolloutQuery prob alg T hT)))

/-- Achievement of expected $\varepsilon$-stationarity at 1-indexed query `T : ℕ`, defined via the
extended-nonnegative Lebesgue integral `∫⁻ ω, ofReal ‖∇ f_θ(x^{(T)})‖ ≤ ofReal ε` so that
non-integrable heavy-tailed algorithm queries cannot spuriously evaluate to `0`. -/
def AchievesStationarity {d : ℕ} {L₀ L₁ Δ σ p : ℝ}
    (prob : DistributionalSFO d L₀ L₁ Δ σ p)
    (alg : RandFirstOrderAlg (EuclideanSpace ℝ (Fin d)))
    (ε : ℝ) (T : ℕ) : Prop :=
  ∃ hT : 1 ≤ T,
    ∫⁻ ω, ENNReal.ofReal ‖gradient (prob.obj ω.1) (rolloutQuery prob alg T hT ω)‖
      ∂(rolloutMeasure prob alg T) ≤ ENNReal.ofReal ε

/-- Definitional unfolding of `AchievesStationarity`. -/
theorem achievesStationarity_def {d : ℕ} {L₀ L₁ Δ σ p : ℝ}
    (prob : DistributionalSFO d L₀ L₁ Δ σ p)
    (alg : RandFirstOrderAlg (EuclideanSpace ℝ (Fin d)))
    (ε : ℝ) (T : ℕ) :
    AchievesStationarity prob alg ε T =
      (∃ hT : 1 ≤ T,
        ∫⁻ ω, ENNReal.ofReal ‖gradient (prob.obj ω.1) (rolloutQuery prob alg T hT ω)‖
          ∂(rolloutMeasure prob alg T) ≤ ENNReal.ofReal ε) := by
  rfl

/-- Zero queries (`T = 0`) never satisfy `AchievesStationarity` since queries are 1-indexed
(`T ∈ ℕ₊`). -/
@[simp]
theorem not_achievesStationarity_zero {d : ℕ} {L₀ L₁ Δ σ p : ℝ}
    (prob : DistributionalSFO d L₀ L₁ Δ σ p)
    (alg : RandFirstOrderAlg (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    ¬ AchievesStationarity prob alg ε 0 := by
  rw [achievesStationarity_def]
  rintro ⟨hT, _⟩
  omega

/-- Every horizon `T` satisfying `AchievesStationarity prob alg ε T` satisfies `1 ≤ T`. -/
theorem one_le_of_achievesStationarity {d : ℕ} {L₀ L₁ Δ σ p : ℝ}
    {prob : DistributionalSFO d L₀ L₁ Δ σ p}
    {alg : RandFirstOrderAlg (EuclideanSpace ℝ (Fin d))} {ε : ℝ} {T : ℕ}
    (h : AchievesStationarity prob alg ε T) :
    1 ≤ T :=
  h.1

/-- Equivalence between the `lintegral` stationarity predicate `AchievesStationarity` and Bochner
integrability together with `∫ ω, ‖∇ f_θ(x^{(T)})‖ ≤ ε` for any `0 ≤ ε`. -/
theorem achievesStationarity_iff_integrable_integral_le {d : ℕ} {L₀ L₁ Δ σ p : ℝ}
    (prob : DistributionalSFO d L₀ L₁ Δ σ p)
    (alg : RandFirstOrderAlg (EuclideanSpace ℝ (Fin d)))
    {ε : ℝ} (hε : 0 ≤ ε) (T : ℕ) :
    AchievesStationarity prob alg ε T ↔
      ∃ hT : 1 ≤ T,
        Integrable (fun ω ↦ ‖gradient (prob.obj ω.1) (rolloutQuery prob alg T hT ω)‖)
          (rolloutMeasure prob alg T) ∧
        ∫ ω, ‖gradient (prob.obj ω.1) (rolloutQuery prob alg T hT ω)‖
          ∂(rolloutMeasure prob alg T) ≤ ε := by
  rw [achievesStationarity_def]
  refine ⟨fun ⟨hT, hle⟩ ↦ ⟨hT, ?_⟩, fun ⟨hT, hint, hle⟩ ↦ ⟨hT, ?_⟩⟩
  · set μ := rolloutMeasure prob alg T
    set g := fun ω ↦ ‖gradient (prob.obj ω.1) (rolloutQuery prob alg T hT ω)‖
    have hg_meas : Measurable g := measurable_norm_grad_rolloutQuery prob alg T hT
    have hg_nn : ∀ ω, 0 ≤ g ω := fun _ ↦ norm_nonneg _
    have hfin : HasFiniteIntegral g μ := by
      rw [HasFiniteIntegral]
      have heq : (fun ω ↦ (‖g ω‖ₑ : ℝ≥0∞)) = fun ω ↦ ENNReal.ofReal (g ω) := by
        ext ω
        rw [Real.eNorm_eq_ofReal (hg_nn ω)]
      rw [heq]
      exact hle.trans_lt ENNReal.ofReal_lt_top
    have hint : Integrable g μ := ⟨hg_meas.aestronglyMeasurable, hfin⟩
    refine ⟨hint, ?_⟩
    have hofReal := ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hg_nn)
    exact (ENNReal.ofReal_le_ofReal_iff hε).mp (hofReal.trans_le hle)
  · set μ := rolloutMeasure prob alg T
    set g := fun ω ↦ ‖gradient (prob.obj ω.1) (rolloutQuery prob alg T hT ω)‖
    have hofReal := ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    exact hofReal.symm.trans_le (ENNReal.ofReal_le_ofReal hle)

/-- **Markov lower-bound criterion against stationarity.** If `0 < ε`, `1 ≤ T`, and the event
`{ω | 4 * ε ≤ ‖gradient (prob.obj ω.1) (rolloutQuery prob alg T hT ω)‖}` has probability at least
`1 / 2` under `rolloutMeasure prob alg T`, then `¬ AchievesStationarity prob alg ε T`. -/
theorem not_achievesStationarity_of_prob_ge {d : ℕ} {L₀ L₁ Δ σ p : ℝ}
    (prob : DistributionalSFO d L₀ L₁ Δ σ p)
    (alg : RandFirstOrderAlg (EuclideanSpace ℝ (Fin d)))
    {ε : ℝ} (hε : 0 < ε) {T : ℕ} (hT : 1 ≤ T)
    (hprob : 1 / 2 ≤ (rolloutMeasure prob alg T).real
      {ω | 4 * ε ≤ ‖gradient (prob.obj ω.1) (rolloutQuery prob alg T hT ω)‖}) :
    ¬ AchievesStationarity prob alg ε T := by
  rintro ⟨hT', hlint⟩
  rw [Subsingleton.elim hT' hT] at hlint
  set μ := rolloutMeasure prob alg T
  set g := fun ω ↦ ‖gradient (prob.obj ω.1) (rolloutQuery prob alg T hT ω)‖
  set F : (prob.Idx × alg.Seed × (Fin T → prob.Sample)) → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (g ω)
  have hF_meas : Measurable F :=
    ENNReal.measurable_ofReal.comp (measurable_norm_grad_rolloutQuery prob alg T hT)
  have hmarkov :
      ENNReal.ofReal (4 * ε) * μ {ω | ENNReal.ofReal (4 * ε) ≤ F ω} ≤ ∫⁻ ω, F ω ∂μ :=
    mul_meas_ge_le_lintegral hF_meas (ENNReal.ofReal (4 * ε))
  have hsub : {ω | 4 * ε ≤ g ω} ⊆ {ω | ENNReal.ofReal (4 * ε) ≤ F ω} :=
    fun ω hω ↦ ENNReal.ofReal_le_ofReal hω
  have hμ_ge : ENNReal.ofReal (1 / 2 : ℝ) ≤ μ {ω | ENNReal.ofReal (4 * ε) ≤ F ω} := by
    calc ENNReal.ofReal (1 / 2 : ℝ)
        ≤ ENNReal.ofReal (μ.real {ω | 4 * ε ≤ g ω}) := ENNReal.ofReal_le_ofReal hprob
      _ = μ {ω | 4 * ε ≤ g ω} := by
          rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
      _ ≤ μ {ω | ENNReal.ofReal (4 * ε) ≤ F ω} := measure_mono hsub
  have h2ε : ENNReal.ofReal (2 * ε) ≤ ENNReal.ofReal ε := by
    calc ENNReal.ofReal (2 * ε)
        = ENNReal.ofReal ((4 * ε) * (1 / 2 : ℝ)) := by congr 1; ring
      _ = ENNReal.ofReal (4 * ε) * ENNReal.ofReal (1 / 2 : ℝ) :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (4 * ε) * μ {ω | ENNReal.ofReal (4 * ε) ≤ F ω} :=
          mul_le_mul_right hμ_ge (ENNReal.ofReal (4 * ε))
      _ ≤ ∫⁻ ω, F ω ∂μ := hmarkov
      _ ≤ ENNReal.ofReal ε := hlint
  have hle : 2 * ε ≤ ε := (ENNReal.ofReal_le_ofReal_iff hε.le).mp h2ε
  linarith

/-- Per-instance query complexity $\inf \{T \in \mathbb{N} : \mathrm{AchievesStationarity}\}$ in
`ℕ∞` of algorithm `alg` on distributional SFO instance `prob`. -/
noncomputable def algComplexity {d : ℕ} {L₀ L₁ Δ σ p : ℝ}
    (prob : DistributionalSFO d L₀ L₁ Δ σ p)
    (alg : RandFirstOrderAlg (EuclideanSpace ℝ (Fin d))) (ε : ℝ) : ℕ∞ :=
  ⨅ T ∈ {T : ℕ | AchievesStationarity prob alg ε T}, (T : ℕ∞)

/-- Definitional unfolding of `algComplexity`. -/
theorem algComplexity_def {d : ℕ} {L₀ L₁ Δ σ p : ℝ}
    (prob : DistributionalSFO d L₀ L₁ Δ σ p)
    (alg : RandFirstOrderAlg (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    algComplexity prob alg ε =
      ⨅ T ∈ {T : ℕ | AchievesStationarity prob alg ε T}, (T : ℕ∞) := by
  rfl

/-- Dimension-fixed minimax distributional complexity on $\mathbb{R}^d$. -/
noncomputable def distComplexityDim (d : ℕ) (L₀ L₁ Δ σ p ε : ℝ) : ℕ∞ :=
  ⨆ prob : DistributionalSFO d L₀ L₁ Δ σ p,
    ⨅ alg : RandFirstOrderAlg.{0, 0} (EuclideanSpace ℝ (Fin d)), algComplexity prob alg ε

/-- Definitional unfolding of `distComplexityDim`. -/
theorem distComplexityDim_def (d : ℕ) (L₀ L₁ Δ σ p ε : ℝ) :
    distComplexityDim d L₀ L₁ Δ σ p ε =
      ⨆ prob : DistributionalSFO d L₀ L₁ Δ σ p,
        ⨅ alg : RandFirstOrderAlg.{0, 0} (EuclideanSpace ℝ (Fin d)),
          algComplexity prob alg ε := by
  rfl

/-- Dimension-free distributional SFO complexity $m_\varepsilon^{\mathrm{rand}}(L_0, L_1, \Delta,
\sigma, p) = \sup_{d \in \mathbb{N}} \mathrm{distComplexityDim}\; d\; L_0\; L_1\; \Delta\; \sigma\;
p\; \varepsilon$. -/
noncomputable def distComplexity (L₀ L₁ Δ σ p ε : ℝ) : ℕ∞ :=
  ⨆ d : ℕ, distComplexityDim d L₀ L₁ Δ σ p ε

/-- Definitional unfolding of `distComplexity`. -/
theorem distComplexity_def (L₀ L₁ Δ σ p ε : ℝ) :
    distComplexity L₀ L₁ Δ σ p ε = ⨆ d : ℕ, distComplexityDim d L₀ L₁ Δ σ p ε := by
  rfl

/-- Upper bound on `algComplexity` from achieving $\varepsilon$-stationarity at step `T`. -/
theorem algComplexity_le_of_achievesStationarity {d : ℕ} {L₀ L₁ Δ σ p : ℝ}
    {prob : DistributionalSFO d L₀ L₁ Δ σ p}
    {alg : RandFirstOrderAlg (EuclideanSpace ℝ (Fin d))} {ε : ℝ} {T : ℕ}
    (h : AchievesStationarity prob alg ε T) :
    algComplexity prob alg ε ≤ (T : ℕ∞) := by
  rw [algComplexity_def]
  exact biInf_le (fun n : ℕ ↦ (n : ℕ∞)) h

/-- Every algorithm complexity satisfies `1 ≤ algComplexity prob alg ε`. -/
theorem one_le_algComplexity {d : ℕ} {L₀ L₁ Δ σ p : ℝ}
    (prob : DistributionalSFO d L₀ L₁ Δ σ p)
    (alg : RandFirstOrderAlg (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    1 ≤ algComplexity prob alg ε := by
  rw [algComplexity_def]
  exact le_iInf₂ fun T hT ↦ by exact_mod_cast hT.1

/-- Dimension-fixed complexity is bounded above by the dimension-free complexity
`distComplexity`. -/
theorem le_distComplexity_of_dim (d : ℕ) (L₀ L₁ Δ σ p ε : ℝ) :
    distComplexityDim d L₀ L₁ Δ σ p ε ≤ distComplexity L₀ L₁ Δ σ p ε := by
  rw [distComplexity_def]
  exact le_iSup (fun n : ℕ ↦ distComplexityDim n L₀ L₁ Δ σ p ε) d

/-- Lower bound `(N : ℕ∞) < distComplexityDim d L₀ L₁ Δ σ p ε` whenever there exists a hard
instance `prob` on which no randomized algorithm achieves $\varepsilon$-stationarity within `N`
queries. -/
theorem lt_distComplexityDim_of_forall_alg {d : ℕ} {L₀ L₁ Δ σ p ε : ℝ} {N : ℕ}
    (h : ∃ prob : DistributionalSFO d L₀ L₁ Δ σ p,
      ∀ alg : RandFirstOrderAlg.{0, 0} (EuclideanSpace ℝ (Fin d)),
        ∀ T : ℕ, T ≤ N → ¬ AchievesStationarity prob alg ε T) :
    (N : ℕ∞) < distComplexityDim d L₀ L₁ Δ σ p ε := by
  rcases h with ⟨prob, hprob⟩
  rw [distComplexityDim_def]
  refine lt_of_lt_of_le (b := ((N + 1 : ℕ) : ℕ∞)) (Nat.cast_lt.mpr (Nat.lt_succ_self N)) ?_
  refine le_trans ?_ (le_iSup (fun q : DistributionalSFO d L₀ L₁ Δ σ p ↦
    ⨅ alg : RandFirstOrderAlg.{0, 0} (EuclideanSpace ℝ (Fin d)), algComplexity q alg ε) prob)
  refine le_iInf fun alg ↦ ?_
  rw [algComplexity_def]
  exact le_iInf₂ fun T hT ↦ by
    exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge fun hle ↦ hprob alg T hle hT)

/-- Lower bound `(N : ℕ∞) < distComplexity L₀ L₁ Δ σ p ε` from a hard instance in dimension `d`. -/
theorem lt_distComplexity_of_forall_alg {d : ℕ} {L₀ L₁ Δ σ p ε : ℝ} {N : ℕ}
    (h : ∃ prob : DistributionalSFO d L₀ L₁ Δ σ p,
      ∀ alg : RandFirstOrderAlg.{0, 0} (EuclideanSpace ℝ (Fin d)),
        ∀ T : ℕ, T ≤ N → ¬ AchievesStationarity prob alg ε T) :
    (N : ℕ∞) < distComplexity L₀ L₁ Δ σ p ε :=
  (lt_distComplexityDim_of_forall_alg h).trans_le (le_distComplexity_of_dim d L₀ L₁ Δ σ p ε)

/-- Upper bound `distComplexityDim d L₀ L₁ Δ σ p ε ≤ (T : ℕ∞)` whenever there exists a randomized
algorithm achieving $\varepsilon$-stationarity at horizon `T` across all instances on
$\mathbb{R}^d$. -/
theorem distComplexityDim_le_of_exists_alg {d : ℕ} {L₀ L₁ Δ σ p ε : ℝ} {T : ℕ}
    (h : ∃ alg : RandFirstOrderAlg.{0, 0} (EuclideanSpace ℝ (Fin d)),
      ∀ prob : DistributionalSFO d L₀ L₁ Δ σ p, AchievesStationarity prob alg ε T) :
    distComplexityDim d L₀ L₁ Δ σ p ε ≤ (T : ℕ∞) := by
  rcases h with ⟨alg, halg⟩
  rw [distComplexityDim_def]
  exact iSup_le fun prob ↦
    (iInf_le (fun a ↦ algComplexity prob a ε) alg).trans
      (algComplexity_le_of_achievesStationarity (halg prob))

/-- Upper bound `distComplexity L₀ L₁ Δ σ p ε ≤ (T : ℕ∞)` when `distComplexityDim` is uniformly
bounded by `T` across all dimensions `d : ℕ`. -/
theorem distComplexity_le_of_forall_dim {L₀ L₁ Δ σ p ε : ℝ} {T : ℕ}
    (h : ∀ d : ℕ, distComplexityDim d L₀ L₁ Δ σ p ε ≤ (T : ℕ∞)) :
    distComplexity L₀ L₁ Δ σ p ε ≤ (T : ℕ∞) := by
  rw [distComplexity_def]
  exact iSup_le h

/-- Covariant monotonicity of `distComplexityDim` in $(L_0, L_1, \Delta, \sigma)$. -/
theorem distComplexityDim_mono {d : ℕ} {L₀ L₀' L₁ L₁' Δ Δ' σ σ' p ε : ℝ}
    (hL₀ : L₀ ≤ L₀') (hL₁ : L₁ ≤ L₁') (hΔ : Δ ≤ Δ') (hσ : σ ≤ σ') :
    distComplexityDim d L₀ L₁ Δ σ p ε ≤ distComplexityDim d L₀' L₁' Δ' σ' p ε := by
  rw [distComplexityDim_def, distComplexityDim_def]
  refine iSup_le fun prob ↦ ?_
  have heq : (⨅ alg : RandFirstOrderAlg.{0, 0} (EuclideanSpace ℝ (Fin d)),
        algComplexity prob alg ε) =
      ⨅ alg : RandFirstOrderAlg.{0, 0} (EuclideanSpace ℝ (Fin d)),
        algComplexity (prob.mono hL₀ hL₁ hΔ hσ) alg ε := rfl
  rw [heq]
  exact le_iSup (fun q : DistributionalSFO d L₀' L₁' Δ' σ' p ↦
    ⨅ alg : RandFirstOrderAlg.{0, 0} (EuclideanSpace ℝ (Fin d)), algComplexity q alg ε)
    (prob.mono hL₀ hL₁ hΔ hσ)

/-- Monotonicity of `distComplexityDim` in the $L_1$-smoothness parameter. -/
theorem distComplexityDim_mono_L1 {d : ℕ} {L₀ L₁ L₁' Δ σ p ε : ℝ} (hL₁ : L₁ ≤ L₁') :
    distComplexityDim d L₀ L₁ Δ σ p ε ≤ distComplexityDim d L₀ L₁' Δ σ p ε :=
  distComplexityDim_mono le_rfl hL₁ le_rfl le_rfl

/-- Covariant monotonicity of `distComplexity` in $(L_0, L_1, \Delta, \sigma)$. -/
theorem distComplexity_mono {L₀ L₀' L₁ L₁' Δ Δ' σ σ' p ε : ℝ}
    (hL₀ : L₀ ≤ L₀') (hL₁ : L₁ ≤ L₁') (hΔ : Δ ≤ Δ') (hσ : σ ≤ σ') :
    distComplexity L₀ L₁ Δ σ p ε ≤ distComplexity L₀' L₁' Δ' σ' p ε := by
  rw [distComplexity_def, distComplexity_def]
  exact iSup_mono fun d ↦ distComplexityDim_mono hL₀ hL₁ hΔ hσ

/-- Monotonicity of `distComplexity` in the $L_1$-smoothness parameter. -/
theorem distComplexity_mono_L1 {L₀ L₁ L₁' Δ σ p ε : ℝ} (hL₁ : L₁ ≤ L₁') :
    distComplexity L₀ L₁ Δ σ p ε ≤ distComplexity L₀ L₁' Δ σ p ε :=
  distComplexity_mono le_rfl hL₁ le_rfl le_rfl

/-- Every valid parameter regime (`0 ≤ L₀`, `0 ≤ L₁`, `0 ≤ Δ`, `0 ≤ σ`, `1 < p ≤ 2`) satisfies
`1 ≤ distComplexityDim d L₀ L₁ Δ σ p ε`. -/
theorem one_le_distComplexityDim (d : ℕ) {L₀ L₁ Δ σ p : ℝ} (ε : ℝ)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hΔ : 0 ≤ Δ) (hσ : 0 ≤ σ) (hp₁ : 1 < p) (hp₂ : p ≤ 2) :
    1 ≤ distComplexityDim d L₀ L₁ Δ σ p ε := by
  obtain ⟨prob⟩ := nonempty_distributionalSFO d hL₀ hL₁ hΔ hσ hp₁ hp₂
  rw [distComplexityDim_def]
  exact le_trans (le_iInf fun alg ↦ one_le_algComplexity prob alg ε)
    (le_iSup (fun q : DistributionalSFO d L₀ L₁ Δ σ p ↦
      ⨅ alg : RandFirstOrderAlg.{0, 0} (EuclideanSpace ℝ (Fin d)), algComplexity q alg ε) prob)

/-- Every valid parameter regime (`0 ≤ L₀`, `0 ≤ L₁`, `0 ≤ Δ`, `0 ≤ σ`, `1 < p ≤ 2`) satisfies
`1 ≤ distComplexity L₀ L₁ Δ σ p ε`. -/
theorem one_le_distComplexity {L₀ L₁ Δ σ p : ℝ} (ε : ℝ)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hΔ : 0 ≤ Δ) (hσ : 0 ≤ σ) (hp₁ : 1 < p) (hp₂ : p ≤ 2) :
    1 ≤ distComplexity L₀ L₁ Δ σ p ε :=
  (one_le_distComplexityDim 0 ε hL₀ hL₁ hΔ hσ hp₁ hp₂).trans
    (le_distComplexity_of_dim 0 L₀ L₁ Δ σ p ε)

/-- **Minimax hard-instance witness extraction**: if `1 ≤ T` and
`(T : ℕ∞) < distComplexity L₀ L₁ Δ σ p ε`, then there exist a dimension `d : ℕ` and an instance
`prob : DistributionalSFO d L₀ L₁ Δ σ p` such that for every randomized algorithm `alg`,
`¬ AchievesStationarity prob alg ε T`, and in particular there exists an index `θ : prob.Idx`
with `prob.obj θ ∈ funcClass d L₀ L₁ Δ`, `IsPBCMOracle p σ prob.sampleMeasure (prob.obj θ)
(prob.oracle θ)`, and expected gradient norm on `(r, ξ)` strictly exceeding `ENNReal.ofReal ε`. -/
theorem exists_hard_instance_of_lt_distComplexity {L₀ L₁ Δ σ p ε : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hgt : (T : ℕ∞) < distComplexity L₀ L₁ Δ σ p ε) :
    ∃ (d : ℕ) (prob : DistributionalSFO d L₀ L₁ Δ σ p),
      (∀ alg : RandFirstOrderAlg.{0, 0} (EuclideanSpace ℝ (Fin d)),
        ¬ AchievesStationarity prob alg ε T) ∧
      (∀ alg : RandFirstOrderAlg.{0, 0} (EuclideanSpace ℝ (Fin d)),
        ∃ θ : prob.Idx,
          prob.obj θ ∈ funcClass d L₀ L₁ Δ ∧
          IsPBCMOracle p σ prob.sampleMeasure (prob.obj θ) (prob.oracle θ) ∧
          ENNReal.ofReal ε <
            ∫⁻ q : alg.Seed × (Fin T → prob.Sample),
              ENNReal.ofReal ‖gradient (prob.obj θ)
                (algQueryFin alg (prob.oracle θ) q.1 q.2 ⟨T - 1, Nat.sub_lt hT zero_lt_one⟩)‖
              ∂(alg.seedMeasure.prod (Measure.pi fun _ : Fin T ↦ prob.sampleMeasure))) := by
  rw [distComplexity_def, lt_iSup_iff] at hgt
  rcases hgt with ⟨d, hd⟩
  rw [distComplexityDim_def, lt_iSup_iff] at hd
  rcases hd with ⟨prob, hprob⟩
  have hnot : ∀ alg : RandFirstOrderAlg.{0, 0} (EuclideanSpace ℝ (Fin d)),
      ¬ AchievesStationarity prob alg ε T := fun alg halg ↦
    not_le_of_gt (hprob.trans_le (iInf_le (fun a ↦ algComplexity prob a ε) alg))
      (algComplexity_le_of_achievesStationarity halg)
  refine ⟨d, prob, hnot, fun alg ↦ ?_⟩
  have hnot_lint : ¬ ∫⁻ ω,
      ENNReal.ofReal ‖gradient (prob.obj ω.1) (rolloutQuery prob alg T hT ω)‖
        ∂(rolloutMeasure prob alg T) ≤ ENNReal.ofReal ε :=
    fun hle ↦ hnot alg ⟨hT, hle⟩
  have hlt : ENNReal.ofReal ε < ∫⁻ ω,
      ENNReal.ofReal ‖gradient (prob.obj ω.1) (rolloutQuery prob alg T hT ω)‖
        ∂(rolloutMeasure prob alg T) := lt_of_not_ge hnot_lint
  set μ_alg := alg.seedMeasure.prod (Measure.pi fun _ : Fin T ↦ prob.sampleMeasure)
  have hmeas : Measurable (fun ω : prob.Idx × alg.Seed × (Fin T → prob.Sample) ↦
      ENNReal.ofReal ‖gradient (prob.obj ω.1) (rolloutQuery prob alg T hT ω)‖) :=
    ENNReal.measurable_ofReal.comp (measurable_norm_grad_rolloutQuery prob alg T hT)
  rw [rolloutMeasure_def, lintegral_prod _ hmeas.aemeasurable] at hlt
  by_contra! hall
  have hle_all : ∫⁻ θ : prob.Idx,
      (∫⁻ q : alg.Seed × (Fin T → prob.Sample),
        ENNReal.ofReal ‖gradient (prob.obj θ) (rolloutQuery prob alg T hT (θ, q))‖ ∂μ_alg)
      ∂prob.idxMeasure ≤ ENNReal.ofReal ε := by
    calc ∫⁻ θ : prob.Idx,
          (∫⁻ q : alg.Seed × (Fin T → prob.Sample),
            ENNReal.ofReal ‖gradient (prob.obj θ) (rolloutQuery prob alg T hT (θ, q))‖ ∂μ_alg)
          ∂prob.idxMeasure
        ≤ ∫⁻ _θ : prob.Idx, ENNReal.ofReal ε ∂prob.idxMeasure :=
          lintegral_mono fun θ ↦ hall θ (prob.obj_mem θ) (prob.isPBCM θ)
      _ = ENNReal.ofReal ε := by simp
  exact (not_le_of_gt hlt) hle_all

end Papers.arxiv_2610_21692

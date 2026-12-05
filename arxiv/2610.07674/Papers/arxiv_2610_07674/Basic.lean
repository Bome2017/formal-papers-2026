module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clinton Enwerem, Saleh Kemal, John S.
   Baras, Calin Belta, "Belief-Informed Hybrid Control with Almost-Sure Target-Set Convergence",
   arXiv:2610.07674 (v1), https://arxiv.org/abs/2610.07674v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.Basic
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Core Definitions for Belief-Informed Hybrid Control

This module formalizes the mathematical objects, belief-space prediction and Bayes posterior
updates, target-set progress comparison conditions, expected-decrease slack constraints,
two-step lookahead objective, and receding-horizon selector step from Sections 2–4 of
Enwerem, Kemal, Baras, and Belta (`arXiv:2610.07674v1`).

## Main declarations

- `IsTargetProgress`: nonempty closed target set $\mathcal{A}$ and measurable progress function
  $V : S \to \mathbb{R}_{\ge 0}$ bounded between class $\mathcal{K}_\infty$ (`ODE.IsClassKInf`)
  functions of $d_{\mathcal{A}}(s)$.
- `predictiveMeasure` & `bayesUpdate`: belief-averaged endpoint/observation transition law
  $P_b(\mathrm{d}s', \mathrm{d}o \mid s, a)$ and Bayes posterior update $\tau(b, s, a, s', o)$,
  together with the discrete atomic-hypothesis likelihood specialization.
- `postMean`, `reqSlack`, `admissibleSet`, & `slackBudget`: posterior expected endpoint value
  $\mu(s, b, a)$, required slack $e(s, b, a) = [\mu(s, b, a) - (1 - c)V(s)]_+$, admissible
  action set $\mathcal{K}(s, b, B)$, and cumulative slack budget
  $B_k = B_0 - \sum_{j < k} \varepsilon_j$.
- `IsClosedLoopAdmissible`: closed-loop recursive admissibility and conditional expected-decrease
  drift inequality $\mathbb{E}[V(s_{k+1}) \mid \mathcal{F}_k] \le (1 - c) V(s_k) + \varepsilon_k$.
- `secondStageCostToGo`, `twoStepObjective`, & `recedingHorizonStep`: second-stage cost-to-go
  $H(s', b', B')$, two-step objective $J_2(s, b, B; a)$, and one-step/two-step receding-horizon
  action selection algorithm.

## Source correspondence

- `main_arxiv.tex`:
  `predictiveMeasure`, `bayesUpdate`, `atomicLikelihood`, `bayesUpdate_atomicLikelihood_unique`.
- `main_arxiv.tex`:
  `IsTargetProgress`, `IsTargetProgress.eq_zero_iff_mem`.
- `main_arxiv.tex`:
  `postMean`, `reqSlack`, `admissibleSet`, `slackBudget`, `IsClosedLoopAdmissible`.
- `main_arxiv.tex`:
  `secondStageCostToGo`, `twoStepObjective`, `recedingHorizonStep`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07674

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

section ComparisonFunctions

/-- If $d_k \ge 0$ and $\alpha(d_k) \to 0$ for $\alpha \in \mathcal{K}_\infty$, then $d_k \to 0$. -/
lemma tendsto_zero_of_isClassKInf_tendsto_zero {α : ℝ → ℝ} (h : ODE.IsClassKInf α) {d : ℕ → ℝ}
    (hd0 : ∀ k, 0 ≤ d k) (hd : Tendsto (fun k ↦ α (d k)) atTop (nhds 0)) :
    Tendsto d atTop (nhds 0) := by
  rw [Metric.tendsto_atTop] at hd ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hd (α ε) (h.isClassK.pos hε)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hlt : α (d k) < α ε := by
    have hdist := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h.isClassK.nonneg (hd0 k))] at hdist
    exact hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd0 k)]
  exact h.isClassK.lt_of_apply_lt (hd0 k) hε.le hlt

end ComparisonFunctions

section TargetProgress

variable {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]

/-- Target-set and progress-function specification: $\mathcal{A} \subseteq S$ is nonempty and
closed, and $V : S \to \mathbb{R}_{\ge 0}$ is measurable and sandwiched between class
$\mathcal{K}_\infty$ functions of $d_{\mathcal{A}}(s) = \inf_{z \in \mathcal{A}} d_S(s, z)$. -/
def IsTargetProgress (A : Set S) (V : S → ℝ) (α₁ α₂ : ℝ → ℝ) : Prop :=
  A.Nonempty ∧ IsClosed A ∧ ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧
    Measurable V ∧ (∀ s, 0 ≤ V s) ∧
    (∀ s, α₁ (Metric.infDist s A) ≤ V s ∧ V s ≤ α₂ (Metric.infDist s A))

lemma isTargetProgress_iff {A : Set S} {V : S → ℝ} {α₁ α₂ : ℝ → ℝ} :
    IsTargetProgress A V α₁ α₂ ↔
      A.Nonempty ∧ IsClosed A ∧ ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧
        Measurable V ∧ (∀ s, 0 ≤ V s) ∧
        (∀ s, α₁ (Metric.infDist s A) ≤ V s ∧ V s ≤ α₂ (Metric.infDist s A)) :=
  Iff.rfl

lemma IsTargetProgress.nonempty {A : Set S} {V : S → ℝ} {α₁ α₂ : ℝ → ℝ}
    (h : IsTargetProgress A V α₁ α₂) : A.Nonempty :=
  h.1

lemma IsTargetProgress.isClosed {A : Set S} {V : S → ℝ} {α₁ α₂ : ℝ → ℝ}
    (h : IsTargetProgress A V α₁ α₂) : IsClosed A :=
  h.2.1

lemma IsTargetProgress.classKInf_left {A : Set S} {V : S → ℝ} {α₁ α₂ : ℝ → ℝ}
    (h : IsTargetProgress A V α₁ α₂) : ODE.IsClassKInf α₁ :=
  h.2.2.1

lemma IsTargetProgress.classKInf_right {A : Set S} {V : S → ℝ} {α₁ α₂ : ℝ → ℝ}
    (h : IsTargetProgress A V α₁ α₂) : ODE.IsClassKInf α₂ :=
  h.2.2.2.1

lemma IsTargetProgress.measurable {A : Set S} {V : S → ℝ} {α₁ α₂ : ℝ → ℝ}
    (h : IsTargetProgress A V α₁ α₂) : Measurable V :=
  h.2.2.2.2.1

lemma IsTargetProgress.nonneg {A : Set S} {V : S → ℝ} {α₁ α₂ : ℝ → ℝ}
    (h : IsTargetProgress A V α₁ α₂) (s : S) : 0 ≤ V s :=
  h.2.2.2.2.2.1 s

lemma IsTargetProgress.lower_comparison {A : Set S} {V : S → ℝ} {α₁ α₂ : ℝ → ℝ}
    (h : IsTargetProgress A V α₁ α₂) (s : S) : α₁ (Metric.infDist s A) ≤ V s :=
  (h.2.2.2.2.2.2 s).1

lemma IsTargetProgress.upper_comparison {A : Set S} {V : S → ℝ} {α₁ α₂ : ℝ → ℝ}
    (h : IsTargetProgress A V α₁ α₂) (s : S) : V s ≤ α₂ (Metric.infDist s A) :=
  (h.2.2.2.2.2.2 s).2

/-- Under `IsTargetProgress`, the progress function vanishes at $s$ if and only if
$s \in \mathcal{A}$. -/
lemma IsTargetProgress.eq_zero_iff_mem {A : Set S} {V : S → ℝ} {α₁ α₂ : ℝ → ℝ}
    (h : IsTargetProgress A V α₁ α₂) (s : S) : V s = 0 ↔ s ∈ A := by
  constructor
  · intro hV0
    have hlow : α₁ (Metric.infDist s A) ≤ 0 := hV0 ▸ h.lower_comparison s
    have hdist0 : Metric.infDist s A = 0 := by
      by_contra hne
      have hpos : 0 < Metric.infDist s A :=
        lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hne)
      exact not_lt_of_ge hlow (h.classKInf_left.isClassK.pos hpos)
    by_contra hsA
    have hsCl : s ∉ closure A := by
      rwa [h.isClosed.closure_eq]
    have hpos : 0 < Metric.infDist s A :=
      (Metric.infDist_pos_iff_notMem_closure h.nonempty).mp hsCl
    exact hpos.ne' hdist0
  · intro hsA
    have hdist0 : Metric.infDist s A = 0 := Metric.infDist_zero_of_mem hsA
    have hup : V s ≤ 0 := by
      calc
        V s ≤ α₂ (Metric.infDist s A) := h.upper_comparison s
        _ = α₂ 0 := by rw [hdist0]
        _ = 0 := h.classKInf_right.isClassK.map_zero
    exact le_antisymm hup (h.nonneg s)

/-- Outside the $r$-neighborhood of $\mathcal{A}$ ($r > 0$), the progress function satisfies
$V(s) \ge \alpha_1(r)$. -/
lemma IsTargetProgress.lower_bound_of_lt_infDist {A : Set S} {V : S → ℝ} {α₁ α₂ : ℝ → ℝ}
    (h : IsTargetProgress A V α₁ α₂) {r : ℝ} (hr : 0 ≤ r) {s : S}
    (hs : r < Metric.infDist s A) :
    α₁ r ≤ V s := by
  calc
    α₁ r ≤ α₁ (Metric.infDist s A) :=
      h.classKInf_left.isClassK.monotoneOn hr Metric.infDist_nonneg hs.le
    _ ≤ V s := h.lower_comparison s

end TargetProgress

section BeliefAndPrediction

variable {Θ S O A : Type*} [MeasurableSpace Θ] [MeasurableSpace S]
  [MeasurableSpace O] [MeasurableSpace A]

/-- Belief-informed predictive kernel $P_b(\mathrm{d}s', \mathrm{d}o \mid s, a) =
\int_\Theta P_\theta(\mathrm{d}s', \mathrm{d}o \mid s, a)\,b(\mathrm{d}\theta)$. -/
noncomputable def predictiveMeasure (P : Kernel (Θ × S × A) (S × O))
    (b : Measure Θ) (s : S) (a : A) : Measure (S × O) :=
  b.bind (fun θ ↦ P (θ, s, a))

lemma predictiveMeasure_def (P : Kernel (Θ × S × A) (S × O))
    (b : Measure Θ) (s : S) (a : A) :
    predictiveMeasure P b s a = b.bind (fun θ ↦ P (θ, s, a)) :=
  rfl

lemma predictiveMeasure_isProbabilityMeasure (P : Kernel (Θ × S × A) (S × O))
    [IsMarkovKernel P] (b : Measure Θ) [IsProbabilityMeasure b] (s : S) (a : A) :
    IsProbabilityMeasure (predictiveMeasure P b s a) := by
  have hm : AEMeasurable (fun θ ↦ P (θ, s, a)) b :=
    (P.measurable.comp (measurable_id.prodMk measurable_const)).aemeasurable
  exact MeasureTheory.isProbabilityMeasure_bind hm (Eventually.of_forall fun _ ↦ inferInstance)

/-- Integrating a bounded measurable function against the belief-averaged predictive measure
equals integrating its conditional expectation over the parameter belief $b$. -/
theorem integral_predictiveMeasure (P : Kernel (Θ × S × A) (S × O)) [IsMarkovKernel P]
    (b : Measure Θ) [IsProbabilityMeasure b] (s : S) (a : A) {f : S × O → ℝ}
    (hf : StronglyMeasurable f) (hbdd : ∃ C, ∀ y, ‖f y‖ ≤ C) :
    ∫ y, f y ∂predictiveMeasure P b s a = ∫ θ, ∫ y, f y ∂P (θ, s, a) ∂b := by
  have hm : AEMeasurable (fun θ ↦ P (θ, s, a)) b :=
    (P.measurable.comp (measurable_id.prodMk measurable_const)).aemeasurable
  have hint : Integrable f (b.bind (fun θ ↦ P (θ, s, a))) := by
    obtain ⟨C, hC⟩ := hbdd
    have : IsProbabilityMeasure (b.bind (fun θ ↦ P (θ, s, a))) :=
      predictiveMeasure_isProbabilityMeasure P b s a
    exact Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)
  exact Measure.integral_bind hm hint

/-- Bayes posterior update $\tau(b, s, a, s', o)(\mathrm{d}\theta) =
\frac{\ell_\theta(s', o \mid s, a) b(\mathrm{d}\theta)}{\int \ell_\vartheta(s', o \mid s, a)
b(\mathrm{d}\vartheta)}$. -/
noncomputable def bayesUpdate (ℓ : Θ → S → O → S → A → ℝ)
    (b : Measure Θ) (s : S) (a : A) (s' : S) (o : O) : Measure Θ :=
  (∫⁻ θ, ENNReal.ofReal (ℓ θ s' o s a) ∂b)⁻¹ •
    b.withDensity (fun θ ↦ ENNReal.ofReal (ℓ θ s' o s a))

omit [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A] in
lemma bayesUpdate_def (ℓ : Θ → S → O → S → A → ℝ)
    (b : Measure Θ) (s : S) (a : A) (s' : S) (o : O) :
    bayesUpdate ℓ b s a s' o =
      (∫⁻ θ, ENNReal.ofReal (ℓ θ s' o s a) ∂b)⁻¹ •
        b.withDensity (fun θ ↦ ENNReal.ofReal (ℓ θ s' o s a)) :=
  rfl

omit [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A] in
/-- When the observation likelihood has positive finite prior normalizing constant, the Bayes
posterior update is a probability measure. -/
theorem bayesUpdate_isProbabilityMeasure {ℓ : Θ → S → O → S → A → ℝ}
    {b : Measure Θ} {s : S} {a : A} {s' : S} {o : O}
    (hne0 : (∫⁻ θ, ENNReal.ofReal (ℓ θ s' o s a) ∂b) ≠ 0)
    (hnetop : (∫⁻ θ, ENNReal.ofReal (ℓ θ s' o s a) ∂b) ≠ ⊤) :
    IsProbabilityMeasure (bayesUpdate ℓ b s a s' o) := by
  refine ⟨?_⟩
  rw [bayesUpdate, smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact ENNReal.inv_mul_cancel hne0 hnetop

/-- Noiseless atomic likelihood $\ell_{\theta_i}(y \mid s, a) = \mathbf{1}\{y = \Psi_i(s, a)\}$
for deterministic parameter hypotheses. -/
noncomputable def atomicLikelihood {ι : Type*} (Ψ : ι → S → A → S × O)
    (i : ι) (s' : S) (o : O) (s : S) (a : A) : ℝ :=
  by
    classical
    exact if (s', o) = Ψ i s a then 1 else 0

omit [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A] in
lemma atomicLikelihood_def {ι : Type*} [DecidableEq (S × O)] (Ψ : ι → S → A → S × O)
    (i : ι) (s' : S) (o : O) (s : S) (a : A) :
    atomicLikelihood Ψ i s' o s a = if (s', o) = Ψ i s a then 1 else 0 := by
  classical
  dsimp [atomicLikelihood]
  split_ifs <;> rfl

omit [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A] in
/-- For discrete parameter hypotheses with noiseless deterministic predictions, a unique matching
hypothesis $i_0$ receives unit Dirac posterior weight under Bayes' rule. -/
theorem bayesUpdate_atomicLikelihood_unique {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (Ψ : ι → S → A → S × O) (b : Measure ι) [IsFiniteMeasure b]
    {s : S} {a : A} {s' : S} {o : O} {i₀ : ι}
    (hmatch : (s', o) = Ψ i₀ s a) (huniq : ∀ i, (s', o) = Ψ i s a → i = i₀)
    (hb0 : b {i₀} ≠ 0) :
    bayesUpdate (atomicLikelihood Ψ) b s a s' o = Measure.dirac i₀ := by
  classical
  have hfn : (fun i ↦ ENNReal.ofReal (atomicLikelihood Ψ i s' o s a)) =
      Set.indicator {i₀} (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext i
    dsimp [atomicLikelihood]
    by_cases hi : i = i₀
    · subst hi
      simp [hmatch]
    · have hne : (s', o) ≠ Ψ i s a := fun h ↦ hi (huniq i h)
      simp [hi, hne]
  have hZ : (∫⁻ i, ENNReal.ofReal (atomicLikelihood Ψ i s' o s a) ∂b) = b {i₀} := by
    rw [hfn, lintegral_indicator (MeasurableSet.singleton i₀)]
    simp
  ext E hE
  rw [bayesUpdate, smul_apply, smul_eq_mul, hZ,
    withDensity_apply _ hE, hfn, setLIntegral_indicator (MeasurableSet.singleton i₀),
    setLIntegral_const]
  by_cases hi₀ : i₀ ∈ E
  · have hinter : {i₀} ∩ E = {i₀} := Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hi₀)
    rw [hinter, one_mul, ENNReal.inv_mul_cancel hb0 (measure_ne_top b {i₀}),
      Measure.dirac_apply' i₀ hE, Set.indicator_of_mem hi₀]
    simp
  · have hinter : {i₀} ∩ E = ∅ := Set.singleton_inter_eq_empty.mpr hi₀
    rw [hinter, measure_empty, Measure.dirac_apply' i₀ hE, Set.indicator_of_notMem hi₀]
    simp

end BeliefAndPrediction

section AdmissibilityAndSlack

variable {Θ S O A : Type*} [MeasurableSpace Θ] [MeasurableSpace S]
  [MeasurableSpace O] [MeasurableSpace A]

/-- Posterior expected endpoint progress $\mu(s, b, a) =
\int V(s')\,P_b(\mathrm{d}s', \mathrm{d}o \mid s, a)$. -/
noncomputable def postMean (P : Kernel (Θ × S × A) (S × O)) (V : S → ℝ)
    (s : S) (b : Measure Θ) (a : A) : ℝ :=
  ∫ y, V y.1 ∂predictiveMeasure P b s a

lemma postMean_def (P : Kernel (Θ × S × A) (S × O)) (V : S → ℝ)
    (s : S) (b : Measure Θ) (a : A) :
    postMean P V s b a = ∫ y, V y.1 ∂predictiveMeasure P b s a :=
  rfl

lemma postMean_nonneg (P : Kernel (Θ × S × A) (S × O)) (V : S → ℝ)
    (hV : ∀ s', 0 ≤ V s') (s : S) (b : Measure Θ) (a : A) :
    0 ≤ postMean P V s b a :=
  integral_nonneg (fun y ↦ hV y.1)

lemma postMean_le_const (P : Kernel (Θ × S × A) (S × O)) [IsMarkovKernel P]
    (V : S → ℝ) {V_max : ℝ} (hV_meas : Measurable V) (hV_nonneg : ∀ s', 0 ≤ V s')
    (hV_max : ∀ s', V s' ≤ V_max) (s : S) (b : Measure Θ) [IsProbabilityMeasure b] (a : A) :
    postMean P V s b a ≤ V_max := by
  have : IsProbabilityMeasure (predictiveMeasure P b s a) :=
    predictiveMeasure_isProbabilityMeasure P b s a
  have hint : Integrable (fun y : S × O ↦ V y.1) (predictiveMeasure P b s a) :=
    Integrable.of_bound (hV_meas.comp measurable_fst).aestronglyMeasurable V_max
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hV_nonneg y.1)]
        exact hV_max y.1)
  calc
    postMean P V s b a = ∫ y, V y.1 ∂predictiveMeasure P b s a := rfl
    _ ≤ ∫ _, V_max ∂predictiveMeasure P b s a :=
      integral_mono hint (integrable_const V_max) (fun y ↦ hV_max y.1)
    _ = V_max := by simp

/-- Required nonnegative slack $e(s, b, a) = [\mu(s, b, a) - (1 - c)V(s)]_+$ when the
posterior expected decrease is smaller than $c V(s)$. -/
noncomputable def reqSlack (P : Kernel (Θ × S × A) (S × O)) (V : S → ℝ)
    (c : ℝ) (s : S) (b : Measure Θ) (a : A) : ℝ :=
  max (postMean P V s b a - (1 - c) * V s) 0

lemma reqSlack_def (P : Kernel (Θ × S × A) (S × O)) (V : S → ℝ)
    (c : ℝ) (s : S) (b : Measure Θ) (a : A) :
    reqSlack P V c s b a = max (postMean P V s b a - (1 - c) * V s) 0 :=
  rfl

@[simp]
lemma reqSlack_nonneg (P : Kernel (Θ × S × A) (S × O)) (V : S → ℝ)
    (c : ℝ) (s : S) (b : Measure Θ) (a : A) :
    0 ≤ reqSlack P V c s b a :=
  le_max_right _ _

lemma reqSlack_eq_zero_of_le {P : Kernel (Θ × S × A) (S × O)} {V : S → ℝ}
    {c : ℝ} {s : S} {b : Measure Θ} {a : A} (h : postMean P V s b a ≤ (1 - c) * V s) :
    reqSlack P V c s b a = 0 :=
  max_eq_right (sub_nonpos.mpr h)

lemma reqSlack_eq_sub_of_ge {P : Kernel (Θ × S × A) (S × O)} {V : S → ℝ}
    {c : ℝ} {s : S} {b : Measure Θ} {a : A} (h : (1 - c) * V s ≤ postMean P V s b a) :
    reqSlack P V c s b a = postMean P V s b a - (1 - c) * V s :=
  max_eq_left (sub_nonneg.mpr h)

lemma postMean_le_mul_add_reqSlack (P : Kernel (Θ × S × A) (S × O)) (V : S → ℝ)
    (c : ℝ) (s : S) (b : Measure Θ) (a : A) :
    postMean P V s b a ≤ (1 - c) * V s + reqSlack P V c s b a := by
  have h : postMean P V s b a - (1 - c) * V s ≤ reqSlack P V c s b a := le_max_left _ _
  linarith

/-- Admissible feedback action set $\mathcal{K}(s, b, B) = \{a \in \mathcal{U}(s) :
e(s, b, a) \le B\}$. -/
def admissibleSet (P : Kernel (Θ × S × A) (S × O)) (V : S → ℝ)
    (c : ℝ) (U : S → Set A) (s : S) (b : Measure Θ) (B : ℝ) : Set A :=
  {a ∈ U s | reqSlack P V c s b a ≤ B}

lemma admissibleSet_def (P : Kernel (Θ × S × A) (S × O)) (V : S → ℝ)
    (c : ℝ) (U : S → Set A) (s : S) (b : Measure Θ) (B : ℝ) :
    admissibleSet P V c U s b B = {a ∈ U s | reqSlack P V c s b a ≤ B} :=
  rfl

@[simp]
lemma mem_admissibleSet_iff (P : Kernel (Θ × S × A) (S × O)) (V : S → ℝ)
    (c : ℝ) (U : S → Set A) (s : S) (b : Measure Θ) (B : ℝ) (a : A) :
    a ∈ admissibleSet P V c U s b B ↔ a ∈ U s ∧ reqSlack P V c s b a ≤ B :=
  Iff.rfl

/-- Remaining cumulative slack budget $B_k = B_0 - \sum_{j < k} \varepsilon_j$. -/
def slackBudget (B₀ : ℝ) (ε : ℕ → ℝ) (k : ℕ) : ℝ :=
  B₀ - ∑ j ∈ Finset.range k, ε j

lemma slackBudget_def (B₀ : ℝ) (ε : ℕ → ℝ) (k : ℕ) :
    slackBudget B₀ ε k = B₀ - ∑ j ∈ Finset.range k, ε j :=
  rfl

@[simp]
lemma slackBudget_zero (B₀ : ℝ) (ε : ℕ → ℝ) : slackBudget B₀ ε 0 = B₀ := by
  simp [slackBudget]

lemma slackBudget_succ (B₀ : ℝ) (ε : ℕ → ℝ) (k : ℕ) :
    slackBudget B₀ ε (k + 1) = slackBudget B₀ ε k - ε k := by
  simp only [slackBudget, Finset.sum_range_succ]
  ring

lemma slackBudget_nonneg {B₀ : ℝ} {ε : ℕ → ℝ} (hB₀ : 0 ≤ B₀)
    (hadm : ∀ k, ε k ≤ slackBudget B₀ ε k) (k : ℕ) :
    0 ≤ slackBudget B₀ ε k := by
  induction k with
  | zero => simpa using hB₀
  | succ k _ =>
    rw [slackBudget_succ]
    exact sub_nonneg.mpr (hadm k)

lemma sum_slack_le_budget {B₀ : ℝ} {ε : ℕ → ℝ} (hB₀ : 0 ≤ B₀)
    (hadm : ∀ k, ε k ≤ slackBudget B₀ ε k) (k : ℕ) :
    ∑ j ∈ Finset.range k, ε j ≤ B₀ := by
  have h := slackBudget_nonneg hB₀ hadm k
  simp only [slackBudget, sub_nonneg] at h
  exact h

lemma summable_slack_of_budget {B₀ : ℝ} {ε : ℕ → ℝ} (hB₀ : 0 ≤ B₀)
    (hε0 : ∀ k, 0 ≤ ε k) (hadm : ∀ k, ε k ≤ slackBudget B₀ ε k) :
    Summable ε ∧ ∑' k, ε k ≤ B₀ := by
  have hsum : Summable ε :=
    summable_of_sum_range_le hε0 (sum_slack_le_budget hB₀ hadm)
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le (sum_slack_le_budget hB₀ hadm)⟩

end AdmissibilityAndSlack

section ClosedLoopAdmissibility

variable {Ω S : Type*} {m₀ : MeasurableSpace Ω}

/-- Closed-loop recursive admissibility and conditional expected-decrease drift property
for a stochastic state process $s_k$, remaining slack budget $B_k$, and consumed slack
$\varepsilon_k$ adapted to a filtration $(\mathcal{F}_k)_{k \ge 0}$. -/
structure IsClosedLoopAdmissible (ℱ : Filtration ℕ m₀) (ℙ : Measure Ω)
    (V : S → ℝ) (c B₀ : ℝ) (s : ℕ → Ω → S) (B ε : ℕ → Ω → ℝ) : Prop where
  c_pos : 0 < c
  B₀_nonneg : 0 ≤ B₀
  V_nonneg : ∀ x, 0 ≤ V x
  adapted_V : ∀ k, StronglyMeasurable[ℱ k] (fun ω ↦ V (s k ω))
  adapted_B : ∀ k, StronglyMeasurable[ℱ k] (B k)
  adapted_ε : ∀ k, StronglyMeasurable[ℱ k] (ε k)
  integrable_V : ∀ k, Integrable (fun ω ↦ V (s k ω)) ℙ
  integrable_B : ∀ k, Integrable (B k) ℙ
  integrable_ε : ∀ k, Integrable (ε k) ℙ
  B_zero : ∀ ω, B 0 ω = B₀
  B_succ : ∀ k ω, B (k + 1) ω = B k ω - ε k ω
  ε_nonneg : ∀ k ω, 0 ≤ ε k ω
  ε_le_B : ∀ k ω, ε k ω ≤ B k ω
  drift : ∀ k, ℙ[fun ω ↦ V (s (k + 1) ω) | ℱ k] ≤ᵐ[ℙ]
    fun ω ↦ (1 - c) * V (s k ω) + ε k ω

lemma IsClosedLoopAdmissible.B_nonneg {ℱ : Filtration ℕ m₀} {ℙ : Measure Ω}
    {V : S → ℝ} {c B₀ : ℝ} {s : ℕ → Ω → S} {B ε : ℕ → Ω → ℝ}
    (h : IsClosedLoopAdmissible ℱ ℙ V c B₀ s B ε) (k : ℕ) (ω : Ω) :
    0 ≤ B k ω := by
  induction k with
  | zero =>
    rw [h.B_zero]
    exact h.B₀_nonneg
  | succ k _ =>
    rw [h.B_succ]
    exact sub_nonneg.mpr (h.ε_le_B k ω)

lemma IsClosedLoopAdmissible.W_nonneg {ℱ : Filtration ℕ m₀} {ℙ : Measure Ω}
    {V : S → ℝ} {c B₀ : ℝ} {s : ℕ → Ω → S} {B ε : ℕ → Ω → ℝ}
    (h : IsClosedLoopAdmissible ℱ ℙ V c B₀ s B ε) (k : ℕ) (ω : Ω) :
    0 ≤ V (s k ω) + B k ω :=
  add_nonneg (h.V_nonneg (s k ω)) (h.B_nonneg k ω)

/-- Supermartingale drift inequality (`eq:supermart`): for $W_k = V(s_k) + B_k$,
$\mathbb{E}[W_{k+1} \mid \mathcal{F}_k] \le W_k - c V(s_k)$ almost surely. -/
theorem IsClosedLoopAdmissible.condExp_W_le {ℱ : Filtration ℕ m₀} {ℙ : Measure Ω}
    [IsFiniteMeasure ℙ] {V : S → ℝ} {c B₀ : ℝ} {s : ℕ → Ω → S} {B ε : ℕ → Ω → ℝ}
    (h : IsClosedLoopAdmissible ℱ ℙ V c B₀ s B ε) (k : ℕ) :
    ℙ[fun ω ↦ V (s (k + 1) ω) + B (k + 1) ω | ℱ k] ≤ᵐ[ℙ]
      fun ω ↦ V (s k ω) + B k ω - c * V (s k ω) := by
  have hW_eq : (fun ω ↦ V (s (k + 1) ω) + B (k + 1) ω) =
      fun ω ↦ V (s (k + 1) ω) + (B k ω - ε k ω) :=
    funext fun ω ↦ by rw [h.B_succ]
  have hsub_meas : StronglyMeasurable[ℱ k] (fun ω ↦ B k ω - ε k ω) :=
    (h.adapted_B k).sub (h.adapted_ε k)
  have hsub_int : Integrable (fun ω ↦ B k ω - ε k ω) ℙ :=
    (h.integrable_B k).sub (h.integrable_ε k)
  have hce_add : ℙ[fun ω ↦ V (s (k + 1) ω) + B (k + 1) ω | ℱ k] =ᵐ[ℙ]
      ℙ[fun ω ↦ V (s (k + 1) ω) | ℱ k] + ℙ[fun ω ↦ B k ω - ε k ω | ℱ k] := by
    rw [hW_eq]
    exact condExp_add (h.integrable_V (k + 1)) hsub_int (ℱ k)
  have hce_B : ℙ[fun ω ↦ B k ω - ε k ω | ℱ k] = fun ω ↦ B k ω - ε k ω :=
    condExp_of_stronglyMeasurable (ℱ.le k) hsub_meas hsub_int
  filter_upwards [hce_add, h.drift k] with ω hadd hdrift
  rw [hadd, Pi.add_apply, hce_B]
  linarith

/-- Any $\mathcal{F}_k$-measurable action selector $a_k$ evaluated under the exact posterior
predictive kernel satisfies the conditional expected-decrease drift inequality with slack
$\varepsilon_k = e(s_k, b_k, a_k)$. -/
theorem drift_of_exact_posterior
    {Θ O A : Type*} [MeasurableSpace Θ] [MeasurableSpace S]
    [MeasurableSpace O] [MeasurableSpace A]
    {ℱ : Filtration ℕ m₀} {ℙ : Measure Ω}
    {P : Kernel (Θ × S × A) (S × O)} {V : S → ℝ} {c : ℝ}
    {s : ℕ → Ω → S} {b : ℕ → Ω → Measure Θ} {a : ℕ → Ω → A}
    (hcond : ∀ k, ℙ[fun ω ↦ V (s (k + 1) ω) | ℱ k] =ᵐ[ℙ]
      fun ω ↦ postMean P V (s k ω) (b k ω) (a k ω)) (k : ℕ) :
    ℙ[fun ω ↦ V (s (k + 1) ω) | ℱ k] ≤ᵐ[ℙ]
      fun ω ↦ (1 - c) * V (s k ω) + reqSlack P V c (s k ω) (b k ω) (a k ω) := by
  filter_upwards [hcond k] with ω hω
  rw [hω]
  exact postMean_le_mul_add_reqSlack P V c (s k ω) (b k ω) (a k ω)

end ClosedLoopAdmissibility

section TwoStepLookaheadAndAlgorithm

/-- Planning horizon choice $H_p \in \{1, 2\}$ for belief-space receding-horizon selection. -/
inductive HorizonChoice where
  | oneStep
  | twoStep
  deriving DecidableEq, Repr

/-- Output of one step of the belief-space receding-horizon action selector (`Algorithm 1`). -/
inductive SelectorResult (Θ A : Type*) [MeasurableSpace Θ] where
  | noAdmissible
  | noFiniteCost
  | zeroLikelihood (a : A) (B_next : ℝ)
  | selected (a : A) (B_next : ℝ) (b_next : Measure Θ)

variable {Θ S O A : Type*} [MeasurableSpace Θ] [MeasurableSpace S]
  [MeasurableSpace O] [MeasurableSpace A]

/-- Stage-plus-terminal cost $\int [L(s', a', s'') + \gamma V(s'')]\,
P_{b'}(\mathrm{d}s'', \mathrm{d}o' \mid s', a')$. -/
noncomputable def singleStageCost (P : Kernel (Θ × S × A) (S × O))
    (V : S → ℝ) (L : S → A → S → ℝ) (γ : ℝ)
    (s' : S) (b' : Measure Θ) (a' : A) : ℝ :=
  ∫ y, (L s' a' y.1 + γ * V y.1) ∂predictiveMeasure P b' s' a'

lemma singleStageCost_def (P : Kernel (Θ × S × A) (S × O))
    (V : S → ℝ) (L : S → A → S → ℝ) (γ : ℝ)
    (s' : S) (b' : Measure Θ) (a' : A) :
    singleStageCost P V L γ s' b' a' =
      ∫ y, (L s' a' y.1 + γ * V y.1) ∂predictiveMeasure P b' s' a' :=
  rfl

/-- Second-stage cost-to-go $H(s', b', B') = \inf_{a' \in \mathcal{K}(s', b', B')}
\int [L(s', a', s'') + \gamma V(s'')]\,P_{b'}(\mathrm{d}s'', \mathrm{d}o' \mid s', a')$
in `EReal`, equal to $\top$ when no finite-cost admissible action exists. -/
noncomputable def secondStageCostToGo (P : Kernel (Θ × S × A) (S × O))
    (V : S → ℝ) (L : S → A → S → ℝ) (c γ : ℝ) (U : S → Set A)
    (s' : S) (b' : Measure Θ) (B' : ℝ) : EReal :=
  ⨅ (a' : A) (_ : a' ∈ admissibleSet P V c U s' b' B')
    (_ : Integrable (fun y ↦ L s' a' y.1 + γ * V y.1) (predictiveMeasure P b' s' a')),
    (singleStageCost P V L γ s' b' a' : EReal)

lemma secondStageCostToGo_def (P : Kernel (Θ × S × A) (S × O))
    (V : S → ℝ) (L : S → A → S → ℝ) (c γ : ℝ) (U : S → Set A)
    (s' : S) (b' : Measure Θ) (B' : ℝ) :
    secondStageCostToGo P V L c γ U s' b' B' =
      ⨅ (a' : A) (_ : a' ∈ admissibleSet P V c U s' b' B')
        (_ : Integrable (fun y ↦ L s' a' y.1 + γ * V y.1) (predictiveMeasure P b' s' a')),
        (singleStageCost P V L γ s' b' a' : EReal) :=
  rfl

lemma secondStageCostToGo_eq_top_of_empty {P : Kernel (Θ × S × A) (S × O)}
    {V : S → ℝ} {L : S → A → S → ℝ} {c γ : ℝ} {U : S → Set A}
    {s' : S} {b' : Measure Θ} {B' : ℝ}
    (hempty : admissibleSet P V c U s' b' B' = ∅) :
    secondStageCostToGo P V L c γ U s' b' B' = ⊤ := by
  simp [secondStageCostToGo, hempty]

/-- Two-step lookahead objective $J_2(s, b, B; a)$ combining the immediate stage cost $L(s, a, s')$
and the posterior-conditioned second-stage cost-to-go $H(s', \tau(b, s, a, s', o), B - e(s, b, a))$.
Returns $\top$ whenever the future cost-to-go can be $+\infty$ with positive expectation or
stage integrability fails. -/
noncomputable def twoStepObjective (P : Kernel (Θ × S × A) (S × O))
    (ℓ : Θ → S → O → S → A → ℝ) (V : S → ℝ) (L : S → A → S → ℝ) (c γ : ℝ) (U : S → Set A)
    (s : S) (b : Measure Θ) (B : ℝ) (a : A) : EReal :=
  by
    classical
    let B' := B - reqSlack P V c s b a
    let Φ : S × O → EReal := fun y ↦
      (L s a y.1 : EReal) + secondStageCostToGo P V L c γ U y.1 (bayesUpdate ℓ b s a y.1 y.2) B'
    exact if h : (∀ᵐ y ∂predictiveMeasure P b s a, Φ y ≠ ⊤) ∧
        Integrable (fun y ↦ (Φ y).toReal) (predictiveMeasure P b s a) then
      ((∫ y, (Φ y).toReal ∂predictiveMeasure P b s a : ℝ) : EReal)
    else
      ⊤

lemma twoStepObjective_eq_top_of_not_ae_ne_top {P : Kernel (Θ × S × A) (S × O)}
    {ℓ : Θ → S → O → S → A → ℝ} {V : S → ℝ} {L : S → A → S → ℝ} {c γ : ℝ} {U : S → Set A}
    {s : S} {b : Measure Θ} {B : ℝ} {a : A}
    (hnot : ¬ ∀ᵐ y ∂predictiveMeasure P b s a,
      (L s a y.1 : EReal) + secondStageCostToGo P V L c γ U y.1
        (bayesUpdate ℓ b s a y.1 y.2) (B - reqSlack P V c s b a) ≠ ⊤) :
    twoStepObjective P ℓ V L c γ U s b B a = ⊤ := by
  classical
  dsimp only [twoStepObjective]
  exact dite_eq_right_iff.mpr fun h ↦ absurd h.1 hnot

lemma twoStepObjective_eq_of_ae_ne_top {P : Kernel (Θ × S × A) (S × O)}
    {ℓ : Θ → S → O → S → A → ℝ} {V : S → ℝ} {L : S → A → S → ℝ} {c γ : ℝ} {U : S → Set A}
    {s : S} {b : Measure Θ} {B : ℝ} {a : A}
    (hae : ∀ᵐ y ∂predictiveMeasure P b s a,
      (L s a y.1 : EReal) + secondStageCostToGo P V L c γ U y.1
        (bayesUpdate ℓ b s a y.1 y.2) (B - reqSlack P V c s b a) ≠ ⊤)
    (hint : Integrable (fun y ↦ ((L s a y.1 : EReal) + secondStageCostToGo P V L c γ U y.1
      (bayesUpdate ℓ b s a y.1 y.2) (B - reqSlack P V c s b a)).toReal)
      (predictiveMeasure P b s a)) :
    twoStepObjective P ℓ V L c γ U s b B a =
      ((∫ y, ((L s a y.1 : EReal) + secondStageCostToGo P V L c γ U y.1
        (bayesUpdate ℓ b s a y.1 y.2) (B - reqSlack P V c s b a)).toReal
        ∂predictiveMeasure P b s a : ℝ) : EReal) := by
  classical
  dsimp only [twoStepObjective]
  exact dite_eq_left_iff.mpr fun h ↦ absurd ⟨hae, hint⟩ h

/-- Planning horizon score used by `recedingHorizonStep`. -/
noncomputable def horizonScore (P : Kernel (Θ × S × A) (S × O))
    (ℓ : Θ → S → O → S → A → ℝ) (V : S → ℝ) (L : S → A → S → ℝ) (c γ : ℝ) (U : S → Set A)
    (hp : HorizonChoice) (s : S) (b : Measure Θ) (B : ℝ) (a : A) : EReal :=
  by
    classical
    exact match hp with
    | .oneStep =>
      if Integrable (fun y ↦ V y.1) (predictiveMeasure P b s a) then
        (postMean P V s b a : EReal)
      else
        ⊤
    | .twoStep => twoStepObjective P ℓ V L c γ U s b B a

lemma horizonScore_oneStep_of_integrable {P : Kernel (Θ × S × A) (S × O)}
    {ℓ : Θ → S → O → S → A → ℝ} {V : S → ℝ} {L : S → A → S → ℝ} {c γ : ℝ} {U : S → Set A}
    {s : S} {b : Measure Θ} {B : ℝ} {a : A}
    (hint : Integrable (fun y ↦ V y.1) (predictiveMeasure P b s a)) :
    horizonScore P ℓ V L c γ U .oneStep s b B a = (postMean P V s b a : EReal) := by
  classical
  dsimp only [horizonScore]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hint h

lemma horizonScore_twoStep (P : Kernel (Θ × S × A) (S × O))
    (ℓ : Θ → S → O → S → A → ℝ) (V : S → ℝ) (L : S → A → S → ℝ) (c γ : ℝ) (U : S → Set A)
    (s : S) (b : Measure Θ) (B : ℝ) (a : A) :
    horizonScore P ℓ V L c γ U .twoStep s b B a = twoStepObjective P ℓ V L c γ U s b B a := by
  classical
  rfl

/-- One step of the belief-space receding-horizon action selection algorithm (`Algorithm 1`):
filters a finite candidate list by admissibility $e_k(a) \le B_k$ and finite lookahead objective,
selects a tie-broken minimizer, updates the slack budget $B_{k+1} = B_k - e_k(a_k)$, and updates
the parameter belief via Bayes' rule when the observation marginal likelihood is positive. -/
noncomputable def recedingHorizonStep (P : Kernel (Θ × S × A) (S × O))
    (ℓ : Θ → S → O → S → A → ℝ) (V : S → ℝ) (L : S → A → S → ℝ) (c γ : ℝ) (U : S → Set A)
    (candidates : List A) (hp : HorizonChoice) (s : S) (b : Measure Θ) (B : ℝ)
    (obs : S × O) : SelectorResult Θ A :=
  by
    classical
    let adm := candidates.filter (fun a ↦ a ∈ admissibleSet P V c U s b B)
    if hadm : adm = [] then
      exact .noAdmissible
    else
      let finAdm := adm.filter (fun a ↦ horizonScore P ℓ V L c γ U hp s b B a ≠ ⊤)
      match finAdm with
      | [] => exact .noFiniteCost
      | a₀ :: rest =>
        let a_star := rest.foldl
          (fun best a ↦
            if horizonScore P ℓ V L c γ U hp s b B a < horizonScore P ℓ V L c γ U hp s b B best
            then a else best) a₀
        let B_next := B - reqSlack P V c s b a_star
        let lam := ∫ θ, ℓ θ obs.1 obs.2 s a_star ∂b
        if hlam : 0 < lam then
          exact .selected a_star B_next (bayesUpdate ℓ b s a_star obs.1 obs.2)
        else
          exact .zeroLikelihood a_star B_next

lemma recedingHorizonStep_eq_noAdmissible {P : Kernel (Θ × S × A) (S × O)}
    {ℓ : Θ → S → O → S → A → ℝ} {V : S → ℝ} {L : S → A → S → ℝ} {c γ : ℝ} {U : S → Set A}
    {candidates : List A} {hp : HorizonChoice} {s : S} {b : Measure Θ} {B : ℝ} {obs : S × O}
    (hempty : ∀ a ∈ candidates, a ∉ admissibleSet P V c U s b B) :
    recedingHorizonStep P ℓ V L c γ U candidates hp s b B obs = .noAdmissible := by
  classical
  dsimp only [recedingHorizonStep]
  have hnil : candidates.filter (fun a ↦ a ∈ admissibleSet P V c U s b B) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    simpa using hempty a ha
  exact dite_eq_left_iff.mpr fun h ↦ absurd hnil h

lemma recedingHorizonStep_eq_selected_of_filter_singleton {P : Kernel (Θ × S × A) (S × O)}
    {ℓ : Θ → S → O → S → A → ℝ} {V : S → ℝ} {L : S → A → S → ℝ} {c γ : ℝ} {U : S → Set A}
    {candidates : List A} {hp : HorizonChoice} {s : S} {b : Measure Θ} {B : ℝ} {obs : S × O}
    {p₁ p₂ : A → Bool} {a_star : A}
    (hp₁ : ∀ a, p₁ a = true ↔ a ∈ admissibleSet P V c U s b B)
    (hp₂ : ∀ a, p₂ a = true ↔ horizonScore P ℓ V L c γ U hp s b B a ≠ ⊤)
    (hfin : (candidates.filter p₁).filter p₂ = [a_star])
    (hlam : 0 < ∫ θ, ℓ θ obs.1 obs.2 s a_star ∂b) :
    recedingHorizonStep P ℓ V L c γ U candidates hp s b B obs =
      .selected a_star (B - reqSlack P V c s b a_star)
        (bayesUpdate ℓ b s a_star obs.1 obs.2) := by
  classical
  dsimp only [recedingHorizonStep]
  have hp₁_eq : (fun a ↦ decide (a ∈ admissibleSet P V c U s b B)) = p₁ := by
    ext a
    exact Bool.eq_iff_iff.mpr (by simp [hp₁])
  have hp₂_eq : (fun a ↦ decide (horizonScore P ℓ V L c γ U hp s b B a ≠ ⊤)) = p₂ := by
    ext a
    exact Bool.eq_iff_iff.mpr (by simp [hp₂])
  rw [hp₁_eq, hp₂_eq]
  have hadm : candidates.filter p₁ ≠ [] := by
    intro h0
    rw [h0, List.filter_nil] at hfin
    cases hfin
  rw [dite_eq_right_iff.mpr fun h ↦ absurd h hadm, hfin]
  dsimp only [List.foldl_nil]
  exact dite_eq_left_iff.mpr fun h ↦ absurd hlam h

private lemma foldl_eq_of_mem_of_lt {α : Type*} (score : α → EReal) (x : α) :
    ∀ (l : List α) (acc : α), x ∈ acc :: l →
      (∀ y ∈ acc :: l, y ≠ x → score x < score y) →
      l.foldl (fun best a ↦ if score a < score best then a else best) acc = x := by
  intro l
  induction l with
  | nil => intro acc hmem _; exact (List.mem_singleton.mp hmem).symm
  | cons z zs ih =>
    intro acc hmem hlt
    simp only [List.foldl_cons]
    by_cases hacc : acc = x
    · subst hacc
      have hno : ¬ score z < score acc := by
        by_cases hz : z = acc
        · subst hz; exact lt_irrefl _
        · exact not_lt.mpr (hlt z (by simp) hz).le
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hno]
      exact ih acc (by simp) fun y hy hne ↦
        hlt y (by simp only [List.mem_cons] at hy ⊢; tauto) hne
    · simp only [List.mem_cons] at hmem
      rcases hmem with rfl | rfl | hzs
      · exact absurd rfl hacc
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hlt acc (by simp) hacc) h]
        exact ih x (by simp) fun y hy hne ↦
          hlt y (by simp only [List.mem_cons] at hy ⊢; tauto) hne
      · split_ifs
        · exact ih z (by simp [hzs]) fun y hy hne ↦
            hlt y (by simp only [List.mem_cons] at hy ⊢; tauto) hne
        · exact ih acc (by simp [hzs]) fun y hy hne ↦
            hlt y (by simp only [List.mem_cons] at hy ⊢; tauto) hne

/-- When all admissible candidates have finite lookahead score and `a_star` strictly minimizes the
score among admissible candidates, `recedingHorizonStep` selects `a_star` when the observation
likelihood is positive. -/
lemma recedingHorizonStep_eq_selected_of_min {P : Kernel (Θ × S × A) (S × O)}
    {ℓ : Θ → S → O → S → A → ℝ} {V : S → ℝ} {L : S → A → S → ℝ} {c γ : ℝ} {U : S → Set A}
    {candidates : List A} {hp : HorizonChoice} {s : S} {b : Measure Θ} {B : ℝ} {obs : S × O}
    {p₁ : A → Bool} {a_star : A}
    (hp₁ : ∀ a, p₁ a = true ↔ a ∈ admissibleSet P V c U s b B)
    (hadm_mem : a_star ∈ candidates.filter p₁)
    (hfin : ∀ a ∈ candidates.filter p₁, horizonScore P ℓ V L c γ U hp s b B a ≠ ⊤)
    (hmin : ∀ y ∈ candidates.filter p₁, y ≠ a_star →
      horizonScore P ℓ V L c γ U hp s b B a_star < horizonScore P ℓ V L c γ U hp s b B y)
    (hlam : 0 < ∫ θ, ℓ θ obs.1 obs.2 s a_star ∂b) :
    recedingHorizonStep P ℓ V L c γ U candidates hp s b B obs =
      .selected a_star (B - reqSlack P V c s b a_star)
        (bayesUpdate ℓ b s a_star obs.1 obs.2) := by
  classical
  dsimp only [recedingHorizonStep]
  have hp₁_eq : (fun a ↦ decide (a ∈ admissibleSet P V c U s b B)) = p₁ := by
    ext a
    exact Bool.eq_iff_iff.mpr (by simp [hp₁])
  set adm := candidates.filter p₁
  have hadm_ne : adm ≠ [] := List.ne_nil_of_mem hadm_mem
  have hfin_eq : adm.filter
      (fun a ↦ decide (horizonScore P ℓ V L c γ U hp s b B a ≠ ⊤)) = adm := by
    rw [List.filter_eq_self]
    intro a ha
    exact decide_eq_true (hfin a ha)
  rw [hp₁_eq, dite_eq_right_iff.mpr fun h ↦ absurd h hadm_ne, hfin_eq]
  cases hadm_cons : adm with
  | nil => exact absurd hadm_cons hadm_ne
  | cons a₀ rest =>
    dsimp only
    have hfold : rest.foldl (fun best a ↦
        if horizonScore P ℓ V L c γ U hp s b B a < horizonScore P ℓ V L c γ U hp s b B best
        then a else best) a₀ = a_star :=
      foldl_eq_of_mem_of_lt _ a_star rest a₀ (hadm_cons ▸ hadm_mem)
        fun y hy hne ↦ hmin y (hadm_cons ▸ hy) hne
    rw [hfold, dite_eq_left_iff.mpr fun h ↦ absurd hlam h]

private lemma foldl_mem_admissible
    {P : Kernel (Θ × S × A) (S × O)} {V : S → ℝ} {c : ℝ} {U : S → Set A}
    {s : S} {b : Measure Θ} {B : ℝ} (score : A → EReal) :
    ∀ (l : List A) (acc : A), acc ∈ admissibleSet P V c U s b B →
      (∀ x ∈ l, x ∈ admissibleSet P V c U s b B) →
      l.foldl (fun best a ↦ if score a < score best then a else best) acc ∈
        admissibleSet P V c U s b B := by
  intro l
  induction l with
  | nil => intro acc hacc _; exact hacc
  | cons y ys ih =>
    intro acc hacc hys
    simp only [List.foldl_cons]
    apply ih
    · split_ifs
      · exact hys y (List.mem_cons_self ..)
      · exact hacc
    · intro x hx
      exact hys x (List.mem_cons_of_mem _ hx)

/-- Whenever `recedingHorizonStep` returns `.selected a_star B_next b_next`, the chosen action
lies in $\mathcal{K}(s, b, B)$ and the updated budget $B_{\mathrm{next}}$ is nonnegative. -/
theorem recedingHorizonStep_selected_admissible
    {P : Kernel (Θ × S × A) (S × O)} {ℓ : Θ → S → O → S → A → ℝ}
    {V : S → ℝ} {L : S → A → S → ℝ} {c γ : ℝ} {U : S → Set A}
    {candidates : List A} {hp : HorizonChoice} {s : S}
    {b : Measure Θ} {B : ℝ} {obs : S × O}
    {a_star : A} {B_next : ℝ} {b_next : Measure Θ}
    (hsel : recedingHorizonStep P ℓ V L c γ U candidates hp s b B obs =
      .selected a_star B_next b_next) :
    a_star ∈ admissibleSet P V c U s b B ∧
      B_next = B - reqSlack P V c s b a_star ∧ 0 ≤ B_next := by
  classical
  dsimp only [recedingHorizonStep] at hsel
  split_ifs at hsel with hadm
  set adm := candidates.filter (fun a ↦ a ∈ admissibleSet P V c U s b B)
  have hmem_fin_adm :
      ∀ x ∈ adm.filter (fun a ↦ horizonScore P ℓ V L c γ U hp s b B a ≠ ⊤),
      x ∈ admissibleSet P V c U s b B := by
    intro x hx
    rw [List.mem_filter] at hx
    have hx' := hx.1
    rw [List.mem_filter] at hx'
    simpa using hx'.2
  cases hfin : adm.filter (fun a ↦ horizonScore P ℓ V L c γ U hp s b B a ≠ ⊤) with
  | nil =>
    rw [hfin] at hsel
    cases hsel
  | cons a₀ rest =>
    rw [hfin] at hsel
    dsimp only at hsel
    split_ifs at hsel with hlam
    cases hsel
    have ha₀ : a₀ ∈ admissibleSet P V c U s b B :=
      hmem_fin_adm a₀ (hfin ▸ List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x ∈ admissibleSet P V c U s b B :=
      fun x hx ↦ hmem_fin_adm x (hfin ▸ List.mem_cons_of_mem _ hx)
    have ha_star := foldl_mem_admissible
      (horizonScore P ℓ V L c γ U hp s b B) rest a₀ ha₀ hrest
    exact ⟨ha_star, rfl, sub_nonneg.mpr ha_star.2⟩

end TwoStepLookaheadAndAlgorithm

end Papers.arxiv_2610_07674

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Alvo, Daniel Russo, Yash Kanoria,
   "Policy Optimization in Hybrid Discrete-Continuous Action Spaces via Mixed Gradients",
   arXiv:2605.14297 (v1), https://arxiv.org/abs/2605.14297. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14297.TrajectoryKernel

import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Bochner Finite-Prefix Expectations and Markov Prefix-Tail Conditioning

Finite-prefix pushforward laws, Bochner integrability and finite-prefix expectation expansions, and
the time-homogeneous Markov prefix-tail conditioning theorem for stationary hybrid policies.

## Main declarations

- `Papers.«arxiv-2605.14297».hybridTrajMeasure_map_prefix`: exact finite-prefix pushforward law on
  $(\mathrm{Fin}\,t \to X) \times (\mathrm{Fin}\,t \to \Xi)$.
- `Papers.«arxiv-2605.14297».integrable_hybridTrajMeasure_prefix`,
  `Papers.«arxiv-2605.14297».integral_hybridTrajMeasure_prefix`,
  `Papers.«arxiv-2605.14297».integral_hybridJointMeasure_prefix`: Bochner integrability and
  finite-prefix expectation expansion over $(x_{0:t-1}, \xi_{0:t-1})$.
- `Papers.«arxiv-2605.14297».integral_hybridTrajMeasure_split`: time-homogeneous Markov
  prefix-tail conditioning theorem at any epoch $n$.

## Source correspondence

Corresponds to `neurips_2026.tex` (`arXiv:2605.14297v1`):
`\label{appendix:hybrid-gradient-proof}` (lines 1038--1063, 1155--1169) and
`\label{sec:proof-of-vanishing-cross-term}` (lines 1200--1221, 1271--1290).
-/

public section
noncomputable section

namespace Papers.arxiv_2605_14297

open Filter Function MeasureTheory Preorder ProbabilityTheory Set
open scoped Topology ENNReal NNReal Papers.arxiv_2605_14297

private lemma measurableEmbedding_prodMk_left {X Ξ : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Ξ] (x : X) :
    MeasurableEmbedding (Prod.mk x : Ξ → X × Ξ) where
  injective := Prod.mk_right_injective x
  measurable := measurable_prodMk_left
  measurableSet_image' := by
    intro s hs
    have himg : (Prod.mk x : Ξ → X × Ξ) '' s = {x} ×ˢ s := by
      ext ⟨y, ξ⟩
      simp [and_comm, eq_comm]
    rw [himg]
    exact (measurableSet_singleton x).prod hs

private lemma stronglyMeasurable_uncurry_of_discrete {X α E : Type*}
    [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → α → E}
    (hf : ∀ x, StronglyMeasurable (f x)) :
    StronglyMeasurable (Function.uncurry f) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  have h_eq : Function.uncurry f =
      ∑ x : X, fun p : X × α ↦ (if p.1 = x then (1 : ℝ) else 0) • f x p.2 := by
    ext1 ⟨x₀, a⟩
    simp [Finset.sum_apply]
  rw [h_eq]
  refine Finset.stronglyMeasurable_sum Finset.univ fun x _ ↦ ?_
  have hind : Measurable (fun p : X × α ↦ if p.1 = x then (1 : ℝ) else 0) :=
    Measurable.ite (measurable_fst (measurableSet_singleton x)) measurable_const measurable_const
  exact hind.stronglyMeasurable.smul ((hf x).comp_measurable measurable_snd)

private lemma measurable_prefixProj {X Ξ : Type*} [MeasurableSpace X] [MeasurableSpace Ξ]
    (t : ℕ) :
    Measurable (fun ω : ℕ → X × Ξ ↦ (fun k : Fin t ↦ (ω k.1).1, fun k : Fin t ↦ (ω k.1).2)) :=
  (Measurable.of_eval fun k ↦ measurable_fst.comp (measurable_pi_apply k.1)).prodMk
    (Measurable.of_eval fun k ↦ measurable_snd.comp (measurable_pi_apply k.1))

private lemma measurable_prefixProbProd {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) {t : ℕ} (x : Fin t → X) :
    Measurable (fun ξ : Fin t → Ξ ↦
      ∏ u : Fin t, πX.prob (prefixState M πB s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)) :=
  Finset.measurable_prod Finset.univ fun u _ ↦
    (πX.measurable_prob (x u)).comp
      ((measurable_prefixState M πB x u.1 (Nat.le_of_lt u.2)).comp
        (measurable_const.prodMk measurable_id))

private lemma measurable_ennreal_prefixProbProd {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) {t : ℕ} (x : Fin t → X) :
    Measurable (fun ξ : Fin t → Ξ ↦ ENNReal.ofReal
      (∏ u : Fin t, πX.prob (prefixState M πB s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u))) :=
  (measurable_prefixProbProd M πX πB s₀ x).ennreal_ofReal

/-- Exact finite-prefix pushforward measure of `hybridTrajMeasure` on
$(\mathrm{Fin}\,t \to X) \times (\mathrm{Fin}\,t \to \Xi)$. -/
theorem hybridTrajMeasure_map_prefix {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (t : ℕ) :
    (hybridTrajMeasure M πX πB s₀).map
        (fun ω : ℕ → X × Ξ ↦ (fun k : Fin t ↦ (ω k.1).1, fun k : Fin t ↦ (ω k.1).2)) =
      ∑ x : Fin t → X,
        ((Measure.pi (fun _ : Fin t ↦ M.noiseLaw)).withDensity
          (fun ξ ↦ ENNReal.ofReal
            (∏ u : Fin t, πX.prob (prefixState M πB s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)))).map
          (Prod.mk x) := by
  have hproj := measurable_prefixProj (X := X) (Ξ := Ξ) t
  ext S hS
  have hind_meas : Measurable (S.indicator (1 : ((Fin t → X) × (Fin t → Ξ)) → ℝ≥0∞)) :=
    measurable_one.indicator hS
  rw [← lintegral_indicator_one hS, ← lintegral_indicator_one hS,
    lintegral_map hind_meas hproj]
  have hf : ∀ x : Fin t → X,
      Measurable (fun ξ : Fin t → Ξ ↦
        S.indicator (1 : ((Fin t → X) × (Fin t → Ξ)) → ℝ≥0∞) (x, ξ)) :=
    fun x ↦ hind_meas.comp measurable_prodMk_left
  have hlhs : ∫⁻ ω, S.indicator (1 : ((Fin t → X) × (Fin t → Ξ)) → ℝ≥0∞)
        (fun k : Fin t ↦ (ω k.1).1, fun k : Fin t ↦ (ω k.1).2)
      ∂(hybridTrajMeasure M πX πB s₀) =
      ∫⁻ ω, (fun x ξ ↦ S.indicator (1 : ((Fin t → X) × (Fin t → Ξ)) → ℝ≥0∞) (x, ξ))
        (fun k : Fin t ↦ (ω k.1).1) (fun k : Fin t ↦ (ω k.1).2)
      ∂(hybridTrajMeasure M πX πB s₀) := rfl
  rw [hlhs, lintegral_hybridTrajMeasure_prefix M πX πB s₀ t hf,
    MeasureTheory.lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [lintegral_map hind_meas measurable_prodMk_left,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_ennreal_prefixProbProd M πX πB s₀ x)
      (hf x)]
  rfl

private lemma map_shift_traj_eq_hybridTrajMeasure {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (b : ℕ) (u₀ : Π i : Finset.Iic b, trajCoord dS X Ξ i.1) :
    (Kernel.traj (trajHistStepKernels M πX πB) b u₀).map (fun y m ↦ y (b + m + 1)) =
      hybridTrajMeasure M πX πB (trajHistTerminalState M πB u₀) := by
  have hshift_meas : Measurable (fun y : Π n : ℕ, trajCoord dS X Ξ n ↦ fun m ↦ y (b + m + 1)) :=
    Measurable.of_eval fun m ↦ measurable_pi_apply (b + m + 1)
  let μ₁ : Measure (ℕ → X × Ξ) :=
    (Kernel.traj (trajHistStepKernels M πX πB) b u₀).map (fun y m ↦ y (b + m + 1))
  let μ₂ : Measure (ℕ → X × Ξ) := hybridTrajMeasure M πX πB (trajHistTerminalState M πB u₀)
  have _ : IsProbabilityMeasure μ₁ :=
    ⟨by rw [Measure.map_apply hshift_meas MeasurableSet.univ]; simp⟩
  refine MeasureTheory.ext_of_generate_finite
    (measurableCylinders (fun _ : ℕ ↦ X × Ξ))
    generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders
    (fun C hC ↦ ?_) (by simp)
  obtain ⟨N, S, hS, rfl⟩ :
      ∃ (N : ℕ) (S : Set (Π _ : Finset.Iic N, X × Ξ)),
        MeasurableSet S ∧ C = cylinder (α := fun _ : ℕ ↦ X × Ξ) (Finset.Iic N) S := by
    simpa [measurableCylinders_nat] using hC
  let rebuild : (Fin (N + 1) → X) → (Fin (N + 1) → Ξ) → (Π _ : Finset.Iic N, X × Ξ) :=
    fun x ξ i ↦
      let idx : Fin (N + 1) := ⟨i.1, Nat.lt_succ_of_le (Finset.mem_Iic.1 i.2)⟩
      (x idx, ξ idx)
  have hS_ind : Measurable (S.indicator (1 : (Π _ : Finset.Iic N, X × Ξ) → ℝ≥0∞)) :=
    measurable_one.indicator hS
  have hrebuild_meas : ∀ x : Fin (N + 1) → X,
      Measurable (fun ξ ↦ S.indicator (1 : (Π _ : Finset.Iic N, X × Ξ) → ℝ≥0∞) (rebuild x ξ)) := by
    intro x
    have harg : Measurable (fun ξ : Fin (N + 1) → Ξ ↦ rebuild x ξ) :=
      Measurable.of_eval fun i ↦
        let idx : Fin (N + 1) := ⟨i.1, Nat.lt_succ_of_le (Finset.mem_Iic.1 i.2)⟩
        measurable_const.prodMk (measurable_pi_apply idx)
    exact hS_ind.comp harg
  have hcyl : ∀ ω : ℕ → X × Ξ,
      (cylinder (α := fun _ : ℕ ↦ X × Ξ) (Finset.Iic N) S).indicator
          (1 : (ℕ → X × Ξ) → ℝ≥0∞) ω =
        S.indicator (1 : (Π _ : Finset.Iic N, X × Ξ) → ℝ≥0∞)
          (rebuild (fun k : Fin (N + 1) ↦ (ω k.1).1) (fun k : Fin (N + 1) ↦ (ω k.1).2)) := by
    intro ω
    have h_eq : rebuild (fun k : Fin (N + 1) ↦ (ω k.1).1) (fun k : Fin (N + 1) ↦ (ω k.1).2) =
        (Finset.Iic N).restrict ω := by
      ext i <;> rfl
    by_cases hmem : (Finset.Iic N).restrict ω ∈ S <;> simp [cylinder, h_eq, hmem]
  have hcyl_meas : MeasurableSet (cylinder (α := fun _ : ℕ ↦ X × Ξ) (Finset.Iic N) S) := by
    rw [cylinder]
    exact hS.preimage (Finset.measurable_restrict (Finset.Iic N))
  rw [← lintegral_indicator_one hcyl_meas, ← lintegral_indicator_one hcyl_meas]
  simp_rw [hcyl]
  have hμ₁ : ∫⁻ ω, S.indicator (1 : (Π _ : Finset.Iic N, X × Ξ) → ℝ≥0∞)
        (rebuild (fun k : Fin (N + 1) ↦ (ω k.1).1) (fun k : Fin (N + 1) ↦ (ω k.1).2)) ∂μ₁ =
      ∫⁻ y, S.indicator (1 : (Π _ : Finset.Iic N, X × Ξ) → ℝ≥0∞)
        (rebuild (fun k : Fin (N + 1) ↦ (y (b + k.1 + 1)).1)
          (fun k : Fin (N + 1) ↦ (y (b + k.1 + 1)).2))
        ∂(Kernel.traj (trajHistStepKernels M πX πB) b u₀) := by
    have hmeas_ind : Measurable (fun ω : ℕ → X × Ξ ↦
        S.indicator (1 : (Π _ : Finset.Iic N, X × Ξ) → ℝ≥0∞)
          (rebuild (fun k : Fin (N + 1) ↦ (ω k.1).1) (fun k : Fin (N + 1) ↦ (ω k.1).2))) :=
      (measurable_uncurry_of_discrete hrebuild_meas).comp
        (measurable_prefixProj (X := X) (Ξ := Ξ) (N + 1))
    exact lintegral_map hmeas_ind hshift_meas
  rw [hμ₁, lintegral_traj_tail_prefix M πX πB b u₀ (N + 1) hrebuild_meas,
    lintegral_hybridTrajMeasure_prefix M πX πB (trajHistTerminalState M πB u₀) (N + 1)
      hrebuild_meas]

/-- Bochner integrability criterion for finite-prefix trajectory observables under
`hybridTrajMeasure`. -/
theorem integrable_hybridTrajMeasure_prefix {dS p : ℕ} {X Ξ E : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : HybridMDP dS p X Ξ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (t : ℕ) {g : (Fin t → X) → (Fin t → Ξ) → E}
    (hg : ∀ x : Fin t → X, Integrable (fun ξ : Fin t → Ξ ↦
      (∏ u : Fin t, πX.prob (prefixState M πB s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)) • g x ξ)
      (Measure.pi (fun _ : Fin t ↦ M.noiseLaw))) :
    Integrable (fun ω : ℕ → X × Ξ ↦
      g (fun k : Fin t ↦ (ω k.1).1) (fun k : Fin t ↦ (ω k.1).2))
      (hybridTrajMeasure M πX πB s₀) := by
  have hproj := measurable_prefixProj (X := X) (Ξ := Ξ) t
  have hpush : Integrable (fun p : (Fin t → X) × (Fin t → Ξ) ↦ g p.1 p.2)
      ((hybridTrajMeasure M πX πB s₀).map
        (fun ω : ℕ → X × Ξ ↦ (fun k : Fin t ↦ (ω k.1).1, fun k : Fin t ↦ (ω k.1).2))) := by
    rw [hybridTrajMeasure_map_prefix]
    refine integrable_finsetSum_measure.2 fun x _ ↦ ?_
    rw [(measurableEmbedding_prodMk_left x).integrable_map_iff]
    have hw_lt : ∀ᵐ ξ ∂(Measure.pi (fun _ : Fin t ↦ M.noiseLaw)),
        ENNReal.ofReal
          (∏ u : Fin t, πX.prob (prefixState M πB s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)) < ∞ :=
      Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    rw [integrable_withDensity_iff_integrable_smul'
      (measurable_ennreal_prefixProbProd M πX πB s₀ x) hw_lt]
    refine (hg x).congr (Eventually.of_forall fun ξ ↦ ?_)
    simp [ENNReal.toReal_ofReal (Finset.prod_nonneg fun u _ ↦ πX.prob_nonneg _ _)]
  exact (integrable_map_measure hpush.aestronglyMeasurable hproj.aemeasurable).1 hpush

/-- Convenience integrability corollary when each fixed-mode slice $\xi_{0:t-1} \mapsto g(x, \xi)$
is integrable under $\mu_\xi^{\otimes t}$. -/
lemma integrable_hybridTrajMeasure_prefix_of_integrable {dS p : ℕ} {X Ξ E : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : HybridMDP dS p X Ξ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (t : ℕ) {g : (Fin t → X) → (Fin t → Ξ) → E}
    (hg : ∀ x : Fin t → X, Integrable (g x) (Measure.pi (fun _ : Fin t ↦ M.noiseLaw))) :
    Integrable (fun ω : ℕ → X × Ξ ↦
      g (fun k : Fin t ↦ (ω k.1).1) (fun k : Fin t ↦ (ω k.1).2))
      (hybridTrajMeasure M πX πB s₀) := by
  refine integrable_hybridTrajMeasure_prefix M πX πB s₀ t fun x ↦ ?_
  have hw_meas := measurable_prefixProbProd M πX πB s₀ x
  refine Integrable.mono' (hg x).norm
      (hw_meas.aestronglyMeasurable.smul (hg x).aestronglyMeasurable) ?_
  refine Eventually.of_forall fun ξ ↦ ?_
  have hw0 : 0 ≤ ∏ u : Fin t, πX.prob (prefixState M πB s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u) :=
    Finset.prod_nonneg fun u _ ↦ πX.prob_nonneg _ _
  have hw1 : ∏ u : Fin t, πX.prob (prefixState M πB s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u) ≤ 1 :=
    Finset.prod_le_one₀ (fun u _ ↦ πX.prob_nonneg _ _) (fun u _ ↦ πX.prob_le_one _ _)
  rw [norm_smul, Real.norm_of_nonneg hw0]
  exact mul_le_of_le_one_left (norm_nonneg _) hw1

/-- Exact finite-prefix Bochner expectation expansion for `hybridTrajMeasure`:
$\mathbb{E}_{\omega \sim \mathcal{D}_\theta(\cdot \mid s_0)}[g(x_{0:t-1}, \xi_{0:t-1})] =
\sum_{x_{0:t-1}} \int (\prod_{u=0}^{t-1} \pi^{\mathcal{X}}(x_u \mid s_u)) \, g(x_{0:t-1},
\xi_{0:t-1}) \, d\mu_\xi^{\otimes t}$. -/
theorem integral_hybridTrajMeasure_prefix {dS p : ℕ} {X Ξ E : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : HybridMDP dS p X Ξ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (t : ℕ) {g : (Fin t → X) → (Fin t → Ξ) → E}
    (hg : ∀ x : Fin t → X, Integrable (fun ξ : Fin t → Ξ ↦
      (∏ u : Fin t, πX.prob (prefixState M πB s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)) • g x ξ)
      (Measure.pi (fun _ : Fin t ↦ M.noiseLaw))) :
    ∫ ω, g (fun k : Fin t ↦ (ω k.1).1) (fun k : Fin t ↦ (ω k.1).2)
        ∂(hybridTrajMeasure M πX πB s₀) =
      ∑ x : Fin t → X, ∫ ξ : Fin t → Ξ,
        (∏ u : Fin t, πX.prob (prefixState M πB s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)) • g x ξ
        ∂(Measure.pi (fun _ : Fin t ↦ M.noiseLaw)) := by
  have hproj := measurable_prefixProj (X := X) (Ξ := Ξ) t
  have h_each : ∀ x : Fin t → X,
      Integrable (fun p : (Fin t → X) × (Fin t → Ξ) ↦ g p.1 p.2)
        (((Measure.pi (fun _ : Fin t ↦ M.noiseLaw)).withDensity
          (fun ξ ↦ ENNReal.ofReal
            (∏ u : Fin t, πX.prob (prefixState M πB s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)))).map
          (Prod.mk x)) := by
    intro x
    rw [(measurableEmbedding_prodMk_left x).integrable_map_iff]
    rw [integrable_withDensity_iff_integrable_smul'
      (measurable_ennreal_prefixProbProd M πX πB s₀ x)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact (hg x).congr (Eventually.of_forall fun ξ ↦ by
      simp [ENNReal.toReal_ofReal (Finset.prod_nonneg fun u _ ↦ πX.prob_nonneg _ _)])
  have hpush : Integrable (fun p : (Fin t → X) × (Fin t → Ξ) ↦ g p.1 p.2)
      ((hybridTrajMeasure M πX πB s₀).map
        (fun ω : ℕ → X × Ξ ↦ (fun k : Fin t ↦ (ω k.1).1, fun k : Fin t ↦ (ω k.1).2))) := by
    rw [hybridTrajMeasure_map_prefix]
    exact integrable_finsetSum_measure.2 fun x _ ↦ h_each x
  have h_lhs :
      ∫ ω, g (fun k : Fin t ↦ (ω k.1).1) (fun k : Fin t ↦ (ω k.1).2)
        ∂(hybridTrajMeasure M πX πB s₀) =
      ∫ p, g p.1 p.2 ∂((hybridTrajMeasure M πX πB s₀).map
        (fun ω : ℕ → X × Ξ ↦ (fun k : Fin t ↦ (ω k.1).1, fun k : Fin t ↦ (ω k.1).2))) :=
    (integral_map hproj.aemeasurable hpush.aestronglyMeasurable).symm
  rw [h_lhs, hybridTrajMeasure_map_prefix, integral_finsetSum_measure fun x _ ↦ h_each x]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [(measurableEmbedding_prodMk_left x).integral_map,
    integral_withDensity_eq_integral_toReal_smul (measurable_ennreal_prefixProbProd M πX πB s₀ x)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp [ENNReal.toReal_ofReal (Finset.prod_nonneg fun u _ ↦ πX.prob_nonneg _ _)]

/-- Finite-prefix Bochner expectation expansion for `hybridJointMeasure` with an initial state
distribution $\rho$. -/
theorem integral_hybridJointMeasure_prefix {dS p : ℕ} {X Ξ E : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : HybridMDP dS p X Ξ) (ρ : Measure (EuclideanSpace ℝ (Fin dS))) [SFinite ρ]
    (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X) (t : ℕ)
    {g : EuclideanSpace ℝ (Fin dS) → (Fin t → X) → (Fin t → Ξ) → E}
    (hg_int : Integrable (fun z : EuclideanSpace ℝ (Fin dS) × (ℕ → X × Ξ) ↦
      g z.1 (fun k : Fin t ↦ (z.2 k.1).1) (fun k : Fin t ↦ (z.2 k.1).2))
      (hybridJointMeasure M ρ πX πB))
    (hg_slice : ∀ s₀ (x : Fin t → X), Integrable (fun ξ : Fin t → Ξ ↦
      (∏ u : Fin t, πX.prob (prefixState M πB s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)) • g s₀ x ξ)
      (Measure.pi (fun _ : Fin t ↦ M.noiseLaw))) :
    ∫ z, g z.1 (fun k : Fin t ↦ (z.2 k.1).1) (fun k : Fin t ↦ (z.2 k.1).2)
        ∂(hybridJointMeasure M ρ πX πB) =
      ∫ s₀, (∑ x : Fin t → X, ∫ ξ : Fin t → Ξ,
        (∏ u : Fin t, πX.prob (prefixState M πB s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)) • g s₀ x ξ
        ∂(Measure.pi (fun _ : Fin t ↦ M.noiseLaw))) ∂ρ := by
  rw [hybridJointMeasure_def] at hg_int ⊢
  rw [Measure.integral_compProd hg_int]
  refine integral_congr_ae (Eventually.of_forall fun s₀ ↦ ?_)
  simpa only [← hybridTrajMeasure_def] using
    integral_hybridTrajMeasure_prefix M πX πB s₀ t (hg_slice s₀)

/-- Time-homogeneous Markov prefix-tail conditioning theorem: for any epoch $n$, integrating a
measurable integrable functional $G(x_{0:n-1}, \xi_{0:n-1}, \omega_{n:\infty})$ under
`hybridTrajMeasure M πX πB s₀` equals integrating the continuation expectation under
`hybridTrajMeasure M πX πB s_n` over the length-$n$ prefix. -/
theorem integral_hybridTrajMeasure_split {dS p : ℕ} {X Ξ E : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : HybridMDP dS p X Ξ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (n : ℕ)
    {G : (Fin n → X) → (Fin n → Ξ) → (ℕ → X × Ξ) → E}
    (hG_meas : ∀ x : Fin n → X, StronglyMeasurable
      (fun p : (Fin n → Ξ) × (ℕ → X × Ξ) ↦ G x p.1 p.2))
    (hG_int : Integrable (fun ω : ℕ → X × Ξ ↦
      G (fun k : Fin n ↦ (ω k.1).1) (fun k : Fin n ↦ (ω k.1).2) (fun m ↦ ω (n + m)))
      (hybridTrajMeasure M πX πB s₀)) :
    ∫ ω, G (fun k : Fin n ↦ (ω k.1).1) (fun k : Fin n ↦ (ω k.1).2) (fun m ↦ ω (n + m))
        ∂(hybridTrajMeasure M πX πB s₀) =
      ∫ ω, (∫ ω', G (fun k : Fin n ↦ (ω k.1).1) (fun k : Fin n ↦ (ω k.1).2) ω'
          ∂(hybridTrajMeasure M πX πB (trajState M πB s₀ ω n)))
        ∂(hybridTrajMeasure M πX πB s₀) := by
  let κ := trajHistStepKernels M πX πB
  let u₀ := trajInitCoord dS X Ξ s₀
  have hG_joint : StronglyMeasurable
      (fun p : (Fin n → X) × ((Fin n → Ξ) × (ℕ → X × Ξ)) ↦ G p.1 p.2.1 p.2.2) :=
    stronglyMeasurable_uncurry_of_discrete hG_meas
  let H : (ℕ → X × Ξ) → E := fun ω ↦
    G (fun k : Fin n ↦ (ω k.1).1) (fun k : Fin n ↦ (ω k.1).2) (fun m ↦ ω (n + m))
  have hH_sm : StronglyMeasurable H :=
    hG_joint.comp_measurable
      ((Measurable.of_eval fun k ↦ measurable_fst.comp (measurable_pi_apply k.1)).prodMk
        ((Measurable.of_eval fun k ↦ measurable_snd.comp (measurable_pi_apply k.1)).prodMk
          (Measurable.of_eval fun m ↦ measurable_pi_apply (n + m))))
  let F : (Π i : Finset.Iic n, trajCoord dS X Ξ i.1) → (Π j : ℕ, trajCoord dS X Ξ j) → E :=
    fun u y ↦ G (trajHistDiscActions u) (trajHistNoises u) (fun m ↦ y (n + m + 1))
  have hF_sm : StronglyMeasurable F.uncurry :=
    hG_joint.comp_measurable
      (((measurable_trajHistDiscActions n).comp measurable_fst).prodMk
        (((measurable_trajHistNoises n).comp measurable_fst).prodMk
          (Measurable.of_eval fun m ↦ (measurable_pi_apply (n + m + 1)).comp measurable_snd)))
  have hF_diag : ∀ y : Π j : ℕ, trajCoord dS X Ξ j,
      F (frestrictLe n y) y = H (trajTailProj y) := by
    intro y
    dsimp only [F, H]
    have hx : trajHistDiscActions (frestrictLe n y) =
        fun k : Fin n ↦ (trajTailProj y k.1).1 := by
      ext k
      simp [frestrictLe_apply]
    have hξ : trajHistNoises (frestrictLe n y) =
        fun k : Fin n ↦ (trajTailProj y k.1).2 := by
      ext k
      simp [frestrictLe_apply]
    have htail : (fun m ↦ y (n + m + 1)) = fun m ↦ trajTailProj y (n + m) := by
      ext1 m
      simp
    rw [hx, hξ, htail]
  have hH_tail_int : Integrable (fun y ↦ H (trajTailProj y)) (Kernel.traj κ 0 u₀) := by
    rw [hybridTrajMeasure_def, hybridTrajKernel_def, Kernel.map_apply _ measurable_trajTailProj,
      Kernel.comap_apply] at hG_int
    exact (integrable_map_measure hH_sm.aestronglyMeasurable measurable_trajTailProj.aemeasurable).1
      hG_int
  have hF_int : Integrable F.uncurry ((Kernel.partialTraj κ 0 n u₀) ⊗ₘ (Kernel.traj κ n)) := by
    rw [Kernel.partialTraj_compProd_traj (Nat.zero_le n) u₀]
    refine (integrable_map_measure hF_sm.aestronglyMeasurable
      ((measurable_frestrictLe n).prodMk measurable_id).aemeasurable).2 ?_
    simpa [Function.comp_def, hF_diag] using hH_tail_int
  have h_lhs : ∫ ω, H ω ∂(hybridTrajMeasure M πX πB s₀) =
      ∫ y, F (frestrictLe n y) y ∂(Kernel.traj κ 0 u₀) := by
    rw [hybridTrajMeasure_def, hybridTrajKernel_def, Kernel.map_apply _ measurable_trajTailProj,
      Kernel.comap_apply, integral_map_of_stronglyMeasurable measurable_trajTailProj hH_sm]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ (hF_diag y).symm)
  rw [h_lhs, ← Kernel.integral_traj_partialTraj' (Nat.zero_le n) hF_int]
  have h_inner : ∀ u : Π i : Finset.Iic n, trajCoord dS X Ξ i.1,
      ∫ y, F u y ∂(Kernel.traj κ n u) =
        ∫ ω', G (trajHistDiscActions u) (trajHistNoises u) ω'
          ∂(hybridTrajMeasure M πX πB (trajHistTerminalState M πB u)) := by
    intro u
    have hshift : Measurable (fun y : Π j : ℕ, trajCoord dS X Ξ j ↦ fun m ↦ y (n + m + 1)) :=
      Measurable.of_eval fun m ↦ measurable_pi_apply (n + m + 1)
    have hslice_sm : StronglyMeasurable
        (fun ω' : ℕ → X × Ξ ↦ G (trajHistDiscActions u) (trajHistNoises u) ω') :=
      (hG_meas (trajHistDiscActions u)).comp_measurable (measurable_const.prodMk measurable_id)
    rw [← map_shift_traj_eq_hybridTrajMeasure M πX πB n u,
      integral_map_of_stronglyMeasurable hshift hslice_sm]
  simp_rw [h_inner]
  let Q : (Fin n → X) → (Fin n → Ξ) → EuclideanSpace ℝ (Fin dS) → E :=
    fun x ξ s ↦ ∫ ω', G x ξ ω' ∂(hybridTrajKernel M πX πB s)
  have hQ_sm : ∀ x : Fin n → X,
      StronglyMeasurable (fun p : (Fin n → Ξ) × EuclideanSpace ℝ (Fin dS) ↦ Q x p.1 p.2) := by
    intro x
    let Kx : Kernel ((Fin n → Ξ) × EuclideanSpace ℝ (Fin dS)) (ℕ → X × Ξ) :=
      (hybridTrajKernel M πX πB).comap Prod.snd measurable_snd
    have hsm : StronglyMeasurable
        (fun q : ((Fin n → Ξ) × EuclideanSpace ℝ (Fin dS)) × (ℕ → X × Ξ) ↦ G x q.1.1 q.2) :=
      (hG_meas x).comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    simpa [Q, Kx, Kernel.comap_apply] using hsm.integral_kernel_prod_right' (κ := Kx)
  have hQ_joint : StronglyMeasurable
      (fun p : (Fin n → X) × ((Fin n → Ξ) × EuclideanSpace ℝ (Fin dS)) ↦ Q p.1 p.2.1 p.2.2) :=
    stronglyMeasurable_uncurry_of_discrete hQ_sm
  have hu_sm : StronglyMeasurable (fun u : Π i : Finset.Iic n, trajCoord dS X Ξ i.1 ↦
      Q (trajHistDiscActions u) (trajHistNoises u) (trajHistTerminalState M πB u)) :=
    hQ_joint.comp_measurable
      ((measurable_trajHistDiscActions n).prodMk
        ((measurable_trajHistNoises n).prodMk (measurable_trajHistTerminalState M πB n)))
  have hω_sm : StronglyMeasurable (fun ω : ℕ → X × Ξ ↦
      Q (fun k : Fin n ↦ (ω k.1).1) (fun k : Fin n ↦ (ω k.1).2) (trajState M πB s₀ ω n)) :=
    hQ_joint.comp_measurable
      ((Measurable.of_eval fun k ↦ measurable_fst.comp (measurable_pi_apply k.1)).prodMk
        ((Measurable.of_eval fun k ↦ measurable_snd.comp (measurable_pi_apply k.1)).prodMk
          ((measurable_trajState M πB n).comp (measurable_const.prodMk measurable_id))))
  have hu_comp_sm : StronglyMeasurable (fun x : Π i : ℕ, trajCoord dS X Ξ i ↦
      Q (trajHistDiscActions (frestrictLe n x)) (trajHistNoises (frestrictLe n x))
        (trajHistTerminalState M πB (frestrictLe n x))) :=
    hu_sm.comp_measurable (measurable_frestrictLe n)
  have hω_comp_sm : StronglyMeasurable (fun x : Π i : ℕ, trajCoord dS X Ξ i ↦
      Q (fun k : Fin n ↦ ((trajTailProj x) k.1).1) (fun k : Fin n ↦ ((trajTailProj x) k.1).2)
        (trajState M πB s₀ (trajTailProj x) n)) :=
    hω_sm.comp_measurable measurable_trajTailProj
  simp_rw [hybridTrajMeasure_def]
  change ∫ u, Q (trajHistDiscActions u) (trajHistNoises u) (trajHistTerminalState M πB u)
      ∂(Kernel.partialTraj κ 0 n u₀) =
    ∫ ω, Q (fun k : Fin n ↦ (ω k.1).1) (fun k : Fin n ↦ (ω k.1).2) (trajState M πB s₀ ω n)
      ∂(hybridTrajKernel M πX πB s₀)
  rw [← Kernel.traj_map_frestrictLe_apply 0 n u₀,
    integral_map_of_stronglyMeasurable (measurable_frestrictLe n) hu_sm,
    Kernel.integral_traj u₀ hu_comp_sm.aestronglyMeasurable,
    hybridTrajKernel_def, Kernel.map_apply _ measurable_trajTailProj,
    Kernel.comap_apply, integral_map_of_stronglyMeasurable measurable_trajTailProj hω_sm]
  change _ = ∫ x, Q (fun k : Fin n ↦ ((trajTailProj x) k.1).1)
    (fun k : Fin n ↦ ((trajTailProj x) k.1).2) (trajState M πB s₀ (trajTailProj x) n)
    ∂(Kernel.traj κ 0 u₀)
  rw [Kernel.integral_traj u₀ hω_comp_sm.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  let y' := updateFinset y (Finset.Iic 0) u₀
  have hy'0 : trajHistInitState (frestrictLe n y') = s₀ := by
    simp [frestrictLe_apply, y', updateFinset, u₀]
  have hx_y' : trajHistDiscActions (frestrictLe n y') =
      fun k : Fin n ↦ ((trajTailProj y') k.1).1 := by
    ext k
    simp [frestrictLe_apply]
  have hξ_y' : trajHistNoises (frestrictLe n y') =
      fun k : Fin n ↦ ((trajTailProj y') k.1).2 := by
    ext k
    simp [frestrictLe_apply]
  have hstate : trajHistTerminalState M πB (frestrictLe n y') =
      trajState M πB s₀ (trajTailProj y') n := by
    rw [trajHistTerminalState_def, hy'0, hx_y', hξ_y']
    exact prefixState_eq_trajState M πB s₀ (trajTailProj y') n le_rfl
  have hx_eq : trajHistDiscActions (frestrictLe n y') =
      fun k : Fin n ↦ ((trajTailProj y) k.1).1 := by
    ext k
    simp [frestrictLe_apply, y', updateFinset]
  have hξ_eq : trajHistNoises (frestrictLe n y') =
      fun k : Fin n ↦ ((trajTailProj y) k.1).2 := by
    ext k
    simp [frestrictLe_apply, y', updateFinset]
  have ht_eq : trajTailProj y' = trajTailProj y := by
    ext1 k
    simp [y', updateFinset]
  change Q (trajHistDiscActions (frestrictLe n y')) (trajHistNoises (frestrictLe n y'))
      (trajHistTerminalState M πB (frestrictLe n y')) =
    Q (fun k : Fin n ↦ ((trajTailProj y') k.1).1) (fun k : Fin n ↦ ((trajTailProj y') k.1).2)
      (trajState M πB s₀ (trajTailProj y') n)
  rw [hstate, hx_eq, hξ_eq, ht_eq]

end Papers.arxiv_2605_14297

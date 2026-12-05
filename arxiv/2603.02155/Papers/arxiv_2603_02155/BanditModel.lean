module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaixuan Ji, Qingyue Zhao, Heyang Zhao,
   Qiwei Di, Quanquan Gu, "Near-Optimal Regret for KL-Regularized Multi-Armed Bandits",
   arXiv:2603.02155 (v1), https://arxiv.org/abs/2603.02155. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2603_02155.Defs

/-!
# Stochastic Multi-Armed Bandit Interaction Model, KL-UCB Algorithm, and Regret

This module formalizes the online multi-armed bandit interaction protocol, unit-variance Gaussian
bandit environments, empirical mean and upper-confidence bonus estimators, the KL-regularized UCB
algorithm (`KL-UCB`), and cumulative and expected KL-regularized regret from `arXiv:2603.02155v1`.

## Main declarations

- `Papers.arxiv_2603_02155.BanditEnv`: stochastic multi-armed bandit environment with $1$-sub-
  Gaussian reward noise around `mean : A → ℝ`.
- `Papers.arxiv_2603_02155.gaussianBanditEnv`: canonical unit-variance Gaussian bandit environment
  $\mathcal{N}(r(a), 1)$ used in minimax lower bounds.
- `Papers.arxiv_2603_02155.Hist`, `Papers.arxiv_2603_02155.BanditAlg`,
  `Papers.arxiv_2603_02155.stepKernel`, `Papers.arxiv_2603_02155.trajMeasure`: online trajectory
  space $(A \times \mathbb{R})^T$, measurable bandit algorithms, transition kernels, and induced
  trajectory probability measure $\mathbb{P}_{r, \mathrm{Alg}}$.
- `Papers.arxiv_2603_02155.pullCountHist`, `Papers.arxiv_2603_02155.empiricalMeanHist`,
  `Papers.arxiv_2603_02155.ucbBonusHist`, `Papers.arxiv_2603_02155.klUcbOptimisticReward`,
  `Papers.arxiv_2603_02155.klUcbAlg`: empirical reward, UCB exploration bonus, clamped optimistic
  reward, and Algorithm 1 (`KL-UCB`).
- `Papers.arxiv_2603_02155.cumulativeRegret`, `Papers.arxiv_2603_02155.expectedRegret`:
  pathwise and expected KL-regularized cumulative regret over $T$ rounds.

## Source correspondence

- Online stochastic MAB protocol and KL-regularized regret:
  `BanditEnv`, `BanditEnv.IsBounded`, `BanditAlg`, `trajMeasure`, `cumulativeRegret`,
  `expectedRegret`.
- Algorithm 1: `pullCountHist`, `empiricalMeanHist`, `ucbBonusHist`,
  `klUcbOptimisticReward`, `klUcbAlg`.
- Gaussian hard-instance noise model: `gaussianBanditEnv`,
  `hasSubgaussianMGF_sub_gaussianReal_one`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2603_02155

/-! ### Finite discrete measurability helper -/

private lemma measurable_of_finite_dom {A β : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace β] (f : A → β) : Measurable f :=
  fun _ _ ↦ (Set.toFinite _).measurableSet

/-! ### Stochastic 1-sub-Gaussian bandit environments -/

/-- A stochastic multi-armed bandit environment over action space `A` with true mean reward
`mean : A → ℝ` and arm reward distributions `rewardLaw : A → Measure ℝ` whose centered noise
`x - mean a` is $1$-sub-Gaussian (`HasSubgaussianMGF _ 1`). -/
structure BanditEnv (A : Type*) where
  /-- Ground-truth mean reward function $r : A \to \mathbb{R}$. -/
  mean : A → ℝ
  /-- Reward distribution of arm $a$ when pulled. -/
  rewardLaw : A → Measure ℝ
  /-- Each arm's reward law is a probability measure. -/
  isProb : ∀ a : A, IsProbabilityMeasure (rewardLaw a)
  /-- Centered reward noise $r_t - r(a)$ is $1$-sub-Gaussian under `rewardLaw a`. -/
  subgaussian : ∀ a : A, HasSubgaussianMGF (fun x : ℝ ↦ x - mean a) 1 (rewardLaw a)

attribute [instance] BanditEnv.isProb

/-- Standing bounded-mean condition $r : A \to [0, 1]$ of Section 3. -/
def BanditEnv.IsBounded {A : Type*} (env : BanditEnv A) : Prop :=
  ∀ a : A, env.mean a ∈ Set.Icc (0 : ℝ) 1

lemma BanditEnv.isBounded_def {A : Type*} (env : BanditEnv A) :
    env.IsBounded ↔ ∀ a : A, env.mean a ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- Any probability-space random variable with `HasSubgaussianMGF X c μ` has zero expectation. -/
theorem integral_eq_zero_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c μ) :
    ∫ ω, X ω ∂μ = 0 := by
  have hint : Integrable X μ := hX.integrable
  have hbound : ∀ (Y : Ω → ℝ), Integrable Y μ → HasSubgaussianMGF Y c μ → ∫ ω, Y ω ∂μ ≤ 0 := by
    intro Y hYint hY
    by_contra! hpos
    set m : ℝ := ∫ ω, Y ω ∂μ
    let t : ℝ := m / ((c : ℝ) + 1)
    have ht_pos : 0 < t := div_pos hpos (by positivity)
    have hpt : ∀ ω, 1 + t * (Y ω - m) ≤ Real.exp (t * (Y ω - m)) := fun ω ↦ by
      linarith [Real.add_one_le_exp (t * (Y ω - m))]
    have hsub_int : Integrable (fun ω ↦ Y ω - m) μ := Integrable.sub hYint (integrable_const m)
    have hmul_int : Integrable (fun ω ↦ t * (Y ω - m)) μ := hsub_int.const_mul t
    have hint_lhs : Integrable (fun ω ↦ 1 + t * (Y ω - m)) μ :=
      Integrable.add (integrable_const 1) hmul_int
    have hint_rhs : Integrable (fun ω ↦ Real.exp (t * (Y ω - m))) μ := by
      have hrew : (fun ω ↦ Real.exp (t * (Y ω - m))) =
          fun ω ↦ Real.exp (t * Y ω) * Real.exp (-t * m) := by
        ext ω; rw [← Real.exp_add]; congr 1; ring
      rw [hrew]
      exact (hY.integrable_exp_mul t).mul_const _
    have hle := integral_mono hint_lhs hint_rhs hpt
    have hlhs : ∫ ω, (1 + t * (Y ω - m)) ∂μ = 1 := by
      rw [integral_add (integrable_const 1) hmul_int, integral_const, probReal_univ, one_smul,
        integral_const_mul, integral_sub hYint (integrable_const m), integral_const,
        probReal_univ, one_smul]
      simp [m]
    have hrhs : ∫ ω, Real.exp (t * (Y ω - m)) ∂μ = mgf Y μ t * Real.exp (-t * m) := by
      have hrew : (fun ω ↦ Real.exp (t * (Y ω - m))) =
          fun ω ↦ Real.exp (t * Y ω) * Real.exp (-t * m) := by
        ext ω; rw [← Real.exp_add]; congr 1; ring
      rw [hrew, integral_mul_const, mgf]
    rw [hlhs, hrhs] at hle
    have hmgf : mgf Y μ t * Real.exp (-t * m) ≤ Real.exp ((c : ℝ) * t ^ 2 / 2 - t * m) := by
      calc mgf Y μ t * Real.exp (-t * m)
          ≤ Real.exp ((c : ℝ) * t ^ 2 / 2) * Real.exp (-t * m) :=
            mul_le_mul_of_nonneg_right (hY.mgf_le t) (Real.exp_nonneg _)
        _ = Real.exp ((c : ℝ) * t ^ 2 / 2 - t * m) := by
            rw [← Real.exp_add]; congr 1; ring
    have hexp : (0 : ℝ) ≤ (c : ℝ) * t ^ 2 / 2 - t * m := by
      rw [← Real.exp_le_exp, Real.exp_zero]
      exact hle.trans hmgf
    have hquad : t * m ≤ (c : ℝ) * t ^ 2 / 2 := by linarith
    have hdiv : m ≤ (c : ℝ) * t / 2 := by
      have h1 : t * m ≤ t * ((c : ℝ) * t / 2) := by linarith
      exact le_of_mul_le_mul_left h1 ht_pos
    dsimp [t] at hdiv
    rw [le_div_iff₀ (by norm_num), mul_div_assoc', le_div_iff₀ (by positivity)] at hdiv
    have hc_nn : (0 : ℝ) ≤ c := NNReal.coe_nonneg c
    have hbad : m * ((c : ℝ) + 2) ≤ 0 := by nlinarith
    have hm_pos : 0 < m * ((c : ℝ) + 2) := mul_pos hpos (by positivity)
    linarith
  have h1 : ∫ ω, X ω ∂μ ≤ 0 := hbound X hint hX
  have h2 : ∫ ω, (-X) ω ∂μ ≤ 0 := hbound (-X) hint.neg hX.neg
  rw [Pi.neg_def, integral_neg] at h2
  linarith

/-- Centered arm noise under any `BanditEnv` has mean zero. -/
theorem BanditEnv.integral_sub_mean_eq_zero {A : Type*} (env : BanditEnv A) (a : A) :
    ∫ x, (x - env.mean a) ∂(env.rewardLaw a) = 0 :=
  integral_eq_zero_of_hasSubgaussianMGF (env.subgaussian a)

/-- Each arm's reward law is integrable and has expectation equal to `env.mean a`. -/
theorem BanditEnv.integrable_rewardLaw {A : Type*} (env : BanditEnv A) (a : A) :
    Integrable (fun x : ℝ ↦ x) (env.rewardLaw a) := by
  have h : Integrable (fun x : ℝ ↦ (x - env.mean a) + env.mean a) (env.rewardLaw a) :=
    Integrable.add (env.subgaussian a).integrable (integrable_const (env.mean a))
  exact h.congr (ae_of_all _ fun x ↦ sub_add_cancel x (env.mean a))

/-- The expectation of `env.rewardLaw a` equals `env.mean a`. -/
@[simp]
theorem BanditEnv.integral_rewardLaw {A : Type*} (env : BanditEnv A) (a : A) :
    ∫ x, x ∂(env.rewardLaw a) = env.mean a := by
  have h0 := env.integral_sub_mean_eq_zero a
  rw [integral_sub (env.integrable_rewardLaw a) (integrable_const _), integral_const,
    probReal_univ, one_smul] at h0
  linarith

/-- Centered unit-variance Gaussian noise $x - m$ under $\mathcal{N}(m, 1)$ is $1$-sub-Gaussian. -/
theorem hasSubgaussianMGF_sub_gaussianReal_one (m : ℝ) :
    HasSubgaussianMGF (fun x : ℝ ↦ x - m) 1 (gaussianReal m 1) := by
  have hlaw : HasLaw (fun x : ℝ ↦ x - m) (gaussianReal (m - m) 1) (gaussianReal m 1) :=
    gaussianReal_sub_const ⟨aemeasurable_id, Measure.map_id⟩ m
  rw [sub_self] at hlaw
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [← mgf_pos_iff, mgf_gaussianReal hlaw t]
    exact Real.exp_pos _
  · rw [mgf_gaussianReal hlaw t]
    simp

/-- Canonical unit-variance Gaussian bandit environment with arm reward law
$\mathcal{N}(r(a), 1)$. -/
noncomputable def gaussianBanditEnv {A : Type*} (r : A → ℝ) : BanditEnv A where
  mean := r
  rewardLaw a := gaussianReal (r a) 1
  isProb _ := inferInstance
  subgaussian a := hasSubgaussianMGF_sub_gaussianReal_one (r a)

@[simp]
lemma gaussianBanditEnv_mean {A : Type*} (r : A → ℝ) : (gaussianBanditEnv r).mean = r := by rfl

@[simp]
lemma gaussianBanditEnv_rewardLaw {A : Type*} (r : A → ℝ) (a : A) :
    (gaussianBanditEnv r).rewardLaw a = gaussianReal (r a) 1 := by rfl

@[simp]
lemma gaussianBanditEnv_isBounded_iff {A : Type*} (r : A → ℝ) :
    (gaussianBanditEnv r).IsBounded ↔ ∀ a : A, r a ∈ Set.Icc (0 : ℝ) 1 := by
  simp [BanditEnv.IsBounded]

/-! ### Histories, online bandit algorithms, transition kernels, and trajectory measure -/

/-- Interaction history $(a_1, r_1, \dots, a_t, r_t) \in (A \times \mathbb{R})^t$ of length $t$. -/
abbrev Hist (A : Type*) (t : ℕ) : Type _ := Fin t → A × ℝ

/-- Restriction of a length-$T$ trajectory to its first $s$ interaction rounds ($s \le T$). -/
def prefixHist {A : Type*} {T : ℕ} (s : ℕ) (hs : s ≤ T) (ω : Hist A T) : Hist A s :=
  fun i ↦ ω (Fin.castLE hs i)

@[simp]
lemma prefixHist_apply {A : Type*} {T : ℕ} (s : ℕ) (hs : s ≤ T) (ω : Hist A T) (i : Fin s) :
    prefixHist s hs ω i = ω (Fin.castLE hs i) := by rfl

@[simp]
lemma prefixHist_rfl {A : Type*} {T : ℕ} (ω : Hist A T) :
    prefixHist T le_rfl ω = ω := by
  funext i; rfl

lemma prefixHist_comp {A : Type*} {s t T : ℕ} (hst : s ≤ t) (htT : t ≤ T) (ω : Hist A T) :
    prefixHist s hst (prefixHist t htT ω) = prefixHist s (hst.trans htT) ω := by
  funext i; rfl

lemma measurable_prefixHist {A : Type*} [MeasurableSpace A] {s T : ℕ} (hs : s ≤ T) :
    Measurable (prefixHist (A := A) s hs) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castLE hs i)

/-- Measurable equivalence appending one interaction round $(a_{t+1}, r_{t+1})$ to a length-$t$
history. -/
noncomputable def histSnocEquiv (A : Type*) [MeasurableSpace A] (t : ℕ) :
    (Hist A t × (A × ℝ)) ≃ᵐ Hist A (t + 1) where
  toFun p := @Fin.snoc t (fun _ ↦ A × ℝ) p.1 p.2
  invFun h := (@Fin.init t (fun _ ↦ A × ℝ) h, h (Fin.last t))
  left_inv p := by
    cases p
    exact Prod.ext (@Fin.init_snoc t (fun _ ↦ A × ℝ) _ _) (@Fin.snoc_last t (fun _ ↦ A × ℝ) _ _)
  right_inv h := @Fin.snoc_init_self t (fun _ ↦ A × ℝ) h
  measurable_toFun := Measurable.of_eval fun i ↦ by
    simp only [Equiv.coe_fn_mk]
    refine Fin.lastCases ?_ ?_ i
    · have hrew : (fun p : Hist A t × (A × ℝ) ↦
          @Fin.snoc t (fun _ ↦ A × ℝ) p.1 p.2 (Fin.last t)) = Prod.snd := by
        funext p; exact @Fin.snoc_last t (fun _ ↦ A × ℝ) p.2 p.1
      rw [hrew]; exact measurable_snd
    · intro j
      have hrew : (fun p : Hist A t × (A × ℝ) ↦
          @Fin.snoc t (fun _ ↦ A × ℝ) p.1 p.2 j.castSucc) =
          (fun h : Hist A t ↦ h j) ∘ Prod.fst := by
        funext p; exact @Fin.snoc_castSucc t (fun _ ↦ A × ℝ) p.2 p.1 j
      rw [hrew]; exact (measurable_pi_apply j).comp measurable_fst
  measurable_invFun :=
    (Measurable.of_eval fun j ↦ measurable_pi_apply j.castSucc).prodMk
      (measurable_pi_apply (Fin.last t))

@[simp]
lemma histSnocEquiv_apply {A : Type*} [MeasurableSpace A] (t : ℕ) (p : Hist A t × (A × ℝ)) :
    histSnocEquiv A t p = @Fin.snoc t (fun _ ↦ A × ℝ) p.1 p.2 := by
  simp [histSnocEquiv]

@[simp]
lemma histSnocEquiv_symm_apply {A : Type*} [MeasurableSpace A] (t : ℕ) (h : Hist A (t + 1)) :
    (histSnocEquiv A t).symm h = (@Fin.init t (fun _ ↦ A × ℝ) h, h (Fin.last t)) := by
  simp [histSnocEquiv]

lemma prefixHist_snoc {A : Type*} {s t : ℕ} (hs : s ≤ t) (h : Hist A t) (z : A × ℝ) :
    prefixHist s (Nat.le_succ_of_le hs) (@Fin.snoc t (fun _ ↦ A × ℝ) h z) = prefixHist s hs h := by
  funext i
  rw [prefixHist_apply, prefixHist_apply,
    show Fin.castLE (Nat.le_succ_of_le hs) i = (Fin.castLE hs i).castSucc from rfl,
    @Fin.snoc_castSucc t (fun _ ↦ A × ℝ)]

/-- An online randomized multi-armed bandit algorithm mapping each length-$t$ history $h_t$ to the
next action distribution $\pi_{t+1}(\cdot \mid h_t) \in \Delta(A)$. -/
structure BanditAlg (A : Type*) [MeasurableSpace A] where
  /-- Policy $\pi_{t+1}(\cdot \mid h_t) \in \Delta(A)$ played at round $t + 1$ given $h_t$. -/
  policy : (t : ℕ) → Hist A t → PMF A
  /-- Measurability of each action-selection probability $h_t \mapsto \pi_{t+1}(a \mid h_t)$. -/
  measurable_policy : ∀ (t : ℕ) (a : A), Measurable (fun h : Hist A t ↦ policy t h a)

/-- Non-adaptive constant-policy bandit algorithm playing a fixed distribution $\pi \in \Delta(A)$
at every round regardless of observed rewards. -/
def constBanditAlg {A : Type*} [MeasurableSpace A] (π : PMF A) : BanditAlg A where
  policy _ _ := π
  measurable_policy _ _ := measurable_const

@[simp]
lemma constBanditAlg_policy {A : Type*} [MeasurableSpace A] (π : PMF A) (t : ℕ) (h : Hist A t) :
    (constBanditAlg π).policy t h = π := by rfl

section KernelsAndTrajectory

/-- Markov reward kernel $a \mapsto P_r(\cdot \mid a)$ of a bandit environment. -/
noncomputable def rewardKernel {A : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (env : BanditEnv A) : Kernel A ℝ where
  toFun := env.rewardLaw
  measurable' := measurable_of_finite_dom env.rewardLaw

@[simp]
lemma rewardKernel_apply {A : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (env : BanditEnv A) (a : A) :
    rewardKernel env a = env.rewardLaw a := by rfl

/-- Every arm reward kernel `rewardKernel env` is a Markov kernel. -/
instance isMarkovKernel_rewardKernel {A : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (env : BanditEnv A) :
    IsMarkovKernel (rewardKernel env) :=
  ⟨fun a ↦ by rw [rewardKernel_apply]; infer_instance⟩

/-- Markov action-selection kernel $h_t \mapsto \pi_{t+1}(\cdot \mid h_t)$ of a bandit algorithm at
round $t + 1$. -/
noncomputable def actionKernel {A : Type*} [Fintype A] [MeasurableSpace A]
    (alg : BanditAlg A) (t : ℕ) : Kernel (Hist A t) A where
  toFun h := (alg.policy t h).toMeasure
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    have hrew : (fun h : Hist A t ↦ (alg.policy t h).toMeasure s) =
        fun h ↦ ∑ a : A, s.indicator (alg.policy t h) a := by
      funext h
      rw [(alg.policy t h).toMeasure_apply hs, tsum_fintype]
    rw [hrew]
    refine Finset.measurable_sum Finset.univ fun a _ ↦ ?_
    by_cases ha : a ∈ s
    · simpa [Set.indicator_of_mem ha] using alg.measurable_policy t a
    · simp [Set.indicator_of_notMem ha]

@[simp]
lemma actionKernel_apply {A : Type*} [Fintype A] [MeasurableSpace A]
    (alg : BanditAlg A) (t : ℕ) (h : Hist A t) :
    actionKernel alg t h = (alg.policy t h).toMeasure := by rfl

/-- The action-selection kernel `actionKernel alg t` is a Markov kernel. -/
instance isMarkovKernel_actionKernel {A : Type*} [Fintype A] [MeasurableSpace A]
    (alg : BanditAlg A) (t : ℕ) :
    IsMarkovKernel (actionKernel alg t) :=
  ⟨fun h ↦ by rw [actionKernel_apply]; exact PMF.toMeasure.isProbabilityMeasure _⟩

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- One-step interaction kernel
$h_t \mapsto \pi_{t+1}(\cdot \mid h_t) \otimes P_r(\cdot \mid \cdot)$
generating $(a_{t+1}, r_{t+1})$ from history $h_t$. -/
noncomputable def stepKernel (env : BanditEnv A) (alg : BanditAlg A) (t : ℕ) :
    Kernel (Hist A t) (A × ℝ) :=
  actionKernel alg t ⊗ₖ Kernel.prodMkLeft (Hist A t) (rewardKernel env)

/-- The one-step bandit interaction kernel `stepKernel env alg t` is a Markov kernel. -/
instance isMarkovKernel_stepKernel (env : BanditEnv A) (alg : BanditAlg A) (t : ℕ) :
    IsMarkovKernel (stepKernel env alg t) := by
  rw [stepKernel]; infer_instance

lemma stepKernel_apply (env : BanditEnv A) (alg : BanditAlg A) (t : ℕ) (h : Hist A t) :
    stepKernel env alg t h = (alg.policy t h).toMeasure ⊗ₘ rewardKernel env := by
  rw [stepKernel, Kernel.compProd_apply_eq_compProd_sectR, actionKernel_apply]
  rfl

/-- Trajectory probability distribution $\mathbb{P}_{r, \mathrm{Alg}}^{(T)}$ on `Hist A T` induced
by $T$ rounds of online interaction between `alg` and `env`. -/
noncomputable def trajMeasure (env : BanditEnv A) (alg : BanditAlg A) :
    (T : ℕ) → Measure (Hist A T)
  | 0 => Measure.dirac Fin.elim0
  | t + 1 => ((trajMeasure env alg t) ⊗ₘ (stepKernel env alg t)).map (histSnocEquiv A t)

@[simp]
lemma trajMeasure_zero (env : BanditEnv A) (alg : BanditAlg A) :
    trajMeasure env alg 0 = Measure.dirac Fin.elim0 := by rfl

lemma trajMeasure_succ (env : BanditEnv A) (alg : BanditAlg A) (t : ℕ) :
    trajMeasure env alg (t + 1) =
      ((trajMeasure env alg t) ⊗ₘ (stepKernel env alg t)).map (histSnocEquiv A t) := by rfl

/-- The induced $T$-round trajectory distribution `trajMeasure env alg T` is a probability
measure. -/
instance isProbabilityMeasure_trajMeasure (env : BanditEnv A) (alg : BanditAlg A) (T : ℕ) :
    IsProbabilityMeasure (trajMeasure env alg T) := by
  induction T with
  | zero => rw [trajMeasure_zero]; infer_instance
  | succ t ih =>
    rw [trajMeasure_succ]
    exact ⟨by rw [Measure.map_apply (histSnocEquiv A t).measurable MeasurableSet.univ]; simp⟩

/-- Projecting the $T$-round trajectory distribution onto the first $s \le T$ rounds recovers the
$s$-round trajectory distribution. -/
theorem trajMeasure_map_prefixHist (env : BanditEnv A) (alg : BanditAlg A) {s T : ℕ}
    (hs : s ≤ T) :
    (trajMeasure env alg T).map (prefixHist s hs) = trajMeasure env alg s := by
  induction T with
  | zero =>
    obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hs
    have hid : prefixHist (A := A) 0 le_rfl = id := by funext ω i; exact i.elim0
    rw [hid, Measure.map_id]
  | succ t ih =>
    rcases Nat.of_le_succ hs with hst | rfl
    · have hcomp : prefixHist (A := A) s (Nat.le_succ_of_le hst) =
          prefixHist s hst ∘ Prod.fst ∘ (histSnocEquiv A t).symm := by
        funext ω i
        simp only [Function.comp_apply, histSnocEquiv_symm_apply, prefixHist_apply]
        rfl
      rw [trajMeasure_succ, hcomp, ← Measure.map_map (measurable_prefixHist hst)
          (measurable_fst.comp (histSnocEquiv A t).symm.measurable),
        ← Measure.map_map measurable_fst (histSnocEquiv A t).symm.measurable,
        Measure.map_map (histSnocEquiv A t).symm.measurable (histSnocEquiv A t).measurable]
      simp only [MeasurableEquiv.symm_comp_self, Measure.map_id]
      have hfst : ((trajMeasure env alg t) ⊗ₘ (stepKernel env alg t)).map Prod.fst =
          trajMeasure env alg t :=
        Measure.fst_compProd (trajMeasure env alg t) (stepKernel env alg t)
      rw [hfst, ih hst]
    · have hid : prefixHist (A := A) (t + 1) le_rfl = id := by funext ω i; rfl
      rw [hid, Measure.map_id]

end KernelsAndTrajectory

/-! ### Empirical statistics, UCB bonus, and KL-UCB algorithm (`Algorithm 1`) -/

section AlgorithmAndRegret

/-- Number of times arm `a` is pulled in a length-$t$ history `h`:
$N_t(a) = \sum_{i=1}^t \mathbf{1}\{a_i = a\}$. -/
def pullCountHist {A : Type*} [DecidableEq A] {t : ℕ} (a : A) (h : Hist A t) : ℕ :=
  ∑ i : Fin t, if (h i).1 = a then 1 else 0

lemma pullCountHist_def {A : Type*} [DecidableEq A] {t : ℕ} (a : A) (h : Hist A t) :
    pullCountHist a h = ∑ i : Fin t, if (h i).1 = a then 1 else 0 := by rfl

@[simp]
lemma pullCountHist_zero {A : Type*} [DecidableEq A] (a : A) (h : Hist A 0) :
    pullCountHist a h = 0 := by simp [pullCountHist]

lemma pullCountHist_snoc {A : Type*} [DecidableEq A] {t : ℕ} (a : A) (h : Hist A t)
    (z : A × ℝ) :
    pullCountHist a (Fin.snoc h z) = pullCountHist a h + if z.1 = a then 1 else 0 := by
  rw [pullCountHist_def, pullCountHist_def, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Sum of pull counts across all arms in a length-$t$ history equals $t$. -/
theorem sum_pullCountHist {A : Type*} [Fintype A] [DecidableEq A] {t : ℕ} (h : Hist A t) :
    ∑ a : A, pullCountHist a h = t := by
  simp only [pullCountHist]
  rw [Finset.sum_comm]
  simp

lemma pullCountHist_le {A : Type*} [DecidableEq A] {t : ℕ} (a : A) (h : Hist A t) :
    pullCountHist a h ≤ t := by
  calc pullCountHist a h
      ≤ ∑ _i : Fin t, 1 := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
    _ = t := by simp

/-- Cumulative observed reward from arm `a` in a length-$t$ history:
$\sum_{i=1}^t r_i \mathbf{1}\{a_i = a\}$. -/
def rewardSumHist {A : Type*} [DecidableEq A] {t : ℕ} (a : A) (h : Hist A t) : ℝ :=
  ∑ i : Fin t, if (h i).1 = a then (h i).2 else 0

lemma rewardSumHist_def {A : Type*} [DecidableEq A] {t : ℕ} (a : A) (h : Hist A t) :
    rewardSumHist a h = ∑ i : Fin t, if (h i).1 = a then (h i).2 else 0 := by rfl

@[simp]
lemma rewardSumHist_zero {A : Type*} [DecidableEq A] (a : A) (h : Hist A 0) :
    rewardSumHist a h = 0 := by simp [rewardSumHist]

lemma rewardSumHist_snoc {A : Type*} [DecidableEq A] {t : ℕ} (a : A) (h : Hist A t)
    (z : A × ℝ) :
    rewardSumHist a (Fin.snoc h z) = rewardSumHist a h + if z.1 = a then z.2 else 0 := by
  rw [rewardSumHist_def, rewardSumHist_def, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Empirical mean reward estimator $\bar{r}_t(a) = \frac{1}{N_t(a) \vee 1}
\sum_{i=1}^t r_i \mathbf{1}\{a_i = a\}$ of Algorithm 1. -/
noncomputable def empiricalMeanHist {A : Type*} [DecidableEq A] {t : ℕ} (a : A) (h : Hist A t) :
    ℝ :=
  rewardSumHist a h / (max (pullCountHist a h) 1 : ℕ)

lemma empiricalMeanHist_def {A : Type*} [DecidableEq A] {t : ℕ} (a : A) (h : Hist A t) :
    empiricalMeanHist a h = rewardSumHist a h / (max (pullCountHist a h) 1 : ℕ) := by rfl

@[simp]
lemma empiricalMeanHist_zero {A : Type*} [DecidableEq A] (a : A) (h : Hist A 0) :
    empiricalMeanHist a h = 0 := by simp [empiricalMeanHist]

/-- Upper-confidence exploration bonus
$b_t(a) = \sqrt{\frac{2 \log(T K / \delta)}{N_t(a) \vee 1}}$ of Algorithm 1 (`KL-UCB`). -/
noncomputable def ucbBonusHist {A : Type*} [Fintype A] [DecidableEq A] {t : ℕ} (T : ℕ) (δ : ℝ)
    (a : A) (h : Hist A t) : ℝ :=
  Real.sqrt (2 * Real.log ((T : ℝ) * Fintype.card A / δ) / (max (pullCountHist a h) 1 : ℕ))

lemma ucbBonusHist_def {A : Type*} [Fintype A] [DecidableEq A] {t : ℕ} (T : ℕ) (δ : ℝ)
    (a : A) (h : Hist A t) :
    ucbBonusHist T δ a h =
      Real.sqrt
        (2 * Real.log ((T : ℝ) * Fintype.card A / δ) / (max (pullCountHist a h) 1 : ℕ)) := by
  rfl

lemma ucbBonusHist_nonneg {A : Type*} [Fintype A] [DecidableEq A] {t : ℕ} (T : ℕ) (δ : ℝ)
    (a : A) (h : Hist A t) : 0 ≤ ucbBonusHist T δ a h :=
  Real.sqrt_nonneg _

/-- Clamped optimistic reward estimator $\hat{r}_t(a) = [\bar{r}_t(a) + b_t(a)]_{[0, 1]}$ of
Algorithm 1 (`KL-UCB`). -/
noncomputable def klUcbOptimisticReward {A : Type*} [Fintype A] [DecidableEq A] {t : ℕ} (T : ℕ)
    (δ : ℝ) (h : Hist A t) (a : A) : ℝ :=
  clampUnit (empiricalMeanHist a h + ucbBonusHist T δ a h)

lemma klUcbOptimisticReward_def {A : Type*} [Fintype A] [DecidableEq A] {t : ℕ} (T : ℕ)
    (δ : ℝ) (h : Hist A t) (a : A) :
    klUcbOptimisticReward T δ h a =
      clampUnit (empiricalMeanHist a h + ucbBonusHist T δ a h) := by rfl

lemma klUcbOptimisticReward_mem_Icc {A : Type*} [Fintype A] [DecidableEq A] {t : ℕ} (T : ℕ)
    (δ : ℝ) (h : Hist A t) (a : A) :
    klUcbOptimisticReward T δ h a ∈ Set.Icc (0 : ℝ) 1 :=
  clampUnit_mem_Icc _

private lemma measurable_pullCountHist {A : Type*} [DecidableEq A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {t : ℕ} (a : A) :
    Measurable (pullCountHist a : Hist A t → ℕ) := by
  unfold pullCountHist
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  exact Measurable.ite (measurable_fst.comp (measurable_pi_apply i) (measurableSet_singleton a))
    measurable_const measurable_const

private lemma measurable_rewardSumHist {A : Type*} [DecidableEq A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {t : ℕ} (a : A) :
    Measurable (rewardSumHist a : Hist A t → ℝ) := by
  unfold rewardSumHist
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  exact Measurable.ite (measurable_fst.comp (measurable_pi_apply i) (measurableSet_singleton a))
    (measurable_snd.comp (measurable_pi_apply i)) measurable_const

private lemma measurable_klUcbOptimisticReward {A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {t : ℕ} (T : ℕ) (δ : ℝ) (a : A) :
    Measurable (fun h : Hist A t ↦ klUcbOptimisticReward T δ h a) := by
  simp_rw [klUcbOptimisticReward_def, clampUnit_def]
  have hm_cnt : Measurable (fun h : Hist A t ↦ ((max (pullCountHist a h) 1 : ℕ) : ℝ)) :=
    (measurable_of_countable (fun n : ℕ ↦ ((max n 1 : ℕ) : ℝ))).comp (measurable_pullCountHist a)
  have hm_emp : Measurable (empiricalMeanHist a : Hist A t → ℝ) :=
    (measurable_rewardSumHist a).div hm_cnt
  have hm_bon : Measurable (ucbBonusHist T δ a : Hist A t → ℝ) :=
    Real.continuous_sqrt.measurable.comp (measurable_const.div hm_cnt)
  exact ((hm_emp.add hm_bon).max measurable_const).min measurable_const

/-- Algorithm 1 (`KL-UCB`): plays $\pi_{t+1}(a) \propto \pi^{\mathrm{ref}}(a)
\exp(\eta \hat{r}_t(a))$ at each round $t + 1$. -/
noncomputable def klUcbAlg {A : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (η : ℝ) (πref : PMF A) (T : ℕ) (δ : ℝ) : BanditAlg A where
  policy _ h := gibbsPolicy πref η (klUcbOptimisticReward T δ h)
  measurable_policy t a := by
    simp only [gibbsPolicy_apply, gibbsPartition_def]
    have hm_part : Measurable (fun h : Hist A t ↦
        ∑ b : A, (πref b).toReal * Real.exp (η * klUcbOptimisticReward T δ h b)) :=
      Finset.measurable_sum Finset.univ fun b _ ↦
        measurable_const.mul
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul (measurable_klUcbOptimisticReward T δ b)))
    have hm_num : Measurable (fun h : Hist A t ↦
        (πref a).toReal * Real.exp (η * klUcbOptimisticReward T δ h a)) :=
      measurable_const.mul
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_klUcbOptimisticReward T δ a)))
    exact ENNReal.measurable_ofReal.comp (hm_num.div hm_part)

@[simp]
lemma klUcbAlg_policy {A : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (η : ℝ) (πref : PMF A) (T : ℕ) (δ : ℝ) (t : ℕ) (h : Hist A t) :
    (klUcbAlg η πref T δ).policy t h = gibbsPolicy πref η (klUcbOptimisticReward T δ h) := by
  rfl

/-- Pathwise cumulative KL-regularized regret
$\mathrm{Regret}(T) = \sum_{t=1}^T [J_r(\pi^*_r) - J_r(\pi_t)]$ along trajectory $\omega$. -/
noncomputable def cumulativeRegret {A : Type*} [Fintype A] [MeasurableSpace A]
    (r : A → ℝ) (η : ℝ) (πref : PMF A) (alg : BanditAlg A) (T : ℕ) (ω : Hist A T) : ℝ :=
  ∑ t : Fin T, subOptGap r η πref (alg.policy t.1 (prefixHist t.1 t.2.le ω))

lemma cumulativeRegret_def {A : Type*} [Fintype A] [MeasurableSpace A]
    (r : A → ℝ) (η : ℝ) (πref : PMF A) (alg : BanditAlg A) (T : ℕ) (ω : Hist A T) :
    cumulativeRegret r η πref alg T ω =
      ∑ t : Fin T, subOptGap r η πref (alg.policy t.1 (prefixHist t.1 t.2.le ω)) := by rfl

@[simp]
lemma cumulativeRegret_zero {A : Type*} [Fintype A] [MeasurableSpace A]
    (r : A → ℝ) (η : ℝ) (πref : PMF A) (alg : BanditAlg A) (ω : Hist A 0) :
    cumulativeRegret r η πref alg 0 ω = 0 := by simp [cumulativeRegret]

/-- Expected KL-regularized regret $\mathbb{E}_{r, \mathrm{Alg}}[\mathrm{Regret}(T)]$ over $T$
rounds of online interaction. -/
noncomputable def expectedRegret {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (env : BanditEnv A) (η : ℝ) (πref : PMF A)
    (alg : BanditAlg A) (T : ℕ) : ℝ :=
  ∫ ω, cumulativeRegret env.mean η πref alg T ω ∂(trajMeasure env alg T)

lemma expectedRegret_def {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (env : BanditEnv A) (η : ℝ) (πref : PMF A)
    (alg : BanditAlg A) (T : ℕ) :
    expectedRegret env η πref alg T =
      ∫ ω, cumulativeRegret env.mean η πref alg T ω ∂(trajMeasure env alg T) := by rfl

/-- Deterministic pathwise bound $\mathrm{Regret}(T) \le 2T$ for `klUcbAlg` on any $[0, 1]$-bounded
bandit environment (used when $T \le K$). -/
theorem cumulativeRegret_klUcbAlg_le_two_mul {A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {r : A → ℝ} {η : ℝ} (hη : 0 < η)
    (πref : PMF A) (T : ℕ) (δ : ℝ) (hr : ∀ a : A, r a ∈ Set.Icc (0 : ℝ) 1) (ω : Hist A T) :
    cumulativeRegret r η πref (klUcbAlg η πref T δ) T ω ≤ 2 * (T : ℝ) := by
  rw [cumulativeRegret_def]
  calc ∑ t : Fin T, subOptGap r η πref
          ((klUcbAlg η πref T δ).policy t.1 (prefixHist t.1 t.2.le ω))
      ≤ ∑ _t : Fin T, (2 : ℝ) :=
        Finset.sum_le_sum fun t _ ↦
          subOptGap_gibbsPolicy_le_two hη πref hr (klUcbOptimisticReward_mem_Icc T δ _)
    _ = 2 * (T : ℝ) := by simp [mul_comm]

/-- Expected regret of the non-adaptive reference-policy algorithm `constBanditAlg πref` on any
$[0, 1]$-bounded bandit is at most $T$. -/
theorem expectedRegret_constBanditAlg_le_T {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (env : BanditEnv A) {η : ℝ} (hη : 0 < η) (πref : PMF A)
    (hbdd : env.IsBounded) (T : ℕ) :
    expectedRegret env η πref (constBanditAlg πref) T ≤ (T : ℝ) := by
  rw [expectedRegret_def]
  have hconst : (fun ω : Hist A T ↦ cumulativeRegret env.mean η πref (constBanditAlg πref) T ω) =
      fun _ ↦ (T : ℝ) * subOptGap env.mean η πref πref := by
    ext ω; simp [cumulativeRegret]
  rw [hconst, integral_const, probReal_univ, one_smul]
  have h1 : subOptGap env.mean η πref πref ≤ 1 := subOptGap_self_ref_le_one hη πref hbdd
  nlinarith [Nat.cast_nonneg (α := ℝ) T]

/-- Sharp Hoeffding bound on the expected regret of `constBanditAlg πref`: on every $[0, 1]$-bounded
bandit environment, $\mathbb{E}[\mathrm{Regret}(T)] \le \eta T / 8$. -/
theorem expectedRegret_constBanditAlg_le_eta_mul_T_div_eight {A : Type*} [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (env : BanditEnv A) {η : ℝ} (hη : 0 < η)
    (πref : PMF A) (hbdd : env.IsBounded) (T : ℕ) :
    expectedRegret env η πref (constBanditAlg πref) T ≤ η * (T : ℝ) / 8 := by
  rw [expectedRegret_def]
  have hconst : (fun ω : Hist A T ↦ cumulativeRegret env.mean η πref (constBanditAlg πref) T ω) =
      fun _ ↦ (T : ℝ) * subOptGap env.mean η πref πref := by
    ext ω; simp [cumulativeRegret]
  rw [hconst, integral_const, probReal_univ, one_smul]
  have h1 : subOptGap env.mean η πref πref ≤ η / 8 :=
    subOptGap_self_ref_le_eta_div_eight hη πref hbdd
  nlinarith [Nat.cast_nonneg (α := ℝ) T]

end AlgorithmAndRegret

end Papers.arxiv_2603_02155

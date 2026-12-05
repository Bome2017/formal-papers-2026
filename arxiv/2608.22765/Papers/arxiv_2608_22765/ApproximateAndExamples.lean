module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege C. Kaya, Aliasghar Pourghani, Mahsa
   Ghasemi, Vijay Gupta, Abolfazl Hashemi, "Learning to Control Coupled-Dynamics Environments
   with Joint Markov Decision Processes", arXiv:2608.22765 (v1),
   https://arxiv.org/abs/2608.22765. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22765.GreedyDistributionalControl
public import Papers.arxiv_2608_22765.MomentControl

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Approximate Joint Moment Control, Benchmark Environments, and Risk-Aware Route Allocation

Formalization of Sections 6 and 7 of `arXiv:2608.22765v1`, covering parametric positive-semidefinite
second-moment heads, coupled sampled Bellman targets, the population moment loss, concrete tabular
and continuous-state benchmark JMDPs, the optimal-tie oscillation counterexample, the
anti-correlated route-choice Markowitz problem, and joint non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2608_22765.psdSecondMomentHead`,
  `Papers.arxiv_2608_22765.psdSecondMomentHead_posSemidef`: the positive-semidefinite covariance
  kernel parameterization (`tmlr.tex:354`).
- `Papers.arxiv_2608_22765.JMDP.meanSampleTarget`,
  `Papers.arxiv_2608_22765.JMDP.secondMomentSampleTarget`,
  `Papers.arxiv_2608_22765.JMDP.populationMomentLoss`: sampled first- and second-moment targets
  (Equation 40) and population objective (Equation 41).
- `Papers.arxiv_2608_22765.coupledChainJMDP`,
  `Papers.arxiv_2608_22765.strictCoupledChainJMDP`: the coupled-reward chain (`tmlr.tex:380-398`)
  and its strict-gap variant satisfying both Condition 1 and Condition 2.
- `Papers.arxiv_2608_22765.tieOscillationJMDP`: the two-state optimal-tie counterexample
  (`tmlr.tex:384-391`) whose optimal selectors induce distinct second moments.
- `Papers.arxiv_2608_22765.windyGridJMDP`: the $5 \times 5$ windy gridworld JMDP
  (`tmlr.tex:400-411`).
- `Papers.arxiv_2608_22765.routeMarkowitzObj`,
  `Papers.arxiv_2608_22765.equalRidgeWeights_catastrophe_free`: the anti-correlated route-choice
  environment (Equation 42, `tmlr.tex:413-430`).
- `Papers.arxiv_2608_22765.pendulumStep`, `Papers.arxiv_2608_22765.energyDistance`: the
  coupled inverted pendulum dynamics (`tmlr.tex:437-438`) and energy distance (`tmlr.tex:445`).

## Source correspondence

Corresponds to `tmlr.tex` (`arXiv:2608.22765v1`, Sections 6–7):
- `tmlr.tex:348-355`: `psdSecondMomentHead`, `psdSecondMomentHead_posSemidef`,
  `psdCovarianceKernel_posSemidef`.
- Equations 40 and 41 (`tmlr.tex:357-374`):
  `JMDP.meanSampleTarget`, `JMDP.secondMomentSampleTarget`, `JMDP.populationMomentLoss`,
  `JMDP.expectation_meanSampleTarget_eq`, `JMDP.expectation_secondMomentSampleTarget_eq`.
- `tmlr.tex:380-398`: `coupledChainJMDP`, `coupledChainJMDP_nonterminal_unique_opt`,
  `strictCoupledChainJMDP`, `tieOscillationJMDP`.
- `tmlr.tex:400-411`: `windyGridJMDP`.
- Equation 42 (`tmlr.tex:413-430`): `routeRewardVec`, `routeMean`, `routeCov`,
  `routeMarkowitzObj`, `equalRidgeWeights_catastrophe_free`,
  `equalRidgeWeights_variance_lt_diag`.
- `tmlr.tex:432-460`: `pendulumStep`, `pendulumStabilizer`, `energyDistance`.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory

namespace Papers.arxiv_2608_22765

/-! ### Section 6: Parametric Covariance Kernels and Sampled Moment Targets -/

/-- Positive-semidefinite uncentered second-moment parameterization (`tmlr.tex:354`):
$$\Sigma_{\theta,\psi}(s,a,\tilde{s},\tilde{a}) = \mu_\theta(s,a)\mu_\theta(\tilde{s},\tilde{a}) +
\phi_\psi(s,a)^\top \phi_\psi(\tilde{s},\tilde{a}).$$ -/
def psdSecondMomentHead {S A : Type*} {k : ℕ}
    (μ : S × A → ℝ) (φ : S × A → Fin k → ℝ)
    (sa₁ sa₂ : S × A) : ℝ :=
  μ sa₁ * μ sa₂ + ∑ r : Fin k, φ sa₁ r * φ sa₂ r

/-- Symmetry of `psdSecondMomentHead`. -/
lemma psdSecondMomentHead_symm {S A : Type*} {k : ℕ}
    (μ : S × A → ℝ) (φ : S × A → Fin k → ℝ) (sa₁ sa₂ : S × A) :
    psdSecondMomentHead μ φ sa₁ sa₂ = psdSecondMomentHead μ φ sa₂ sa₁ := by
  simp only [psdSecondMomentHead, mul_comm]

/-- Positive semidefiniteness of `psdSecondMomentHead` (`tmlr.tex:352-354`). -/
theorem psdSecondMomentHead_posSemidef {S A ι : Type*} [Fintype ι] {k : ℕ}
    (μ : S × A → ℝ) (φ : S × A → Fin k → ℝ)
    (x : ι → S × A) (c : ι → ℝ) :
    0 ≤ ∑ i : ι, ∑ j : ι, c i * c j * psdSecondMomentHead μ φ (x i) (x j) := by
  have hid : ∑ i : ι, ∑ j : ι, c i * c j * psdSecondMomentHead μ φ (x i) (x j) =
      (∑ i : ι, c i * μ (x i)) ^ 2 + ∑ r : Fin k, (∑ i : ι, c i * φ (x i) r) ^ 2 := by
    simp only [psdSecondMomentHead, mul_add, Finset.sum_add_distrib, sq,
      Finset.sum_mul, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · simp_rw [Finset.sum_comm (f := fun j : ι ↦ fun r : Fin k ↦
        c _ * c j * (φ (x _) r * φ (x j) r))]
      rw [Finset.sum_comm (f := fun i : ι ↦ fun r : Fin k ↦
        ∑ j : ι, c i * c j * (φ (x i) r * φ (x j) r))]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hid]
  exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun r _ ↦ sq_nonneg _)

/-- Positive semidefiniteness of the induced covariance kernel
$\mathrm{Cov}_\psi(s, a, \tilde{s}, \tilde{a}) =
\phi_\psi(s, a)^\top \phi_\psi(\tilde{s}, \tilde{a})$ (`tmlr.tex:352-354`). -/
theorem psdCovarianceKernel_posSemidef {S A ι : Type*} [Fintype ι] {k : ℕ}
    (μ : S × A → ℝ) (φ : S × A → Fin k → ℝ)
    (x : ι → S × A) (c : ι → ℝ) :
    0 ≤ ∑ i : ι, ∑ j : ι,
      c i * c j * (psdSecondMomentHead μ φ (x i) (x j) - μ (x i) * μ (x j)) := by
  have hid : ∑ i : ι, ∑ j : ι,
      c i * c j * (psdSecondMomentHead μ φ (x i) (x j) - μ (x i) * μ (x j)) =
      ∑ r : Fin k, (∑ i : ι, c i * φ (x i) r) ^ 2 := by
    simp only [psdSecondMomentHead, add_sub_cancel_left, sq, Finset.sum_mul, Finset.mul_sum]
    simp_rw [Finset.sum_comm (f := fun j : ι ↦ fun r : Fin k ↦
      c _ * c j * (φ (x _) r * φ (x j) r))]
    rw [Finset.sum_comm (f := fun i : ι ↦ fun r : Fin k ↦
      ∑ j : ι, c i * c j * (φ (x i) r * φ (x j) r))]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hid]
  exact Finset.sum_nonneg fun r _ ↦ sq_nonneg _

namespace JMDP

section ApproximateControl

variable {S A : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace A] [Finite S] [Nonempty S]

/-- Sampled first-moment target $y_\mu = r + \gamma \mu_{\bar{\theta}}(s', g_{\bar{\theta}}(s'))$
(`tmlr.tex:359`). -/
@[expose] def meanSampleTarget (J : JMDP S A) (μBar : S × A → ℝ) (gBar : S → A)
    (x : Set.Icc (0 : ℝ) 1 × S) : ℝ :=
  (x.1 : ℝ) + J.discount * μBar (x.2, gBar x.2)

/-- Sampled uncentered second-moment target (Equation 40, `tmlr.tex:364`):
$$y_\Sigma = r\tilde{r} + \gamma r \mu_{\bar{\theta}}(\tilde{s}', g_{\bar{\theta}}(\tilde{s}')) +
\gamma \tilde{r} \mu_{\bar{\theta}}(s', g_{\bar{\theta}}(s')) +
\gamma^2 \Sigma_{\bar{\theta},\bar{\psi}}(s', g_{\bar{\theta}}(s'),
\tilde{s}', g_{\bar{\theta}}(\tilde{s}')).$$ -/
@[expose] def secondMomentSampleTarget (J : JMDP S A) (μBar : S × A → ℝ) (gBar : S → A)
    (MBar : (S × A) × (S × A) → ℝ)
    (z : (Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S)) : ℝ :=
  (z.1.1 : ℝ) * (z.2.1 : ℝ) +
    J.discount * (z.1.1 : ℝ) * μBar (z.2.2, gBar z.2.2) +
    J.discount * (z.2.1 : ℝ) * μBar (z.1.2, gBar z.1.2) +
    J.discount ^ 2 * MBar ((z.1.2, gBar z.1.2), (z.2.2, gBar z.2.2))

/-- Population moment-control loss $\mathcal{L}(\theta, \psi)$ (Equation 41,
`tmlr.tex:371`). -/
@[expose] def populationMomentLoss (J : JMDP S A)
    (ν₁ : ProbabilityMeasure (S × A))
    (ν₂ : ProbabilityMeasure ((S × A) × (S × A)))
    (lam : ℝ)
    (μ μBar : S × A → ℝ) (gBar : S → A)
    (M MBar : (S × A) × (S × A) → ℝ) : ℝ :=
  (∫ sa : S × A,
    ∫ x : Set.Icc (0 : ℝ) 1 × S, (μ sa - J.meanSampleTarget μBar gBar x) ^ 2
      ∂(J.toMDP.kernel sa.1 sa.2 : Measure (Set.Icc (0 : ℝ) 1 × S))
    ∂(ν₁ : Measure (S × A))) +
  lam * (∫ p : (S × A) × (S × A),
    ∫ z : (Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S),
      (M p - J.secondMomentSampleTarget μBar gBar MBar z) ^ 2
      ∂(J.coupledPairKernel p.1 p.2 :
        Measure ((Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S)))
    ∂(ν₂ : Measure ((S × A) × (S × A))))

omit [DiscreteMeasurableSpace S] [Finite S] [Nonempty S] in
/-- Nonnegativity of `populationMomentLoss` for $\lambda \ge 0$. -/
lemma populationMomentLoss_nonneg (J : JMDP S A)
    (ν₁ : ProbabilityMeasure (S × A))
    (ν₂ : ProbabilityMeasure ((S × A) × (S × A)))
    {lam : ℝ} (hlam : 0 ≤ lam)
    (μ μBar : S × A → ℝ) (gBar : S → A)
    (M MBar : (S × A) × (S × A) → ℝ) :
    0 ≤ J.populationMomentLoss ν₁ ν₂ lam μ μBar gBar M MBar := by
  rw [populationMomentLoss]
  refine add_nonneg
    (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (mul_nonneg hlam (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))

/-- The conditional expectation of `meanSampleTarget` under $P_{\mathcal{J}}(\cdot \mid s, a)$
equals the exact policy Bellman operator $(T^{g_{\bar{\theta}}} \mu_{\bar{\theta}})(s, a)$. -/
lemma expectation_meanSampleTarget_eq (J : JMDP S A)
    (μBar : S × A → ℝ) (gBar : S → A) (sa : S × A) :
    ∫ x : Set.Icc (0 : ℝ) 1 × S, J.meanSampleTarget μBar gBar x
      ∂(J.toMDP.kernel sa.1 sa.2 : Measure (Set.Icc (0 : ℝ) 1 × S)) =
      J.toMDP.policyQOp gBar μBar sa := by
  rw [MDP.policyQOp_def, MDP.meanReward_def]
  simp only [meanSampleTarget]
  rw [integral_add
    (f := fun x : Set.Icc (0 : ℝ) 1 × S ↦ (x.1 : ℝ))
    (g := fun x : Set.Icc (0 : ℝ) 1 × S ↦ J.discount * μBar (x.2, gBar x.2))
    (J.toMDP.integrable_of_bounded sa.1 sa.2
      (measurable_subtype_coe.comp measurable_fst) 1 fun x ↦ by
        rw [Real.norm_of_nonneg x.1.2.1]; exact x.1.2.2)
    ((J.toMDP.integrable_comp_snd sa.1 sa.2
      (fun s' ↦ μBar (s', gBar s'))).const_mul J.discount),
    integral_const_mul]
  rfl

omit [DiscreteMeasurableSpace S] [Finite S] [Nonempty S] in
/-- The conditional expectation of `secondMomentSampleTarget` under
$\mathsf{K}_J(\cdot \mid s, a, \tilde{s}, \tilde{a})$ equals the exact second-moment backup
with target parameters $(\mu_{\bar{\theta}}, g_{\bar{\theta}}, \Sigma_{\bar{\theta},\bar{\psi}})$
(Equation 40, `tmlr.tex:364`). -/
lemma expectation_secondMomentSampleTarget_eq (J : JMDP S A)
    (μBar : S × A → ℝ) (gBar : S → A)
    (MBar : (S × A) × (S × A) → ℝ) (p : (S × A) × (S × A)) :
    ∫ z : (Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S),
      J.secondMomentSampleTarget μBar gBar MBar z
      ∂(J.coupledPairKernel p.1 p.2 :
        Measure ((Set.Icc (0 : ℝ) 1 × S) × (Set.Icc (0 : ℝ) 1 × S))) =
      J.momentControlStep μBar gBar MBar p :=
  rfl

end ApproximateControl

end JMDP

/-! ### Section 7: Concrete Tabular Benchmark Environments and Counterexamples -/

/-- Helper constructing a two-outcome `ProbabilityMeasure` putting mass `min p 1` on `x` and
`1 - min p 1` on `y`. -/
private def twoOutcomeKernel {α : Type*} [MeasurableSpace α]
    (p : ℝ≥0) (x y : α) : ProbabilityMeasure α :=
  let q : ℝ≥0∞ := min (p : ℝ≥0∞) 1
  ⟨(PMF.map (fun b ↦ if b then x else y)
    (PMF.ofFintype (α := Bool) (fun b ↦ if b then q else 1 - q)
      (by
        rw [Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true]
        exact add_tsub_cancel_of_le (min_le_right _ _)))).toMeasure,
    PMF.toMeasure.isProbabilityMeasure _⟩

private lemma integral_twoOutcomeKernel {α : Type*} [MeasurableSpace α]
    (p : ℝ≥0) (hp : (p : ℝ) ≤ 1) (x y : α) (f : α → ℝ) (hf : Measurable f) :
    ∫ z, f z ∂((twoOutcomeKernel p x y : ProbabilityMeasure α) : Measure α) =
      (p : ℝ) * f x + (1 - (p : ℝ)) * f y := by
  have hp_nn : p ≤ 1 := by exact_mod_cast hp
  have hq : min (p : ℝ≥0∞) 1 = (p : ℝ≥0∞) := min_eq_left (ENNReal.coe_le_coe.mpr hp_nn)
  simp only [twoOutcomeKernel, ProbabilityMeasure.coe_mk]
  rw [← PMF.toMeasure_map _ _ (measurable_of_countable _),
    integral_map (f := f) (measurable_of_countable _).aemeasurable hf.aestronglyMeasurable,
    integral_fintype _]
  · simp only [Fintype.sum_bool, Measure.real_def,
      PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
      PMF.ofFintype_apply, hq, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]
    have h1p : ((1 - (p : ℝ≥0∞)).toReal) = 1 - (p : ℝ) := by
      rw [← ENNReal.coe_one, ← ENNReal.coe_sub, ENNReal.coe_toReal, NNReal.coe_sub hp_nn,
        NNReal.coe_one]
    simp only [ENNReal.coe_toReal, h1p]
  · exact Integrable.of_finite

private lemma integral_twoOutcomeKernel_eval {ι α : Type*} [MeasurableSpace α]
    (p : ℝ≥0) (hp : (p : ℝ) ≤ 1) (x y : ι → α) (a : ι) (g : α → ℝ) (hg : Measurable g) :
    ∫ z : α, g z ∂((twoOutcomeKernel p x y : ProbabilityMeasure (ι → α)).toMeasure.map
      (fun ω ↦ ω a)) = (p : ℝ) * g (x a) + (1 - (p : ℝ)) * g (y a) := by
  rw [integral_map (f := g)
        (measurable_pi_apply (X := fun _ : ι ↦ α) a).aemeasurable hg.aestronglyMeasurable,
      integral_twoOutcomeKernel p hp x y (fun ω ↦ g (ω a))
        (hg.comp (measurable_pi_apply (X := fun _ : ι ↦ α) a))]

private lemma integral_twoOutcomeKernel_pair {ι α : Type*} [MeasurableSpace α]
    (p : ℝ≥0) (hp : (p : ℝ) ≤ 1) (x y : ι → α) (a₁ a₂ : ι) (g : α × α → ℝ) (hg : Measurable g) :
    ∫ z : α × α, g z ∂((twoOutcomeKernel p x y : ProbabilityMeasure (ι → α)).toMeasure.map
      (fun ω ↦ (ω a₁, ω a₂))) =
      (p : ℝ) * g (x a₁, x a₂) + (1 - (p : ℝ)) * g (y a₁, y a₂) := by
  rw [integral_map (f := g)
        ((measurable_pi_apply (X := fun _ : ι ↦ α) a₁).prodMk
          (measurable_pi_apply (X := fun _ : ι ↦ α) a₂)).aemeasurable
        hg.aestronglyMeasurable,
      integral_twoOutcomeKernel p hp x y (fun ω ↦ g (ω a₁, ω a₂))
        (hg.comp ((measurable_pi_apply (X := fun _ : ι ↦ α) a₁).prodMk
          (measurable_pi_apply (X := fun _ : ι ↦ α) a₂)))]

private lemma fin2_sup' (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  simp [huniv]

section ChainAndCounterexample

/-- Deterministic transition of the 6-state coupled-reward chain (`tmlr.tex:382`):
states `0..4` are nonterminal (action `0` advances by `1`, action `1` advances by `2`, clipped at
`5`), and state `5` is absorbing terminal. -/
def coupledChainNext (s : Fin 6) (a : Fin 2) : Fin 6 :=
  if s.1 < 5 then
    if a = 0 then ⟨min (s.1 + 1) 5, by omega⟩
    else ⟨min (s.1 + 2) 5, by omega⟩
  else ⟨5, by omega⟩

private def chainReward0 : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨by norm_num, by norm_num⟩⟩
private def chainReward1 : Set.Icc (0 : ℝ) 1 := ⟨1, ⟨by norm_num, by norm_num⟩⟩
private def chainReward02 : Set.Icc (0 : ℝ) 1 := ⟨1 / 5, ⟨by norm_num, by norm_num⟩⟩
private def chainReward08 : Set.Icc (0 : ℝ) 1 := ⟨4 / 5, ⟨by norm_num, by norm_num⟩⟩
private def chainReward01 : Set.Icc (0 : ℝ) 1 := ⟨1 / 10, ⟨by norm_num, by norm_num⟩⟩
private def chainReward05 : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩

private def coupledChainTableA (s : Fin 6) : Fin 2 → Set.Icc (0 : ℝ) 1 × Fin 6 :=
  fun a ↦ (if s.1 < 5 then (if a = 0 then chainReward1 else chainReward0) else chainReward0,
    coupledChainNext s a)

private def coupledChainTableB (s : Fin 6) : Fin 2 → Set.Icc (0 : ℝ) 1 × Fin 6 :=
  fun a ↦ (if s.1 < 5 then (if a = 0 then chainReward02 else chainReward08) else chainReward0,
    coupledChainNext s a)

/-- Coupled-reward chain JMDP (`tmlr.tex:380-398`) with states `Fin 6`, actions `Fin 2`,
discount $\gamma = 0.95$, and equiprobable shared reward tables $(1, 0)$ and $(0.2, 0.8)$ at
nonterminal states $\{0, \dots, 4\}$. -/
def coupledChainJMDP : JMDP (Fin 6) (Fin 2) where
  jointKernel s :=
    twoOutcomeKernel (1 / 2) (coupledChainTableA s) (coupledChainTableB s)
  discount := 19 / 20
  discount_pos := by norm_num
  discount_lt_one := by norm_num

/-- Mean rewards of `coupledChainJMDP`: at nonterminal states $s < 5$, $r(s, 0) = 0.6$ and
$r(s, 1) = 0.4$; at terminal state $5$, $r(5, 0) = r(5, 1) = 0$ (`tmlr.tex:382`). -/
lemma coupledChainJMDP_meanReward (s : Fin 6) (a : Fin 2) :
    coupledChainJMDP.toMDP.meanReward s a =
      if s.1 < 5 then (if a = 0 then 3 / 5 else 2 / 5) else 0 := by
  simp only [MDP.meanReward_def, JMDP.toMDP_kernel_coe, coupledChainJMDP]
  rw [integral_twoOutcomeKernel_eval _ (by norm_num) _ _ _
    (fun x : Set.Icc (0 : ℝ) 1 × Fin 6 ↦ (x.1 : ℝ))
    (measurable_subtype_coe.comp measurable_fst)]
  simp only [coupledChainTableA, coupledChainTableB, chainReward0, chainReward1,
    chainReward02, chainReward08, NNReal.coe_ofNat, NNReal.coe_div, NNReal.coe_one]
  split_ifs <;> norm_num

/-- Closed-form optimal action-value function $Q^*$ for `coupledChainJMDP`. -/
private def coupledChainQStar : Fin 6 × Fin 2 → ℝ
  | (⟨5, _⟩, _) => 0
  | (⟨4, _⟩, 0) => 3 / 5
  | (⟨4, _⟩, 1) => 2 / 5
  | (⟨3, _⟩, 0) => 3 / 5 + (19 / 20) * (3 / 5)
  | (⟨3, _⟩, 1) => 2 / 5
  | (⟨2, _⟩, 0) => 3 / 5 + (19 / 20) * (3 / 5 + (19 / 20) * (3 / 5))
  | (⟨2, _⟩, 1) => 2 / 5 + (19 / 20) * (3 / 5)
  | (⟨1, _⟩, 0) => 3 / 5 + (19 / 20) * (3 / 5 + (19 / 20) * (3 / 5 + (19 / 20) * (3 / 5)))
  | (⟨1, _⟩, 1) => 2 / 5 + (19 / 20) * (3 / 5 + (19 / 20) * (3 / 5))
  | (⟨0, _⟩, 0) =>
      3 / 5 + (19 / 20) * (3 / 5 + (19 / 20) * (3 / 5 + (19 / 20) * (3 / 5 + (19 / 20) * (3 / 5))))
  | (⟨0, _⟩, 1) =>
      2 / 5 + (19 / 20) * (3 / 5 + (19 / 20) * (3 / 5 + (19 / 20) * (3 / 5)))

private lemma coupledChainJMDP_qOpt_eq :
    coupledChainJMDP.toMDP.qOpt = coupledChainQStar := by
  symm
  refine coupledChainJMDP.toMDP.qOpt_unique ?_
  ext ⟨s, a⟩
  rw [MDP.bellmanQOp_def, coupledChainJMDP_meanReward]
  have hint : ∫ x : Set.Icc (0 : ℝ) 1 × Fin 6,
      Finset.univ.sup' Finset.univ_nonempty (fun b ↦ coupledChainQStar (x.2, b))
      ∂(coupledChainJMDP.toMDP.kernel s a : Measure _) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun b ↦ coupledChainQStar (coupledChainNext s a, b)) := by
    simp only [JMDP.toMDP_kernel_coe, coupledChainJMDP]
    have hmeas_sup : Measurable (fun x : Set.Icc (0 : ℝ) 1 × Fin 6 ↦
        Finset.univ.sup' Finset.univ_nonempty (fun b ↦ coupledChainQStar (x.2, b))) :=
      (measurable_of_countable (α := Fin 6) (fun s' : Fin 6 ↦
        Finset.univ.sup' Finset.univ_nonempty (fun b ↦ coupledChainQStar (s', b)))).comp
        measurable_snd
    rw [integral_twoOutcomeKernel_eval _ (by norm_num) _ _ _ _ hmeas_sup]
    simp only [coupledChainTableA, coupledChainTableB, NNReal.coe_one, NNReal.coe_div,
      NNReal.coe_ofNat]
    ring
  rw [hint]
  change _ + (19 / 20 : ℝ) * _ = _
  fin_cases s <;> fin_cases a <;>
    simp [coupledChainNext, coupledChainQStar, fin2_sup', max_def] <;> norm_num

/-- Action `0` is uniquely optimal at every nonterminal state $s \in \{0, \dots, 4\}$ of
`coupledChainJMDP` (`tmlr.tex:382`). -/
theorem coupledChainJMDP_nonterminal_unique_opt :
    ∀ s : Fin 6, s.1 < 5 → ∀ a : Fin 2, a ≠ 0 →
      coupledChainJMDP.toMDP.qOpt (s, a) < coupledChainJMDP.toMDP.qOpt (s, 0) := by
  rw [coupledChainJMDP_qOpt_eq]
  intro s hs a ha
  fin_cases s <;> fin_cases a <;> simp at hs ha
  all_goals simp [coupledChainQStar]; norm_num

private def strictChainTableA (s : Fin 6) : Fin 2 → Set.Icc (0 : ℝ) 1 × Fin 6 :=
  fun a ↦ (if s.1 < 5 then (if a = 0 then chainReward1 else chainReward0)
    else (if a = 0 then chainReward01 else chainReward0), coupledChainNext s a)

private def strictChainTableB (s : Fin 6) : Fin 2 → Set.Icc (0 : ℝ) 1 × Fin 6 :=
  fun a ↦ (if s.1 < 5 then (if a = 0 then chainReward02 else chainReward08)
    else (if a = 0 then chainReward01 else chainReward0), coupledChainNext s a)

/-- Strict-gap variant of the coupled-reward chain where absorbing state `5` also assigns
positive tie-breaking reward `0.1` to action `0`, ensuring a unique optimal action at *every*
state $s \in \{0, \dots, 5\}$. -/
def strictCoupledChainJMDP : JMDP (Fin 6) (Fin 2) where
  jointKernel s :=
    twoOutcomeKernel (1 / 2) (strictChainTableA s) (strictChainTableB s)
  discount := 19 / 20
  discount_pos := by norm_num
  discount_lt_one := by norm_num

/-- Mean rewards of `strictCoupledChainJMDP`. -/
lemma strictCoupledChainJMDP_meanReward (s : Fin 6) (a : Fin 2) :
    strictCoupledChainJMDP.toMDP.meanReward s a =
      if s.1 < 5 then (if a = 0 then 3 / 5 else 2 / 5) else (if a = 0 then 1 / 10 else 0) := by
  simp only [MDP.meanReward_def, JMDP.toMDP_kernel_coe, strictCoupledChainJMDP]
  rw [integral_twoOutcomeKernel_eval _ (by norm_num) _ _ _
    (fun x : Set.Icc (0 : ℝ) 1 × Fin 6 ↦ (x.1 : ℝ))
    (measurable_subtype_coe.comp measurable_fst)]
  simp only [strictChainTableA, strictChainTableB, chainReward0, chainReward1,
    chainReward02, chainReward08, chainReward01, NNReal.coe_ofNat, NNReal.coe_div,
    NNReal.coe_one]
  split_ifs <;> norm_num

/-- Closed-form optimal action-value function $Q^*$ for `strictCoupledChainJMDP`. -/
private def strictChainQStar : Fin 6 × Fin 2 → ℝ
  | (⟨5, _⟩, 0) => 2
  | (⟨5, _⟩, 1) => 19 / 10
  | (⟨4, _⟩, 0) => 3 / 5 + (19 / 20) * 2
  | (⟨4, _⟩, 1) => 2 / 5 + (19 / 20) * 2
  | (⟨3, _⟩, 0) => 3 / 5 + (19 / 20) * (3 / 5 + (19 / 20) * 2)
  | (⟨3, _⟩, 1) => 2 / 5 + (19 / 20) * 2
  | (⟨2, _⟩, 0) => 3 / 5 + (19 / 20) * (3 / 5 + (19 / 20) * (3 / 5 + (19 / 20) * 2))
  | (⟨2, _⟩, 1) => 2 / 5 + (19 / 20) * (3 / 5 + (19 / 20) * 2)
  | (⟨1, _⟩, 0) =>
      3 / 5 + (19 / 20) * (3 / 5 + (19 / 20) * (3 / 5 + (19 / 20) * (3 / 5 + (19 / 20) * 2)))
  | (⟨1, _⟩, 1) =>
      2 / 5 + (19 / 20) * (3 / 5 + (19 / 20) * (3 / 5 + (19 / 20) * 2))
  | (⟨0, _⟩, 0) =>
      3 / 5 + (19 / 20) *
        (3 / 5 + (19 / 20) * (3 / 5 + (19 / 20) * (3 / 5 + (19 / 20) * (3 / 5 + (19 / 20) * 2))))
  | (⟨0, _⟩, 1) =>
      2 / 5 + (19 / 20) * (3 / 5 + (19 / 20) * (3 / 5 + (19 / 20) * (3 / 5 + (19 / 20) * 2)))

private lemma strictCoupledChainJMDP_qOpt_eq :
    strictCoupledChainJMDP.toMDP.qOpt = strictChainQStar := by
  symm
  refine strictCoupledChainJMDP.toMDP.qOpt_unique ?_
  ext ⟨s, a⟩
  rw [MDP.bellmanQOp_def, strictCoupledChainJMDP_meanReward]
  have hint : ∫ x : Set.Icc (0 : ℝ) 1 × Fin 6,
      Finset.univ.sup' Finset.univ_nonempty (fun b ↦ strictChainQStar (x.2, b))
      ∂(strictCoupledChainJMDP.toMDP.kernel s a : Measure _) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun b ↦ strictChainQStar (coupledChainNext s a, b)) := by
    simp only [JMDP.toMDP_kernel_coe, strictCoupledChainJMDP]
    have hmeas_sup : Measurable (fun x : Set.Icc (0 : ℝ) 1 × Fin 6 ↦
        Finset.univ.sup' Finset.univ_nonempty (fun b ↦ strictChainQStar (x.2, b))) :=
      (measurable_of_countable (α := Fin 6) (fun s' : Fin 6 ↦
        Finset.univ.sup' Finset.univ_nonempty (fun b ↦ strictChainQStar (s', b)))).comp
        measurable_snd
    rw [integral_twoOutcomeKernel_eval _ (by norm_num) _ _ _ _ hmeas_sup]
    simp only [strictChainTableA, strictChainTableB, NNReal.coe_one, NNReal.coe_div,
      NNReal.coe_ofNat]
    ring
  rw [hint]
  change _ + (19 / 20 : ℝ) * _ = _
  fin_cases s <;> fin_cases a <;>
    simp [coupledChainNext, strictChainQStar, fin2_sup', max_def] <;> norm_num

/-- Joint non-vacuity witness: `strictCoupledChainJMDP` satisfies BOTH Condition 1
(unique optimal policy $\pi^*(s) = 0$) and Condition 2 (common second-moment fixed point
across optimal selectors). -/
theorem strictCoupledChainJMDP_satisfies_conditions :
    strictCoupledChainJMDP.toMDP.HasUniqueOptimalPolicy ∧
      strictCoupledChainJMDP.HasCommonOptimalSecondMoment := by
  have huniq_witness : ∀ s : Fin 6, ∀ a : Fin 2, a ≠ 0 →
      strictCoupledChainJMDP.toMDP.qOpt (s, a) < strictCoupledChainJMDP.toMDP.qOpt (s, 0) := by
    rw [strictCoupledChainJMDP_qOpt_eq]
    intro s a ha
    fin_cases s <;> fin_cases a <;> simp at ha
    all_goals simp [strictChainQStar]; norm_num
  refine ⟨⟨fun _ ↦ 0, huniq_witness⟩, ?_⟩
  intro σ σ' hσ hσ'
  have h1 := strictCoupledChainJMDP.toMDP.eq_of_isOptimalSelector_of_uniqueOptimalPolicy
    huniq_witness hσ
  have h2 := strictCoupledChainJMDP.toMDP.eq_of_isOptimalSelector_of_uniqueOptimalPolicy
    huniq_witness hσ'
  rw [h1, h2]

private def tieTableA (s : Fin 2) : Fin 2 → Set.Icc (0 : ℝ) 1 × Fin 2 :=
  fun a ↦ if s = 0 then (chainReward0, 1)
    else (if a = 0 then chainReward0 else chainReward05, 1)

private def tieTableB (s : Fin 2) : Fin 2 → Set.Icc (0 : ℝ) 1 × Fin 2 :=
  fun a ↦ if s = 0 then (chainReward0, 1)
    else (if a = 0 then chainReward1 else chainReward05, 1)

/-- Two-state optimal-tie counterexample (`tmlr.tex:384-391`, normalized into $[0, 1]$ by $1/2$):
state `0` transitions to choice state `1` with reward `0`; at state `1`, equiprobable outcome
tables give action-`0` rewards `0` and `1` while action `1` always gives `1/2`. -/
def tieOscillationJMDP : JMDP (Fin 2) (Fin 2) where
  jointKernel s :=
    twoOutcomeKernel (1 / 2) (tieTableA s) (tieTableB s)
  discount := 19 / 20
  discount_pos := by norm_num
  discount_lt_one := by norm_num

/-- Closed-form optimal action-value function $Q^*$ for `tieOscillationJMDP`: both actions at
choice state `1` have identical mean value $10$, creating an optimal tie. -/
lemma tieOscillationJMDP_qOpt (sa : Fin 2 × Fin 2) :
    tieOscillationJMDP.toMDP.qOpt sa = if sa.1 = 0 then 19 / 2 else 10 := by
  have hfix : tieOscillationJMDP.toMDP.bellmanQOp
      (fun p : Fin 2 × Fin 2 ↦ if p.1 = 0 then 19 / 2 else 10) =
      (fun p : Fin 2 × Fin 2 ↦ if p.1 = 0 then 19 / 2 else 10) := by
    ext ⟨s, a⟩
    have hk : (tieOscillationJMDP.toMDP.kernel s a : Measure (Set.Icc (0 : ℝ) 1 × Fin 2)) =
        (twoOutcomeKernel (1 / 2) (tieTableA s) (tieTableB s) :
          ProbabilityMeasure _).toMeasure.map (fun ω ↦ ω a) := rfl
    rw [MDP.bellmanQOp_def, MDP.meanReward_def, hk]
    have hmeas_sup : Measurable (fun x : Set.Icc (0 : ℝ) 1 × Fin 2 ↦
        Finset.univ.sup' Finset.univ_nonempty
          (fun _ : Fin 2 ↦ if x.2 = 0 then (19 / 2 : ℝ) else 10)) :=
      (measurable_of_countable (α := Fin 2) (fun s' : Fin 2 ↦
        Finset.univ.sup' Finset.univ_nonempty
          (fun _ : Fin 2 ↦ if s' = 0 then (19 / 2 : ℝ) else 10))).comp
        measurable_snd
    rw [integral_twoOutcomeKernel_eval _ (by norm_num) _ _ _
          (fun x : Set.Icc (0 : ℝ) 1 × Fin 2 ↦ (x.1 : ℝ))
          (measurable_subtype_coe.comp measurable_fst),
        integral_twoOutcomeKernel_eval _ (by norm_num) _ _ _ _ hmeas_sup]
    change _ + (19 / 20 : ℝ) * _ = _
    fin_cases s <;> fin_cases a <;>
      simp [tieTableA, tieTableB, chainReward0, chainReward1, chainReward05] <;>
      norm_num
  exact congr_fun (tieOscillationJMDP.toMDP.qOpt_unique hfix).symm sa

/-- Failure of Condition 2 in `tieOscillationJMDP`: the constant optimal
selectors $\sigma_0 \equiv 0$ and $\sigma_1 \equiv 1$ have distinct second-moment fixed points
($M^{\sigma_0}(1, 0, 1, 0) \ne M^{\sigma_1}(1, 1, 1, 1)$), illustrating why optimal ties can
prevent second-moment convergence (`tmlr.tex:345`, `384`). -/
theorem tieOscillationJMDP_not_commonOptimalSecondMoment :
    ¬ tieOscillationJMDP.HasCommonOptimalSecondMoment := by
  intro hcommon
  have hopt0 : tieOscillationJMDP.toMDP.IsOptimalSelector (fun _ : Fin 2 ↦ (0 : Fin 2)) := by
    intro s b; rw [tieOscillationJMDP_qOpt, tieOscillationJMDP_qOpt]
  have hopt1 : tieOscillationJMDP.toMDP.IsOptimalSelector (fun _ : Fin 2 ↦ (1 : Fin 2)) := by
    intro s b; rw [tieOscillationJMDP_qOpt, tieOscillationJMDP_qOpt]
  have hmeas_z (σ : Fin 2 → Fin 2) (M : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ℝ) :
      Measurable (fun z : (Set.Icc (0 : ℝ) 1 × Fin 2) × (Set.Icc (0 : ℝ) 1 × Fin 2) ↦
        ((z.1.1 : ℝ) * (z.2.1 : ℝ) +
          (19 / 20 : ℝ) * (z.1.1 : ℝ) *
            tieOscillationJMDP.toMDP.qOpt (z.2.2, σ z.2.2) +
          (19 / 20 : ℝ) * (z.2.1 : ℝ) *
            tieOscillationJMDP.toMDP.qOpt (z.1.2, σ z.1.2) +
          (19 / 20 : ℝ) ^ 2 * M ((z.1.2, σ z.1.2), (z.2.2, σ z.2.2)))) := by
    have hz1r : Measurable (fun z : (Set.Icc (0 : ℝ) 1 × Fin 2) × (Set.Icc (0 : ℝ) 1 × Fin 2) ↦
        (z.1.1 : ℝ)) := measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)
    have hz2r : Measurable (fun z : (Set.Icc (0 : ℝ) 1 × Fin 2) × (Set.Icc (0 : ℝ) 1 × Fin 2) ↦
        (z.2.1 : ℝ)) := measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)
    have hz1s : Measurable (fun z : (Set.Icc (0 : ℝ) 1 × Fin 2) × (Set.Icc (0 : ℝ) 1 × Fin 2) ↦
        z.1.2) := measurable_snd.comp measurable_fst
    have hz2s : Measurable (fun z : (Set.Icc (0 : ℝ) 1 × Fin 2) × (Set.Icc (0 : ℝ) 1 × Fin 2) ↦
        z.2.2) := measurable_snd.comp measurable_snd
    have hq1 : Measurable (fun z : (Set.Icc (0 : ℝ) 1 × Fin 2) × (Set.Icc (0 : ℝ) 1 × Fin 2) ↦
        tieOscillationJMDP.toMDP.qOpt (z.1.2, σ z.1.2)) :=
      (measurable_of_countable (α := Fin 2) (fun s' : Fin 2 ↦
        tieOscillationJMDP.toMDP.qOpt (s', σ s'))).comp hz1s
    have hq2 : Measurable (fun z : (Set.Icc (0 : ℝ) 1 × Fin 2) × (Set.Icc (0 : ℝ) 1 × Fin 2) ↦
        tieOscillationJMDP.toMDP.qOpt (z.2.2, σ z.2.2)) :=
      (measurable_of_countable (α := Fin 2) (fun s' : Fin 2 ↦
        tieOscillationJMDP.toMDP.qOpt (s', σ s'))).comp hz2s
    have hm12 : Measurable (fun z : (Set.Icc (0 : ℝ) 1 × Fin 2) × (Set.Icc (0 : ℝ) 1 × Fin 2) ↦
        M ((z.1.2, σ z.1.2), (z.2.2, σ z.2.2))) :=
      (measurable_of_countable (α := Fin 2 × Fin 2) (fun p : Fin 2 × Fin 2 ↦
        M ((p.1, σ p.1), (p.2, σ p.2)))).comp (hz1s.prodMk hz2s)
    fun_prop
  have hk_pair (a₁ a₂ : Fin 2) :
      (tieOscillationJMDP.coupledPairKernel (1, a₁) (1, a₂) :
        Measure ((Set.Icc (0 : ℝ) 1 × Fin 2) × (Set.Icc (0 : ℝ) 1 × Fin 2))) =
        (twoOutcomeKernel (1 / 2) (tieTableA 1) (tieTableB 1) :
          ProbabilityMeasure _).toMeasure.map (fun ω ↦ (ω a₁, ω a₂)) :=
    tieOscillationJMDP.coupledPairKernel_eq_of_eq rfl
  have hdisc : tieOscillationJMDP.discount = 19 / 20 := rfl
  have h0_eq : tieOscillationJMDP.optimalSelectorMoment (fun _ : Fin 2 ↦ (0 : Fin 2))
      ((1, 0), (1, 0)) =
      (1 / 2 : ℝ) + 2 * (19 / 20) * (1 / 2) * 10 + (19 / 20) ^ 2 *
        tieOscillationJMDP.optimalSelectorMoment (fun _ : Fin 2 ↦ (0 : Fin 2))
          ((1, 0), (1, 0)) := by
    have hfp := congr_fun
      (tieOscillationJMDP.optimalSelectorMomentOp_optimalSelectorMoment
        (fun _ : Fin 2 ↦ (0 : Fin 2)))
      ((1, 0), (1, 0))
    rw [JMDP.optimalSelectorMomentOp_def, hk_pair 0 0, hdisc] at hfp
    rw [integral_twoOutcomeKernel_pair (g := fun z :
          (Set.Icc (0 : ℝ) 1 × Fin 2) × (Set.Icc (0 : ℝ) 1 × Fin 2) ↦
          (z.1.1 : ℝ) * (z.2.1 : ℝ) +
            (19 / 20 : ℝ) * (z.1.1 : ℝ) * tieOscillationJMDP.toMDP.qOpt (z.2.2, (0 : Fin 2)) +
            (19 / 20 : ℝ) * (z.2.1 : ℝ) * tieOscillationJMDP.toMDP.qOpt (z.1.2, (0 : Fin 2)) +
            (19 / 20 : ℝ) ^ 2 *
              tieOscillationJMDP.optimalSelectorMoment (fun _ : Fin 2 ↦ (0 : Fin 2))
                ((z.1.2, 0), (z.2.2, 0)))
        _ (by norm_num) _ _ _ _
        (hmeas_z (fun _ : Fin 2 ↦ (0 : Fin 2))
          (tieOscillationJMDP.optimalSelectorMoment (fun _ : Fin 2 ↦ (0 : Fin 2))))] at hfp
    simp [tieTableA, tieTableB, chainReward0, chainReward1, tieOscillationJMDP_qOpt] at hfp
    linarith
  have h1_eq : tieOscillationJMDP.optimalSelectorMoment (fun _ : Fin 2 ↦ (1 : Fin 2))
      ((1, 0), (1, 0)) =
      (1 / 2 : ℝ) + 2 * (19 / 20) * (1 / 2) * 10 + (19 / 20) ^ 2 *
        tieOscillationJMDP.optimalSelectorMoment (fun _ : Fin 2 ↦ (1 : Fin 2))
          ((1, 1), (1, 1)) := by
    have hfp := congr_fun
      (tieOscillationJMDP.optimalSelectorMomentOp_optimalSelectorMoment
        (fun _ : Fin 2 ↦ (1 : Fin 2)))
      ((1, 0), (1, 0))
    rw [JMDP.optimalSelectorMomentOp_def, hk_pair 0 0, hdisc] at hfp
    rw [integral_twoOutcomeKernel_pair (g := fun z :
          (Set.Icc (0 : ℝ) 1 × Fin 2) × (Set.Icc (0 : ℝ) 1 × Fin 2) ↦
          (z.1.1 : ℝ) * (z.2.1 : ℝ) +
            (19 / 20 : ℝ) * (z.1.1 : ℝ) * tieOscillationJMDP.toMDP.qOpt (z.2.2, (1 : Fin 2)) +
            (19 / 20 : ℝ) * (z.2.1 : ℝ) * tieOscillationJMDP.toMDP.qOpt (z.1.2, (1 : Fin 2)) +
            (19 / 20 : ℝ) ^ 2 *
              tieOscillationJMDP.optimalSelectorMoment (fun _ : Fin 2 ↦ (1 : Fin 2))
                ((z.1.2, 1), (z.2.2, 1)))
        _ (by norm_num) _ _ _ _
        (hmeas_z (fun _ : Fin 2 ↦ (1 : Fin 2))
          (tieOscillationJMDP.optimalSelectorMoment (fun _ : Fin 2 ↦ (1 : Fin 2))))] at hfp
    simp [tieTableA, tieTableB, chainReward0, chainReward1, tieOscillationJMDP_qOpt] at hfp
    linarith
  have h1_diag : tieOscillationJMDP.optimalSelectorMoment (fun _ : Fin 2 ↦ (1 : Fin 2))
      ((1, 1), (1, 1)) =
      (1 / 4 : ℝ) + 2 * (19 / 20) * (1 / 2) * 10 + (19 / 20) ^ 2 *
        tieOscillationJMDP.optimalSelectorMoment (fun _ : Fin 2 ↦ (1 : Fin 2))
          ((1, 1), (1, 1)) := by
    have hfp := congr_fun
      (tieOscillationJMDP.optimalSelectorMomentOp_optimalSelectorMoment
        (fun _ : Fin 2 ↦ (1 : Fin 2)))
      ((1, 1), (1, 1))
    rw [JMDP.optimalSelectorMomentOp_def, hk_pair 1 1, hdisc] at hfp
    rw [integral_twoOutcomeKernel_pair (g := fun z :
          (Set.Icc (0 : ℝ) 1 × Fin 2) × (Set.Icc (0 : ℝ) 1 × Fin 2) ↦
          (z.1.1 : ℝ) * (z.2.1 : ℝ) +
            (19 / 20 : ℝ) * (z.1.1 : ℝ) * tieOscillationJMDP.toMDP.qOpt (z.2.2, (1 : Fin 2)) +
            (19 / 20 : ℝ) * (z.2.1 : ℝ) * tieOscillationJMDP.toMDP.qOpt (z.1.2, (1 : Fin 2)) +
            (19 / 20 : ℝ) ^ 2 *
              tieOscillationJMDP.optimalSelectorMoment (fun _ : Fin 2 ↦ (1 : Fin 2))
                ((z.1.2, 1), (z.2.2, 1)))
        _ (by norm_num) _ _ _ _
        (hmeas_z (fun _ : Fin 2 ↦ (1 : Fin 2))
          (tieOscillationJMDP.optimalSelectorMoment (fun _ : Fin 2 ↦ (1 : Fin 2))))] at hfp
    simp [tieTableA, tieTableB, chainReward05, tieOscillationJMDP_qOpt] at hfp
    linarith
  have heq := congr_fun (hcommon _ _ hopt0 hopt1) ((1, 0), (1, 0))
  linarith

end ChainAndCounterexample

/-! ### Section 7.2: $5 \times 5$ Stochastic Windy Gridworld -/

section WindyGridworld

/-- Clipped grid transition on `Fin 5 × Fin 5` (`tmlr.tex:402`): `(4, 4)` is the absorbing
lower-right goal; actions `0, 1, 2, 3` move up, down, left, right, and a shared gust shifts
every successor one column left. -/
def windyGridStep (s : Fin 5 × Fin 5) (a : Fin 4) (gust : Bool) : Fin 5 × Fin 5 :=
  if s = (4, 4) then (4, 4)
  else
    let r : ℕ := match a with
      | 0 => s.1.1 - 1
      | 1 => min (s.1.1 + 1) 4
      | _ => s.1.1
    let c0 : ℕ := match a with
      | 2 => s.2.1 - 1
      | 3 => min (s.2.1 + 1) 4
      | _ => s.2.1
    let c : ℕ := if gust then c0 - 1 else c0
    (⟨r, by
        dsimp only [r]
        fin_cases a
        · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.1.2
        · exact Nat.lt_succ_of_le (Nat.min_le_right _ _)
        · exact s.1.2
        · exact s.1.2⟩,
      ⟨c, by
        dsimp only [c, c0]
        fin_cases a <;> split_ifs <;> simp <;> omega⟩)

private def windyGridTable (s : Fin 5 × Fin 5) (gust : Bool) :
    Fin 4 → Set.Icc (0 : ℝ) 1 × (Fin 5 × Fin 5) :=
  fun a ↦
    let s' := windyGridStep s a gust
    (if s ≠ (4, 4) ∧ s' = (4, 4) then chainReward1 else chainReward0, s')

/-- The $5 \times 5$ windy gridworld JMDP (`tmlr.tex:400-411`) with $\gamma = 0.95$, probability
$0.75$ normal movement, probability $0.25$ shared leftward gust, and reward $1$ upon entering
goal `(4, 4)`. -/
def windyGridJMDP : JMDP (Fin 5 × Fin 5) (Fin 4) where
  jointKernel s :=
    twoOutcomeKernel (1 / 4) (windyGridTable s true) (windyGridTable s false)
  discount := 19 / 20
  discount_pos := by norm_num
  discount_lt_one := by norm_num

end WindyGridworld

/-! ### Section 7.3: Anti-Correlated Route-Choice Environment (Equation 42) -/

section RouteChoice

/-- Coupled reward vector $(R^{\mathrm{safe}}, R^{\mathrm{left}}, R^{\mathrm{right}})$ across
the four wind-table realizations (`tmlr.tex:415`):
- `0`: $(1, 8, -4)$ with probability $0.40$;
- `1`: $(1, -4, 8)$ with probability $0.40$;
- `2`: $(1, 8, 8)$ with probability $0.10$;
- `3`: $(1, 0, 0)$ with probability $0.10$. -/
def routeRewardVec : Fin 4 → Fin 3 → ℝ
  | 0, 0 => 1 | 0, 1 => 8  | 0, 2 => -4
  | 1, 0 => 1 | 1, 1 => -4 | 1, 2 => 8
  | 2, 0 => 1 | 2, 1 => 8  | 2, 2 => 8
  | 3, 0 => 1 | 3, 1 => 0  | 3, 2 => 0

/-- Outcome table probabilities $(0.40, 0.40, 0.10, 0.10)$ (`tmlr.tex:415`). -/
def routeProb : Fin 4 → ℝ
  | 0 => 2 / 5
  | 1 => 2 / 5
  | 2 => 1 / 10
  | 3 => 1 / 10

/-- Mean route return $\mu_a = \mathbb{E}[Z_a]$ (`tmlr.tex:419`). -/
def routeMean (a : Fin 3) : ℝ :=
  ∑ ω : Fin 4, routeProb ω * routeRewardVec ω a

/-- Cross-action covariance matrix $C_{ab} = \mathrm{Cov}(Z_a, Z_b)$ (`tmlr.tex:419`). -/
def routeCov (a b : Fin 3) : ℝ :=
  ∑ ω : Fin 4, routeProb ω * (routeRewardVec ω a - routeMean a) * (routeRewardVec ω b - routeMean b)

/-- Diagonal-baseline covariance matrix setting $C_{ab} = 0$ for $a \ne b$ (`tmlr.tex:423`). -/
def routeCovDiag (a b : Fin 3) : ℝ :=
  if a = b then routeCov a b else 0

/-- Mean-risk Markowitz portfolio objective (Equation 42, `tmlr.tex:417`):
$$w^\top \mu - \beta \sqrt{w^\top C w}.$$ -/
def routeMarkowitzObj (C : Fin 3 → Fin 3 → ℝ) (β : ℝ) (w : Fin 3 → ℝ) : ℝ :=
  (∑ a : Fin 3, w a * routeMean a) -
    β * Real.sqrt (∑ a : Fin 3, ∑ b : Fin 3, w a * w b * C a b)

/-- Equal allocation $w = (0, 1/2, 1/2)$ between the two anti-correlated ridge routes
(`tmlr.tex:423`). -/
def equalRidgeWeights : Fin 3 → ℝ
  | 0 => 0
  | 1 => 1 / 2
  | 2 => 1 / 2

/-- Pure safe-route allocation $w = (1, 0, 0)$. -/
def pureSafeWeights : Fin 3 → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => 0

/-- Exact route means: $\mu = (1, 2.4, 2.4)$. -/
lemma routeMean_values :
    routeMean 0 = 1 ∧ routeMean 1 = 12 / 5 ∧ routeMean 2 = 12 / 5 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [routeMean, Fin.sum_univ_four, routeProb, routeRewardVec] <;> norm_num

/-- Exact route covariance matrix entries: safe route has zero variance and covariance; the ridge
routes have exact marginal variance $816/25 = 32.64$ and negative cross-covariance
$-624/25 = -24.96$ (`tmlr.tex:415`). -/
lemma routeCov_values :
    routeCov 0 0 = 0 ∧ routeCov 0 1 = 0 ∧ routeCov 0 2 = 0 ∧
    routeCov 1 1 = 816 / 25 ∧ routeCov 2 2 = 816 / 25 ∧ routeCov 1 2 = -624 / 25 := by
  have hm := routeMean_values
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [routeCov, hm.1, hm.2.1, hm.2.2, Fin.sum_univ_four, routeProb, routeRewardVec] <;>
    norm_num

/-- Equal ridge allocation $w = (0, 1/2, 1/2)$ eliminates catastrophic negative returns
($w^\top Z(\omega) \ge 0$ in every wind table $\omega$, `tmlr.tex:423`), whereas either single
ridge route suffers $-4 < 0$ with probability $0.40$. -/
theorem equalRidgeWeights_catastrophe_free :
    ∀ ω : Fin 4, 0 ≤ ∑ a : Fin 3, equalRidgeWeights a * routeRewardVec ω a := by
  intro ω
  fin_cases ω <;>
    simp [equalRidgeWeights, Fin.sum_univ_three, routeRewardVec] <;> norm_num

/-- Because $\mathrm{Cov}(Z_{\mathrm{left}}, Z_{\mathrm{right}}) = -24.96 < 0$, the exact portfolio
variance under $w = (0, 1/2, 1/2)$ is $96/25 = 3.84$, strictly smaller than the diagonal
baseline's $408/25 = 16.32$, yielding a strictly higher Markowitz objective at $\beta = 0.5$
(`tmlr.tex:423`). -/
theorem equalRidgeWeights_markowitz_superior :
    (∑ a : Fin 3, ∑ b : Fin 3, equalRidgeWeights a * equalRidgeWeights b * routeCov a b) =
      96 / 25 ∧
    (∑ a : Fin 3, ∑ b : Fin 3, equalRidgeWeights a * equalRidgeWeights b * routeCovDiag a b) =
      408 / 25 ∧
    routeMarkowitzObj routeCovDiag (1 / 2) equalRidgeWeights <
      routeMarkowitzObj routeCov (1 / 2) equalRidgeWeights ∧
    routeMarkowitzObj routeCov (1 / 2) pureSafeWeights <
      routeMarkowitzObj routeCov (1 / 2) equalRidgeWeights := by
  have hm := routeMean_values
  have hc := routeCov_values
  have hc21 : routeCov 2 1 = -624 / 25 := by
    rw [← hc.2.2.2.2.2]
    simp only [routeCov]
    congr 1
    ext ω
    ring
  have hv_true :
      (∑ a : Fin 3, ∑ b : Fin 3, equalRidgeWeights a * equalRidgeWeights b * routeCov a b) =
        96 / 25 := by
    simp [equalRidgeWeights, Fin.sum_univ_three, hc.2.2.2.1, hc.2.2.2.2.1,
      hc.2.2.2.2.2, hc21]
    norm_num
  have hv_diag :
      (∑ a : Fin 3, ∑ b : Fin 3, equalRidgeWeights a * equalRidgeWeights b * routeCovDiag a b) =
        408 / 25 := by
    simp [equalRidgeWeights, routeCovDiag, Fin.sum_univ_three, hc.2.2.2.1, hc.2.2.2.2.1]
    norm_num
  have hobj_true : routeMarkowitzObj routeCov (1 / 2) equalRidgeWeights =
      12 / 5 - (1 / 2) * Real.sqrt (96 / 25) := by
    rw [routeMarkowitzObj, hv_true]
    simp [equalRidgeWeights, Fin.sum_univ_three, hm.2.1, hm.2.2]
    ring
  have hobj_diag : routeMarkowitzObj routeCovDiag (1 / 2) equalRidgeWeights =
      12 / 5 - (1 / 2) * Real.sqrt (408 / 25) := by
    rw [routeMarkowitzObj, hv_diag]
    simp [equalRidgeWeights, Fin.sum_univ_three, hm.2.1, hm.2.2]
    ring
  have hobj_safe : routeMarkowitzObj routeCov (1 / 2) pureSafeWeights = 1 := by
    simp [routeMarkowitzObj, pureSafeWeights, Fin.sum_univ_three, hm.1, hc.1]
  have hsqrt1 : Real.sqrt (96 / 25) < Real.sqrt (408 / 25) :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt2 : Real.sqrt (96 / 25) < 14 / 5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨hv_true, hv_diag, ?_, ?_⟩
  · linarith
  · linarith

end RouteChoice

/-! ### Section 7.4: Coupled Inverted Pendulum and Energy Distance -/

section ContinuousPendulum

/-- Continuous-state coupled inverted pendulum one-step transition and reward
$(\vartheta, \omega, a, \epsilon) \mapsto (\vartheta', \omega', r)$ (`tmlr.tex:437-438`). -/
def pendulumStep (ϑ ω a ε : ℝ) : ℝ × ℝ × ℝ :=
  let ω' := (18 / 25) * ω + (3 / 10) * a + (9 / 50) * ε - (1 / 10) * ϑ
  let ϑ' := ϑ + ω'
  let r := (3 / 4) - (9 / 50) * ϑ ^ 2 - (3 / 50) * ω ^ 2 - (7 / 200) * a ^ 2 +
    (3 / 4) * a * ε - (1 / 10) * ε ^ 2
  (ϑ', ω', r)

/-- Fixed threshold stabilizer policy (`tmlr.tex:441`): chooses force $-1$ when
$\vartheta + 0.65\omega > 0.18$, $+1$ when $\vartheta + 0.65\omega < -0.18$, and $0$ otherwise. -/
def pendulumStabilizer (ϑ ω : ℝ) : ℝ :=
  if ϑ + (13 / 20) * ω > 9 / 50 then -1
  else if ϑ + (13 / 20) * ω < -(9 / 50) then 1
  else 0

/-- Energy distance $\mathcal{E}(P, Q) = 2\mathbb{E}\|X - Y\| - \mathbb{E}\|X - X'\| -
\mathbb{E}\|Y - Y'\|$ between two probability measures on a normed space (`tmlr.tex:445`,
Székely & Rizzo 2013). -/
def energyDistance {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (P Q : ProbabilityMeasure E) : ℝ :=
  2 * (∫ z : E × E, ‖z.1 - z.2‖ ∂((P : Measure E).prod (Q : Measure E))) -
    (∫ z : E × E, ‖z.1 - z.2‖ ∂((P : Measure E).prod (P : Measure E))) -
    (∫ z : E × E, ‖z.1 - z.2‖ ∂((Q : Measure E).prod (Q : Measure E)))

/-- The energy distance $\mathcal{E}(P, P)$ vanishes for every distribution $P$
(`tmlr.tex:447`). -/
@[simp] lemma energyDistance_self {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (P : ProbabilityMeasure E) :
    energyDistance P P = 0 := by
  simp [energyDistance]
  ring

/-- Symmetry of the energy distance: $\mathcal{E}(P, Q) = \mathcal{E}(Q, P)$. -/
lemma energyDistance_comm {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [SecondCountableTopology E] [BorelSpace E]
    (P Q : ProbabilityMeasure E) :
    energyDistance P Q = energyDistance Q P := by
  have hswap : (∫ z : E × E, ‖z.1 - z.2‖ ∂((P : Measure E).prod (Q : Measure E))) =
      ∫ z : E × E, ‖z.1 - z.2‖ ∂((Q : Measure E).prod (P : Measure E)) := by
    rw [← Measure.prod_swap, integral_map (f := fun z : E × E ↦ ‖z.1 - z.2‖)
      measurable_swap.aemeasurable
      (continuous_fst.sub continuous_snd).norm.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp [norm_sub_rev]
  rw [energyDistance, energyDistance, hswap]
  ring

end ContinuousPendulum

end Papers.arxiv_2608_22765

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, "Optimal Privacy-Utility Trade-Offs in LDP: Functional and Geometric Perspectives",
   arXiv:2605.02319 (v2), https://arxiv.org/abs/2605.02319. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2605_02319.Defs
public import Papers.arxiv_2605_02319.FunctionalRisks
public import Papers.arxiv_2605_02319.GroupInvariantPUT

import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Privacy-Preserving Hypothesis Testing (Smoothed Point-Mass Model)

Formalization of Section IV-A (`\label{sec:priv_HT}`) of `arXiv:2605.02319v2`:
the $m$-ary hypothesis testing scenario ($m \ge 2$) on $\Theta = \mathcal{X} = \mathcal{A} =
\mathrm{Fin}\ m$ with smoothed point-mass distributions $(P_{X|\vartheta})_{x, \theta} =
\frac{1 - \gamma}{m} + \gamma \delta_{x, \theta}$ ($\gamma \in (0, 1]$), zero-one loss, and
uniform prior $\lambda = \mathrm{Unif}(\mathcal{X})$; symmetry under $\mathrm{Sym}(\mathcal{X})$;
exact Bayesian risk of the $k$-subset selection channel and optimality of the subset-uniform rule;
closed-form optimal Bayesian PUT attained at $k = 1$; and equality with the minimax PUT via the
equalizer rule.

## Main declarations

- `Papers.«arxiv-2605.02319».smoothedPointMassModel`,
  `Papers.«arxiv-2605.02319».zeroOneLoss`,
  `Papers.«arxiv-2605.02319».hypothesisTestingScenario`,
  `Papers.«arxiv-2605.02319».uniformFinPrior`: smoothed point-mass hypothesis testing scenario and
  uniform prior.
- `Papers.«arxiv-2605.02319».hypothesisTestingScenario_isGInvariant`,
  `Papers.«arxiv-2605.02319».uniformFinPrior_isGInvariantPrior`: $\mathrm{Sym}(\mathrm{Fin}\ m)$
  invariance.
- `Papers.«arxiv-2605.02319».subsetUniformRule`,
  `Papers.«arxiv-2605.02319».optBayesRisk_subsetSelectionChannel`,
  `Papers.«arxiv-2605.02319».hypothesisTestingScenario_putBayes`,
  `Papers.«arxiv-2605.02319».hypothesisTestingScenario_isOptimalBayesLDPChannel_one`: exact
  Bayesian risk and closed-form optimal Bayesian PUT attained at $k = 1$.
- `Papers.«arxiv-2605.02319».optMinimaxRisk_subsetSelectionChannel`,
  `Papers.«arxiv-2605.02319».hypothesisTestingScenario_putMinimax_eq_putBayes`,
  `Papers.«arxiv-2605.02319».hypothesisTestingScenario_putMinimax`,
  `Papers.«arxiv-2605.02319».hypothesisTestingScenario_isOptimalMinimaxLDPChannel_one`:
  equalizer rule and closed-form optimal minimax PUT.

## Source correspondence

From `2611_main_single.tex` (`arXiv:2605.02319v2`), Section IV-A
(`\label{sec:priv_HT}`):

- Model, loss, prior, and $\mathrm{Sym}(\mathrm{Fin}\ m)$ invariance:
  `smoothedPointMassModel`, `zeroOneLoss`, `hypothesisTestingScenario`, `uniformFinPrior`,
  `hypothesisTestingScenario_isGInvariant`, `uniformFinPrior_isGInvariantPrior`.
- Subset-selection Bayesian risk and $\mathrm{PUT}_{\mathrm{B}}$: `subsetUniformRule`,
  `optBayesRisk_subsetSelectionChannel`, `hypothesisTestingRisk_mono_k`,
  `hypothesisTestingScenario_putBayes`, `hypothesisTestingScenario_isOptimalBayesLDPChannel_one`.
- Frequentist risk constancy, equalizer rule, and $\mathrm{PUT}_{\mathrm{M}}$
  (`\label{eq:PUT_B_eq_PUT_M_1}`–`\label{eq:PUT_B_eq_PUT_M_2}`):
  `hypothesisTestingScenario_risk_subsetUniformRule_eq_choose`,
  `hypothesisTestingScenario_risk_subsetUniformRule_const`, `optMinimaxRisk_subsetSelectionChannel`,
  `hypothesisTestingScenario_putMinimax_eq_putBayes`, `hypothesisTestingScenario_putMinimax`,
  `hypothesisTestingScenario_isOptimalMinimaxLDPChannel_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_02319

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix

/-! ### 1. Smoothed point-mass model, zero-one loss, uniform prior, and `DecisionScenario` -/

/-- Smoothed point-mass likelihood model
$(P_{X|\vartheta})_{x, \theta} = \frac{1 - \gamma}{m} + \gamma \delta_{x, \theta}$ on
$\Theta = \mathcal{X} = \mathrm{Fin}\ m$. -/
noncomputable def smoothedPointMassModel (m : ℕ) (γ : ℝ) (θ x : Fin m) : ℝ :=
  (1 - γ) / (m : ℝ) + if x = θ then γ else 0

theorem smoothedPointMassModel_def (m : ℕ) (γ : ℝ) (θ x : Fin m) :
    smoothedPointMassModel m γ θ x = (1 - γ) / (m : ℝ) + if x = θ then γ else 0 := by rfl

@[simp, grind =] theorem smoothedPointMassModel_apply (m : ℕ) (γ : ℝ) (θ x : Fin m) :
    smoothedPointMassModel m γ θ x = (1 - γ) / (m : ℝ) + if x = θ then γ else 0 := by rfl

/-- Nonnegativity of `smoothedPointMassModel m γ` for $\gamma \in [0, 1]$. -/
theorem smoothedPointMassModel_nonneg {m : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (θ x : Fin m) : 0 ≤ smoothedPointMassModel m γ θ x := by
  rw [smoothedPointMassModel_apply]
  have h1 : 0 ≤ (1 - γ) / (m : ℝ) := div_nonneg (sub_nonneg.mpr hγ₁) (Nat.cast_nonneg m)
  have h2 : 0 ≤ if x = θ then γ else 0 := by split_ifs <;> [exact hγ₀; exact le_rfl]
  exact add_nonneg h1 h2

/-- Normalization $\sum_x P_{X|\vartheta}(x \mid \theta) = 1$ for $m \ge 1$. -/
theorem smoothedPointMassModel_sum {m : ℕ} (hm : 1 ≤ m) (γ : ℝ) (θ : Fin m) :
    ∑ x : Fin m, smoothedPointMassModel m γ θ x = 1 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [smoothedPointMassModel_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  field_simp [hm0]
  ring

/-- Zero-one loss function $l(\theta, a) = 1 - \delta_{\theta, a}$ on a decidable type. -/
def zeroOneLoss (α : Type*) [DecidableEq α] (θ a : α) : ℝ :=
  if θ = a then 0 else 1

theorem zeroOneLoss_def (α : Type*) [DecidableEq α] (θ a : α) :
    zeroOneLoss α θ a = if θ = a then 0 else 1 := by rfl

@[simp, grind =] theorem zeroOneLoss_apply (α : Type*) [DecidableEq α] (θ a : α) :
    zeroOneLoss α θ a = if θ = a then 0 else 1 := by rfl

/-- Statistical decision-making scenario for $m$-ary hypothesis testing ($m \ge 2$,
$\gamma \in (0, 1]$) with smoothed point-mass distributions and zero-one loss. -/
noncomputable def hypothesisTestingScenario (m : ℕ) (hm : 2 ≤ m) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ ≤ 1) : DecisionScenario (Fin m) (Fin m) (Fin m) where
  model := smoothedPointMassModel m γ
  model_nonneg := smoothedPointMassModel_nonneg hγ₀.le hγ₁
  model_sum := smoothedPointMassModel_sum (by omega) γ
  model_measurable _ := Measurable.of_discrete
  loss := zeroOneLoss (Fin m)
  loss_measurable := Measurable.of_discrete
  loss_bdd := ⟨1, fun θ a ↦ by simp only [zeroOneLoss_apply]; split_ifs <;> norm_num⟩

@[simp, grind =] theorem hypothesisTestingScenario_model (m : ℕ) (hm : 2 ≤ m) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) :
    (hypothesisTestingScenario m hm hγ₀ hγ₁).model = smoothedPointMassModel m γ := by rfl

@[simp, grind =] theorem hypothesisTestingScenario_loss (m : ℕ) (hm : 2 ≤ m) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) :
    (hypothesisTestingScenario m hm hγ₀ hγ₁).loss = zeroOneLoss (Fin m) := by rfl

/-- Uniform prior measure $\lambda = \mathrm{Unif}(\mathrm{Fin}\ m)$ on parameter space
$\Theta = \mathrm{Fin}\ m$. -/
noncomputable def uniformFinPrior (m : ℕ) : Measure (Fin m) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Fin m))

theorem uniformFinPrior_def (m : ℕ) :
    uniformFinPrior m = Measure.uniformOfFinset (Finset.univ : Finset (Fin m)) := by rfl

/-- `uniformFinPrior m` is a probability measure whenever `m ≠ 0`. -/
instance instIsProbabilityMeasureUniformFinPrior (m : ℕ) [NeZero m] :
    IsProbabilityMeasure (uniformFinPrior m) := by
  rw [uniformFinPrior_def]
  infer_instance

/-- `uniformFinPrior m` is a probability measure whenever `1 ≤ m`. -/
theorem isProbabilityMeasure_uniformFinPrior {m : ℕ} (hm : 1 ≤ m) :
    IsProbabilityMeasure (uniformFinPrior m) := by
  have _ : NeZero m := ⟨by omega⟩
  exact instIsProbabilityMeasureUniformFinPrior m

/-- Integration against `uniformFinPrior m` equals the uniform average
$\frac{1}{m} \sum_{\theta : \mathrm{Fin}\ m} f(\theta)$. -/
theorem integral_uniformFinPrior (m : ℕ) (f : Fin m → ℝ) :
    ∫ θ, f θ ∂uniformFinPrior m = (1 / (m : ℝ)) * ∑ θ : Fin m, f θ := by
  rw [uniformFinPrior_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Finset.integral_uniformOn_finset, Finset.card_univ, Fintype.card_fin, smul_eq_mul, one_div]

/-! ### 2. `Equiv.Perm (Fin m)` invariance -/

/-- The hypothesis testing scenario is invariant under the natural permutation action of
$\mathrm{Sym}(\mathrm{Fin}\ m)$ on $\Theta = \mathcal{X} = \mathcal{A} = \mathrm{Fin}\ m$. -/
theorem hypothesisTestingScenario_isGInvariant (m : ℕ) (hm : 2 ≤ m) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) :
    (hypothesisTestingScenario m hm hγ₀ hγ₁).IsGInvariant (Equiv.Perm (Fin m)) := by
  rw [DecisionScenario.isGInvariant_iff]
  refine ⟨fun σ θ x ↦ ?_, fun σ θ a ↦ ?_⟩
  · simp only [hypothesisTestingScenario_model, smoothedPointMassModel_apply, Equiv.Perm.smul_def,
      σ.injective.eq_iff]
  · simp only [hypothesisTestingScenario_loss, zeroOneLoss_apply, Equiv.Perm.smul_def,
      σ.injective.eq_iff]

/-- The uniform prior on `Fin m` is invariant under $\mathrm{Sym}(\mathrm{Fin}\ m)$. -/
theorem uniformFinPrior_isGInvariantPrior (m : ℕ) :
    IsGInvariantPrior (Equiv.Perm (Fin m)) (uniformFinPrior m) := by
  rw [isGInvariantPrior_iff]
  intro σ B _
  rw [uniformFinPrior_def, Measure.uniformOfFinset_apply, Measure.uniformOfFinset_apply]
  classical
  have hcard : (Finset.univ.filter (fun x : Fin m ↦ x ∈ (σ • ·) '' B)).card =
      (Finset.univ.filter (fun x : Fin m ↦ x ∈ B)).card := by
    refine Finset.card_bij (fun x _ ↦ σ⁻¹ x) ?_ (fun _ _ _ _ h ↦ σ⁻¹.injective h) ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨_, θ, hθ, hσθ⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [← hσθ] using hθ⟩
    · intro θ hθ
      exact ⟨σ θ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨θ, (Finset.mem_filter.mp hθ).2, rfl⟩⟩, σ.symm_apply_apply θ⟩
  rw [hcard]

/-! ### 3. Bayesian risk of $k$-subset selection channel and optimal Bayes estimator -/

/-- The subset-uniform Bayes estimator $P^*_{A|Y}(\cdot \mid y) = \mathrm{Unif}(y)$ assigning
probability $1/k$ to each element $a \in y$ ($1 \le k$). -/
noncomputable def subsetUniformRule (m k : ℕ) (hk₁ : 1 ≤ k) :
    DecisionRule {y : Finset (Fin m) // y.card = k} (Fin m) := fun y ↦
  ⟨Measure.uniformOfFinset y.1, by
    refine ⟨?_⟩
    rw [Measure.uniformOfFinset_apply]
    have hne0 : (y.1.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa using ENNReal.div_self hne0 (ENNReal.natCast_ne_top _)⟩

theorem subsetUniformRule_val (m k : ℕ) (hk₁ : 1 ≤ k)
    (y : {y : Finset (Fin m) // y.card = k}) :
    (subsetUniformRule m k hk₁ y).1 = Measure.uniformOfFinset y.1 := by rfl

/-- Expected zero-one loss of `subsetUniformRule m k hk₁` at $\theta$ given subset $y$:
$1 - \frac{1}{k} \mathbb{1}(\theta \in y)$. -/
theorem integral_subsetUniformRule_zeroOneLoss {m k : ℕ} (hk₁ : 1 ≤ k)
    (y : {y : Finset (Fin m) // y.card = k}) (θ : Fin m) :
    ∫ a, zeroOneLoss (Fin m) θ a ∂(subsetUniformRule m k hk₁ y).1 =
      1 - if θ ∈ y.1 then (1 : ℝ) / (k : ℝ) else 0 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [subsetUniformRule_val, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Finset.integral_uniformOn_finset, y.2, smul_eq_mul]
  have hsum : ∑ a ∈ y.1, zeroOneLoss (Fin m) θ a = (k : ℝ) - if θ ∈ y.1 then 1 else 0 := by
    simp only [zeroOneLoss_apply]
    by_cases hθ : θ ∈ y.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hθ h, ← Finset.add_sum_erase _ _ hθ,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_add]
      have hconst : ∀ a ∈ y.1.erase θ, (if θ = a then (0 : ℝ) else 1) = 1 := fun a ha ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.ne_of_mem_erase ha)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem hθ, y.2,
        nsmul_eq_mul, mul_one, Nat.cast_sub hk₁, Nat.cast_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hθ, sub_zero]
      have hconst : ∀ a ∈ y.1, (if θ = a then (0 : ℝ) else 1) = 1 := fun a ha ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ ha) hθ
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, y.2, nsmul_eq_mul, mul_one]
  rw [hsum]
  by_cases hθ : θ ∈ y.1 <;> simp [hθ] <;> field_simp [hk0]

private lemma sum_staircase_row_kSubset {m k : ℕ} (ε : ℝ)
    (y : {y : Finset (Fin m) // y.card = k}) :
    ∑ x : Fin m, (if x ∈ y.1 then Real.exp ε else 1) =
      (k : ℝ) * Real.exp ε + (m : ℝ) - (k : ℝ) := by
  classical
  have hpt : ∀ x : Fin m, (if x ∈ y.1 then Real.exp ε else 1) =
      (1 : ℝ) + (if x ∈ y.1 then Real.exp ε - 1 else 0) := fun x ↦ by split_ifs <;> ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, y.2,
    nsmul_eq_mul]
  ring

/-- Innermost $x$-sum identity (Section IV-A): for any $y$ of size $k$ and
$\theta : \mathrm{Fin}\ m$, $\sum_x P_{X|\vartheta}(x \mid \theta) Q_{y, x} =
w_k (\frac{1-\gamma}{m}(k e^\varepsilon + m - k) +
\gamma (S_{\mathcal{X}, \varepsilon})_{y, \theta})$. -/
theorem sum_smoothedPointMassModel_mul_subsetSelection (m : ℕ) {γ ε : ℝ}
    (hε : 0 ≤ ε) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < Fintype.card (Fin m))
    (y : {y : Finset (Fin m) // y.card = k}) (θ : Fin m) :
    ∑ x : Fin m, smoothedPointMassModel m γ θ x *
        (subsetSelectionChannel (Fin m) hε k hk₁ hk₂).matrix y x =
      subsetSelectionWeight m ε k *
        (((1 - γ) / (m : ℝ)) * ((k : ℝ) * Real.exp ε + (m : ℝ) - (k : ℝ)) +
          γ * (if θ ∈ y.1 then Real.exp ε else 1)) := by
  classical
  have hterm : ∀ x : Fin m,
      smoothedPointMassModel m γ θ x *
          (subsetSelectionChannel (Fin m) hε k hk₁ hk₂).matrix y x =
        subsetSelectionWeight m ε k *
          (((1 - γ) / (m : ℝ)) * (if x ∈ y.1 then Real.exp ε else 1) +
            (if x = θ then γ * (if x ∈ y.1 then Real.exp ε else 1) else 0)) := fun x ↦ by
    rw [smoothedPointMassModel_apply, subsetSelectionChannel_matrix_apply, Fintype.card_fin]
    have hdec : (let _ := Classical.decPred (· ∈ y.1); if x ∈ y.1 then Real.exp ε else 1) =
        if x ∈ y.1 then Real.exp ε else 1 := by simp only; split_ifs <;> rfl
    rw [hdec]
    by_cases hx : x = θ
    · subst hx; by_cases hxy : x ∈ y.1 <;> simp [hxy] <;> ring
    · by_cases hxy : x ∈ y.1 <;> simp [hx, hxy] <;> ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, sum_staircase_row_kSubset ε y]
  simp [Finset.mem_univ]

/-- $\theta$-sum over $\theta \ne a$ (Section IV-A) for $Q = \mathrm{subsetSelectionChannel}$. -/
theorem sum_theta_ne_smoothedPointMassModel_mul_subsetSelection (m : ℕ) (hm : 1 ≤ m) {γ ε : ℝ}
    (hε : 0 ≤ ε) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < Fintype.card (Fin m))
    (y : {y : Finset (Fin m) // y.card = k}) (a : Fin m) :
    ∑ θ : Fin m, zeroOneLoss (Fin m) θ a *
        (∑ x : Fin m, smoothedPointMassModel m γ θ x *
          (subsetSelectionChannel (Fin m) hε k hk₁ hk₂).matrix y x) =
      subsetSelectionWeight m ε k *
        (((1 - γ) * ((m : ℝ) - 1) / (m : ℝ) + γ) *
            ((k : ℝ) * Real.exp ε + (m : ℝ) - (k : ℝ)) -
          γ * (if a ∈ y.1 then Real.exp ε else 1)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpt : ∀ θ : Fin m,
      zeroOneLoss (Fin m) θ a *
          (∑ x : Fin m, smoothedPointMassModel m γ θ x *
            (subsetSelectionChannel (Fin m) hε k hk₁ hk₂).matrix y x) =
        subsetSelectionWeight m ε k *
          (if θ = a then 0 else
            ((1 - γ) / (m : ℝ)) * ((k : ℝ) * Real.exp ε + (m : ℝ) - (k : ℝ)) +
              γ * (if θ ∈ y.1 then Real.exp ε else 1)) := fun θ ↦ by
    rw [sum_smoothedPointMassModel_mul_subsetSelection m hε hk₁ hk₂ y θ, zeroOneLoss_apply]
    by_cases hθ : θ = a <;> simp [hθ]
  simp_rw [hpt, ← Finset.mul_sum]
  congr 1
  let f : Fin m → ℝ := fun θ ↦
    ((1 - γ) / (m : ℝ)) * ((k : ℝ) * Real.exp ε + (m : ℝ) - (k : ℝ)) +
      γ * (if θ ∈ y.1 then Real.exp ε else 1)
  have hsplit : (∑ θ : Fin m, if θ = a then (0 : ℝ) else f θ) = (∑ θ : Fin m, f θ) - f a := by
    have hpt' : ∀ θ : Fin m, (if θ = a then (0 : ℝ) else f θ) =
        f θ - if θ = a then f a else 0 := fun θ ↦ by by_cases h : θ = a <;> simp [h]
    simp_rw [hpt', Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  dsimp only [f] at hsplit
  rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, sum_staircase_row_kSubset ε y]
  field_simp [hm0]
  ring

/-- Exact Bayesian risk formula (Section IV-A) for any decision rule `rule` under
$Q = \mathrm{subsetSelectionChannel}$ and uniform prior on $\mathrm{Fin}\ m$. -/
theorem hypothesisTestingScenario_bayesRiskOfRule_subsetSelection (m : ℕ) (hm : 2 ≤ m)
    {γ ε : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hε : 0 ≤ ε)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < Fintype.card (Fin m))
    (rule : DecisionRule {y : Finset (Fin m) // y.card = k} (Fin m)) :
    (hypothesisTestingScenario m hm hγ₀ hγ₁).bayesRiskOfRule (uniformFinPrior m)
        (subsetSelectionChannel (Fin m) hε k hk₁ hk₂).matrix rule =
      (1 / (m : ℝ)) * ∑ y : {y : Finset (Fin m) // y.card = k}, ∑ a : Fin m,
        (rule y).1.real {a} *
          (subsetSelectionWeight m ε k *
            (((1 - γ) * ((m : ℝ) - 1) / (m : ℝ) + γ) *
                ((k : ℝ) * Real.exp ε + (m : ℝ) - (k : ℝ)) -
              γ * (if a ∈ y.1 then Real.exp ε else 1))) := by
  let Y := {y : Finset (Fin m) // y.card = k}
  let Qm : Matrix Y (Fin m) ℝ := (subsetSelectionChannel (Fin m) hε k hk₁ hk₂).matrix
  change (hypothesisTestingScenario m hm hγ₀ hγ₁).bayesRiskOfRule (uniformFinPrior m) Qm rule = _
  rw [DecisionScenario.bayesRiskOfRule_apply, integral_uniformFinPrior]
  congr 1
  have hloss : ∀ (θ : Fin m) (y : Y),
      ∫ a, (hypothesisTestingScenario m hm hγ₀ hγ₁).loss θ a ∂(rule y).1 =
        ∑ a : Fin m, (rule y).1.real {a} * zeroOneLoss (Fin m) θ a := fun θ y ↦ by
    have _ := (rule y).2
    rw [integral_fintype ((hypothesisTestingScenario m hm hγ₀ hγ₁).integrable_loss θ (rule y).1)]
    rfl
  calc ∑ θ : Fin m, (hypothesisTestingScenario m hm hγ₀ hγ₁).risk θ Qm rule
      = ∑ θ : Fin m, ∑ y : Y, ∑ a : Fin m, (rule y).1.real {a} *
          (zeroOneLoss (Fin m) θ a *
            (∑ x : Fin m, smoothedPointMassModel m γ θ x * Qm y x)) := by
        refine Finset.sum_congr rfl fun θ _ ↦ ?_
        rw [DecisionScenario.risk_eq_sum_out]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [hloss θ y, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by
          rw [hypothesisTestingScenario_model]; ring
    _ = ∑ y : Y, ∑ a : Fin m, (rule y).1.real {a} *
          (∑ θ : Fin m, zeroOneLoss (Fin m) θ a *
            (∑ x : Fin m, smoothedPointMassModel m γ θ x * Qm y x)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
    _ = ∑ y : Y, ∑ a : Fin m, (rule y).1.real {a} *
          (subsetSelectionWeight m ε k *
            (((1 - γ) * ((m : ℝ) - 1) / (m : ℝ) + γ) *
                ((k : ℝ) * Real.exp ε + (m : ℝ) - (k : ℝ)) -
              γ * (if a ∈ y.1 then Real.exp ε else 1))) :=
        Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun a _ ↦ by
          dsimp only [Qm]
          rw [sum_theta_ne_smoothedPointMassModel_mul_subsetSelection m (by omega) hε hk₁ hk₂ y a]

private lemma card_kSubsets_fin (m k : ℕ) :
    Fintype.card {y : Finset (Fin m) // y.card = k} = Nat.choose m k := by
  classical
  have hf : (Finset.univ : Finset (Finset (Fin m))).filter (fun y ↦ y.card = k) =
      Finset.powersetCard k (Finset.univ : Finset (Fin m)) := by
    ext y; simp [Finset.mem_powersetCard]
  rw [Fintype.card_subtype, hf, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma subsetSelectionWeight_eq (m : ℕ) (ε : ℝ) (k : ℕ) :
    subsetSelectionWeight m ε k =
      (m : ℝ) / ((Nat.choose m k : ℝ) * ((k : ℝ) * Real.exp ε + (m : ℝ) - (k : ℝ))) := rfl

private lemma subsetSelectionWeight_nonneg {m k : ℕ} (ε : ℝ) (hk₁ : 1 ≤ k) (hk₂ : k < m) :
    0 ≤ subsetSelectionWeight m ε k := by
  have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk₁
  have h2 : (k : ℝ) < (m : ℝ) := by exact_mod_cast hk₂
  exact div_nonneg (Nat.cast_nonneg m)
    (mul_nonneg (Nat.cast_nonneg _) (by nlinarith [Real.exp_pos ε]))

private lemma closedForm_risk_eq (m k : ℕ) (hm : 2 ≤ m) (hk₁ : 1 ≤ k) (hk₂ : k < m)
    {γ ε : ℝ} :
    (1 / (m : ℝ)) * (Nat.choose m k : ℝ) *
        (subsetSelectionWeight m ε k *
          (((1 - γ) * ((m : ℝ) - 1) / (m : ℝ) + γ) *
              ((k : ℝ) * Real.exp ε + (m : ℝ) - (k : ℝ)) -
            γ * Real.exp ε)) =
      1 - (1 - γ) / (m : ℝ) - γ * Real.exp ε / ((k : ℝ) * Real.exp ε + (m : ℝ) - (k : ℝ)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch0 : (Nat.choose m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk₂.le).ne'
  have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk₁
  have h2 : (k : ℝ) < (m : ℝ) := by exact_mod_cast hk₂
  have hden0 : ((k : ℝ) * Real.exp ε + (m : ℝ) - (k : ℝ)) ≠ 0 := by nlinarith [Real.exp_pos ε]
  rw [subsetSelectionWeight_eq]
  field_simp [hm0, hch0, hden0]
  ring

/-- Sharp lower bound on the Bayesian risk of any decision rule under `subsetSelectionChannel`. -/
theorem hypothesisTestingScenario_bayesRisk_lower_subsetSelection (m : ℕ) (hm : 2 ≤ m)
    {γ ε : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hε : 0 ≤ ε)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < Fintype.card (Fin m))
    (rule : DecisionRule {y : Finset (Fin m) // y.card = k} (Fin m)) :
    1 - (1 - γ) / (m : ℝ) - γ * Real.exp ε / ((k : ℝ) * Real.exp ε + (m : ℝ) - (k : ℝ)) ≤
      (hypothesisTestingScenario m hm hγ₀ hγ₁).bayesRiskOfRule (uniformFinPrior m)
        (subsetSelectionChannel (Fin m) hε k hk₁ hk₂).matrix rule := by
  have hk₂' : k < m := by simpa [Fintype.card_fin] using hk₂
  rw [hypothesisTestingScenario_bayesRiskOfRule_subsetSelection m hm hγ₀ hγ₁ hε hk₁ hk₂ rule,
    ← closedForm_risk_eq m k hm hk₁ hk₂']
  let C := ((1 - γ) * ((m : ℝ) - 1) / (m : ℝ) + γ) * ((k : ℝ) * Real.exp ε + (m : ℝ) - (k : ℝ))
  have hw_nn := subsetSelectionWeight_nonneg ε hk₁ hk₂'
  have hexp_le : ∀ a : Fin m, ∀ y : Finset (Fin m),
      (if a ∈ y then Real.exp ε else 1) ≤ Real.exp ε := fun a y ↦ by
    split_ifs <;> [exact le_rfl; exact Real.one_le_exp hε]
  have hy_ge : ∀ y : {y : Finset (Fin m) // y.card = k},
      subsetSelectionWeight m ε k * (C - γ * Real.exp ε) ≤
        ∑ a : Fin m, (rule y).1.real {a} *
          (subsetSelectionWeight m ε k * (C - γ * (if a ∈ y.1 then Real.exp ε else 1))) :=
    fun y ↦ by
      have _ := (rule y).2
      calc subsetSelectionWeight m ε k * (C - γ * Real.exp ε)
          = ∑ a : Fin m, (rule y).1.real {a} *
              (subsetSelectionWeight m ε k * (C - γ * Real.exp ε)) := by
            rw [← Finset.sum_mul, InformationTheory.sum_probReal_singleton (rule y).1, one_mul]
        _ ≤ ∑ a : Fin m, (rule y).1.real {a} *
              (subsetSelectionWeight m ε k *
                (C - γ * (if a ∈ y.1 then Real.exp ε else 1))) :=
            Finset.sum_le_sum fun a _ ↦
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (by linarith [mul_le_mul_of_nonneg_left (hexp_le a y.1) hγ₀.le]) hw_nn)
                measureReal_nonneg
  calc (1 / (m : ℝ)) * (Nat.choose m k : ℝ) *
        (subsetSelectionWeight m ε k * (C - γ * Real.exp ε))
      = (1 / (m : ℝ)) * ∑ _ : {y : Finset (Fin m) // y.card = k},
          subsetSelectionWeight m ε k * (C - γ * Real.exp ε) := by
        rw [Finset.sum_const, Finset.card_univ, card_kSubsets_fin, nsmul_eq_mul, mul_assoc]
    _ ≤ (1 / (m : ℝ)) * ∑ y : {y : Finset (Fin m) // y.card = k}, ∑ a : Fin m,
          (rule y).1.real {a} *
            (subsetSelectionWeight m ε k * (C - γ * (if a ∈ y.1 then Real.exp ε else 1))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ hy_ge y)
          (one_div_nonneg.mpr (Nat.cast_nonneg m))

/-- The subset-uniform estimator `subsetUniformRule m k hk₁` attains the exact Bayesian risk
$1 - \frac{1 - \gamma}{m} - \frac{\gamma e^\varepsilon}{k e^\varepsilon + m - k}$. -/
theorem hypothesisTestingScenario_bayesRisk_subsetUniformRule (m : ℕ) (hm : 2 ≤ m)
    {γ ε : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hε : 0 ≤ ε)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < Fintype.card (Fin m)) :
    (hypothesisTestingScenario m hm hγ₀ hγ₁).bayesRiskOfRule (uniformFinPrior m)
        (subsetSelectionChannel (Fin m) hε k hk₁ hk₂).matrix (subsetUniformRule m k hk₁) =
      1 - (1 - γ) / (m : ℝ) - γ * Real.exp ε / ((k : ℝ) * Real.exp ε + (m : ℝ) - (k : ℝ)) := by
  have hk₂' : k < m := by simpa [Fintype.card_fin] using hk₂
  rw [hypothesisTestingScenario_bayesRiskOfRule_subsetSelection m hm hγ₀ hγ₁ hε hk₁ hk₂
    (subsetUniformRule m k hk₁), ← closedForm_risk_eq m k hm hk₁ hk₂']
  let C := ((1 - γ) * ((m : ℝ) - 1) / (m : ℝ) + γ) * ((k : ℝ) * Real.exp ε + (m : ℝ) - (k : ℝ))
  have hy_eq : ∀ y : {y : Finset (Fin m) // y.card = k},
      ∑ a : Fin m, (subsetUniformRule m k hk₁ y).1.real {a} *
          (subsetSelectionWeight m ε k * (C - γ * (if a ∈ y.1 then Real.exp ε else 1))) =
        subsetSelectionWeight m ε k * (C - γ * Real.exp ε) := fun y ↦ by
    have _ := (subsetUniformRule m k hk₁ y).2
    have hpt : ∀ a : Fin m,
        (subsetUniformRule m k hk₁ y).1.real {a} *
            (subsetSelectionWeight m ε k * (C - γ * (if a ∈ y.1 then Real.exp ε else 1))) =
          (subsetUniformRule m k hk₁ y).1.real {a} *
            (subsetSelectionWeight m ε k * (C - γ * Real.exp ε)) := fun a ↦ by
      by_cases ha : a ∈ y.1
      · simp [ha]
      · have h0 : (subsetUniformRule m k hk₁ y).1.real {a} = 0 := by
          rw [subsetUniformRule_val, Measure.real_def,
            Measure.uniformOfFinset_apply_singleton_of_notMem ha, ENNReal.toReal_zero]
        simp [h0]
    rw [Finset.sum_congr rfl fun a _ ↦ hpt a, ← Finset.sum_mul,
      InformationTheory.sum_probReal_singleton (subsetUniformRule m k hk₁ y).1, one_mul]
  dsimp only [C] at hy_eq
  rw [Finset.sum_congr rfl fun y _ ↦ hy_eq y, Finset.sum_const, Finset.card_univ,
    card_kSubsets_fin, nsmul_eq_mul, ← mul_assoc]

/-- Closed-form optimal Bayesian risk of `subsetSelectionChannel` (Section IV-A):
$R_{\mathrm{B}}^*(Q; \lambda) = 1 - \frac{1 - \gamma}{m} -
\frac{\gamma e^\varepsilon}{k e^\varepsilon + m - k}$. -/
theorem optBayesRisk_subsetSelectionChannel (m : ℕ) (hm : 2 ≤ m) {γ ε : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hε : 0 ≤ ε)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < Fintype.card (Fin m)) :
    (hypothesisTestingScenario m hm hγ₀ hγ₁).optBayesRisk (uniformFinPrior m)
        (subsetSelectionChannel (Fin m) hε k hk₁ hk₂) =
      1 - (1 - γ) / (m : ℝ) - γ * Real.exp ε / ((k : ℝ) * Real.exp ε + (m : ℝ) - (k : ℝ)) := by
  have _ : IsProbabilityMeasure (uniformFinPrior m) :=
    isProbabilityMeasure_uniformFinPrior (by omega)
  have _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have _ := DecisionRule.nonempty (subsetSelectionChannel (Fin m) hε k hk₁ hk₂).Out (Fin m)
  rw [DecisionScenario.optBayesRisk_apply]
  refine le_antisymm ?_ (le_ciInf fun rule ↦
    hypothesisTestingScenario_bayesRisk_lower_subsetSelection m hm hγ₀ hγ₁ hε hk₁ hk₂ rule)
  exact (ciInf_le ((hypothesisTestingScenario m hm hγ₀ hγ₁).bddBelow_bayesRiskOfRule
    (uniformFinPrior m) (subsetSelectionChannel (Fin m) hε k hk₁ hk₂).matrix)
    (subsetUniformRule m k hk₁)).trans_eq
    (hypothesisTestingScenario_bayesRisk_subsetUniformRule m hm hγ₀ hγ₁ hε hk₁ hk₂)

/-- `subsetUniformRule m k hk₁` attains the optimal Bayesian risk of `subsetSelectionChannel`. -/
theorem subsetUniformRule_attains_optBayesRisk (m : ℕ) (hm : 2 ≤ m) {γ ε : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hε : 0 ≤ ε)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < Fintype.card (Fin m)) :
    (hypothesisTestingScenario m hm hγ₀ hγ₁).bayesRiskOfRule (uniformFinPrior m)
        (subsetSelectionChannel (Fin m) hε k hk₁ hk₂).matrix (subsetUniformRule m k hk₁) =
      (hypothesisTestingScenario m hm hγ₀ hγ₁).optBayesRisk (uniformFinPrior m)
        (subsetSelectionChannel (Fin m) hε k hk₁ hk₂) :=
  (hypothesisTestingScenario_bayesRisk_subsetUniformRule m hm hγ₀ hγ₁ hε hk₁ hk₂).trans
    (optBayesRisk_subsetSelectionChannel m hm hγ₀ hγ₁ hε hk₁ hk₂).symm

/-! ### 4. Optimality of $k = 1$ and closed-form $\mathrm{PUT}_{\mathrm{B}}$ -/

/-- Monotonicity of the subset-selection hypothesis-testing risk in $k \in [1, m - 1]$:
$k = 1$ minimizes the risk. -/
theorem hypothesisTestingRisk_mono_k {m k : ℕ} (hm : 2 ≤ m) (hk₁ : 1 ≤ k) (hk₂ : k < m)
    {γ ε : ℝ} (hγ₀ : 0 < γ) (hε : 0 ≤ ε) :
    1 - (1 - γ) / (m : ℝ) - γ * Real.exp ε / (Real.exp ε + (m : ℝ) - 1) ≤
      1 - (1 - γ) / (m : ℝ) - γ * Real.exp ε / ((k : ℝ) * Real.exp ε + (m : ℝ) - (k : ℝ)) := by
  have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk₁
  have h2 : (k : ℝ) < (m : ℝ) := by exact_mod_cast hk₂
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hexp : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hden1 : 0 < Real.exp ε + (m : ℝ) - 1 := by linarith
  have hden_le : Real.exp ε + (m : ℝ) - 1 ≤ (k : ℝ) * Real.exp ε + (m : ℝ) - (k : ℝ) := by
    nlinarith
  have hfrac : γ * Real.exp ε / ((k : ℝ) * Real.exp ε + (m : ℝ) - (k : ℝ)) ≤
      γ * Real.exp ε / (Real.exp ε + (m : ℝ) - 1) :=
    div_le_div_of_nonneg_left (mul_nonneg hγ₀.le (Real.exp_pos ε).le) hden1 hden_le
  linarith

/-- Closed-form optimal Bayesian privacy-utility trade-off (Section IV-A):
$\mathrm{PUT}_{\mathrm{B}}(\mathrm{Fin}\ m, \varepsilon; \mathrm{Unif}) =
1 - \frac{1 - \gamma}{m} - \frac{\gamma e^\varepsilon}{e^\varepsilon + m - 1}$. -/
theorem hypothesisTestingScenario_putBayes (m : ℕ) (hm : 2 ≤ m) {γ ε : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hε : 0 < ε) :
    (hypothesisTestingScenario m hm hγ₀ hγ₁).putBayes ε (uniformFinPrior m) =
      1 - (1 - γ) / (m : ℝ) - γ * Real.exp ε / (Real.exp ε + (m : ℝ) - 1) := by
  let S := hypothesisTestingScenario m hm hγ₀ hγ₁
  have _ : IsProbabilityMeasure (uniformFinPrior m) :=
    isProbabilityMeasure_uniformFinPrior (by omega)
  have _ : Nontrivial (Fin m) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  let _ : MeasurableConstSMul (Equiv.Perm (Fin m)) (Fin m) := ⟨fun _ ↦ Measurable.of_discrete⟩
  obtain ⟨k, hk₁, hk₂, hk_opt, hk_min⟩ := perm_sInf_epsLDPChannels_eq_subsetSelection (X := Fin m)
    hε (S.optBayesRisk_satisfiesDPI (uniformFinPrior m))
    (S.optBayesRisk_isGInvariantMap (hypothesisTestingScenario_isGInvariant m hm hγ₀ hγ₁)
      (uniformFinPrior_isGInvariantPrior m))
    (S.optBayesRisk_satisfiesDSQCVX (uniformFinPrior m))
    (S.optBayesRisk_satisfiesCCV (uniformFinPrior m))
  have hk₂' : k < m := by simpa [Fintype.card_fin] using hk₂
  have h1_lt : 1 < Fintype.card (Fin m) := by rw [Fintype.card_fin]; omega
  have hle1 := hk_min 1 le_rfl h1_lt
  have hge1 : S.optBayesRisk (uniformFinPrior m)
        (subsetSelectionChannel (Fin m) hε.le 1 le_rfl h1_lt) ≤
      S.optBayesRisk (uniformFinPrior m)
        (subsetSelectionChannel (Fin m) hε.le k hk₁ hk₂) := by
    rw [optBayesRisk_subsetSelectionChannel m hm hγ₀ hγ₁ hε.le le_rfl h1_lt,
      optBayesRisk_subsetSelectionChannel m hm hγ₀ hγ₁ hε.le hk₁ hk₂, Nat.cast_one, one_mul]
    exact hypothesisTestingRisk_mono_k hm hk₁ hk₂' hγ₀ hε.le
  rw [S.putBayes_def, ← hk_opt, ← le_antisymm hge1 hle1,
    optBayesRisk_subsetSelectionChannel m hm hγ₀ hγ₁ hε.le le_rfl h1_lt, Nat.cast_one, one_mul]

/-- The $1$-subset selection channel is an optimal Bayesian $\varepsilon$-LDP channel. -/
theorem hypothesisTestingScenario_isOptimalBayesLDPChannel_one (m : ℕ) (hm : 2 ≤ m)
    {γ ε : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hε : 0 < ε) :
    (hypothesisTestingScenario m hm hγ₀ hγ₁).IsOptimalBayesLDPChannel ε (uniformFinPrior m)
      (subsetSelectionChannel (Fin m) hε.le 1 (by omega)
        (by rw [Fintype.card_fin]; omega)) := by
  have h1_lt : 1 < Fintype.card (Fin m) := by rw [Fintype.card_fin]; omega
  rw [DecisionScenario.isOptimalBayesLDPChannel_iff]
  refine ⟨subsetSelectionChannel_mem_epsLDPChannels (Fin m) hε.le 1 (by omega) h1_lt, ?_⟩
  rw [optBayesRisk_subsetSelectionChannel m hm hγ₀ hγ₁ hε.le (by omega) h1_lt,
    hypothesisTestingScenario_putBayes m hm hγ₀ hγ₁ hε]
  simp

/-! ### 5. Frequentist risk constancy, Equalizer Rule, and $\mathrm{PUT}_{\mathrm{M}}$ -/

/-- Number of $k$-element subsets of $\mathrm{Fin}\ m$ containing a fixed element $\theta$ is
$\binom{m - 1}{k - 1}$ ($1 \le k$). -/
theorem card_kSubsets_mem {m k : ℕ} (hk₁ : 1 ≤ k) (θ : Fin m) :
    Fintype.card {y : {y : Finset (Fin m) // y.card = k} // θ ∈ y.1} =
      Nat.choose (m - 1) (k - 1) := by
  classical
  let T := ((Finset.univ : Finset (Fin m)).erase θ).powersetCard (k - 1)
  let e : {y : {y : Finset (Fin m) // y.card = k} // θ ∈ y.1} ≃ T :=
    { toFun := fun y ↦ ⟨y.1.1.erase θ, Finset.mem_powersetCard.mpr ⟨fun z hz ↦
        Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hz, Finset.mem_univ z⟩,
        by rw [Finset.card_erase_of_mem y.2, y.1.2]⟩⟩
      invFun := fun s ↦
        let hs := Finset.mem_powersetCard.mp s.2
        have hθs : θ ∉ s.1 := fun h ↦ Finset.notMem_erase θ _ (hs.1 h)
        ⟨⟨insert θ s.1, by rw [Finset.card_insert_of_notMem hθs, hs.2]; omega⟩,
          Finset.mem_insert_self θ s.1⟩
      left_inv := fun y ↦ Subtype.ext (Subtype.ext (Finset.insert_erase y.2))
      right_inv := fun s ↦ Subtype.ext <| by
        have hθs : θ ∉ s.1 := fun h ↦
          Finset.notMem_erase θ _ ((Finset.mem_powersetCard.mp s.2).1 h)
        exact Finset.erase_insert hθs }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ θ), Finset.card_univ, Fintype.card_fin]

/-- Number of $k$-element subsets of $\mathrm{Fin}\ m$ not containing a fixed element $\theta$ is
$\binom{m - 1}{k}$. -/
theorem card_kSubsets_notMem (m k : ℕ) (θ : Fin m) :
    Fintype.card {y : {y : Finset (Fin m) // y.card = k} // θ ∉ y.1} =
      Nat.choose (m - 1) k := by
  classical
  let T := ((Finset.univ : Finset (Fin m)).erase θ).powersetCard k
  let e : {y : {y : Finset (Fin m) // y.card = k} // θ ∉ y.1} ≃ T :=
    { toFun := fun y ↦ ⟨y.1.1, Finset.mem_powersetCard.mpr ⟨fun z hz ↦
        Finset.mem_erase.mpr ⟨fun h ↦ y.2 (h ▸ hz), Finset.mem_univ z⟩, y.1.2⟩⟩
      invFun := fun s ↦
        let hs := Finset.mem_powersetCard.mp s.2
        ⟨⟨s.1, hs.2⟩, fun h ↦ Finset.notMem_erase θ _ (hs.1 h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ θ), Finset.card_univ, Fintype.card_fin]

/-- Exact binomial expansion (Section IV-A) for the frequentist risk of `subsetSelectionChannel`
paired with `subsetUniformRule m k hk₁`. -/
theorem hypothesisTestingScenario_risk_subsetUniformRule_eq_choose (m : ℕ) (hm : 2 ≤ m)
    {γ ε : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hε : 0 ≤ ε)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < Fintype.card (Fin m)) (θ : Fin m) :
    (hypothesisTestingScenario m hm hγ₀ hγ₁).risk θ
        (subsetSelectionChannel (Fin m) hε k hk₁ hk₂).matrix (subsetUniformRule m k hk₁) =
      subsetSelectionWeight m ε k *
        ((Nat.choose (m - 1) (k - 1) : ℝ) * (1 - 1 / (k : ℝ)) *
            ((1 - γ) / (m : ℝ) * ((k : ℝ) * Real.exp ε + (m : ℝ) - (k : ℝ)) +
              γ * Real.exp ε) +
          (Nat.choose (m - 1) k : ℝ) *
            ((1 - γ) / (m : ℝ) * ((k : ℝ) * Real.exp ε + (m : ℝ) - (k : ℝ)) + γ)) := by
  classical
  let Y := {y : Finset (Fin m) // y.card = k}
  let Qm : Matrix Y (Fin m) ℝ := (subsetSelectionChannel (Fin m) hε k hk₁ hk₂).matrix
  let B := (1 - γ) / (m : ℝ) * ((k : ℝ) * Real.exp ε + (m : ℝ) - (k : ℝ))
  change (hypothesisTestingScenario m hm hγ₀ hγ₁).risk θ Qm (subsetUniformRule m k hk₁) = _
  rw [DecisionScenario.risk_eq_sum_out]
  have hterm : ∀ y : Y,
      (∑ x : Fin m, (hypothesisTestingScenario m hm hγ₀ hγ₁).model θ x * Qm y x) *
          ∫ a, (hypothesisTestingScenario m hm hγ₀ hγ₁).loss θ a ∂
            (subsetUniformRule m k hk₁ y).1 =
        subsetSelectionWeight m ε k * ((1 - if θ ∈ y.1 then (1 : ℝ) / (k : ℝ) else 0) *
          (B + γ * (if θ ∈ y.1 then Real.exp ε else 1))) := fun y ↦ by
    dsimp only [Qm]
    change (∑ x : Fin m, smoothedPointMassModel m γ θ x *
        (subsetSelectionChannel (Fin m) hε k hk₁ hk₂).matrix y x) *
        ∫ a, zeroOneLoss (Fin m) θ a ∂(subsetUniformRule m k hk₁ y).1 = _
    rw [sum_smoothedPointMassModel_mul_subsetSelection m hε hk₁ hk₂ y θ,
      integral_subsetUniformRule_zeroOneLoss hk₁ y θ]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Y) (fun y ↦ θ ∈ y.1)]
  have h1 : ∀ y ∈ Finset.univ.filter (fun y : Y ↦ θ ∈ y.1),
      (1 - if θ ∈ y.1 then (1 : ℝ) / (k : ℝ) else 0) *
        (B + γ * (if θ ∈ y.1 then Real.exp ε else 1)) =
        (1 - 1 / (k : ℝ)) * (B + γ * Real.exp ε) :=
    fun y hy ↦ by simp [(Finset.mem_filter.mp hy).2]
  have h2 : ∀ y ∈ Finset.univ.filter (fun y : Y ↦ θ ∉ y.1),
      (1 - if θ ∈ y.1 then (1 : ℝ) / (k : ℝ) else 0) *
        (B + γ * (if θ ∈ y.1 then Real.exp ε else 1)) = B + γ :=
    fun y hy ↦ by simp [(Finset.mem_filter.mp hy).2]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const,
    ← Fintype.card_subtype, ← Fintype.card_subtype, card_kSubsets_mem hk₁ θ,
    card_kSubsets_notMem m k θ, nsmul_eq_mul, nsmul_eq_mul, mul_assoc]

/-- Constancy of frequentist risk (Section IV-A): for all $\theta : \mathrm{Fin}\ m$, the
frequentist risk of `subsetSelectionChannel` paired with `subsetUniformRule m k hk₁` equals
the $\theta$-independent constant $1 - \frac{1 - \gamma}{m} -
\frac{\gamma e^\varepsilon}{k e^\varepsilon + m - k}$. -/
theorem hypothesisTestingScenario_risk_subsetUniformRule_const (m : ℕ) (hm : 2 ≤ m)
    {γ ε : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hε : 0 ≤ ε)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < Fintype.card (Fin m)) (θ : Fin m) :
    (hypothesisTestingScenario m hm hγ₀ hγ₁).risk θ
        (subsetSelectionChannel (Fin m) hε k hk₁ hk₂).matrix (subsetUniformRule m k hk₁) =
      1 - (1 - γ) / (m : ℝ) - γ * Real.exp ε / ((k : ℝ) * Real.exp ε + (m : ℝ) - (k : ℝ)) := by
  have hk₂' : k < m := by simpa [Fintype.card_fin] using hk₂
  rw [hypothesisTestingScenario_risk_subsetUniformRule_eq_choose m hm hγ₀ hγ₁ hε hk₁ hk₂ θ,
    subsetSelectionWeight_eq]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch0 : (Nat.choose m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk₂'.le).ne'
  have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk₁
  have h2 : (k : ℝ) < (m : ℝ) := by exact_mod_cast hk₂'
  have hden0 : ((k : ℝ) * Real.exp ε + (m : ℝ) - (k : ℝ)) ≠ 0 := by nlinarith [Real.exp_pos ε]
  have hch1 : (Nat.choose (m - 1) (k - 1) : ℝ) = (k : ℝ) * (Nat.choose m k : ℝ) / (m : ℝ) :=
    (eq_div_iff hm0).mpr <| by
      have hnat := Nat.add_one_mul_choose_eq (m - 1) (k - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.sub_add_cancel hk₁,
        mul_comm (Nat.choose m k) k] at hnat
      linarith [show (m : ℝ) * (Nat.choose (m - 1) (k - 1) : ℝ) =
        (k : ℝ) * (Nat.choose m k : ℝ) from by exact_mod_cast hnat]
  have hch2 : (Nat.choose (m - 1) k : ℝ) =
      (Nat.choose m k : ℝ) * ((m : ℝ) - (k : ℝ)) / (m : ℝ) := (eq_div_iff hm0).mpr <| by
    have hnat := Nat.choose_mul_succ_eq (m - 1) k
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hnat
    have hcast : (Nat.choose (m - 1) k : ℝ) * (m : ℝ) =
        (Nat.choose m k : ℝ) * ((m - k : ℕ) : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub hk₂'.le] at hcast
  rw [hch1, hch2]
  field_simp [hm0, hk0, hch0, hden0]
  ring

/-- Equalizer Rule for $k$-subset selection channels: $R_{\mathrm{M}}^*(Q) =
R_{\mathrm{B}}^*(Q; \mathrm{Unif})$. -/
theorem optMinimaxRisk_subsetSelectionChannel (m : ℕ) (hm : 2 ≤ m) {γ ε : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hε : 0 ≤ ε)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < Fintype.card (Fin m)) :
    (hypothesisTestingScenario m hm hγ₀ hγ₁).optMinimaxRisk
        (subsetSelectionChannel (Fin m) hε k hk₁ hk₂) =
      (hypothesisTestingScenario m hm hγ₀ hγ₁).optBayesRisk (uniformFinPrior m)
        (subsetSelectionChannel (Fin m) hε k hk₁ hk₂) := by
  have _ : IsProbabilityMeasure (uniformFinPrior m) :=
    isProbabilityMeasure_uniformFinPrior (by omega)
  have _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  exact ((hypothesisTestingScenario m hm hγ₀ hγ₁).equalizer_optMinimaxRisk_eq_optBayesRisk
    (uniformFinPrior m) (subsetSelectionChannel (Fin m) hε k hk₁ hk₂) (subsetUniformRule m k hk₁)
    (1 - (1 - γ) / (m : ℝ) - γ * Real.exp ε / ((k : ℝ) * Real.exp ε + (m : ℝ) - (k : ℝ)))
    (subsetUniformRule_attains_optBayesRisk m hm hγ₀ hγ₁ hε hk₁ hk₂)
    (hypothesisTestingScenario_risk_subsetUniformRule_const m hm hγ₀ hγ₁ hε hk₁ hk₂)).1

/-- Equality of minimax and Bayesian optimal PUTs (Section IV-A,
`\label{eq:PUT_B_eq_PUT_M_1}`–`\label{eq:PUT_B_eq_PUT_M_2}`):
$\mathrm{PUT}_{\mathrm{M}}(\mathrm{Fin}\ m, \varepsilon) =
\mathrm{PUT}_{\mathrm{B}}(\mathrm{Fin}\ m, \varepsilon; \mathrm{Unif})$. -/
theorem hypothesisTestingScenario_putMinimax_eq_putBayes (m : ℕ) (hm : 2 ≤ m)
    {γ ε : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hε : 0 < ε) :
    (hypothesisTestingScenario m hm hγ₀ hγ₁).putMinimax ε =
      (hypothesisTestingScenario m hm hγ₀ hγ₁).putBayes ε (uniformFinPrior m) := by
  let S := hypothesisTestingScenario m hm hγ₀ hγ₁
  have _ : IsProbabilityMeasure (uniformFinPrior m) :=
    isProbabilityMeasure_uniformFinPrior (by omega)
  have _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have h1_lt : 1 < Fintype.card (Fin m) := by rw [Fintype.card_fin]; omega
  let Q₁ := subsetSelectionChannel (Fin m) hε.le 1 (by omega) h1_lt
  have hle : S.putMinimax ε ≤ S.putBayes ε (uniformFinPrior m) := by
    calc S.putMinimax ε
        ≤ S.optMinimaxRisk Q₁ := by
          rw [S.putMinimax_apply]
          exact csInf_le (S.bddBelow_optMinimaxRisk _)
            ⟨Q₁, subsetSelectionChannel_mem_epsLDPChannels (Fin m) hε.le 1 (by omega) h1_lt, rfl⟩
      _ = S.optBayesRisk (uniformFinPrior m) Q₁ :=
          optMinimaxRisk_subsetSelectionChannel m hm hγ₀ hγ₁ hε.le (by omega) h1_lt
      _ = S.putBayes ε (uniformFinPrior m) :=
          (S.isOptimalBayesLDPChannel_iff.mp
            (hypothesisTestingScenario_isOptimalBayesLDPChannel_one m hm hγ₀ hγ₁ hε)).2
  exact le_antisymm hle (S.putBayes_le_putMinimax hε.le (uniformFinPrior m))

/-- Closed-form optimal minimax privacy-utility trade-off for $m$-ary hypothesis testing:
$\mathrm{PUT}_{\mathrm{M}}(\mathrm{Fin}\ m, \varepsilon) =
1 - \frac{1 - \gamma}{m} - \frac{\gamma e^\varepsilon}{e^\varepsilon + m - 1}$. -/
theorem hypothesisTestingScenario_putMinimax (m : ℕ) (hm : 2 ≤ m)
    {γ ε : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hε : 0 < ε) :
    (hypothesisTestingScenario m hm hγ₀ hγ₁).putMinimax ε =
      1 - (1 - γ) / (m : ℝ) - γ * Real.exp ε / (Real.exp ε + (m : ℝ) - 1) := by
  rw [hypothesisTestingScenario_putMinimax_eq_putBayes m hm hγ₀ hγ₁ hε,
    hypothesisTestingScenario_putBayes m hm hγ₀ hγ₁ hε]

/-- The $1$-subset selection channel is an optimal minimax $\varepsilon$-LDP channel. -/
theorem hypothesisTestingScenario_isOptimalMinimaxLDPChannel_one (m : ℕ) (hm : 2 ≤ m)
    {γ ε : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hε : 0 < ε) :
    (hypothesisTestingScenario m hm hγ₀ hγ₁).IsOptimalMinimaxLDPChannel ε
      (subsetSelectionChannel (Fin m) hε.le 1 (by omega)
        (by rw [Fintype.card_fin]; omega)) := by
  have h1_lt : 1 < Fintype.card (Fin m) := by rw [Fintype.card_fin]; omega
  rw [DecisionScenario.isOptimalMinimaxLDPChannel_iff]
  refine ⟨subsetSelectionChannel_mem_epsLDPChannels (Fin m) hε.le 1 (by omega) h1_lt, ?_⟩
  rw [optMinimaxRisk_subsetSelectionChannel m hm hγ₀ hγ₁ hε.le (by omega) h1_lt,
    optBayesRisk_subsetSelectionChannel m hm hγ₀ hγ₁ hε.le (by omega) h1_lt,
    hypothesisTestingScenario_putMinimax m hm hγ₀ hγ₁ hε]
  simp

end Papers.arxiv_2605_02319

end

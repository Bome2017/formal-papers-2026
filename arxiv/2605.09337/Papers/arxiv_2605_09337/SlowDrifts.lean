module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anik Kumar Paul, Nibedita Roy, Nagesh
   Talagani, Swetha Ganesh, Gugan Thoppe, Alexandre Reiffers-Masson, "Adversary-Robust Learning
   from Fully Asynchronous Directional Derivative Estimates", arXiv:2605.09337 (v1),
   https://arxiv.org/abs/2605.09337. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2605_09337.Setup

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Slow-Timescale Drift Decomposition and Uniform Asynchronous Arrivals

This module formalizes the deterministic and conditional slow-timescale drift analysis from
Section 2.3 and Appendix B of `arXiv:2605.09337v1`:

1. **Slow-timescale ideal drift $g(x, y)$ and tracking-bias drift $b(x, y)$**
   (`idealSlowDrift`, `biasSlowDrift`, `idealSlowDrift_add_biasSlowDrift`,
   `biasSlowDrift_eq_zero_of_eq`, `norm_idealSlowDrift_le`,
   `inner_gradf_idealSlowDrift_le`, `inner_gradf_biasSlowDrift_le`): exact decomposition of the
   full signed worker drift into adversarial-plus-ideal honest drift $g(x, y)$ and honest
   tracking residual $b(x, y)$, directional-margin descent
   $\langle \nabla f(x), g(x, y) \rangle \le -\eta \|\nabla f(x)\|_1$, and sign-perturbation bound
   $\langle \nabla f(x), b(x, y) \rangle \le 2 \sum_{w \in \mathcal{A}^c}
   \|y^{(w)} - (A^{(w)})^\top \nabla f(x)\|_1$.
2. **Uniform asynchronous arrival process and slow-drift properties**
   (`HasUniformArrival`, `HasUniformArrival.condExp_pullOut`, `condExp_asyncSlowDrift_eq`,
   `norm_asyncSlowDrift_omega_le`): conditional pull-out calculus for uniformly arriving
   worker-direction pairs $(l_n, i_n) \in \mathrm{Fin}\,N \times \mathrm{Fin}\,m$,
   $\mathbb{E}[\widetilde{g}(n) \mid \mathcal{F}_n] = g(x_n, y_n) + b(x_n, y_n)$ a.s., and the
   uniform norm bound $\|\widetilde{g}(n)\| \le m N \bar{A}$.

## Main declarations

* `Papers.arxiv_2605_09337.idealSlowDrift`, `Papers.arxiv_2605_09337.biasSlowDrift`,
  `Papers.arxiv_2605_09337.idealSlowDrift_add_biasSlowDrift`,
  `Papers.arxiv_2605_09337.biasSlowDrift_eq_zero_of_eq`,
  `Papers.arxiv_2605_09337.norm_idealSlowDrift_le`,
  `Papers.arxiv_2605_09337.inner_gradf_idealSlowDrift_le`,
  `Papers.arxiv_2605_09337.inner_gradf_biasSlowDrift_le`.
* `Papers.arxiv_2605_09337.exists_hasDirectionalMargin_all`.
* `Papers.arxiv_2605_09337.HasUniformArrival`,
  `Papers.arxiv_2605_09337.HasUniformArrival.condExp_pullOut`,
  `Papers.arxiv_2605_09337.condExp_asyncSlowDrift_eq`,
  `Papers.arxiv_2605_09337.norm_asyncSlowDrift_omega_le`.

## Source correspondence

* `neurips_2026.tex` (`arXiv:2605.09337v1`):
  * Equation (`\label{e:filtration.defn}`, lines 563–572): `HasUniformArrival`.
  * Lemma B.3 (`\label{lem:drift_g}`, lines 3499–3560): `idealSlowDrift`, `biasSlowDrift`,
    `idealSlowDrift_add_biasSlowDrift`, `norm_idealSlowDrift_le`,
    `condExp_asyncSlowDrift_eq`, `norm_asyncSlowDrift_omega_le`.
  * Lemma B.8 Steps 1–2 (lines 4455–4565): `inner_gradf_idealSlowDrift_le`,
    `inner_gradf_biasSlowDrift_le`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory Metric Set
open scoped Topology InnerProductSpace NNReal ENNReal ProbabilityTheory

namespace Papers.arxiv_2605_09337

/-! ### 1. Slow-Timescale Ideal Drift $g(x, y)$ and Tracking-Bias Drift $b(x, y)$ -/

/-- Ideal slow-timescale drift $g(x, y)$ from Lemma B.3 (`\label{lem:drift_g}`, lines 3509–3511):
$g(x, y) = \sum_{w \in \mathcal{A}} A^{(w)} \mathrm{sign}(-y^{(w)}) +
\sum_{w \in \mathcal{A}^c} A^{(w)} \mathrm{sign}(-(A^{(w)})^\top \nabla f(x))$. -/
noncomputable def idealSlowDrift {d N m : ℕ} (A : WorkerDictionary d N m)
    (A_adv : Finset (Fin N)) (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : Fin N → EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin d) :=
  (∑ w ∈ A_adv, dictApply A w (vecSgn (-y w))) +
    ∑ w ∈ A_advᶜ, dictApply A w (vecSgn (-dictTranspose A w (gradf x)))

/-- Definitional expansion of `idealSlowDrift`. -/
theorem idealSlowDrift_def {d N m : ℕ} (A : WorkerDictionary d N m) (A_adv : Finset (Fin N))
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : Fin N → EuclideanSpace ℝ (Fin m)) :
    idealSlowDrift A A_adv gradf x y =
      (∑ w ∈ A_adv, dictApply A w (vecSgn (-y w))) +
        ∑ w ∈ A_advᶜ, dictApply A w (vecSgn (-dictTranspose A w (gradf x))) := by rfl

/-- Slow-timescale tracking-bias drift $b(x, y)$ from Lemma B.3 (`\label{lem:drift_g}`,
lines 3512–3514):
$b(x, y) = \sum_{w \in \mathcal{A}^c} A^{(w)} \mathrm{sign}(-y^{(w)}) -
\sum_{w \in \mathcal{A}^c} A^{(w)} \mathrm{sign}(-(A^{(w)})^\top \nabla f(x))$. -/
noncomputable def biasSlowDrift {d N m : ℕ} (A : WorkerDictionary d N m)
    (A_adv : Finset (Fin N)) (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : Fin N → EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin d) :=
  (∑ w ∈ A_advᶜ, dictApply A w (vecSgn (-y w))) -
    ∑ w ∈ A_advᶜ, dictApply A w (vecSgn (-dictTranspose A w (gradf x)))

/-- Definitional expansion of `biasSlowDrift`. -/
theorem biasSlowDrift_def {d N m : ℕ} (A : WorkerDictionary d N m) (A_adv : Finset (Fin N))
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : Fin N → EuclideanSpace ℝ (Fin m)) :
    biasSlowDrift A A_adv gradf x y =
      (∑ w ∈ A_advᶜ, dictApply A w (vecSgn (-y w))) -
        ∑ w ∈ A_advᶜ, dictApply A w (vecSgn (-dictTranspose A w (gradf x))) := by rfl

/-- Exact algebraic decomposition of the full signed worker sum into `idealSlowDrift` plus
`biasSlowDrift` (`\label{lem:drift_g}`, lines 3535–3551). -/
theorem idealSlowDrift_add_biasSlowDrift {d N m : ℕ} (A : WorkerDictionary d N m)
    (A_adv : Finset (Fin N)) (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : Fin N → EuclideanSpace ℝ (Fin m)) :
    idealSlowDrift A A_adv gradf x y + biasSlowDrift A A_adv gradf x y =
      ∑ w : Fin N, dictApply A w (vecSgn (-y w)) := by
  rw [idealSlowDrift_def, biasSlowDrift_def, add_add_sub_cancel, Finset.sum_add_sum_compl]

/-- When all honest worker states match the true directional gradients
$y^{(w)} = (A^{(w)})^\top \nabla f(x)$ for $w \in \mathcal{A}^c$, the tracking-bias drift
$b(x, y)$ vanishes (used on line 4798). -/
theorem biasSlowDrift_eq_zero_of_eq {d N m : ℕ} (A : WorkerDictionary d N m)
    (A_adv : Finset (Fin N)) (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : Fin N → EuclideanSpace ℝ (Fin m))
    (hy : ∀ w ∈ A_advᶜ, y w = dictTranspose A w (gradf x)) :
    biasSlowDrift A A_adv gradf x y = 0 := by
  rw [biasSlowDrift_def, sub_eq_zero]
  exact Finset.sum_congr rfl fun w hw ↦ by rw [hy w hw]

/-- Uniform norm bound on `idealSlowDrift` under `IsDictionaryBound A A_bar`:
`‖idealSlowDrift A A_adv gradf x y‖ ≤ m * N * A_bar`. -/
theorem norm_idealSlowDrift_le {d N m : ℕ} {A : WorkerDictionary d N m} {A_bar : ℝ}
    (hA : IsDictionaryBound A A_bar) (A_adv : Finset (Fin N))
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : Fin N → EuclideanSpace ℝ (Fin m)) :
    ‖idealSlowDrift A A_adv gradf x y‖ ≤ (m : ℝ) * (N : ℝ) * A_bar := by
  rw [idealSlowDrift_def]
  have h1 : ‖∑ w ∈ A_adv, dictApply A w (vecSgn (-y w))‖ ≤
      (A_adv.card : ℝ) * ((m : ℝ) * A_bar) := by
    refine (norm_sum_le _ _).trans ?_
    simpa using Finset.sum_le_sum fun w (_ : w ∈ A_adv) ↦ norm_dictApply_vecSgn_le hA w (-y w)
  have h2 : ‖∑ w ∈ A_advᶜ, dictApply A w (vecSgn (-dictTranspose A w (gradf x)))‖ ≤
      (A_advᶜ.card : ℝ) * ((m : ℝ) * A_bar) := by
    refine (norm_sum_le _ _).trans ?_
    simpa using Finset.sum_le_sum fun w (_ : w ∈ A_advᶜ) ↦
      norm_dictApply_vecSgn_le hA w (-dictTranspose A w (gradf x))
  have hcard_nat : A_adv.card + A_advᶜ.card = N := by
    simp [Finset.card_add_card_compl A_adv]
  have hcard : (A_adv.card : ℝ) + (A_advᶜ.card : ℝ) = (N : ℝ) := by exact_mod_cast hcard_nat
  calc ‖(∑ w ∈ A_adv, dictApply A w (vecSgn (-y w))) +
          ∑ w ∈ A_advᶜ, dictApply A w (vecSgn (-dictTranspose A w (gradf x)))‖
      ≤ (A_adv.card : ℝ) * ((m : ℝ) * A_bar) + (A_advᶜ.card : ℝ) * ((m : ℝ) * A_bar) :=
        (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = ((A_adv.card : ℝ) + (A_advᶜ.card : ℝ)) * ((m : ℝ) * A_bar) := by ring
    _ = (m : ℝ) * (N : ℝ) * A_bar := by rw [hcard]; ring

/-- Uniform directional margin `HasDirectionalMargin A A_adv η` for every dimension `d : ℕ`
(extending `SatisfiesDirectionalRobustness.exists_hasDirectionalMargin` to `d = 0`). -/
theorem exists_hasDirectionalMargin_all {d N m : ℕ} {A : WorkerDictionary d N m}
    {A_adv : Finset (Fin N)} (hA : SatisfiesDirectionalRobustness A A_adv) :
    ∃ η > 0, HasDirectionalMargin A A_adv η := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, one_pos, one_pos, fun S _ x ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim x 0
    simp [hx]
  · exact hA.exists_hasDirectionalMargin hd

/-- Step 1 of Lemma B.8 (lines 4455–4509): under `HasDirectionalMargin A A_adv η`, the ideal
slow-timescale drift $g(x, y)$ satisfies the strict $\ell^1$ descent inequality
$\langle \nabla f(x), g(x, y) \rangle \le -\eta \|\nabla f(x)\|_1$ for every $x$ and every (even
adversarial) state $y$. -/
theorem inner_gradf_idealSlowDrift_le {d N m : ℕ} {A : WorkerDictionary d N m}
    {A_adv : Finset (Fin N)} {η : ℝ} (hmargin : HasDirectionalMargin A A_adv η)
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : Fin N → EuclideanSpace ℝ (Fin m)) :
    inner ℝ (gradf x) (idealSlowDrift A A_adv gradf x y) ≤ -η * l1Norm (gradf x) := by
  rw [idealSlowDrift_def, inner_add_right, inner_sum, inner_sum]
  have hadv : ∑ w ∈ A_adv, inner ℝ (gradf x) (dictApply A w (vecSgn (-y w))) ≤
      ∑ w ∈ A_adv, l1Norm (dictTranspose A w (gradf x)) := by
    refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [inner_eq_inner_dictTranspose_of_dictApply]
    exact (le_abs_self _).trans
      (abs_inner_le_l1Norm_of_abs_le_one (abs_vecSgn_apply_le_one (-y w)))
  have hhon : ∑ w ∈ A_advᶜ,
      inner ℝ (gradf x) (dictApply A w (vecSgn (-dictTranspose A w (gradf x)))) =
      -∑ w ∈ A_advᶜ, l1Norm (dictTranspose A w (gradf x)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ by
      rw [inner_eq_inner_dictTranspose_of_dictApply, inner_vecSgn_neg]
  have hdom := hmargin.2 A_adv le_rfl (gradf x)
  linarith

/-- Step 2 of Lemma B.8 (lines 4514–4565): the tracking-bias drift $b(x, y)$ satisfies
$\langle \nabla f(x), b(x, y) \rangle \le 2 \sum_{w \in \mathcal{A}^c}
\|y^{(w)} - (A^{(w)})^\top \nabla f(x)\|_1$. -/
theorem inner_gradf_biasSlowDrift_le {d N m : ℕ} (A : WorkerDictionary d N m)
    (A_adv : Finset (Fin N)) (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : Fin N → EuclideanSpace ℝ (Fin m)) :
    inner ℝ (gradf x) (biasSlowDrift A A_adv gradf x y) ≤
      2 * ∑ w ∈ A_advᶜ, l1Norm (y w - dictTranspose A w (gradf x)) := by
  rw [biasSlowDrift_def, ← Finset.sum_sub_distrib, inner_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  rw [← dictApply_sub, inner_eq_inner_dictTranspose_of_dictApply]
  exact inner_vecSgn_neg_sub_le_two_l1Norm (dictTranspose A w (gradf x)) (y w)

/-! ### 2. Uniform Asynchronous Arrival and Lemma B.3 -/

private theorem measurable_scalarSgn : Measurable ODE.scalarSgn := by
  have heq : ODE.scalarSgn = fun x : ℝ ↦ if 0 < x then 1 else if x < 0 then -1 else 0 :=
    funext ODE.scalarSgn_def
  rw [heq]
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const ?_
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const

private theorem stronglyMeasurable_eval_euclideanSpace {Ω : Type*} {m : MeasurableSpace Ω}
    {k : ℕ} {f : Ω → EuclideanSpace ℝ (Fin k)} (hf : StronglyMeasurable[m] f) (j : Fin k) :
    StronglyMeasurable[m] (fun ω ↦ f ω j) :=
  ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).continuous).comp_stronglyMeasurable hf

private theorem apply_eq_sum_indicator {N m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (V : Fin N → Fin m → E) (l₀ : Fin N) (i₀ : Fin m) :
    V l₀ i₀ = ∑ w : Fin N, ∑ j : Fin m,
      (if l₀ = w ∧ i₀ = j then (1 : ℝ) else 0) • V w j := by
  rw [Finset.sum_eq_single l₀]
  · rw [Finset.sum_eq_single i₀]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro hi₀; exact False.elim (hi₀ (Finset.mem_univ i₀))
  · intro w _ hw
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hw.symm]
  · intro hl₀; exact False.elim (hl₀ (Finset.mem_univ l₀))

/-- Sequential uniform asynchronous arrival process across all steps $n \ge 0$ with respect to a
filtration $\mathcal{F}_n$: at each step $n$, a single worker $l_n \in \mathrm{Fin}\,N$ and
direction $i_n \in \mathrm{Fin}\,m$ ($m, N > 0$) arrive with conditional probability
$\mathbb{P}(l_n = w, i_n = j \mid \mathcal{F}_n) = \frac{1}{m N}$. -/
structure HasUniformArrival {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) {N m : ℕ}
    (l : ℕ → Ω → Fin N) (i : ℕ → Ω → Fin m) : Prop where
  /-- Positivity of dictionary size $m > 0$. -/
  m_pos : 0 < m
  /-- Positivity of worker count $N > 0$. -/
  N_pos : 0 < N
  /-- Strong $\mathcal{F}_{n+1}$-measurability of each arrival indicator. -/
  stronglyMeasurable_indicator : ∀ (n : ℕ) (w : Fin N) (j : Fin m),
    StronglyMeasurable[ℱ (n + 1)]
      (fun ω ↦ if l n ω = w ∧ i n ω = j then (1 : ℝ) else 0)
  /-- Uniform conditional arrival probability
  $\mathbb{P}(l_n = w, i_n = j \mid \mathcal{F}_n) = (m N)^{-1}$. -/
  condExp_indicator : ∀ (n : ℕ) (w : Fin N) (j : Fin m),
    μ[fun ω ↦ if l n ω = w ∧ i n ω = j then (1 : ℝ) else 0 | ℱ n] =ᵐ[μ]
      fun _ ↦ ((m : ℝ) * (N : ℝ))⁻¹

/-- Tower reduction: a `HasUniformArrival` process with respect to a larger filtration `𝒢`
(`ℱ n ≤ 𝒢 n`) whose indicators are `ℱ (n + 1)`-measurable also satisfies `HasUniformArrival` with
respect to `ℱ`. -/
theorem HasUniformArrival.of_filtration_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ 𝒢 : Filtration ℕ mΩ}
    {N m : ℕ} {l : ℕ → Ω → Fin N} {i : ℕ → Ω → Fin m}
    (hunif : HasUniformArrival μ 𝒢 l i) (hFG : ∀ n, ℱ n ≤ 𝒢 n)
    (hmeas : ∀ (n : ℕ) (w : Fin N) (j : Fin m),
      StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ if l n ω = w ∧ i n ω = j then (1 : ℝ) else 0)) :
    HasUniformArrival μ ℱ l i where
  m_pos := hunif.m_pos
  N_pos := hunif.N_pos
  stronglyMeasurable_indicator := hmeas
  condExp_indicator n w j := by
    have htower :
        μ[fun ω ↦ if l n ω = w ∧ i n ω = j then (1 : ℝ) else 0 | ℱ n] =ᵐ[μ]
          μ[μ[fun ω ↦ if l n ω = w ∧ i n ω = j then (1 : ℝ) else 0 | 𝒢 n] | ℱ n] :=
      (condExp_condExp_of_le (hFG n) (𝒢.le n)).symm
    have hconst : μ[fun _ : Ω ↦ ((m : ℝ) * (N : ℝ))⁻¹ | ℱ n] =
        fun _ : Ω ↦ ((m : ℝ) * (N : ℝ))⁻¹ :=
      condExp_const (ℱ.le n) (((m : ℝ) * (N : ℝ))⁻¹)
    filter_upwards [htower, condExp_congr_ae (hunif.condExp_indicator n w j)] with ω ht hc
    rw [ht, hc, hconst]

/-- General conditional expectation pull-out theorem for a uniform worker-direction arrival
$(l_n, i_n)$ acting on an `ℱ n`-strongly measurable integrable family
`V : Ω → Fin N → Fin m → E`. -/
theorem HasUniformArrival.condExp_pullOut {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {N m : ℕ} {l : ℕ → Ω → Fin N} {i : ℕ → Ω → Fin m}
    (hunif : HasUniformArrival μ ℱ l i) (n : ℕ)
    {V : Ω → Fin N → Fin m → E}
    (hV_meas : ∀ w j, StronglyMeasurable[ℱ n] (fun ω ↦ V ω w j))
    (hV_int : ∀ w j, Integrable (fun ω ↦ V ω w j) μ) :
    μ[fun ω ↦ V ω (l n ω) (i n ω) | ℱ n] =ᵐ[μ]
      fun ω ↦ ((m : ℝ) * (N : ℝ))⁻¹ • ∑ w : Fin N, ∑ j : Fin m, V ω w j := by
  let ind : Fin N → Fin m → Ω → ℝ := fun w j ω ↦
    if l n ω = w ∧ i n ω = j then (1 : ℝ) else 0
  have hind_meas : ∀ w j, StronglyMeasurable (ind w j) := fun w j ↦
    (hunif.stronglyMeasurable_indicator n w j).mono (ℱ.le (n + 1))
  have hind_bdd : ∀ w j ω, ‖ind w j ω‖ ≤ 1 := fun w j ω ↦ by
    dsimp [ind]; split_ifs <;> norm_num
  have hind_int : ∀ w j, Integrable (ind w j) μ := fun w j ↦
    Integrable.of_bound (hind_meas w j).aestronglyMeasurable 1 (ae_of_all _ (hind_bdd w j))
  have hterm_int : ∀ w j, Integrable (fun ω ↦ ind w j ω • V ω w j) μ := fun w j ↦
    (hV_int w j).bdd_smul 1 (hind_meas w j).aestronglyMeasurable (ae_of_all _ (hind_bdd w j))
  have hterm_ce : ∀ w j,
      μ[fun ω ↦ ind w j ω • V ω w j | ℱ n] =ᵐ[μ]
        fun ω ↦ ((m : ℝ) * (N : ℝ))⁻¹ • V ω w j := fun w j ↦ by
    have hpull : μ[ind w j • (fun ω ↦ V ω w j) | ℱ n] =ᵐ[μ]
        μ[ind w j | ℱ n] • (fun ω ↦ V ω w j) :=
      condExp_smul_of_aestronglyMeasurable_right (hind_int w j) (hterm_int w j)
        (hV_meas w j).aestronglyMeasurable
    filter_upwards [hpull, hunif.condExp_indicator n w j] with ω hp hce
    change μ[ind w j • (fun ω' ↦ V ω' w j) | ℱ n] ω = ((m : ℝ) * (N : ℝ))⁻¹ • V ω w j
    rw [hp, Pi.smul_apply', hce]
  have hinner_sum : ∀ w : Fin N,
      μ[∑ j : Fin m, (fun ω ↦ ind w j ω • V ω w j) | ℱ n] =ᵐ[μ]
        fun ω ↦ ∑ j : Fin m, ((m : ℝ) * (N : ℝ))⁻¹ • V ω w j := fun w ↦ by
    have hsum := condExp_finsetSum (s := Finset.univ)
      (f := fun j ω ↦ ind w j ω • V ω w j) (fun j _ ↦ hterm_int w j) (ℱ n)
    have hall : (∑ j : Fin m, μ[fun ω ↦ ind w j ω • V ω w j | ℱ n]) =ᵐ[μ]
        ∑ j : Fin m, (fun ω ↦ ((m : ℝ) * (N : ℝ))⁻¹ • V ω w j) :=
      eventuallyEq_sum fun j _ ↦ hterm_ce w j
    filter_upwards [hsum, hall] with ω hs ha
    rw [hs, ha]; simp [Finset.sum_apply]
  have houter_sum :
      μ[∑ w : Fin N, ∑ j : Fin m, (fun ω ↦ ind w j ω • V ω w j) | ℱ n] =ᵐ[μ]
        fun ω ↦ ((m : ℝ) * (N : ℝ))⁻¹ • ∑ w : Fin N, ∑ j : Fin m, V ω w j := by
    have hsum := condExp_finsetSum (s := Finset.univ)
      (f := fun w ↦ ∑ j : Fin m, fun ω ↦ ind w j ω • V ω w j)
      (fun w _ ↦ integrable_finsetSum' _ fun j _ ↦ hterm_int w j) (ℱ n)
    have hall : (∑ w : Fin N, μ[∑ j : Fin m, (fun ω ↦ ind w j ω • V ω w j) | ℱ n]) =ᵐ[μ]
        ∑ w : Fin N, (fun ω ↦ ∑ j : Fin m, ((m : ℝ) * (N : ℝ))⁻¹ • V ω w j) :=
      eventuallyEq_sum fun w _ ↦ hinner_sum w
    filter_upwards [hsum, hall] with ω hs ha
    rw [hs, ha]; simp [Finset.sum_apply, Finset.smul_sum]
  have hpt : (fun ω ↦ V ω (l n ω) (i n ω)) =
      ∑ w : Fin N, ∑ j : Fin m, (fun ω ↦ ind w j ω • V ω w j) := by
    ext ω; simpa [Finset.sum_apply, ind] using apply_eq_sum_indicator (V ω) (l n ω) (i n ω)
  rwa [hpt]

/-- **Lemma B.3(a)** (`\label{lem:drift_g}`, lines 3501–3516): conditional expectation of the
asynchronous slow-timescale drift $\widetilde{g}(n)$ given $\mathcal{F}_n$:
$\mathbb{E}[\widetilde{g}(n) \mid \mathcal{F}_n] = g(x_n, y_n) + b(x_n, y_n)$ almost surely. -/
theorem condExp_asyncSlowDrift_eq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {d N m : ℕ} (A : WorkerDictionary d N m) (A_adv : Finset (Fin N))
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {l : ℕ → Ω → Fin N} {i : ℕ → Ω → Fin m}
    (hunif : HasUniformArrival μ ℱ l i)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)) (n : ℕ)
    (hy_meas : ∀ w, StronglyMeasurable[ℱ n] (fun ω ↦ y n ω w)) :
    μ[fun ω ↦ asyncSlowDrift A (y n ω) (l n ω) (i n ω) | ℱ n] =ᵐ[μ]
      fun ω ↦ idealSlowDrift A A_adv gradf (x n ω) (y n ω) +
        biasSlowDrift A A_adv gradf (x n ω) (y n ω) := by
  let V : Ω → Fin N → Fin m → EuclideanSpace ℝ (Fin d) :=
    fun ω w j ↦ asyncSlowDrift A (y n ω) w j
  have hV_eq : ∀ w j, (fun ω ↦ V ω w j) =
      fun ω ↦ ((m : ℝ) * (N : ℝ) * ODE.scalarSgn (-y n ω w j)) • A w j := fun w j ↦
    funext fun ω ↦ asyncSlowDrift_def A (y n ω) w j
  have hV_meas : ∀ w j, StronglyMeasurable[ℱ n] (fun ω ↦ V ω w j) := fun w j ↦ by
    rw [hV_eq w j]
    have hcoord : StronglyMeasurable[ℱ n] (fun ω ↦ -y n ω w j) :=
      (stronglyMeasurable_eval_euclideanSpace (hy_meas w) j).neg
    have hsgn : StronglyMeasurable[ℱ n] (fun ω ↦ ODE.scalarSgn (-y n ω w j)) :=
      (measurable_scalarSgn.comp hcoord.measurable).stronglyMeasurable
    exact (hsgn.const_mul ((m : ℝ) * (N : ℝ))).smul stronglyMeasurable_const
  have hV_int : ∀ w j, Integrable (fun ω ↦ V ω w j) μ := fun w j ↦ by
    refine Integrable.of_bound ((hV_meas w j).mono (ℱ.le n)).aestronglyMeasurable
      (((m : ℝ) * (N : ℝ)) * ‖A w j‖) (ae_of_all _ fun ω ↦ ?_)
    rw [congr_fun (hV_eq w j) ω, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
      Nat.abs_cast, Nat.abs_cast]
    calc (m : ℝ) * (N : ℝ) * |ODE.scalarSgn (-y n ω w j)| * ‖A w j‖
        ≤ (m : ℝ) * (N : ℝ) * 1 * ‖A w j‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left (ODE.abs_scalarSgn_le_one _) (by positivity)
      _ = ((m : ℝ) * (N : ℝ)) * ‖A w j‖ := by ring
  have hmN_ne : (m : ℝ) * (N : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hunif.m_pos.ne') (Nat.cast_ne_zero.mpr hunif.N_pos.ne')
  filter_upwards [hunif.condExp_pullOut n hV_meas hV_int] with ω hω
  rw [hω]
  dsimp [V]
  rw [sum_asyncSlowDrift A (y n ω), smul_smul, inv_mul_cancel₀ hmN_ne, one_smul,
    idealSlowDrift_add_biasSlowDrift]

/-- **Lemma B.3(b)** (`\label{lem:drift_g}`, lines 3518–3521): uniform pointwise norm bound
$\|\widetilde{g}(n)(\omega)\| \le m N \bar{A}$. -/
theorem norm_asyncSlowDrift_omega_le {Ω : Type*} {d N m : ℕ}
    {A : WorkerDictionary d N m} {A_bar : ℝ} (hA : IsDictionaryBound A A_bar)
    (y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m))
    (l : ℕ → Ω → Fin N) (i : ℕ → Ω → Fin m) (n : ℕ) (ω : Ω) :
    ‖asyncSlowDrift A (y n ω) (l n ω) (i n ω)‖ ≤ (m : ℝ) * (N : ℝ) * A_bar :=
  norm_asyncSlowDrift_le hA (y n ω) (l n ω) (i n ω)

end Papers.arxiv_2605_09337

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuche Wang, Adarsh Barik, Vincent Y. F.
   Tan, "Bandit Convex Optimization with Gradient Prediction Adaptivity", arXiv:2605.22191 (v1),
   https://arxiv.org/abs/2605.22191v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22191.Defs
public import PaperLib.Probability.Decision.OnlineRegret.MinimaxLowerBound
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Information-Theoretic Minimax Regret Lower Bound in Terms of Prediction Error

Formalization of the prediction-error minimax lower bound for convex, $L$-Lipschitz, $0$-smooth
linear losses over a well-rounded convex domain $\mathcal{X} \subset \mathbb{R}^d$ against any
non-anticipating learning algorithm (one-point, two-point, or full-information, with optional
exogenous randomness) and any admissible non-anticipating clipped prediction policy.

## Main declarations

- `Papers.arxiv_2605_22191.exists_diam_attaining_pair`,
  `Papers.arxiv_2605_22191.unitDiamDir`, `Papers.arxiv_2605_22191.diamMidpoint`,
  `Papers.arxiv_2605_22191.diamMidpoint_add_smul_mem`: compactness attainment of a
  diameter-attaining pair $x_+, x_- \in \mathcal{X}$ and containment of the connecting segment in
  $\mathcal{X}$.
- `Papers.arxiv_2605_22191.rademacherMeasure`,
  `Papers.arxiv_2605_22191.rademacherProdMeasure`,
  `Papers.arxiv_2605_22191.causalFiltration`,
  `Papers.arxiv_2605_22191.condExp_rademacherSign_eq_zero`: uniform Rademacher measure,
  product space with exogenous algorithm randomness, causal history filtration, and martingale
  zero-mean property $\mathbb{E}[\zeta_t \mid \mathcal{H}_{t-1}] = 0$.
- `Papers.arxiv_2605_22191.linearAdvGrad`, `Papers.arxiv_2605_22191.linearAdvLoss`,
  `Papers.arxiv_2605_22191.randExpectedPredError`,
  `Papers.arxiv_2605_22191.zeroPredictor`,
  `Papers.arxiv_2605_22191.intrinsicPredError_linearAdvLoss_eq`: hard Rademacher linear loss
  distribution $\mathcal{D}_S$, optimality of $m_t \equiv 0$, and $\bar{S}_T^\star = S$.
- `Papers.arxiv_2605_22191.expected_cum_linearAdvLoss_eq_zero`,
  `Papers.arxiv_2605_22191.khintchine_abs_rademacherWalk_ge`: vanishing expected learner loss and
  sharp Khintchine lower bound $\mathbb{E}[|\sum_t \zeta_t|] \ge \frac{1}{\sqrt{2}}\sqrt{T}$
  proved directly via binomial telescoping and central binomial bounds.
- `Papers.arxiv_2605_22191.minimax_linear_lower_bound`,
  `Papers.arxiv_2605_22191.exists_minimax_linear_lower_bound`,
  `Papers.arxiv_2605_22191.minimax_linear_nonvacuity`: explicit
  $\frac{1}{2\sqrt{2}} D \sqrt{S}$ minimax regret lower bound, universal existential form, and
  intended-domain non-vacuity check on `unitBallDomain 2`.

## Source correspondence

Corresponds to `arXiv:2605.22191v1`, Section `sec:tp-vr-minimax` (`twopoint_vr.tex`) and
Appendix `app_two_point.tex`:
- Theorem `thm:lb-linear` (`eqn:lower_bd_S`): `minimax_linear_lower_bound`,
  `exists_minimax_linear_lower_bound`.
- Equation `eq:expectation_lower` & $\bar S_T^\star(\mathcal D_S, A) = S$:
  `randExpectedPredError_linearAdvLoss_eq`, `intrinsicPredError_linearAdvLoss_eq`.
- Equations `eq:restrict_to_segment`--`eq:regret_lower_before_scaling`:
  `diamMidpoint_add_smul_mem`, `expected_cum_linearAdvLoss_eq_zero`,
  `sum_linearAdvLoss_advComparator`, `khintchine_abs_rademacherWalk_ge`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_22191

/-! ### Diameter Attainment and Segment Containment -/

/-- Every well-rounded compact nonempty domain `dom.X` contains a pair `x_plus, x_minus` attaining
its Euclidean diameter `dom.D`. -/
theorem exists_diam_attaining_pair {d : ℕ} (dom : BcoDomain d) :
    ∃ x_plus ∈ dom.X, ∃ x_minus ∈ dom.X, ‖x_plus - x_minus‖ = dom.D := by
  by_cases hD : dom.D = 0
  · exact ⟨0, dom.zero_mem, 0, dom.zero_mem, by simp [hD]⟩
  have hDpos : 0 < dom.D := lt_of_le_of_ne dom.D_nonneg (Ne.symm hD)
  have hex : ∀ n : ℕ,
      ∃ x ∈ dom.X, ∃ y ∈ dom.X, dom.D - 1 / ((n : ℝ) + 1) ≤ dist x y := by
    intro n
    let r : ℝ := max 0 (dom.D - 1 / ((n : ℝ) + 1))
    have hr0 : 0 ≤ r := le_max_left _ _
    have hrD : r < dom.D :=
      max_lt hDpos (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    by_contra hno
    push Not at hno
    have hle : Metric.diam dom.X ≤ r :=
      Metric.diam_le_of_forall_dist_le hr0 fun x hx y hy ↦
        (hno x hx y hy).le.trans (le_max_right _ _)
    rw [← dom.D_eq] at hle
    linarith
  choose u hu v hv hdist using hex
  obtain ⟨x_plus, hx_plus, φ, hφ_mono, hφ_lim⟩ := dom.isCompact.isSeqCompact hu
  obtain ⟨x_minus, hx_minus, ψ, hψ_mono, hψ_lim⟩ :=
    dom.isCompact.isSeqCompact (fun n ↦ hv (φ n))
  refine ⟨x_plus, hx_plus, x_minus, hx_minus, ?_⟩
  have hφψ_lim : Tendsto (fun n ↦ u (φ (ψ n))) atTop (𝓝 x_plus) :=
    hφ_lim.comp hψ_mono.tendsto_atTop
  have hdist_lim : Tendsto (fun n ↦ dist (u (φ (ψ n))) (v (φ (ψ n)))) atTop
      (𝓝 (dist x_plus x_minus)) :=
    hφψ_lim.dist hψ_lim
  have hle_D : dist x_plus x_minus ≤ dom.D := by
    rw [dist_eq_norm]
    exact dom.norm_sub_le_D hx_plus hx_minus
  have hge_D : dom.D ≤ dist x_plus x_minus := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < (dom.D - dist x_plus x_minus) / 2 := by linarith
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 hdist_lim) _ hpos
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / (dom.D - dist x_plus x_minus))
    let n : ℕ := max M N
    have hM' := hM n (le_max_left M N)
    rw [Real.dist_eq, abs_lt] at hM'
    have hN_le : (N : ℝ) ≤ (φ (ψ n) : ℝ) :=
      Nat.cast_le.2 ((le_max_right M N).trans ((hψ_mono.id_le n).trans (hφ_mono.id_le (ψ n))))
    have h1 : 1 / ((φ (ψ n) : ℝ) + 1) < (dom.D - dist x_plus x_minus) / 2 := by
      have hpos_den : (0 : ℝ) < (φ (ψ n) : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hpos_den]
      have h2 : 2 / (dom.D - dist x_plus x_minus) < (φ (ψ n) : ℝ) + 1 := by linarith
      have h3 := (div_lt_iff₀ (by linarith : 0 < dom.D - dist x_plus x_minus)).1 h2
      linarith
    linarith [hdist (φ (ψ n)), hM'.2]
  rw [← dist_eq_norm]
  exact le_antisymm hle_D hge_D

/-- Unit vector `v = (x_+ - x_-) / D` along a diameter-attaining pair. -/
def unitDiamDir {d : ℕ} (dom : BcoDomain d)
    (x_plus x_minus : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (dom.D)⁻¹ • (x_plus - x_minus)

/-- Defining formula for `unitDiamDir`. -/
lemma unitDiamDir_def {d : ℕ} (dom : BcoDomain d)
    (x_plus x_minus : EuclideanSpace ℝ (Fin d)) :
    unitDiamDir dom x_plus x_minus = (dom.D)⁻¹ • (x_plus - x_minus) :=
  rfl

/-- Midpoint `x₀ = (x_+ + x_-) / 2` of a diameter-attaining pair. -/
def diamMidpoint {d : ℕ} (x_plus x_minus : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (2 : ℝ)⁻¹ • (x_plus + x_minus)

/-- Defining formula for `diamMidpoint`. -/
lemma diamMidpoint_def {d : ℕ} (x_plus x_minus : EuclideanSpace ℝ (Fin d)) :
    diamMidpoint x_plus x_minus = (2 : ℝ)⁻¹ • (x_plus + x_minus) :=
  rfl

/-- When `‖x_+ - x_-‖ = dom.D > 0`, `unitDiamDir dom x_+ x_-` has unit Euclidean norm. -/
lemma norm_unitDiamDir {d : ℕ} (dom : BcoDomain d)
    {x_plus x_minus : EuclideanSpace ℝ (Fin d)} (hD : 0 < dom.D)
    (hdiam : ‖x_plus - x_minus‖ = dom.D) :
    ‖unitDiamDir dom x_plus x_minus‖ = 1 := by
  rw [unitDiamDir_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hD.le), hdiam,
    inv_mul_cancel₀ hD.ne']

/-- By convexity of `dom.X`, the entire segment `x₀ + α • v` for `α ∈ [-D/2, D/2]` lies inside
`dom.X`. -/
lemma diamMidpoint_add_smul_mem {d : ℕ} (dom : BcoDomain d)
    {x_plus x_minus : EuclideanSpace ℝ (Fin d)} (hx_plus : x_plus ∈ dom.X)
    (hx_minus : x_minus ∈ dom.X) (hD : 0 < dom.D) {α : ℝ}
    (hα : α ∈ Set.Icc (-(dom.D / 2)) (dom.D / 2)) :
    diamMidpoint x_plus x_minus + α • unitDiamDir dom x_plus x_minus ∈ dom.X := by
  let t : ℝ := (2 : ℝ)⁻¹ + α / dom.D
  have ht0 : 0 ≤ t := by
    have h1 : -(2 : ℝ)⁻¹ ≤ α / dom.D := by
      rw [le_div_iff₀ hD]
      linarith [hα.1]
    dsimp [t]
    linarith
  have ht1 : 0 ≤ 1 - t := by
    have h1 : α / dom.D ≤ (2 : ℝ)⁻¹ := by
      rw [div_le_iff₀ hD]
      linarith [hα.2]
    dsimp [t]
    linarith
  have hid : t • x_plus + (1 - t) • x_minus =
      diamMidpoint x_plus x_minus + α • unitDiamDir dom x_plus x_minus := by
    rw [diamMidpoint_def, unitDiamDir_def]
    have h1mt : 1 - t = (2 : ℝ)⁻¹ - α / dom.D := by dsimp [t]; ring
    rw [h1mt, div_eq_mul_inv]
    module
  rw [← hid]
  exact dom.convex hx_plus hx_minus ht0 ht1 (add_sub_cancel _ _)

/-! ### Uniform Rademacher Space, Exogenous Randomness, and Causal Filtration -/

/-- Uniform Rademacher probability measure on `Fin T → Bool`. -/
def rademacherMeasure (T : ℕ) : Measure (Fin T → Bool) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Fin T → Bool))

/-- `rademacherMeasure T` is a probability measure. -/
local instance instIsProbabilityMeasureRademacherMeasure (T : ℕ) :
    IsProbabilityMeasure (rademacherMeasure T) := by
  refine ⟨?_⟩
  rw [rademacherMeasure, Measure.uniformOfFinset_apply, Finset.card_filter]
  simp_rw [ite_eq_left (Set.mem_univ _)]
  simp only [Finset.sum_const, smul_eq_mul, mul_one]
  have hcard : (Finset.univ : Finset (Fin T → Bool)).card ≠ 0 :=
    Finset.card_ne_zero.2 ⟨fun _ ↦ true, Finset.mem_univ _⟩
  exact ENNReal.div_self (Nat.cast_ne_zero.2 hcard) (ENNReal.natCast_ne_top _)

/-- Expectation under `rademacherMeasure T` equals the uniform finite average `𝔼` over
`Fin T → Bool`. -/
lemma integral_rademacherMeasure (T : ℕ) (φ : (Fin T → Bool) → ℝ) :
    (∫ ζ, φ ζ ∂rademacherMeasure T) = 𝔼 ζ : Fin T → Bool, φ ζ := by
  rw [integral_fintype Integrable.of_finite, Finset.expect_eq_sum_div_card, Finset.sum_div]
  refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  have hsing : rademacherMeasure T {ζ} =
      ((Finset.univ : Finset (Fin T → Bool)).card : ℝ≥0∞)⁻¹ := by
    rw [rademacherMeasure, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ ζ)]
  rw [measureReal_def, hsing, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    div_eq_inv_mul]

/-- Product probability measure of the Rademacher sign sequence and exogenous algorithm randomness
`P_alg` on `(Fin T → Bool) × Ω_alg`. -/
def rademacherProdMeasure (T : ℕ) {Ω_alg : Type*} [MeasurableSpace Ω_alg]
    (P_alg : Measure Ω_alg) : Measure ((Fin T → Bool) × Ω_alg) :=
  (rademacherMeasure T).prod P_alg

/-- `rademacherProdMeasure T P_alg` is a probability measure whenever `P_alg` is. -/
local instance instIsProbabilityMeasureRademacherProdMeasure (T : ℕ) {Ω_alg : Type*}
    [MeasurableSpace Ω_alg] (P_alg : Measure Ω_alg) [IsProbabilityMeasure P_alg] :
    IsProbabilityMeasure (rademacherProdMeasure T P_alg) := by
  change IsProbabilityMeasure ((rademacherMeasure T).prod P_alg)
  infer_instance

/-- Projection extracting the prefix `(ζ_0, ..., ζ_{t-1})` together with exogenous algorithm
randomness `ω_alg`. -/
def historyProj (T t : ℕ) {Ω_alg : Type*} (ω : (Fin T → Bool) × Ω_alg) :
    ({s : Fin T // (s : ℕ) < t} → Bool) × Ω_alg :=
  (fun s ↦ ω.1 s.1, ω.2)

/-- Prefix projection `historyProj` is measurable with respect to the product σ-algebra. -/
lemma measurable_historyProj (T t : ℕ) (Ω_alg : Type*) [MeasurableSpace Ω_alg] :
    Measurable (historyProj T t (Ω_alg := Ω_alg)) := by
  refine Measurable.prodMk ?_ measurable_snd
  exact measurable_pi_iff.2 fun s ↦ (measurable_pi_apply s.1).comp measurable_fst

/-- Canonical causal history filtration `H_{t-1}` (0-based `F t`) generated by `(ζ_{<t}, ω_alg)`
on `(Fin T → Bool) × Ω_alg`. Any non-anticipating learner or predictor under one-point, two-point,
or full-information feedback is `F t`-measurable. -/
def causalFiltration (T : ℕ) (Ω_alg : Type*) [MeasurableSpace Ω_alg] :
    Filtration ℕ (inferInstance : MeasurableSpace ((Fin T → Bool) × Ω_alg)) where
  seq t := MeasurableSpace.comap (historyProj T t) inferInstance
  mono' i j hij := by
    let restrict : ({s : Fin T // (s : ℕ) < j} → Bool) × Ω_alg →
        ({s : Fin T // (s : ℕ) < i} → Bool) × Ω_alg :=
      fun p ↦ (fun s ↦ p.1 ⟨s.1, lt_of_lt_of_le s.2 hij⟩, p.2)
    have hcomp : historyProj T i (Ω_alg := Ω_alg) = restrict ∘ historyProj T j := rfl
    have hrestrict : Measurable restrict :=
      Measurable.prodMk
        (measurable_pi_iff.2 fun s ↦ (measurable_pi_apply _).comp measurable_fst)
        measurable_snd
    dsimp only
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hrestrict.comap_le
  le' t := (measurable_historyProj T t Ω_alg).comap_le

private def flipBoolEquiv {T : ℕ} (t : Fin T) : (Fin T → Bool) ≃ (Fin T → Bool) where
  toFun ζ := Function.update ζ t (!ζ t)
  invFun ζ := Function.update ζ t (!ζ t)
  left_inv ζ := by
    ext s
    rcases eq_or_ne s t with rfl | hne
    · simp
    · simp [Function.update_of_ne hne]
  right_inv ζ := by
    ext s
    rcases eq_or_ne s t with rfl | hne
    · simp
    · simp [Function.update_of_ne hne]

private def flipProdMeasEquiv {T : ℕ} (t : Fin T) (Ω_alg : Type*) [MeasurableSpace Ω_alg] :
    ((Fin T → Bool) × Ω_alg) ≃ᵐ ((Fin T → Bool) × Ω_alg) where
  toEquiv := (flipBoolEquiv t).prodCongr (Equiv.refl Ω_alg)
  measurable_toFun := by
    refine Measurable.prodMk ?_ measurable_snd
    exact (measurable_of_finite (flipBoolEquiv t : (Fin T → Bool) → (Fin T → Bool))).comp
      measurable_fst
  measurable_invFun := by
    refine Measurable.prodMk ?_ measurable_snd
    exact (measurable_of_finite ((flipBoolEquiv t).symm : (Fin T → Bool) → (Fin T → Bool))).comp
      measurable_fst

private lemma measurePreserving_flipBoolEquiv {T : ℕ} (t : Fin T) :
    MeasurePreserving (flipBoolEquiv t) (rademacherMeasure T) (rademacherMeasure T) := by
  refine ⟨measurable_of_finite _, ?_⟩
  refine Measure.ext_of_singleton fun ζ ↦ ?_
  have hpre : flipBoolEquiv t ⁻¹' {ζ} = {flipBoolEquiv t ζ} := by
    ext η
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      have := congrArg (flipBoolEquiv t) h
      simpa using (flipBoolEquiv t).left_inv η ▸ this
    · intro h
      rw [h]
      exact (flipBoolEquiv t).right_inv ζ
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton ζ), hpre,
    rademacherMeasure, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
    Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _)]

private lemma measurePreserving_flipProdMeasEquiv {T : ℕ} (t : Fin T) {Ω_alg : Type*}
    [MeasurableSpace Ω_alg] (P_alg : Measure Ω_alg) [SFinite P_alg] :
    MeasurePreserving (flipProdMeasEquiv t Ω_alg) (rademacherProdMeasure T P_alg)
      (rademacherProdMeasure T P_alg) :=
  (measurePreserving_flipBoolEquiv t).prod (MeasurePreserving.id P_alg)

private lemma historyProj_flipProdMeasEquiv {T : ℕ} {t : ℕ} (ht : t < T) {Ω_alg : Type*}
    [MeasurableSpace Ω_alg] (ω : (Fin T → Bool) × Ω_alg) :
    historyProj T t (flipProdMeasEquiv ⟨t, ht⟩ Ω_alg ω) = historyProj T t ω := by
  ext s
  · have hne : s.1 ≠ ⟨t, ht⟩ := Fin.ne_of_lt s.2
    simp [historyProj, flipProdMeasEquiv, flipBoolEquiv, Function.update_of_ne hne]
  · rfl

private lemma comp_flipProdMeasEquiv_of_measurable {T : ℕ} {t : ℕ} (ht : t < T) {Ω_alg α : Type*}
    [MeasurableSpace Ω_alg] [MeasurableSpace α] [MeasurableSingletonClass α]
    {h : (Fin T → Bool) × Ω_alg → α} (hh : Measurable[causalFiltration T Ω_alg t] h)
    (ω : (Fin T → Bool) × Ω_alg) :
    h (flipProdMeasEquiv ⟨t, ht⟩ Ω_alg ω) = h ω := by
  have hs : MeasurableSet[causalFiltration T Ω_alg t] (h ⁻¹' {h ω}) :=
    hh (measurableSet_singleton (h ω))
  obtain ⟨B, -, hB⟩ := hs
  have hmem : ω ∈ historyProj T t ⁻¹' B := by
    rw [hB]
    exact Set.mem_singleton (h ω)
  have hmem' : flipProdMeasEquiv ⟨t, ht⟩ Ω_alg ω ∈ historyProj T t ⁻¹' B := by
    change historyProj T t (flipProdMeasEquiv ⟨t, ht⟩ Ω_alg ω) ∈ B
    rw [historyProj_flipProdMeasEquiv ht ω]
    exact hmem
  rw [hB] at hmem'
  exact hmem'

private lemma rademacherSign_flipProdMeasEquiv {T : ℕ} {t : ℕ} (ht : t < T) {Ω_alg : Type*}
    [MeasurableSpace Ω_alg] (ω : (Fin T → Bool) × Ω_alg) :
    rademacherSign ((flipProdMeasEquiv ⟨t, ht⟩ Ω_alg ω).1 ⟨t, ht⟩) =
      -rademacherSign (ω.1 ⟨t, ht⟩) := by
  simp [flipProdMeasEquiv, flipBoolEquiv]

/-- For any causal `F t`-measurable scalar random variable `φ`, its product with the fresh
Rademacher sign `ζ_t` has expectation zero. -/
theorem integral_rademacherSign_mul_of_measurable {T : ℕ} {Ω_alg : Type*} [MeasurableSpace Ω_alg]
    (P_alg : Measure Ω_alg) [IsProbabilityMeasure P_alg] {t : ℕ} (ht : t < T)
    {φ : (Fin T → Bool) × Ω_alg → ℝ} (hφ_meas : Measurable[causalFiltration T Ω_alg t] φ) :
    ∫ ω, rademacherSign (ω.1 ⟨t, ht⟩) * φ ω ∂(rademacherProdMeasure T P_alg) = 0 := by
  set P := rademacherProdMeasure T P_alg
  let e := flipProdMeasEquiv ⟨t, ht⟩ Ω_alg
  have he : MeasurePreserving e P P := measurePreserving_flipProdMeasEquiv ⟨t, ht⟩ P_alg
  have hcomp : ∫ ω, rademacherSign ((e ω).1 ⟨t, ht⟩) * φ (e ω) ∂P =
      ∫ ω, rademacherSign (ω.1 ⟨t, ht⟩) * φ ω ∂P :=
    he.integral_comp' (fun ω ↦ rademacherSign (ω.1 ⟨t, ht⟩) * φ ω)
  have hneg : (fun ω ↦ rademacherSign ((e ω).1 ⟨t, ht⟩) * φ (e ω)) =
      fun ω ↦ -(rademacherSign (ω.1 ⟨t, ht⟩) * φ ω) := by
    ext ω
    rw [rademacherSign_flipProdMeasEquiv ht ω, comp_flipProdMeasEquiv_of_measurable ht hφ_meas ω]
    ring
  rw [hneg, integral_neg] at hcomp
  linarith

/-- The conditional expectation of the round-`t` Rademacher sign `ζ_t` given the causal history
`H_{t-1}` (`causalFiltration T Ω_alg t`) vanishes almost surely. -/
theorem condExp_rademacherSign_eq_zero {T : ℕ} {Ω_alg : Type*} [MeasurableSpace Ω_alg]
    (P_alg : Measure Ω_alg) [IsProbabilityMeasure P_alg] {t : ℕ} (ht : t < T) :
    (rademacherProdMeasure T P_alg)[fun ω ↦ rademacherSign (ω.1 ⟨t, ht⟩) |
      causalFiltration T Ω_alg t] =ᵐ[rademacherProdMeasure T P_alg] 0 := by
  set P := rademacherProdMeasure T P_alg
  have hf_meas : @Measurable ((Fin T → Bool) × Ω_alg) ℝ Prod.instMeasurableSpace _
      (fun ω ↦ rademacherSign (ω.1 ⟨t, ht⟩)) :=
    (measurable_of_finite (fun ζ : Fin T → Bool ↦ rademacherSign (ζ ⟨t, ht⟩))).comp measurable_fst
  have hf_int : Integrable (fun ω : (Fin T → Bool) × Ω_alg ↦ rademacherSign (ω.1 ⟨t, ht⟩)) P := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_rademacherSign]
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((causalFiltration T Ω_alg).le t) hf_int
    (fun _ _ _ ↦ integrableOn_zero) ?_ aestronglyMeasurable_zero).symm
  intro s hs _
  rw [integral_zero, eq_comm,
    ← integral_indicator ((causalFiltration T Ω_alg).le t s hs)]
  have hind_meas : Measurable[causalFiltration T Ω_alg t]
      (s.indicator fun _ : (Fin T → Bool) × Ω_alg ↦ (1 : ℝ)) :=
    measurable_const.indicator hs
  have hzero := integral_rademacherSign_mul_of_measurable P_alg ht hind_meas
  have hind_eq : (fun ω ↦ rademacherSign (ω.1 ⟨t, ht⟩) *
      s.indicator (fun _ ↦ (1 : ℝ)) ω) =
      s.indicator (fun ω ↦ rademacherSign (ω.1 ⟨t, ht⟩)) := by
    ext ω
    by_cases hω : ω ∈ s <;> simp [hω]
  rwa [hind_eq] at hzero

/-! ### Hard Linear Loss Construction and Intrinsic Prediction Error -/

/-- Gradient vector `g_t = μ ζ_t v` for `t < T` (and `0` for `t ≥ T`). -/
def linearAdvGrad {d T : ℕ} (μ : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (ζ : Fin T → Bool) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  if h : t < T then (μ * rademacherSign (ζ ⟨t, h⟩)) • v else 0

/-- Defining formula for `linearAdvGrad`. -/
lemma linearAdvGrad_def {d T : ℕ} (μ : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (ζ : Fin T → Bool) (t : ℕ) :
    linearAdvGrad μ v ζ t =
      if h : t < T then (μ * rademacherSign (ζ ⟨t, h⟩)) • v else 0 :=
  rfl

/-- Evaluation of `linearAdvGrad` at an active round `t < T`. -/
lemma linearAdvGrad_of_lt {d T : ℕ} (μ : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (ζ : Fin T → Bool) {t : ℕ} (ht : t < T) :
    linearAdvGrad μ v ζ t = (μ * rademacherSign (ζ ⟨t, ht⟩)) • v := by
  simp [linearAdvGrad_def, ht]

/-- Norm squared of `linearAdvGrad` at an active round `t < T` equals `μ ^ 2`. -/
lemma norm_linearAdvGrad_sq {d T : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (ζ : Fin T → Bool) {t : ℕ} (ht : t < T) :
    ‖linearAdvGrad μ v ζ t‖ ^ 2 = μ ^ 2 := by
  rw [linearAdvGrad_of_lt _ _ _ ht, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hμ0, abs_rademacherSign, mul_one, hv, mul_one]

/-- Norm of `linearAdvGrad` is bounded by `L` whenever `0 ≤ μ ≤ L`. -/
lemma norm_linearAdvGrad_le {d T : ℕ} {L μ : ℝ} (hμ0 : 0 ≤ μ) (hμL : μ ≤ L)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (ζ : Fin T → Bool) (t : ℕ) :
    ‖linearAdvGrad μ v ζ t‖ ≤ L := by
  rw [linearAdvGrad_def]
  split_ifs with ht
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hμ0, abs_rademacherSign,
      mul_one, hv, mul_one]
    exact hμL
  · simpa using hμ0.trans hμL

/-- Linear loss `f_t(x) = ⟪linearAdvGrad μ v ζ t, x⟫` as a convex, `L`-Lipschitz, `0`-smooth
loss on `dom.X`. -/
def linearAdvLoss {d T : ℕ} (dom : BcoDomain d) (L μ : ℝ) (hμ0 : 0 ≤ μ) (hμL : μ ≤ L)
    (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1) (ζ : Fin T → Bool) (t : ℕ) :
    SmoothConvexLoss dom.X L 0 where
  fn x := ⟪linearAdvGrad μ v ζ t, x⟫_ℝ
  grad _ := linearAdvGrad μ v ζ t
  convex := (innerSL ℝ (linearAdvGrad μ v ζ t)).toLinearMap.convexOn dom.convex
  hasFDeriv _ := (innerSL ℝ (linearAdvGrad μ v ζ t)).hasFDerivAt
  lipschitzOn := by
    have hL : 0 ≤ L := hμ0.trans hμL
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    rw [Real.dist_eq, Real.coe_toNNReal L hL, dist_eq_norm, ← inner_sub_right]
    refine (abs_real_inner_le_norm (linearAdvGrad μ v ζ t) (x - y)).trans ?_
    exact mul_le_mul_of_nonneg_right (norm_linearAdvGrad_le hμ0 hμL hv ζ t) (norm_nonneg _)
  grad_norm_le _ _ := norm_linearAdvGrad_le hμ0 hμL hv ζ t
  smoothOn _ _ _ _ := by simp

/-- Evaluation of `linearAdvLoss` function values. -/
lemma linearAdvLoss_fn_apply {d T : ℕ} (dom : BcoDomain d) (L μ : ℝ) (hμ0 : 0 ≤ μ)
    (hμL : μ ≤ L) (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1) (ζ : Fin T → Bool) (t : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (linearAdvLoss dom L μ hμ0 hμL v hv ζ t).fn x = ⟪linearAdvGrad μ v ζ t, x⟫_ℝ :=
  rfl

/-- Evaluation of `linearAdvLoss` gradients. -/
lemma linearAdvLoss_grad_apply {d T : ℕ} (dom : BcoDomain d) (L μ : ℝ) (hμ0 : 0 ≤ μ)
    (hμL : μ ≤ L) (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1) (ζ : Fin T → Bool) (t : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (linearAdvLoss dom L μ hμ0 hμL v hv ζ t).grad x = linearAdvGrad μ v ζ t :=
  rfl

/-- Additivity of the linear loss `linearAdvLoss`. -/
lemma linearAdvLoss_add {d T : ℕ} (dom : BcoDomain d) (L μ : ℝ) (hμ0 : 0 ≤ μ) (hμL : μ ≤ L)
    (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1) (ζ : Fin T → Bool) (t : ℕ)
    (a b : EuclideanSpace ℝ (Fin d)) :
    (linearAdvLoss dom L μ hμ0 hμL v hv ζ t).fn (a + b) =
      (linearAdvLoss dom L μ hμ0 hμL v hv ζ t).fn a +
        (linearAdvLoss dom L μ hμ0 hμL v hv ζ t).fn b :=
  inner_add_right _ _ _

/-- Homogeneity of the linear loss `linearAdvLoss`. -/
lemma linearAdvLoss_smul {d T : ℕ} (dom : BcoDomain d) (L μ : ℝ) (hμ0 : 0 ≤ μ) (hμL : μ ≤ L)
    (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1) (ζ : Fin T → Bool) (t : ℕ)
    (r : ℝ) (a : EuclideanSpace ℝ (Fin d)) :
    (linearAdvLoss dom L μ hμ0 hμL v hv ζ t).fn (r • a) =
      r * (linearAdvLoss dom L μ hμ0 hμL v hv ζ t).fn a :=
  real_inner_smul_right _ _ _

/-- Expected cumulative gradient-prediction error `\bar S_T` when the loss sequence (and hence
gradient sequence `g`) may depend on the underlying probability outcome `ω`. -/
def randExpectedPredError {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (g : Ω → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x m : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (T : ℕ) : ℝ :=
  ∫ ω, predErrorSum (g ω) (fun t ↦ x t ω) (fun t ↦ m t ω) T ∂P

/-- Defining formula for `randExpectedPredError`. -/
lemma randExpectedPredError_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (g : Ω → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x m : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    randExpectedPredError P g x m T =
      ∫ ω, predErrorSum (g ω) (fun t ↦ x t ω) (fun t ↦ m t ω) T ∂P :=
  rfl

/-- The identically zero non-anticipating predictor `m_t ≡ 0`. -/
def zeroPredictor (Ω : Type*) {mΩ : MeasurableSpace Ω} (d : ℕ) (L : ℝ)
    (F : Filtration ℕ mΩ) : AdmissiblePredictor Ω d L F where
  raw _ _ := 0
  adapted _ := measurable_const

/-- For `0 ≤ L`, the clipped output of `zeroPredictor` vanishes identically. -/
lemma zeroPredictor_clipped {Ω : Type*} {mΩ : MeasurableSpace Ω} (d : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (F : Filtration ℕ mΩ) (t : ℕ) (ω : Ω) :
    (zeroPredictor Ω d L F).clipped t ω = 0 := by
  have h := norm_sub_clipPred_le (d := d) (L := L)
    (g := (0 : EuclideanSpace ℝ (Fin d))) (mTilde := ((zeroPredictor Ω d L F).raw t ω))
    (by simpa using hL)
  have hraw : (zeroPredictor Ω d L F).raw t ω = 0 := rfl
  rw [hraw, sub_zero, norm_zero, zero_sub, norm_neg] at h
  exact norm_eq_zero.1 (le_antisymm h (norm_nonneg _))

private lemma predErrorSum_eq {d : ℕ}
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x m : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    predErrorSum g x m T = ∑ t ∈ Finset.range T, ‖g t (x t) - m t‖ ^ 2 :=
  rfl

private lemma measurable_clipped {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ} {L : ℝ}
    {F : Filtration ℕ mΩ} (π : AdmissiblePredictor Ω d L F) (t : ℕ) :
    Measurable[F t] (π.clipped t) :=
  (TauCeti.measurable_projClosedBall 0 L).comp (π.adapted t)

/-- Exact conditional-orthogonality expansion of `randExpectedPredError` for any admissible
predictor `π` under `linearAdvLoss`:
`\bar S_T^π = T μ^2 + ∑_{t < T} E[‖m_t^π‖^2]`. -/
theorem randExpectedPredError_linearAdvLoss_eq {d T : ℕ} (dom : BcoDomain d)
    {L μ : ℝ} (hμ0 : 0 ≤ μ) (hμL : μ ≤ L) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    {Ω_alg : Type*} [MeasurableSpace Ω_alg] (P_alg : Measure Ω_alg) [IsProbabilityMeasure P_alg]
    (x : ℕ → ((Fin T → Bool) × Ω_alg) → EuclideanSpace ℝ (Fin d))
    (π : AdmissiblePredictor ((Fin T → Bool) × Ω_alg) d L (causalFiltration T Ω_alg)) :
    randExpectedPredError (rademacherProdMeasure T P_alg)
        (fun ω t ↦ (linearAdvLoss dom L μ hμ0 hμL v hv ω.1 t).grad) x (fun t ↦ π.clipped t) T =
      (T : ℝ) * μ ^ 2 +
        ∑ t ∈ Finset.range T,
          ∫ ω, ‖π.clipped t ω‖ ^ 2 ∂(rademacherProdMeasure T P_alg) := by
  set P := rademacherProdMeasure T P_alg
  have hL : 0 ≤ L := hμ0.trans hμL
  have hm_meas : ∀ t, Measurable[causalFiltration T Ω_alg t] (π.clipped t) :=
    fun t ↦ measurable_clipped π t
  have hm_amb : ∀ t, Measurable (π.clipped t) :=
    fun t ↦ (hm_meas t).mono ((causalFiltration T Ω_alg).le t) le_rfl
  have hint_term : ∀ t ∈ Finset.range T,
      Integrable (fun ω ↦ ‖linearAdvGrad μ v ω.1 t - π.clipped t ω‖ ^ 2) P := by
    intro t ht
    have hgrad_meas : Measurable (fun ω : (Fin T → Bool) × Ω_alg ↦ linearAdvGrad μ v ω.1 t) :=
      (measurable_of_finite (fun ζ : Fin T → Bool ↦ linearAdvGrad μ v ζ t)).comp measurable_fst
    refine Integrable.of_bound ((hgrad_meas.sub (hm_amb t)).norm.pow_const 2).aestronglyMeasurable
      ((2 * L) ^ 2) (ae_of_all P fun ω ↦ ?_)
    have hbd : ‖linearAdvGrad μ v ω.1 t - π.clipped t ω‖ ≤ 2 * L := by
      calc ‖linearAdvGrad μ v ω.1 t - π.clipped t ω‖
          ≤ ‖linearAdvGrad μ v ω.1 t‖ + ‖π.clipped t ω‖ := norm_sub_le _ _
        _ ≤ L + L := add_le_add (norm_linearAdvGrad_le hμ0 hμL hv ω.1 t) (π.norm_clipped_le hL t ω)
        _ = 2 * L := by ring
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
  have hexp : randExpectedPredError P
      (fun ω t ↦ (linearAdvLoss dom L μ hμ0 hμL v hv ω.1 t).grad) x (fun t ↦ π.clipped t) T =
      ∑ t ∈ Finset.range T, ∫ ω, ‖linearAdvGrad μ v ω.1 t - π.clipped t ω‖ ^ 2 ∂P := by
    rw [randExpectedPredError_def]
    simp_rw [predErrorSum_eq, linearAdvLoss_grad_apply]
    exact MeasureTheory.integral_finsetSum _ hint_term
  rw [hexp]
  have hterm : ∀ t ∈ Finset.range T,
      (∫ ω, ‖linearAdvGrad μ v ω.1 t - π.clipped t ω‖ ^ 2 ∂P) =
        μ ^ 2 + ∫ ω, ‖π.clipped t ω‖ ^ 2 ∂P := by
    intro t ht
    have ht' : t < T := Finset.mem_range.1 ht
    have hsplit : (fun ω ↦ ‖linearAdvGrad μ v ω.1 t - π.clipped t ω‖ ^ 2) =
        fun ω ↦ (μ ^ 2 + ‖π.clipped t ω‖ ^ 2) -
          2 * μ * (rademacherSign (ω.1 ⟨t, ht'⟩) * ⟪v, π.clipped t ω⟫_ℝ) := by
      ext ω
      rw [norm_sub_sq_real, norm_linearAdvGrad_sq hμ0 hv ω.1 ht', linearAdvGrad_of_lt _ _ _ ht',
        real_inner_smul_left]
      ring
    have hm2_int : Integrable (fun ω ↦ ‖π.clipped t ω‖ ^ 2) P := by
      refine Integrable.of_bound ((hm_amb t).norm.pow_const 2).aestronglyMeasurable (L ^ 2)
        (ae_of_all P fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (π.norm_clipped_le hL t ω) 2
    have hinner_meas : Measurable[causalFiltration T Ω_alg t]
        (fun ω ↦ ⟪v, π.clipped t ω⟫_ℝ) :=
      ((innerSL ℝ v).continuous.measurable).comp (hm_meas t)
    have hcross_int : Integrable (fun ω ↦
        2 * μ * (rademacherSign (ω.1 ⟨t, ht'⟩) * ⟪v, π.clipped t ω⟫_ℝ)) P := by
      have hsign_meas : Measurable (fun ω : (Fin T → Bool) × Ω_alg ↦
          rademacherSign (ω.1 ⟨t, ht'⟩)) :=
        (measurable_of_finite (fun ζ : Fin T → Bool ↦ rademacherSign (ζ ⟨t, ht'⟩))).comp
          measurable_fst
      have hinner_amb : Measurable (fun ω ↦ ⟪v, π.clipped t ω⟫_ℝ) :=
        hinner_meas.mono ((causalFiltration T Ω_alg).le t) le_rfl
      refine Integrable.of_bound
        ((measurable_const.mul (hsign_meas.mul hinner_amb)).aestronglyMeasurable)
        (2 * μ * L) (ae_of_all P fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hμ0,
        abs_mul, abs_rademacherSign, one_mul]
      have hbd : |⟪v, π.clipped t ω⟫_ℝ| ≤ L := by
        simpa [hv] using (abs_real_inner_le_norm v (π.clipped t ω)).trans
          (mul_le_mul_of_nonneg_left (π.norm_clipped_le hL t ω) (norm_nonneg v))
      exact mul_le_mul_of_nonneg_left hbd (by positivity)
    have hcross0 : ∫ ω, 2 * μ * (rademacherSign (ω.1 ⟨t, ht'⟩) * ⟪v, π.clipped t ω⟫_ℝ) ∂P = 0 := by
      rw [integral_const_mul,
        integral_rademacherSign_mul_of_measurable P_alg ht' hinner_meas, mul_zero]
    rw [hsplit]
    calc ∫ ω, (μ ^ 2 + ‖π.clipped t ω‖ ^ 2) -
          2 * μ * (rademacherSign (ω.1 ⟨t, ht'⟩) * ⟪v, π.clipped t ω⟫_ℝ) ∂P
        = (∫ ω, μ ^ 2 + ‖π.clipped t ω‖ ^ 2 ∂P) -
            ∫ ω, 2 * μ * (rademacherSign (ω.1 ⟨t, ht'⟩) * ⟪v, π.clipped t ω⟫_ℝ) ∂P :=
          integral_sub (f := fun ω ↦ μ ^ 2 + ‖π.clipped t ω‖ ^ 2)
            (g := fun ω ↦ 2 * μ * (rademacherSign (ω.1 ⟨t, ht'⟩) * ⟪v, π.clipped t ω⟫_ℝ))
            ((integrable_const _).add hm2_int) hcross_int
      _ = ((∫ _ : (Fin T → Bool) × Ω_alg, μ ^ 2 ∂P) + ∫ ω, ‖π.clipped t ω‖ ^ 2 ∂P) - 0 := by
          rw [integral_add (f := fun _ ↦ μ ^ 2) (g := fun ω ↦ ‖π.clipped t ω‖ ^ 2)
            (integrable_const _) hm2_int, hcross0]
      _ = μ ^ 2 + ∫ ω, ‖π.clipped t ω‖ ^ 2 ∂P := by
          simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]

/-- With `μ = √(S / T)`, the zero predictor achieves `S`, every admissible predictor has expected
prediction error at least `S`, and the intrinsic prediction error `\bar S_T^\star` equals `S`. -/
theorem intrinsicPredError_linearAdvLoss_eq {d T : ℕ} (hT : 1 ≤ T) (dom : BcoDomain d)
    {L S : ℝ} (hL : 0 ≤ L) (hS0 : 0 ≤ S) (hSL : S ≤ L ^ 2 * T)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    {Ω_alg : Type*} [MeasurableSpace Ω_alg] (P_alg : Measure Ω_alg) [IsProbabilityMeasure P_alg]
    (x : AdmissiblePredictor ((Fin T → Bool) × Ω_alg) d L (causalFiltration T Ω_alg) →
      ℕ → ((Fin T → Bool) × Ω_alg) → EuclideanSpace ℝ (Fin d)) :
    let μ := √(S / T)
    let hμ0 : 0 ≤ μ := Real.sqrt_nonneg _
    let hμL : μ ≤ L := by
      have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 hT
      have hsq := Real.sqrt_le_sqrt ((div_le_iff₀ hTpos).2 hSL)
      rwa [Real.sqrt_sq hL] at hsq
    let g := fun ω : (Fin T → Bool) × Ω_alg ↦ fun t ↦
      (linearAdvLoss dom L μ hμ0 hμL v hv ω.1 t).grad
    (randExpectedPredError (rademacherProdMeasure T P_alg) g
        (x (zeroPredictor _ d L (causalFiltration T Ω_alg)))
        (fun t ↦ (zeroPredictor _ d L (causalFiltration T Ω_alg)).clipped t) T = S) ∧
      (∀ π : AdmissiblePredictor ((Fin T → Bool) × Ω_alg) d L (causalFiltration T Ω_alg),
        S ≤ randExpectedPredError (rademacherProdMeasure T P_alg) g (x π)
          (fun t ↦ π.clipped t) T) ∧
      (sInf (Set.range fun π : AdmissiblePredictor ((Fin T → Bool) × Ω_alg) d L
          (causalFiltration T Ω_alg) ↦
        randExpectedPredError (rademacherProdMeasure T P_alg) g (x π)
          (fun t ↦ π.clipped t) T) = S) := by
  intro μ hμ0 hμL g
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hTμ : (T : ℝ) * μ ^ 2 = S := by
    rw [Real.sq_sqrt (div_nonneg hS0 hTpos.le), mul_div_cancel₀ _ hTpos.ne']
  have hzero : randExpectedPredError (rademacherProdMeasure T P_alg) g
      (x (zeroPredictor _ d L (causalFiltration T Ω_alg)))
      (fun t ↦ (zeroPredictor _ d L (causalFiltration T Ω_alg)).clipped t) T = S := by
    rw [randExpectedPredError_linearAdvLoss_eq, hTμ]
    simp_rw [zeroPredictor_clipped d hL, norm_zero, zero_pow two_ne_zero, integral_zero,
      Finset.sum_const_zero, add_zero]
  have hge : ∀ π : AdmissiblePredictor ((Fin T → Bool) × Ω_alg) d L (causalFiltration T Ω_alg),
      S ≤ randExpectedPredError (rademacherProdMeasure T P_alg) g (x π)
        (fun t ↦ π.clipped t) T := by
    intro π
    rw [randExpectedPredError_linearAdvLoss_eq, hTμ]
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun t _ ↦ integral_nonneg fun ω ↦ sq_nonneg _)
  refine ⟨hzero, hge, le_antisymm ?_ ?_⟩
  · exact csInf_le ⟨S, by rintro _ ⟨π, rfl⟩; exact hge π⟩
      ⟨zeroPredictor _ d L (causalFiltration T Ω_alg), hzero⟩
  · exact le_csInf ⟨S, zeroPredictor _ d L (causalFiltration T Ω_alg), hzero⟩
      (by rintro _ ⟨π, rfl⟩; exact hge π)

/-! ### Expected Learner Loss, Comparator Bound, and Khintchine Inequality -/

/-- Because each learner decision `x_t` is `H_{t-1}`-measurable and `ζ_t` has conditional mean zero
given `H_{t-1}`, the learner's expected cumulative loss is `0`. -/
theorem expected_cum_linearAdvLoss_eq_zero {d T : ℕ} (dom : BcoDomain d)
    {L μ : ℝ} (hμ0 : 0 ≤ μ) (hμL : μ ≤ L) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    {Ω_alg : Type*} [MeasurableSpace Ω_alg] (P_alg : Measure Ω_alg) [IsProbabilityMeasure P_alg]
    (x : ℕ → ((Fin T → Bool) × Ω_alg) → EuclideanSpace ℝ (Fin d))
    (hx_adapt : ∀ t < T, Measurable[causalFiltration T Ω_alg t] (x t))
    (hx_mem : ∀ t < T, ∀ ω, x t ω ∈ dom.X) :
    ∫ ω, ∑ t ∈ Finset.range T,
        (linearAdvLoss dom L μ hμ0 hμL v hv ω.1 t).fn (x t ω)
      ∂(rademacherProdMeasure T P_alg) = 0 := by
  set P := rademacherProdMeasure T P_alg
  have hint : ∀ t ∈ Finset.range T,
      Integrable (fun ω ↦ (linearAdvLoss dom L μ hμ0 hμL v hv ω.1 t).fn (x t ω)) P := by
    intro t ht
    have ht' : t < T := Finset.mem_range.1 ht
    have hx_amb : Measurable (x t) :=
      (hx_adapt t ht').mono ((causalFiltration T Ω_alg).le t) le_rfl
    have hsign_meas : Measurable (fun ω : (Fin T → Bool) × Ω_alg ↦
        rademacherSign (ω.1 ⟨t, ht'⟩)) :=
      (measurable_of_finite (fun ζ : Fin T → Bool ↦ rademacherSign (ζ ⟨t, ht'⟩))).comp
        measurable_fst
    have hfn_eq : (fun ω ↦ (linearAdvLoss dom L μ hμ0 hμL v hv ω.1 t).fn (x t ω)) =
        fun ω ↦ μ * (rademacherSign (ω.1 ⟨t, ht'⟩) * ⟪v, x t ω⟫_ℝ) := by
      ext ω
      rw [linearAdvLoss_fn_apply, linearAdvGrad_of_lt _ _ _ ht', real_inner_smul_left]
      ring
    rw [hfn_eq]
    refine Integrable.of_bound
      ((measurable_const.mul (hsign_meas.mul
        (((innerSL ℝ v).continuous.measurable).comp hx_amb))).aestronglyMeasurable)
      (μ * dom.D) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hμ0, abs_rademacherSign, one_mul]
    have hbd : |⟪v, x t ω⟫_ℝ| ≤ dom.D := by
      simpa [hv] using (abs_real_inner_le_norm v (x t ω)).trans
        (mul_le_mul_of_nonneg_left (dom.norm_le_D (hx_mem t ht' ω)) (norm_nonneg v))
    exact mul_le_mul_of_nonneg_left hbd hμ0
  rw [MeasureTheory.integral_finsetSum _ hint]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  have ht' : t < T := Finset.mem_range.1 ht
  have hinner_meas : Measurable[causalFiltration T Ω_alg t] (fun ω ↦ ⟪v, x t ω⟫_ℝ) :=
    ((innerSL ℝ v).continuous.measurable).comp (hx_adapt t ht')
  have hfn_eq : (fun ω ↦ (linearAdvLoss dom L μ hμ0 hμL v hv ω.1 t).fn (x t ω)) =
      fun ω ↦ μ * (rademacherSign (ω.1 ⟨t, ht'⟩) * ⟪v, x t ω⟫_ℝ) := by
    ext ω
    rw [linearAdvLoss_fn_apply, linearAdvGrad_of_lt _ _ _ ht', real_inner_smul_left]
    ring
  rw [hfn_eq, integral_const_mul,
    integral_rademacherSign_mul_of_measurable P_alg ht' hinner_meas, mul_zero]

/-- Rademacher partial sum `Z_T(ζ) = ∑_{t < T} ζ_t`. -/
def rademacherWalk (T : ℕ) (ζ : Fin T → Bool) : ℝ :=
  ∑ t : Fin T, rademacherSign (ζ t)

/-- Defining formula for `rademacherWalk`. -/
lemma rademacherWalk_def (T : ℕ) (ζ : Fin T → Bool) :
    rademacherWalk T ζ = ∑ t : Fin T, rademacherSign (ζ t) :=
  rfl

/-- Cumulative linear loss along the segment `x₀ + α • v`. -/
lemma sum_linearAdvLoss_on_segment {d T : ℕ} (dom : BcoDomain d)
    {L μ : ℝ} (hμ0 : 0 ≤ μ) (hμL : μ ≤ L) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (ζ : Fin T → Bool) (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    ∑ t ∈ Finset.range T,
        (linearAdvLoss dom L μ hμ0 hμL v hv ζ t).fn (x₀ + α • v) =
      μ * ⟪v, x₀⟫_ℝ * rademacherWalk T ζ + μ * α * rademacherWalk T ζ := by
  rw [← Fin.sum_univ_eq_sum_range]
  have hterm : ∀ t : Fin T,
      (linearAdvLoss dom L μ hμ0 hμL v hv ζ t).fn (x₀ + α • v) =
        (μ * ⟪v, x₀⟫_ℝ + μ * α) * rademacherSign (ζ t) := by
    intro t
    rw [linearAdvLoss_fn_apply, linearAdvGrad_of_lt _ _ _ t.isLt, Fin.eta, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hv, one_pow, mul_one]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← rademacherWalk_def]
  ring

/-- Explicit segment comparator `u_⋆(ζ) = x₀ ∓ (D / 2) v` pointing opposite to `Z_T(ζ)`. -/
def advComparator {d T : ℕ} (dom : BcoDomain d)
    (x_plus x_minus : EuclideanSpace ℝ (Fin d)) (ζ : Fin T → Bool) :
    EuclideanSpace ℝ (Fin d) :=
  diamMidpoint x_plus x_minus +
    (if 0 ≤ rademacherWalk T ζ then -(dom.D / 2) else dom.D / 2) • unitDiamDir dom x_plus x_minus

/-- The comparator `advComparator` belongs to `dom.X`. -/
lemma advComparator_mem {d T : ℕ} (dom : BcoDomain d)
    {x_plus x_minus : EuclideanSpace ℝ (Fin d)} (hx_plus : x_plus ∈ dom.X)
    (hx_minus : x_minus ∈ dom.X) (hD : 0 < dom.D) (ζ : Fin T → Bool) :
    advComparator dom x_plus x_minus ζ ∈ dom.X := by
  refine diamMidpoint_add_smul_mem dom hx_plus hx_minus hD ?_
  by_cases hZ : 0 ≤ rademacherWalk T ζ <;> simp only [hZ, ↓reduceIte] <;>
    exact ⟨by linarith [hD.le], by linarith [hD.le]⟩

/-- Exact cumulative loss of `advComparator` on the Rademacher linear loss sequence. -/
lemma sum_linearAdvLoss_advComparator {d T : ℕ} (dom : BcoDomain d)
    {L μ : ℝ} (hμ0 : 0 ≤ μ) (hμL : μ ≤ L) {x_plus x_minus : EuclideanSpace ℝ (Fin d)}
    (hD : 0 < dom.D) (hdiam : ‖x_plus - x_minus‖ = dom.D) (ζ : Fin T → Bool) :
    ∑ t ∈ Finset.range T,
        (linearAdvLoss dom L μ hμ0 hμL (unitDiamDir dom x_plus x_minus)
          (norm_unitDiamDir dom hD hdiam) ζ t).fn (advComparator dom x_plus x_minus ζ) =
      μ * ⟪unitDiamDir dom x_plus x_minus, diamMidpoint x_plus x_minus⟫_ℝ * rademacherWalk T ζ -
        (μ * dom.D / 2) * |rademacherWalk T ζ| := by
  have hv := norm_unitDiamDir dom hD hdiam
  rw [advComparator, sum_linearAdvLoss_on_segment dom hμ0 hμL hv]
  by_cases hZ : 0 ≤ rademacherWalk T ζ
  · simp only [hZ, ↓reduceIte, abs_of_nonneg hZ]
    ring
  · have hlt : rademacherWalk T ζ < 0 := not_le.1 hZ
    simp only [hZ, ↓reduceIte, abs_of_neg hlt]
    ring

/-- The Rademacher random walk `Z_T` has expectation `0`. -/
theorem integral_rademacherWalk_eq_zero (T : ℕ) :
    ∫ ζ, rademacherWalk T ζ ∂(rademacherMeasure T) = 0 := by
  rw [integral_rademacherMeasure]
  simp_rw [rademacherWalk_def]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  have hperm := Fintype.expect_equiv (flipBoolEquiv t)
    (fun ζ ↦ -rademacherSign (ζ t)) (fun ζ ↦ rademacherSign (ζ t)) fun ζ ↦ by
      simp [flipBoolEquiv]
  rw [Finset.expect_neg_distrib] at hperm
  linarith

private lemma rademacherWalk_eq_two_mul_card_sub (T : ℕ) (ζ : Fin T → Bool) :
    rademacherWalk T ζ =
      2 * ((Finset.univ.filter fun t : Fin T ↦ ζ t = true).card : ℝ) - T := by
  have hterm : ∀ t : Fin T,
      rademacherSign (ζ t) = (if ζ t = true then (2 : ℝ) else 0) - 1 := by
    intro t
    cases ζ t <;> norm_num [rademacherSign_def]
  rw [rademacherWalk_def]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  ring

private lemma card_filter_true_eq_choose (T k : ℕ) :
    (Finset.univ.filter fun ζ : Fin T → Bool ↦
      (Finset.univ.filter fun t : Fin T ↦ ζ t = true).card = k).card = T.choose k := by
  have hbij :
      (Finset.univ.filter fun ζ : Fin T → Bool ↦
        (Finset.univ.filter fun t : Fin T ↦ ζ t = true).card = k).card =
      ((Finset.univ : Finset (Fin T)).powersetCard k).card := by
    refine Finset.card_bij (fun ζ _ ↦ Finset.univ.filter fun t : Fin T ↦ ζ t = true)
      (fun ζ hζ ↦ Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, (Finset.mem_filter.1 hζ).2⟩)
      (fun ζ₁ _ ζ₂ _ heq ↦ ?_) (fun s hs ↦ ?_)
    · funext t
      have ht : t ∈ (Finset.univ.filter fun u : Fin T ↦ ζ₁ u = true) ↔
          t ∈ (Finset.univ.filter fun u : Fin T ↦ ζ₂ u = true) := by
        rw [heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact Bool.eq_iff_iff.2 ht
    · refine ⟨fun t ↦ decide (t ∈ s), ?_, ?_⟩
      · have hfilt : (Finset.univ.filter fun t : Fin T ↦ decide (t ∈ s) = true) = s := by
          ext t
          simp
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [hfilt]; exact (Finset.mem_powersetCard.1 hs).2⟩
      · ext t
        simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma sum_abs_rademacherWalk_eq_choose (T : ℕ) :
    ∑ ζ : Fin T → Bool, |rademacherWalk T ζ| =
      ∑ k ∈ Finset.range (T + 1), (T.choose k : ℝ) * |2 * (k : ℝ) - T| := by
  let g : (Fin T → Bool) → ℕ := fun ζ ↦ (Finset.univ.filter fun t : Fin T ↦ ζ t = true).card
  have hmaps : ∀ ζ ∈ (Finset.univ : Finset (Fin T → Bool)), g ζ ∈ Finset.range (T + 1) := by
    intro ζ _
    rw [Finset.mem_range]
    have hle : g ζ ≤ (Finset.univ : Finset (Fin T)).card := Finset.card_filter_le _ _
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcongr : ∑ ζ ∈ Finset.univ.filter (fun ζ : Fin T → Bool ↦ g ζ = k), |rademacherWalk T ζ| =
      ∑ _ ∈ Finset.univ.filter (fun ζ : Fin T → Bool ↦ g ζ = k), |2 * (k : ℝ) - T| := by
    refine Finset.sum_congr rfl fun ζ hζ ↦ ?_
    have hgk : (Finset.univ.filter fun t : Fin T ↦ ζ t = true).card = k :=
      (Finset.mem_filter.1 hζ).2
    rw [rademacherWalk_eq_two_mul_card_sub, hgk]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  dsimp only [g]
  rw [card_filter_true_eq_choose]

private lemma succ_mul_choose_eq_sub_mul_choose (T k : ℕ) :
    (k + 1) * T.choose (k + 1) = (T - k) * T.choose k := by
  rw [mul_comm (k + 1), Nat.choose_succ_right_eq, mul_comm]

private lemma add_one_mul_choose_succ_eq (n k : ℕ) (hk : k ≤ n) :
    (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
  rw [Nat.choose_succ_succ, mul_add, succ_mul_choose_eq_sub_mul_choose n k, ← add_mul]
  congr 1
  omega

private lemma sum_choose_mul_abs_eq (T : ℕ) :
    ∑ k ∈ Finset.range (T + 1), (T.choose k : ℝ) * |2 * (k : ℝ) - T| =
      2 * ((T / 2 + 1 : ℕ) : ℝ) * (T.choose (T / 2 + 1) : ℝ) := by
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) * (T.choose k : ℝ)
  have hstep : ∀ k ≤ T, a (k + 1) - a k = (T.choose k : ℝ) * ((T : ℝ) - 2 * (k : ℝ)) := by
    intro k hk
    have hnat : (((k + 1) * T.choose (k + 1) : ℕ) : ℝ) = (((T - k) * T.choose k : ℕ) : ℝ) := by
      exact_mod_cast succ_mul_choose_eq_sub_mul_choose T k
    push_cast [Nat.cast_sub hk] at hnat
    dsimp [a]
    push_cast
    rw [hnat]
    ring
  have hsplit : T / 2 + 1 ≤ T + 1 := by omega
  rw [← Finset.sum_range_add_sum_Ico _ hsplit]
  have hleft : ∑ k ∈ Finset.range (T / 2 + 1), (T.choose k : ℝ) * |2 * (k : ℝ) - T| =
      a (T / 2 + 1) := by
    have hcongr : ∑ k ∈ Finset.range (T / 2 + 1), (T.choose k : ℝ) * |2 * (k : ℝ) - T| =
        ∑ k ∈ Finset.range (T / 2 + 1), (a (k + 1) - a k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k ≤ T / 2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have h2k : 2 * (k : ℝ) - T ≤ 0 := by
        have : 2 * k ≤ T := by omega
        have : (2 * k : ℝ) ≤ T := by exact_mod_cast this
        linarith
      rw [abs_of_nonpos h2k, neg_sub, hstep k (by omega)]
    rw [hcongr, Finset.sum_range_sub a (T / 2 + 1)]
    simp [a]
  have hright : ∑ k ∈ Finset.Ico (T / 2 + 1) (T + 1), (T.choose k : ℝ) * |2 * (k : ℝ) - T| =
      a (T / 2 + 1) := by
    have hcongr : ∑ k ∈ Finset.Ico (T / 2 + 1) (T + 1), (T.choose k : ℝ) * |2 * (k : ℝ) - T| =
        -∑ k ∈ Finset.Ico (T / 2 + 1) (T + 1), (a (k + 1) - a k) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : T / 2 + 1 ≤ k := (Finset.mem_Ico.1 hk).1
      have hk2 : k ≤ T := Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hk).2
      have h2k : 0 ≤ 2 * (k : ℝ) - T := by
        have : T ≤ 2 * k := by omega
        have : (T : ℝ) ≤ 2 * k := by exact_mod_cast this
        linarith
      rw [abs_of_nonneg h2k, hstep k hk2]
      ring
    have htele : ∑ k ∈ Finset.Ico (T / 2 + 1) (T + 1), (a (k + 1) - a k) =
        a (T + 1) - a (T / 2 + 1) := by
      have hall := Finset.sum_range_add_sum_Ico (fun k ↦ a (k + 1) - a k) hsplit
      rw [Finset.sum_range_sub a (T + 1), Finset.sum_range_sub a (T / 2 + 1)] at hall
      linarith
    have ha_top : a (T + 1) = 0 := by
      simp [a]
    rw [hcongr, htele, ha_top]
    ring
  rw [hleft, hright]
  dsimp [a]
  ring

private lemma pow_sixteen_le_central_choose_sq (m : ℕ) (hm : 1 ≤ m) :
    16 ^ m ≤ 4 * m * ((2 * m).choose m) ^ 2 := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m _ ih =>
    have hsym : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) := by
      rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
      congr 1
      omega
    have h1 : (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1).choose (m + 1) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ (2 * m + 1) m,
        hsym, Nat.succ_eq_add_one]
      ring
    have h2 : (m + 1) * (2 * m + 1).choose (m + 1) = (2 * m + 1) * (2 * m).choose m :=
      add_one_mul_choose_succ_eq (2 * m) m (by omega)
    have hrec : (m + 1) * (2 * (m + 1)).choose (m + 1) =
        2 * (2 * m + 1) * (2 * m).choose m := by
      calc (m + 1) * (2 * (m + 1)).choose (m + 1)
          = 2 * ((m + 1) * (2 * m + 1).choose (m + 1)) := by rw [h1]; ring
        _ = 2 * (2 * m + 1) * (2 * m).choose m := by rw [h2]; ring
    have hmul : 16 ^ (m + 1) * (m + 1) ^ 2 ≤
        4 * (m + 1) * ((2 * (m + 1)).choose (m + 1)) ^ 2 * (m + 1) ^ 2 := by
      calc 16 ^ (m + 1) * (m + 1) ^ 2
          = 16 * (m + 1) ^ 2 * 16 ^ m := by ring
        _ ≤ 16 * (m + 1) ^ 2 * (4 * m * ((2 * m).choose m) ^ 2) :=
            Nat.mul_le_mul_left _ ih
        _ = 16 * (m + 1) * (4 * m * (m + 1)) * ((2 * m).choose m) ^ 2 := by ring
        _ ≤ 16 * (m + 1) * (2 * m + 1) ^ 2 * ((2 * m).choose m) ^ 2 := by
            have hsq : 4 * m * (m + 1) ≤ (2 * m + 1) ^ 2 := by nlinarith
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsq)
        _ = 4 * (m + 1) * (2 * (2 * m + 1) * (2 * m).choose m) ^ 2 := by ring
        _ = 4 * (m + 1) * ((m + 1) * (2 * (m + 1)).choose (m + 1)) ^ 2 := by rw [← hrec]
        _ = 4 * (m + 1) * ((2 * (m + 1)).choose (m + 1)) ^ 2 * (m + 1) ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)

private lemma nat_khintchine_sq_bound (T : ℕ) :
    T * (2 ^ T) ^ 2 ≤ 2 * (2 * (T / 2 + 1) * T.choose (T / 2 + 1)) ^ 2 := by
  rcases Nat.even_or_odd' T with ⟨m, rfl | rfl⟩
  · rcases m with _ | m
    · simp
    · have hdiv : (2 * (m + 1)) / 2 + 1 = m + 2 := by omega
      have hch : (m + 2) * (2 * (m + 1)).choose (m + 2) =
          (m + 1) * (2 * (m + 1)).choose (m + 1) := by
        have h := succ_mul_choose_eq_sub_mul_choose (2 * (m + 1)) (m + 1)
        have hsub : 2 * (m + 1) - (m + 1) = m + 1 := by omega
        simpa [hsub] using h
      have hpow : (2 ^ (2 * (m + 1))) ^ 2 = 16 ^ (m + 1) := by
        rw [← pow_mul, show 2 * (m + 1) * 2 = 4 * (m + 1) by ring, pow_mul,
          show (2 ^ 4 : ℕ) = 16 by decide]
      have hbd := pow_sixteen_le_central_choose_sq (m + 1) (by omega)
      rw [hdiv, hpow]
      calc 2 * (m + 1) * 16 ^ (m + 1)
          ≤ 2 * (m + 1) * (4 * (m + 1) * ((2 * (m + 1)).choose (m + 1)) ^ 2) :=
            Nat.mul_le_mul_left _ hbd
        _ = 2 * (2 * ((m + 1) * (2 * (m + 1)).choose (m + 1))) ^ 2 := by ring
        _ = 2 * (2 * ((m + 2) * (2 * (m + 1)).choose (m + 2))) ^ 2 := by rw [← hch]
        _ = 2 * (2 * (m + 2) * (2 * (m + 1)).choose (m + 2)) ^ 2 := by ring
  · rcases m with _ | m
    · decide
    · have hdiv : (2 * (m + 1) + 1) / 2 + 1 = m + 2 := by omega
      have hch : (m + 2) * (2 * (m + 1) + 1).choose (m + 2) =
          (2 * (m + 1) + 1) * (2 * (m + 1)).choose (m + 1) :=
        add_one_mul_choose_succ_eq (2 * (m + 1)) (m + 1) (by omega)
      have hpow : (2 ^ (2 * (m + 1) + 1)) ^ 2 = 4 * 16 ^ (m + 1) := by
        rw [← pow_mul, show (2 * (m + 1) + 1) * 2 = 2 + 4 * (m + 1) by ring, pow_add, pow_mul,
          show (2 ^ 2 : ℕ) = 4 by decide, show (2 ^ 4 : ℕ) = 16 by decide]
      have hbd := pow_sixteen_le_central_choose_sq (m + 1) (by omega)
      have hlin : 4 * (m + 1) ≤ 2 * (2 * (m + 1) + 1) := by omega
      rw [hdiv, hpow]
      calc (2 * (m + 1) + 1) * (4 * 16 ^ (m + 1))
          = 4 * (2 * (m + 1) + 1) * 16 ^ (m + 1) := by ring
        _ ≤ 4 * (2 * (m + 1) + 1) * (4 * (m + 1) * ((2 * (m + 1)).choose (m + 1)) ^ 2) :=
            Nat.mul_le_mul_left _ hbd
        _ ≤ 4 * (2 * (m + 1) + 1) *
              (2 * (2 * (m + 1) + 1) * ((2 * (m + 1)).choose (m + 1)) ^ 2) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hlin)
        _ = 2 * (2 * ((2 * (m + 1) + 1) * (2 * (m + 1)).choose (m + 1))) ^ 2 := by ring
        _ = 2 * (2 * ((m + 2) * (2 * (m + 1) + 1).choose (m + 2))) ^ 2 := by rw [← hch]
        _ = 2 * (2 * (m + 2) * (2 * (m + 1) + 1).choose (m + 2)) ^ 2 := by ring

/-- Sharp Khintchine lower bound `E[|Z_T|] ≥ (1 / √2) * √T` proved directly via exact binomial
telescoping and central binomial bounds. -/
theorem khintchine_abs_rademacherWalk_ge (T : ℕ) :
    (1 / √2) * √T ≤ ∫ ζ, |rademacherWalk T ζ| ∂(rademacherMeasure T) := by
  rw [integral_rademacherMeasure, Finset.expect_eq_sum_div_card, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    sum_abs_rademacherWalk_eq_choose, sum_choose_mul_abs_eq]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ T := by positivity
  have hsqrt2pos : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  rw [one_div, inv_mul_eq_div, div_le_div_iff₀ hsqrt2pos h2pos]
  have hnat : ((T * (2 ^ T) ^ 2 : ℕ) : ℝ) ≤
      ((2 * (2 * (T / 2 + 1) * T.choose (T / 2 + 1)) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast nat_khintchine_sq_bound T
  have hsq : (√T * (2 : ℝ) ^ T) ^ 2 ≤
      (2 * ((T / 2 + 1 : ℕ) : ℝ) * (T.choose (T / 2 + 1) : ℝ) * √2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg T), mul_pow, Real.sq_sqrt two_pos.le]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hnat
    linarith
  have hrhs_nonneg : 0 ≤ 2 * ((T / 2 + 1 : ℕ) : ℝ) * (T.choose (T / 2 + 1) : ℝ) * √2 := by
    positivity
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hrhs_nonneg] at hsqrt

/-! ### Main Minimax Lower Bound (`thm:lb-linear`) and Non-Vacuity -/

private lemma staticRegret_eq {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    staticRegret f x u T = ∑ t ∈ Finset.range T, (f t (x t) - f t u) :=
  rfl

private lemma worstStaticRegret_eq {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    worstStaticRegret X f x T = sSup ((fun u ↦ staticRegret f x u T) '' X) :=
  rfl

private lemma integral_comp_fst_rademacher {T : ℕ} {Ω_alg : Type*} [MeasurableSpace Ω_alg]
    (P_alg : Measure Ω_alg) [IsProbabilityMeasure P_alg] (φ : (Fin T → Bool) → ℝ) :
    ∫ ω : (Fin T → Bool) × Ω_alg, φ ω.1 ∂(rademacherProdMeasure T P_alg) =
      ∫ ζ, φ ζ ∂(rademacherMeasure T) := by
  have hint : Integrable (fun ω : (Fin T → Bool) × Ω_alg ↦ φ ω.1)
      ((rademacherMeasure T).prod P_alg) :=
    (Integrable.of_finite (μ := rademacherMeasure T) (f := φ)).comp_fst P_alg
  rw [rademacherProdMeasure, MeasureTheory.integral_prod _ hint]
  simp_rw [integral_const, probReal_univ, one_smul]

private lemma linear_loss_sum_abs_le {d T : ℕ} (dom : BcoDomain d) {L : ℝ}
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (hg : ∀ t < T, ‖g t‖ ≤ L) (hL : 0 ≤ L)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ dom.X) :
    |∑ t ∈ Finset.range T, ⟪g t, u⟫_ℝ| ≤ (T : ℝ) * (L * dom.D) := by
  calc |∑ t ∈ Finset.range T, ⟪g t, u⟫_ℝ|
      ≤ ∑ t ∈ Finset.range T, |⟪g t, u⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range T, (L * dom.D) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hg t (Finset.mem_range.1 ht)) (dom.norm_le_D hu) (norm_nonneg _) hL)
    _ = (T : ℝ) * (L * dom.D) := by simp [nsmul_eq_mul]

private lemma bddBelow_linear_loss_sum {d T : ℕ} (dom : BcoDomain d) {L : ℝ}
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (hg : ∀ t < T, ‖g t‖ ≤ L) (hL : 0 ≤ L) :
    BddBelow ((fun u ↦ ∑ t ∈ Finset.range T, ⟪g t, u⟫_ℝ) '' dom.X) := by
  refine ⟨-((T : ℝ) * (L * dom.D)), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  linarith [neg_abs_le (∑ t ∈ Finset.range T, ⟪g t, u⟫_ℝ),
    linear_loss_sum_abs_le (T := T) dom g hg hL hu]

private lemma sInf_linear_loss_abs_le {d T : ℕ} (dom : BcoDomain d) {L : ℝ}
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (hg : ∀ t < T, ‖g t‖ ≤ L) (hL : 0 ≤ L) :
    |sInf ((fun u ↦ ∑ t ∈ Finset.range T, ⟪g t, u⟫_ℝ) '' dom.X)| ≤
      (T : ℝ) * (L * dom.D) := by
  refine abs_le.2 ⟨?_, ?_⟩
  · refine le_csInf (dom.nonempty.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    linarith [neg_abs_le (∑ t ∈ Finset.range T, ⟪g t, u⟫_ℝ),
      linear_loss_sum_abs_le (T := T) dom g hg hL hu]
  · have h0 : ∑ t ∈ Finset.range T, ⟪g t, (0 : EuclideanSpace ℝ (Fin d))⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun t _ ↦ inner_zero_right _
    have hle : sInf ((fun u ↦ ∑ t ∈ Finset.range T, ⟪g t, u⟫_ℝ) '' dom.X) ≤ 0 :=
      csInf_le (bddBelow_linear_loss_sum dom g hg hL) ⟨0, dom.zero_mem, h0⟩
    exact hle.trans (mul_nonneg (Nat.cast_nonneg T) (mul_nonneg hL dom.D_nonneg))

private lemma sSup_staticRegret_linear_eq {d T : ℕ} (dom : BcoDomain d) {L : ℝ}
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (hg : ∀ t < T, ‖g t‖ ≤ L) (hL : 0 ≤ L) :
    sSup ((fun u ↦ staticRegret (fun t w ↦ ⟪g t, w⟫_ℝ) x u T) '' dom.X) =
      (∑ t ∈ Finset.range T, ⟪g t, x t⟫_ℝ) -
        sInf ((fun u ↦ ∑ t ∈ Finset.range T, ⟪g t, u⟫_ℝ) '' dom.X) := by
  set A : ℝ := ∑ t ∈ Finset.range T, ⟪g t, x t⟫_ℝ
  set mInf : ℝ := sInf ((fun u ↦ ∑ t ∈ Finset.range T, ⟪g t, u⟫_ℝ) '' dom.X)
  have hreg_eq (u : EuclideanSpace ℝ (Fin d)) :
      staticRegret (fun t w ↦ ⟪g t, w⟫_ℝ) x u T = A - ∑ t ∈ Finset.range T, ⟪g t, u⟫_ℝ := by
    rw [staticRegret_eq, Finset.sum_sub_distrib]
  have hBdd_loss := bddBelow_linear_loss_sum dom g hg hL
  have hne_loss : ((fun u ↦ ∑ t ∈ Finset.range T, ⟪g t, u⟫_ℝ) '' dom.X).Nonempty :=
    dom.nonempty.image _
  have him : ((fun u ↦ staticRegret (fun t w ↦ ⟪g t, w⟫_ℝ) x u T) '' dom.X) =
      (fun y ↦ A - y) '' ((fun u ↦ ∑ t ∈ Finset.range T, ⟪g t, u⟫_ℝ) '' dom.X) := by
    ext z
    simp [hreg_eq]
  rw [him]
  refine le_antisymm ?_ ?_
  · refine csSup_le (hne_loss.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact sub_le_sub_left (csInf_le hBdd_loss hy) A
  · rw [sub_le_iff_le_add]
    have hBdd_sup : BddAbove ((fun y ↦ A - y) ''
        ((fun u ↦ ∑ t ∈ Finset.range T, ⟪g t, u⟫_ℝ) '' dom.X)) := by
      refine ⟨A + (T : ℝ) * (L * dom.D), ?_⟩
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      linarith [neg_abs_le (∑ t ∈ Finset.range T, ⟪g t, u⟫_ℝ),
        linear_loss_sum_abs_le (T := T) dom g hg hL hu]
    have hle : A - sSup ((fun y ↦ A - y) ''
        ((fun u ↦ ∑ t ∈ Finset.range T, ⟪g t, u⟫_ℝ) '' dom.X)) ≤ mInf := by
      refine le_csInf hne_loss fun y hy ↦ ?_
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
      exact le_csSup hBdd_sup ⟨y, hy, rfl⟩
    linarith

private lemma abs_rademacherWalk_le (T : ℕ) (ζ : Fin T → Bool) :
    |rademacherWalk T ζ| ≤ T := by
  calc |rademacherWalk T ζ|
      ≤ ∑ t : Fin T, |rademacherSign (ζ t)| := Finset.abs_sum_le_sum_abs _ _
    _ = T := by simp [abs_rademacherSign]

/-- **Minimax prediction-error regret lower bound (`thm:lb-linear`, concrete constant
`1 / (2 * √2)`).** For any horizon `T ≥ 1`, well-rounded convex domain `dom : BcoDomain d`
(`d ≥ 1`), `L ≥ 0`, target prediction sensitivity `S ∈ [0, L^2 * T]`, and any non-anticipating
algorithm `x` (possibly using exogenous randomness `Ω_alg`), the Rademacher linear loss sequence
`f_t(x) = ⟪√(S/T) ζ_t v, x⟫` satisfies `\bar S_T^\star = S` and every admissible predictor `π`
incurs expected worst-case static regret `worstStaticRegret` at least `(1 / (2 * √2)) * dom.D * √S`.
-/
theorem minimax_linear_lower_bound {d T : ℕ} [NeZero d] (hT : 1 ≤ T) (dom : BcoDomain d)
    {L S : ℝ} (hL : 0 ≤ L) (hS0 : 0 ≤ S) (hSL : S ≤ L ^ 2 * T)
    {x_plus x_minus : EuclideanSpace ℝ (Fin d)} (hx_plus : x_plus ∈ dom.X)
    (hx_minus : x_minus ∈ dom.X) (hdiam : ‖x_plus - x_minus‖ = dom.D)
    {Ω_alg : Type*} [MeasurableSpace Ω_alg] (P_alg : Measure Ω_alg) [IsProbabilityMeasure P_alg]
    (x : AdmissiblePredictor ((Fin T → Bool) × Ω_alg) d L (causalFiltration T Ω_alg) →
      ℕ → ((Fin T → Bool) × Ω_alg) → EuclideanSpace ℝ (Fin d))
    (hx_adapt : ∀ π, ∀ t < T, Measurable[causalFiltration T Ω_alg t] (x π t))
    (hx_mem : ∀ π, ∀ t < T, ∀ ω, x π t ω ∈ dom.X) :
    let μ := √(S / T)
    let hμ0 : 0 ≤ μ := Real.sqrt_nonneg _
    let hμL : μ ≤ L := by
      have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 hT
      have hsq := Real.sqrt_le_sqrt ((div_le_iff₀ hTpos).2 hSL)
      rwa [Real.sqrt_sq hL] at hsq
    let v := unitDiamDir dom x_plus x_minus
    let hv : ‖v‖ = 1 := norm_unitDiamDir dom (dom.D_pos) hdiam
    let f := fun ζ : Fin T → Bool ↦ fun t ↦ linearAdvLoss dom L μ hμ0 hμL v hv ζ t
    (sInf (Set.range fun π : AdmissiblePredictor ((Fin T → Bool) × Ω_alg) d L
        (causalFiltration T Ω_alg) ↦
      randExpectedPredError (rademacherProdMeasure T P_alg) (fun ω t ↦ (f ω.1 t).grad)
        (fun t ↦ x π t) (fun t ↦ π.clipped t) T) = S) ∧
    (∀ π : AdmissiblePredictor ((Fin T → Bool) × Ω_alg) d L (causalFiltration T Ω_alg),
      (1 / (2 * √2)) * dom.D * √S ≤
        ∫ ω, worstStaticRegret dom.X (fun t ↦ (f ω.1 t).fn) (fun t ↦ x π t ω) T
          ∂(rademacherProdMeasure T P_alg)) := by
  intro μ hμ0 hμL v hv f
  have hS_star := (intrinsicPredError_linearAdvLoss_eq hT dom hL hS0 hSL hv P_alg x).2.2
  refine ⟨hS_star, fun π ↦ ?_⟩
  set P := rademacherProdMeasure T P_alg
  have hDpos : 0 < dom.D := dom.D_pos
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hA_meas : Measurable (fun ω : (Fin T → Bool) × Ω_alg ↦
      ∑ t ∈ Finset.range T, (f ω.1 t).fn (x π t ω)) := by
    refine Finset.measurable_sum _ fun t ht ↦ ?_
    have ht' : t < T := Finset.mem_range.1 ht
    have hx_amb : Measurable (x π t) :=
      (hx_adapt π t ht').mono ((causalFiltration T Ω_alg).le t) le_rfl
    have hgrad_meas : Measurable (fun ω : (Fin T → Bool) × Ω_alg ↦ linearAdvGrad μ v ω.1 t) :=
      (measurable_of_finite (fun ζ : Fin T → Bool ↦ linearAdvGrad μ v ζ t)).comp measurable_fst
    have heq : (fun ω : (Fin T → Bool) × Ω_alg ↦ (f ω.1 t).fn (x π t ω)) =
        fun ω ↦ ⟪linearAdvGrad μ v ω.1 t, x π t ω⟫_ℝ := rfl
    rw [heq]
    exact Continuous.measurable (continuous_fst.inner continuous_snd) |>.comp
      (hgrad_meas.prodMk hx_amb)
  have hA_int : Integrable (fun ω : (Fin T → Bool) × Ω_alg ↦
      ∑ t ∈ Finset.range T, (f ω.1 t).fn (x π t ω)) P := by
    refine Integrable.of_bound hA_meas.aestronglyMeasurable ((T : ℝ) * (L * dom.D))
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |∑ t ∈ Finset.range T, (f ω.1 t).fn (x π t ω)|
        ≤ ∑ t ∈ Finset.range T, |(f ω.1 t).fn (x π t ω)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range T, (L * dom.D) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          rw [linearAdvLoss_fn_apply]
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
            (norm_linearAdvGrad_le hμ0 hμL hv ω.1 t)
            (dom.norm_le_D (hx_mem π t (Finset.mem_range.1 ht) ω)) (norm_nonneg _) hL)
      _ = (T : ℝ) * (L * dom.D) := by simp [nsmul_eq_mul]
  let mInf : (Fin T → Bool) → ℝ :=
    fun ζ ↦ sInf ((fun u ↦ ∑ t ∈ Finset.range T, (f ζ t).fn u) '' dom.X)
  have hmInf_meas : Measurable (fun ω : (Fin T → Bool) × Ω_alg ↦ mInf ω.1) :=
    (measurable_of_finite mInf).comp measurable_fst
  have hmInf_int : Integrable (fun ω : (Fin T → Bool) × Ω_alg ↦ mInf ω.1) P := by
    refine Integrable.of_bound hmInf_meas.aestronglyMeasurable ((T : ℝ) * (L * dom.D))
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact sInf_linear_loss_abs_le dom (fun t ↦ linearAdvGrad μ v ω.1 t)
      (fun t _ ↦ norm_linearAdvGrad_le hμ0 hμL hv ω.1 t) hL
  have hcomp_eq : ∀ ω : (Fin T → Bool) × Ω_alg,
      staticRegret (fun t ↦ (f ω.1 t).fn) (fun t ↦ x π t ω) (advComparator dom x_plus x_minus ω.1)
        T =
      (∑ t ∈ Finset.range T, (f ω.1 t).fn (x π t ω)) -
        μ * ⟪v, diamMidpoint x_plus x_minus⟫_ℝ * rademacherWalk T ω.1 +
        (μ * dom.D / 2) * |rademacherWalk T ω.1| := by
    intro ω
    rw [staticRegret_eq, Finset.sum_sub_distrib,
      sum_linearAdvLoss_advComparator dom hμ0 hμL hDpos hdiam ω.1]
    ring
  have hsup_eq : ∀ ω : (Fin T → Bool) × Ω_alg,
      worstStaticRegret dom.X (fun t ↦ (f ω.1 t).fn) (fun t ↦ x π t ω) T =
        (∑ t ∈ Finset.range T, (f ω.1 t).fn (x π t ω)) - mInf ω.1 :=
    fun ω ↦ by
      rw [worstStaticRegret_eq]
      exact sSup_staticRegret_linear_eq dom (fun t ↦ linearAdvGrad μ v ω.1 t) (fun t ↦ x π t ω)
        (fun t _ ↦ norm_linearAdvGrad_le hμ0 hμL hv ω.1 t) hL
  have hpath_le : ∀ ω : (Fin T → Bool) × Ω_alg,
      staticRegret (fun t ↦ (f ω.1 t).fn) (fun t ↦ x π t ω)
          (advComparator dom x_plus x_minus ω.1) T ≤
        worstStaticRegret dom.X (fun t ↦ (f ω.1 t).fn) (fun t ↦ x π t ω) T := by
    intro ω
    rw [hsup_eq ω, staticRegret_eq, Finset.sum_sub_distrib]
    refine sub_le_sub_left (csInf_le (bddBelow_linear_loss_sum dom
      (fun t ↦ linearAdvGrad μ v ω.1 t) (fun t _ ↦ norm_linearAdvGrad_le hμ0 hμL hv ω.1 t) hL)
      ⟨advComparator dom x_plus x_minus ω.1,
        advComparator_mem dom hx_plus hx_minus hDpos ω.1, rfl⟩) _
  have hZ_int : Integrable (fun ω : (Fin T → Bool) × Ω_alg ↦
      μ * ⟪v, diamMidpoint x_plus x_minus⟫_ℝ * rademacherWalk T ω.1) P :=
    Integrable.of_bound
      ((measurable_const.mul ((measurable_of_finite (rademacherWalk T)).comp
        measurable_fst)).aestronglyMeasurable)
      (μ * |⟪v, diamMidpoint x_plus x_minus⟫_ℝ| * T) (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hμ0]
        exact mul_le_mul_of_nonneg_left (abs_rademacherWalk_le T ω.1) (by positivity))
  have hW_int : Integrable (fun ω : (Fin T → Bool) × Ω_alg ↦
      (μ * dom.D / 2) * |rademacherWalk T ω.1|) P :=
    Integrable.of_bound
      ((measurable_const.mul ((measurable_of_finite (fun ζ ↦ |rademacherWalk T ζ|)).comp
        measurable_fst)).aestronglyMeasurable)
      ((μ * dom.D / 2) * T) (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_abs]
        exact mul_le_mul_of_nonneg_left (abs_rademacherWalk_le T ω.1) (by positivity))
  have hcomp_int : Integrable (fun ω : (Fin T → Bool) × Ω_alg ↦
      staticRegret (fun t ↦ (f ω.1 t).fn) (fun t ↦ x π t ω)
        (advComparator dom x_plus x_minus ω.1) T) P := by
    simp_rw [hcomp_eq]
    exact (hA_int.sub hZ_int).add hW_int
  have hsup_int : Integrable (fun ω : (Fin T → Bool) × Ω_alg ↦
      worstStaticRegret dom.X (fun t ↦ (f ω.1 t).fn) (fun t ↦ x π t ω) T) P := by
    simp_rw [hsup_eq]
    exact hA_int.sub hmInf_int
  have hcomp_exp : (1 / (2 * √2)) * dom.D * √S ≤
      ∫ ω, staticRegret (fun t ↦ (f ω.1 t).fn) (fun t ↦ x π t ω)
        (advComparator dom x_plus x_minus ω.1) T ∂P := by
    have hZ0 : ∫ ω, μ * ⟪v, diamMidpoint x_plus x_minus⟫_ℝ * rademacherWalk T ω.1 ∂P = 0 := by
      rw [integral_const_mul, integral_comp_fst_rademacher P_alg (rademacherWalk T),
        integral_rademacherWalk_eq_zero, mul_zero]
    have hW_khint : (1 / √2) * √T ≤ ∫ ω : (Fin T → Bool) × Ω_alg, |rademacherWalk T ω.1| ∂P := by
      rw [integral_comp_fst_rademacher P_alg (fun ζ ↦ |rademacherWalk T ζ|)]
      exact khintchine_abs_rademacherWalk_ge T
    have hA0 := expected_cum_linearAdvLoss_eq_zero dom hμ0 hμL hv P_alg (x π) (hx_adapt π)
      (hx_mem π)
    have hint1 : ∫ ω, staticRegret (fun t ↦ (f ω.1 t).fn) (fun t ↦ x π t ω)
        (advComparator dom x_plus x_minus ω.1) T ∂P =
        (μ * dom.D / 2) * ∫ ω, |rademacherWalk T ω.1| ∂P := by
      simp_rw [hcomp_eq]
      rw [integral_add
          (f := fun ω ↦ ∑ t ∈ Finset.range T, (f ω.1 t).fn (x π t ω) -
            μ * ⟪v, diamMidpoint x_plus x_minus⟫_ℝ * rademacherWalk T ω.1)
          (g := fun ω ↦ (μ * dom.D / 2) * |rademacherWalk T ω.1|)
          (hA_int.sub hZ_int) hW_int,
        integral_sub (f := fun ω ↦ ∑ t ∈ Finset.range T, (f ω.1 t).fn (x π t ω))
          (g := fun ω ↦ μ * ⟪v, diamMidpoint x_plus x_minus⟫_ℝ * rademacherWalk T ω.1)
          hA_int hZ_int,
        hA0, hZ0, sub_zero, zero_add, MeasureTheory.integral_const_mul]
    have hmul_sqrt : μ * √T = √S := by
      dsimp [μ]
      rw [Real.sqrt_div hS0, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.2 hTpos)]
    rw [hint1]
    calc (1 / (2 * √2)) * dom.D * √S
        = (μ * dom.D / 2) * ((1 / √2) * √T) := by rw [← hmul_sqrt]; ring
      _ ≤ (μ * dom.D / 2) * ∫ ω, |rademacherWalk T ω.1| ∂P :=
          mul_le_mul_of_nonneg_left hW_khint (by positivity)
  exact hcomp_exp.trans (integral_mono hcomp_int hsup_int hpath_le)

/-- **Existential universal-constant form of `thm:lb-linear`.** There exists a universal constant
`c > 0` (specifically `c = 1 / (2 * √2)`) such that for every dimension `d ≥ 1`, horizon `T ≥ 1`,
well-rounded convex domain `dom : BcoDomain d`, Lipschitz bound `L ≥ 0`, and target prediction
error `S ∈ [0, L^2 * T]`, there exists a distribution over sequences of convex, `L`-Lipschitz,
`0`-smooth linear losses attaining `\bar S_T^\star = S` and forcing expected static regret at
least `c * dom.D * √S` for every non-anticipating algorithm and admissible predictor. -/
theorem exists_minimax_linear_lower_bound.{u} :
    ∃ c : ℝ, 0 < c ∧
      ∀ {d T : ℕ} [NeZero d], 1 ≤ T → ∀ (dom : BcoDomain d) {L S : ℝ},
        0 ≤ L → 0 ≤ S → S ≤ L ^ 2 * T →
        ∃ f : (Fin T → Bool) → ℕ → SmoothConvexLoss dom.X L 0,
          (∀ ζ t a b, (f ζ t).fn (a + b) = (f ζ t).fn a + (f ζ t).fn b) ∧
          (∀ ζ t r a, (f ζ t).fn (r • a) = r * (f ζ t).fn a) ∧
          ∀ {Ω_alg : Type u} [MeasurableSpace Ω_alg] (P_alg : Measure Ω_alg)
              [IsProbabilityMeasure P_alg]
              (x : AdmissiblePredictor ((Fin T → Bool) × Ω_alg) d L (causalFiltration T Ω_alg) →
                ℕ → ((Fin T → Bool) × Ω_alg) → EuclideanSpace ℝ (Fin d)),
            (∀ π, ∀ t < T, Measurable[causalFiltration T Ω_alg t] (x π t)) →
            (∀ π, ∀ t < T, ∀ ω, x π t ω ∈ dom.X) →
            (sInf (Set.range fun π : AdmissiblePredictor ((Fin T → Bool) × Ω_alg) d L
                (causalFiltration T Ω_alg) ↦
              randExpectedPredError (rademacherProdMeasure T P_alg)
                (fun ω t ↦ (f ω.1 t).grad) (fun t ↦ x π t) (fun t ↦ π.clipped t) T) = S) ∧
            (∀ π : AdmissiblePredictor ((Fin T → Bool) × Ω_alg) d L (causalFiltration T Ω_alg),
              c * dom.D * √S ≤
                ∫ ω, worstStaticRegret dom.X (fun t ↦ (f ω.1 t).fn) (fun t ↦ x π t ω) T
                  ∂(rademacherProdMeasure T P_alg)) := by
  refine ⟨1 / (2 * √2), by positivity, ?_⟩
  intro d T _ hT dom L S hL hS0 hSL
  obtain ⟨x_plus, hx_plus, x_minus, hx_minus, hdiam⟩ := exists_diam_attaining_pair dom
  set μ : ℝ := √(S / T)
  have hμ0 : 0 ≤ μ := Real.sqrt_nonneg _
  have hμL : μ ≤ L := by
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 hT
    have hsq := Real.sqrt_le_sqrt ((div_le_iff₀ hTpos).2 hSL)
    rwa [Real.sqrt_sq hL] at hsq
  set v : EuclideanSpace ℝ (Fin d) := unitDiamDir dom x_plus x_minus
  have hv : ‖v‖ = 1 := norm_unitDiamDir dom dom.D_pos hdiam
  refine ⟨fun ζ t ↦ linearAdvLoss dom L μ hμ0 hμL v hv ζ t,
    fun ζ t a b ↦ linearAdvLoss_add dom L μ hμ0 hμL v hv ζ t a b,
    fun ζ t r a ↦ linearAdvLoss_smul dom L μ hμ0 hμL v hv ζ t r a, ?_⟩
  intro Ω_alg _ P_alg _ x hx_adapt hx_mem
  have hmain := minimax_linear_lower_bound hT dom hL hS0 hSL hx_plus hx_minus hdiam P_alg x
    hx_adapt hx_mem
  exact ⟨hmain.1, fun π ↦ hmain.2 π⟩

/-- Intended-domain non-vacuity witness for `minimax_linear_lower_bound`: on `unitBallDomain 2`
(`D = 2`), `T = 2`, `L = 1`, `S = 1`, with randomized exogenous space `Ω_alg = Bool` and the
predictor-dependent learner `x π t ω = (2 : ℝ)⁻¹ • π.clipped t ω`, all hypotheses hold jointly and
the expected `worstStaticRegret` is at least `1 / √2`. -/
theorem minimax_linear_nonvacuity :
    let dom := unitBallDomain 2
    let P_alg : Measure Bool := Measure.uniformOfFinset (Finset.univ : Finset Bool)
    let x : AdmissiblePredictor ((Fin 2 → Bool) × Bool) 2 1 (causalFiltration 2 Bool) →
        ℕ → ((Fin 2 → Bool) × Bool) → EuclideanSpace ℝ (Fin 2) :=
      fun π t ω ↦ (2 : ℝ)⁻¹ • π.clipped t ω
    let μ := √((1 : ℝ) / (2 : ℕ))
    let hμ0 : 0 ≤ μ := Real.sqrt_nonneg _
    let hμL : μ ≤ 1 := by
      have hdiv : ((1 : ℝ) / (2 : ℕ)) ≤ (1 : ℝ) ^ 2 := by norm_num
      have hsq := Real.sqrt_le_sqrt hdiv
      rwa [Real.sqrt_sq zero_le_one] at hsq
    let v : EuclideanSpace ℝ (Fin 2) :=
      unitDiamDir dom (EuclideanSpace.single 0 (1 : ℝ)) (-EuclideanSpace.single 0 (1 : ℝ))
    have hv : ‖v‖ = 1 := by
      refine norm_unitDiamDir dom dom.D_pos ?_
      change ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) -
        (-EuclideanSpace.single 0 (1 : ℝ))‖ = 2
      rw [sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_of_nonneg two_pos.le,
        PiLp.norm_single, norm_one, mul_one]
    let f := fun ζ : Fin 2 → Bool ↦ fun t ↦ linearAdvLoss dom 1 μ hμ0 hμL v hv ζ t
    ∀ π : AdmissiblePredictor ((Fin 2 → Bool) × Bool) 2 1 (causalFiltration 2 Bool),
      1 / √2 ≤ ∫ ω, worstStaticRegret dom.X (fun t ↦ (f ω.1 t).fn) (fun t ↦ x π t ω) 2
        ∂(rademacherProdMeasure 2 P_alg) := by
  intro dom P_alg x μ hμ0 hμL v hv f π
  have hP_alg : IsProbabilityMeasure P_alg := by
    refine ⟨?_⟩
    dsimp only [P_alg]
    rw [Measure.uniformOfFinset_apply, Finset.card_filter]
    simp_rw [ite_eq_left (Set.mem_univ _)]
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_bool,
      Nat.cast_ofNat]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  have hx_plus : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ∈ dom.X := by
    change (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    simp [Metric.mem_closedBall, dist_zero_right]
  have hx_minus : (-EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ∈ dom.X := by
    change (-EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    simp [Metric.mem_closedBall, dist_zero_right]
  have hdiam : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) -
      (-EuclideanSpace.single 0 (1 : ℝ))‖ = dom.D := by
    change ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) -
      (-EuclideanSpace.single 0 (1 : ℝ))‖ = 2
    rw [sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_of_nonneg two_pos.le,
      PiLp.norm_single, norm_one, mul_one]
  have hmain := minimax_linear_lower_bound (d := 2) (T := 2) (by decide) dom (L := 1) (S := 1)
    zero_le_one zero_le_one (by norm_num) hx_plus hx_minus hdiam P_alg x
    (fun π' t _ ↦
      (continuous_const_smul (2 : ℝ)⁻¹).measurable.comp (measurable_clipped π' t))
    (fun π' t _ ω ↦ by
      change (2 : ℝ)⁻¹ • π'.clipped t ω ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
      have hbd := π'.norm_clipped_le zero_le_one t ω
      linarith)
  have hbound := hmain.2 π
  have hval : (1 / (2 * √2)) * dom.D * √1 = 1 / √2 := by
    have hD : dom.D = 2 := rfl
    rw [hD, Real.sqrt_one]
    ring
  rwa [hval] at hbound

end Papers.arxiv_2605_22191

end

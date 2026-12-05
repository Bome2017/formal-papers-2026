module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuo Matsubara, Peiwen Jiang, Minh-Ngoc
   Tran, Wilson Ye Chen, "Wasserstein Exponential Smoothing for Distributional Time Series
   Forecasting", arXiv:2606.05560 (v2), https://arxiv.org/abs/2606.05560. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.OneDimensionalQuantile
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Moments.FourthMomentDeviation
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Borel
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Separable

/-!
# WES Process, WES Filter, Quantile Residuals, and Error-Correction Form

Formalization of Sections 3.2–3.5 and Section 4 (Assumption 1) of
Takuo Matsubara, Peiwen Jiang, Minh-Ngoc Tran, Wilson Ye Chen,
*Wasserstein Exponential Smoothing for Distributional Time Series Forecasting*
(`arXiv:2606.05560v2`).

## Main declarations

* `Papers.arxiv_2606_05560.RandomPushforwardMap`: jointly measurable family of maps
  $\mathcal{E} : \Omega \to \mathbb{R} \to \mathbb{R}$ with a.s. non-decreasing realizations.
* `Papers.arxiv_2606_05560.WesStandingAssumption`: standing independence and uniform 1st/2nd/4th
  moment assumptions on a sequence of random pushforward maps $\{\mathcal{E}_t\}_{t \ge 1}$.
* `Papers.arxiv_2606_05560.wesPredictor` and `Papers.arxiv_2606_05560.wesObservable`:
  recursive WES process $\{\mu_t, \nu_t\}_{t \ge 0}$ in `TauCeti.WassersteinSpace 2 ℝ`
  (`\label{def:wesp}`).
* `Papers.arxiv_2606_05560.wesFilter`: recursive WES filter $\{\mu_t^\theta\}_{t \ge 0}$
  in `TauCeti.WassersteinSpace 2 ℝ` (Definition "WES Filter", Section 3.2).
* `Papers.arxiv_2606_05560.quantileResidual` and
  `Papers.arxiv_2606_05560.quantileResidualLp`: the quantile residual
  $F_t(q) = V_t(q) - U_{t-1}(q)$ as a function on $\mathbb{R}$ and in $L^2((0, 1))$
  (`\label{def:quantile_residual}`).
* `Papers.arxiv_2606_05560.quantile_wassersteinPushforward_eq_of_continuousWithinAt_Iio`,
  `Papers.arxiv_2606_05560.WesStandingAssumption.ae_quantile_wesObservable_eq_of_leftContinuous`,
  `Papers.arxiv_2606_05560.quantileLp_wesProcess_eq`,
  `Papers.arxiv_2606_05560.wesProcess_of_quantileLp_eq`: equivalence between the WES process and
  the error-correction quantile recursion in $L^2((0, 1))$ (`\label{lem:quantile_process}`).
  For discontinuous non-decreasing maps, the simultaneous pointwise identity
  $\forall q \in (0, 1),\; V_t(q) = \mathcal{E}_t(U_{t-1}(q))$ requires left-continuity of
  $\mathcal{E}_t(\omega)$, whereas the $L^2((0, 1))$ and fixed-$q$ a.s. identities hold without
  continuity (see `Residuals.lean`, `Errata.lean`, and `README.md#formalization-notes`).

## Source correspondence

From `main.tex` (`arXiv:2606.05560v2`):

* Section 3.2 (Definition, WES Filter): `Papers.arxiv_2606_05560.wesFilter`.
* Section 3.4 (Definition, Random Pushforward Map):
  `Papers.arxiv_2606_05560.RandomPushforwardMap`.
* Section 3.4 (`\label{def:wesp}`): `Papers.arxiv_2606_05560.wesPredictor`,
  `Papers.arxiv_2606_05560.wesObservable`.
* Section 3.5 (`\label{def:quantile_residual}`):
  `Papers.arxiv_2606_05560.quantileResidual`,
  `Papers.arxiv_2606_05560.quantileResidualLp`.
* Section 3.5 (`\label{lem:quantile_process}`):
  `Papers.arxiv_2606_05560.quantileLp_wesProcess_eq`,
  `Papers.arxiv_2606_05560.wesProcess_of_quantileLp_eq`.
* Section 4 (`\label{ass:transport_innovations}`): `Papers.arxiv_2606_05560.WesStandingAssumption`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2606_05560

/-- Unit-interval Lebesgue measure on `(0, 1)` used by `TauCeti.WassersteinSpace.quantileLp`. -/
abbrev unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Ioo (0 : ℝ) 1)

/-- `unitIntervalMeasure` is a probability measure. -/
scoped instance instIsProbabilityMeasureUnitInterval :
    IsProbabilityMeasure unitIntervalMeasure :=
  ⟨by simp [unitIntervalMeasure]⟩

/-- Hilbert space $L^2((0, 1))$ carrying quantile functions of elements of
`TauCeti.WassersteinSpace 2 ℝ`. -/
abbrev QuantileL2 : Type := Lp ℝ 2 unitIntervalMeasure

/-- A random pushforward map on `Ω` is a family `map : Ω → ℝ → ℝ`, jointly measurable with respect
to a sub-σ-algebra `σAlg ≤ ‹MeasurableSpace Ω›` and the Borel σ-algebra on `ℝ`, whose realizations
are almost surely monotone non-decreasing on `ℝ`. -/
structure RandomPushforwardMap {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) where
  /-- Sub-σ-algebra supporting this random pushforward map. -/
  σAlg : MeasurableSpace Ω
  /-- Ambient measurability of `σAlg`. -/
  σAlg_le : σAlg ≤ mΩ
  /-- Underlying random transformation `Ω → ℝ → ℝ`. -/
  map : Ω → ℝ → ℝ
  /-- Joint measurability of `(ω, x) ↦ map ω x` with respect to `σAlg ⊗ Borel(ℝ)`. -/
  measurable_map : Measurable[σAlg.prod inferInstance] (Function.uncurry map)
  /-- Almost-sure monotonicity of realizations on `ℝ`. -/
  ae_monotone : ∀ᵐ ω ∂P, Monotone (map ω)

attribute [coe] RandomPushforwardMap.map

instance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} :
    CoeFun (RandomPushforwardMap P) (fun _ ↦ Ω → ℝ → ℝ) :=
  ⟨RandomPushforwardMap.map⟩

/-- Evaluation at a fixed `x : ℝ` of a `RandomPushforwardMap` is measurable with respect to
`E.σAlg`. -/
theorem RandomPushforwardMap.measurable_eval_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : RandomPushforwardMap P) (x : ℝ) : Measurable[E.σAlg] (fun ω ↦ E ω x) :=
  @Measurable.comp _ _ _ E.σAlg (E.σAlg.prod inferInstance) inferInstance
    (Function.uncurry E.map) (fun ω ↦ (ω, x)) E.measurable_map
    ((@measurable_id Ω E.σAlg).prodMk (@measurable_const ℝ Ω _ E.σAlg x))

/-- Evaluation at a fixed `x : ℝ` of a `RandomPushforwardMap` is measurable with respect to the
ambient σ-algebra on `Ω`. -/
theorem RandomPushforwardMap.measurable_eval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : RandomPushforwardMap P) (x : ℝ) : Measurable (fun ω ↦ E ω x) :=
  (E.measurable_eval_sub x).mono E.σAlg_le le_rfl

/-- Joint evaluation `(ω, x) ↦ E ω x` is jointly measurable on `Ω × ℝ`. -/
theorem RandomPushforwardMap.measurable_eval₂ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : RandomPushforwardMap P) : Measurable (fun p : Ω × ℝ ↦ E p.1 p.2) :=
  E.measurable_map.mono (MeasurableSpace.prod_mono E.σAlg_le le_rfl) le_rfl

/-- Each realization `E ω : ℝ → ℝ` is Borel measurable. -/
theorem RandomPushforwardMap.measurable_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : RandomPushforwardMap P) (ω : Ω) : Measurable (E ω) :=
  @Measurable.comp _ _ _ inferInstance (E.σAlg.prod inferInstance) inferInstance
    (Function.uncurry E.map) (fun x ↦ (ω, x)) E.measurable_map
    ((@measurable_const Ω ℝ E.σAlg inferInstance ω).prodMk measurable_id)

/-- History σ-algebra generated by `{E_i}_{1 ≤ i ≤ t}` up to time `t`. -/
@[instance_reducible]
def wesHistorySigma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) (t : ℕ) : MeasurableSpace Ω :=
  ⨆ i ∈ {i : ℕ | 1 ≤ i ∧ i ≤ t}, (E i).σAlg

/-- Standing Assumptions of Section 4 on a sequence of random pushforward maps
`{E t}_{t ≥ 1}`: mutual independence, centered displacement `E[E_t(x) - x] = 0`, deterministic
time-dependent variance `E[(E_t(x) - x)^2] = (σ t)^2`, and uniform fourth-moment bound
`E[(E_t(x) - x)^4] ≤ κ t ≤ κBound` with `0 ≤ σ t ≤ σBound`. -/
structure WesStandingAssumption {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E : ℕ → RandomPushforwardMap P) where
  /-- Standard deviation sequence `σ : ℕ → ℝ` (for `t ≥ 1`). -/
  σ : ℕ → ℝ
  /-- Global uniform bound `σ_t ≤ σBound`. -/
  σBound : ℝ
  /-- Time-dependent fourth-moment bound `κ_t`. -/
  κ : ℕ → ℝ
  /-- Global fourth-moment bound `κ_t ≤ κBound`. -/
  κBound : ℝ
  /-- Nonnegativity of `σ t`. -/
  σ_nonneg : ∀ t : ℕ, 0 ≤ σ t
  /-- Uniform bound `σ t ≤ σBound`. -/
  σ_le_σBound : ∀ t : ℕ, σ t ≤ σBound
  /-- Uniform bound `κ t ≤ κBound`. -/
  κ_le_κBound : ∀ t : ℕ, κ t ≤ κBound
  /-- Mutual independence of the sub-σ-algebras `(E t).σAlg`. -/
  indep : iIndep (fun t ↦ (E t).σAlg) P
  /-- Unbiasedness: `∫ ω, (E t ω x - x) ∂P = 0` for all `t ≥ 1` and `x ∈ ℝ`. -/
  mean_sub_eq_zero : ∀ t : ℕ, 1 ≤ t → ∀ x : ℝ, ∫ ω, (E t ω x - x) ∂P = 0
  /-- Constant spatial variance: `∫ ω, (E t ω x - x)^2 ∂P = (σ t)^2` for `t ≥ 1`. -/
  sq_sub_eq : ∀ t : ℕ, 1 ≤ t → ∀ x : ℝ, ∫ ω, (E t ω x - x) ^ 2 ∂P = σ t ^ 2
  /-- Integrability of `(E t · x - x)^4` for all `t ≥ 1` and `x ∈ ℝ`. -/
  integrable_pow_four :
    ∀ t : ℕ, 1 ≤ t → ∀ x : ℝ, Integrable (fun ω ↦ (E t ω x - x) ^ 4) P
  /-- Fourth-moment bound: `∫ ω, (E t ω x - x)^4 ∂P ≤ κ t` for all `t ≥ 1` and `x ∈ ℝ`. -/
  pow_four_le : ∀ t : ℕ, 1 ≤ t → ∀ x : ℝ, ∫ ω, (E t ω x - x) ^ 4 ∂P ≤ κ t

/-- Every `WesStandingAssumption` lives on a probability space (`iIndep` implies
`IsProbabilityMeasure P`). -/
theorem WesStandingAssumption.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E) :
    IsProbabilityMeasure P :=
  hE.indep.isProbabilityMeasure

/-- `κBound` is nonnegative under `WesStandingAssumption`. -/
theorem WesStandingAssumption.κBound_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E) : 0 ≤ hE.κBound := by
  have := hE.isProbabilityMeasure
  have h0 : 0 ≤ ∫ ω, (E 1 ω 0 - 0) ^ 4 ∂P :=
    integral_nonneg fun _ ↦ by positivity
  exact le_trans h0 ((hE.pow_four_le 1 le_rfl 0).trans (hE.κ_le_κBound 1))

/-- `σBound` is nonnegative under `WesStandingAssumption`. -/
theorem WesStandingAssumption.σBound_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E) : 0 ≤ hE.σBound :=
  (hE.σ_nonneg 1).trans (hE.σ_le_σBound 1)

/-- For any `x ∈ ℝ` and `t ≥ 1`, `ω ↦ E t ω x - x` lies in `L^4(P)`. -/
theorem WesStandingAssumption.memLp_four_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E) {t : ℕ} (ht : 1 ≤ t)
    (x : ℝ) : MemLp (fun ω ↦ E t ω x - x) 4 P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ E t ω x - x) P :=
    (((E t).measurable_eval x).sub measurable_const).aestronglyMeasurable
  have h4 := hE.integrable_pow_four t ht x
  rw [← integrable_norm_rpow_iff hmeas (by norm_num) ENNReal.ofNat_ne_top]
  refine h4.congr (Eventually.of_forall fun ω ↦ ?_)
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
  have h1 : |E t ω x - x| ^ 4 = ((E t ω x - x) ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
  have h2 : (E t ω x - x) ^ 4 = ((E t ω x - x) ^ 2) ^ 2 := by ring
  norm_cast
  exact h2.trans h1.symm

/-- For any `x ∈ ℝ` and `t ≥ 1`, `ω ↦ E t ω x - x` lies in `L^2(P)`. -/
theorem WesStandingAssumption.memLp_two_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E) {t : ℕ} (ht : 1 ≤ t)
    (x : ℝ) : MemLp (fun ω ↦ E t ω x - x) 2 P := by
  have := hE.isProbabilityMeasure
  exact (hE.memLp_four_sub ht x).mono_exponent (by norm_num)

/-- For any `x ∈ ℝ` and `t ≥ 1`, `ω ↦ E t ω x - x` is Bochner integrable under `P`. -/
theorem WesStandingAssumption.integrable_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E) {t : ℕ} (ht : 1 ≤ t)
    (x : ℝ) : Integrable (fun ω ↦ E t ω x - x) P := by
  have := hE.isProbabilityMeasure
  exact integrable_of_memLp_four (hE.memLp_four_sub ht x)

/-- For any `x ∈ ℝ` and `t ≥ 1`, `ω ↦ (E t ω x - x)^2` is Bochner integrable under `P`. -/
theorem WesStandingAssumption.integrable_sq_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E) {t : ℕ} (ht : 1 ≤ t)
    (x : ℝ) : Integrable (fun ω ↦ (E t ω x - x) ^ 2) P := by
  have := hE.isProbabilityMeasure
  exact integrable_sq_of_memLp_four (hE.memLp_four_sub ht x)

/-- The history σ-algebra `wesHistorySigma E t` is a sub-σ-algebra of the ambient σ-algebra. -/
theorem wesHistorySigma_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) (t : ℕ) :
    wesHistorySigma E t ≤ ‹MeasurableSpace Ω› :=
  iSup₂_le fun i _ ↦ (E i).σAlg_le

/-- Monotonicity of the history filtration `wesHistorySigma E s ≤ wesHistorySigma E t` for
`s ≤ t`. -/
theorem wesHistorySigma_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) {s t : ℕ} (hst : s ≤ t) :
    wesHistorySigma E s ≤ wesHistorySigma E t :=
  iSup₂_mono' fun i ⟨h1, h2⟩ ↦ ⟨i, ⟨h1, h2.trans hst⟩, le_rfl⟩

/-- Inclusion of `(E i).σAlg` into `wesHistorySigma E t` whenever `1 ≤ i ≤ t`. -/
theorem le_wesHistorySigma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) {i t : ℕ} (hi : 1 ≤ i) (hit : i ≤ t) :
    (E i).σAlg ≤ wesHistorySigma E t :=
  le_iSup₂ (f := fun k _ ↦ (E k).σAlg) i ⟨hi, hit⟩

/-- Under `WesStandingAssumption`, the history σ-algebra up to time `t - 1` is independent of
`(E t).σAlg` for every `t ≥ 1`. -/
theorem WesStandingAssumption.indep_wesHistorySigma_sub_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E)
    {t : ℕ} (ht : 1 ≤ t) :
    Indep (wesHistorySigma E (t - 1)) (E t).σAlg P := by
  have hdisj : Disjoint {i : ℕ | 1 ≤ i ∧ i ≤ t - 1} {t} := by
    rw [Set.disjoint_singleton_right]
    rintro ⟨_, hle⟩
    omega
  have hind := ProbabilityTheory.indep_iSup_of_disjoint
    (fun i ↦ (E i).σAlg_le) hE.indep hdisj
  refine indep_of_indep_of_le_right hind ?_
  exact le_iSup₂ (f := fun k (_ : k ∈ ({t} : Set ℕ)) ↦ (E k).σAlg) t rfl

/-- Independence between a history-measurable random variable `X` and an `(E t).σAlg`-measurable
random variable `Y`. -/
theorem WesStandingAssumption.indepFun_sub_one {Ω S₁ S₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S₁] [MeasurableSpace S₂] {P : Measure Ω}
    {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E)
    {t : ℕ} (ht : 1 ≤ t) {X : Ω → S₁} {Y : Ω → S₂}
    (hX : Measurable[wesHistorySigma E (t - 1)] X) (hY : Measurable[(E t).σAlg] Y) :
    IndepFun X Y P :=
  (IndepFun_iff_Indep X Y P).2
    (indep_of_indep_of_le (hE.indep_wesHistorySigma_sub_one ht)
      (Measurable.comap_le hX) (Measurable.comap_le hY))

/-! ### 2. Measurable Pushforward and Interpolation on `W_2(ℝ)` -/

private def quantileEvalPair (p : TauCeti.WassersteinSpace 2 ℝ × ℝ) : ℝ := by
  classical
  exact if hp : p.2 ∈ Ioo (0 : ℝ) 1 then
    ((p.1 : ProbabilityMeasure ℝ) : Measure ℝ).quantile (⟨p.2, hp⟩ : Ioo (0 : ℝ) 1)
  else 0

private lemma measurable_quantileEvalPair : Measurable quantileEvalPair := by
  classical
  let s : Set (TauCeti.WassersteinSpace 2 ℝ × ℝ) := Prod.snd ⁻¹' Ioo (0 : ℝ) 1
  have hs : MeasurableSet s := measurable_snd measurableSet_Ioo
  have hsub : Measurable (fun p : s ↦
      ((p.1.1 : ProbabilityMeasure ℝ) : Measure ℝ).quantile (⟨p.1.2, p.2⟩ : Ioo (0 : ℝ) 1)) := by
    have hpair : Measurable (fun p : s ↦
        ((p.1.1 : ProbabilityMeasure ℝ), (⟨p.1.2, p.2⟩ : Ioo (0 : ℝ) 1))) :=
      (TauCeti.WassersteinSpace.measurable_toProbabilityMeasure.comp
        (measurable_fst.comp measurable_subtype_coe)).prodMk
        ((measurable_snd.comp measurable_subtype_coe).subtype_mk)
    exact Measure.measurable_quantile_probabilityMeasure.comp hpair
  have heq : quantileEvalPair = fun p ↦
      if hp : p ∈ s then
        ((p.1 : ProbabilityMeasure ℝ) : Measure ℝ).quantile (⟨p.2, hp⟩ : Ioo (0 : ℝ) 1)
      else 0 := by
    ext p
    by_cases hp : p ∈ s
    · have hp' : p.2 ∈ Ioo (0 : ℝ) 1 := hp
      simp [quantileEvalPair, hp, hp']
    · have hp' : p.2 ∉ Ioo (0 : ℝ) 1 := hp
      simp [quantileEvalPair, hp, hp']
  rw [heq]
  exact Measurable.dite hsub measurable_const hs

private def pushforwardQuantileFn {S : Type*} (g : S → ℝ → ℝ)
    (p : TauCeti.WassersteinSpace 2 ℝ × S) (q : ℝ) : ℝ :=
  g p.2 (quantileEvalPair (p.1, q))

private lemma measurable_pushforwardQuantileFn {S : Type*} [MeasurableSpace S]
    (g : S → ℝ → ℝ) (hg : Measurable (Function.uncurry g)) :
    Measurable (Function.uncurry (pushforwardQuantileFn g)) :=
  hg.comp ((measurable_snd.comp measurable_fst).prodMk
    (measurable_quantileEvalPair.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))

private def pushforwardSubSqLintegral {S : Type*} (g : S → ℝ → ℝ)
    (p : TauCeti.WassersteinSpace 2 ℝ × S) : ℝ≥0∞ :=
  ∫⁻ q, ENNReal.ofReal ((pushforwardQuantileFn g p q - quantileEvalPair (p.1, q)) ^ 2)
    ∂unitIntervalMeasure

private lemma measurable_pushforwardSubSqLintegral {S : Type*} [MeasurableSpace S]
    (g : S → ℝ → ℝ) (hg : Measurable (Function.uncurry g)) :
    Measurable (pushforwardSubSqLintegral g) := by
  have hint : Measurable (fun z : (TauCeti.WassersteinSpace 2 ℝ × S) × ℝ ↦
      ENNReal.ofReal ((pushforwardQuantileFn g z.1 z.2 - quantileEvalPair (z.1.1, z.2)) ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_pushforwardQuantileFn g hg).sub
        (measurable_quantileEvalPair.comp
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).pow_const 2)
  exact hint.lintegral_prod_right'

private lemma pushforwardSubSqLintegral_lt_top_iff {S : Type*} (g : S → ℝ → ℝ)
    (ρ : TauCeti.WassersteinSpace 2 ℝ) (s : S) (hgs : Measurable (g s)) :
    pushforwardSubSqLintegral g (ρ, s) < ⊤ ↔
      MemLp (fun x ↦ g s x - x) 2 ((ρ : ProbabilityMeasure ℝ) : Measure ℝ) := by
  let m : Measure ℝ := ((ρ : ProbabilityMeasure ℝ) : Measure ℝ)
  have hmeas : AEStronglyMeasurable (fun x ↦ g s x - x) m :=
    (hgs.sub measurable_id).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  have hmap : m = unitIntervalMeasure.map m.quantile := m.map_quantile_volume_Ioo.symm
  have hcomp : Integrable (fun x ↦ (g s x - x) ^ 2) m ↔
      Integrable (fun q ↦ (g s (m.quantile q) - m.quantile q) ^ 2) unitIntervalMeasure := by
    conv_lhs => rw [hmap]
    exact integrable_map_measure
      ((hgs.sub measurable_id).pow_const 2).aestronglyMeasurable
      m.measurable_quantile.aemeasurable
  rw [hcomp]
  have hae : (fun q ↦ ENNReal.ofReal ((pushforwardQuantileFn g (ρ, s) q -
      quantileEvalPair (ρ, q)) ^ 2)) =ᵐ[unitIntervalMeasure]
      fun q ↦ ENNReal.ofReal ((g s (m.quantile q) - m.quantile q) ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
    simp [pushforwardQuantileFn, quantileEvalPair, hq, m]
  have hlint : pushforwardSubSqLintegral g (ρ, s) =
      ∫⁻ q, ENNReal.ofReal ((g s (m.quantile q) - m.quantile q) ^ 2) ∂unitIntervalMeasure :=
    lintegral_congr_ae hae
  rw [hlint, ← hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  have hmeas_q : AEStronglyMeasurable
      (fun q ↦ (g s (m.quantile q) - m.quantile q) ^ 2) unitIntervalMeasure :=
    (((hgs.sub measurable_id).pow_const 2).comp
      m.measurable_quantile).aestronglyMeasurable
  exact ⟨fun hf ↦ ⟨hmeas_q, hf⟩, fun hi ↦ hi.2⟩

private lemma measurableSet_goodPushforward {S : Type*} [MeasurableSpace S]
    (g : S → ℝ → ℝ) (hg : Measurable (Function.uncurry g)) :
    MeasurableSet {p : TauCeti.WassersteinSpace 2 ℝ × S |
      MemLp (fun x ↦ g p.2 x - x) 2 ((p.1 : ProbabilityMeasure ℝ) : Measure ℝ)} := by
  have hgs : ∀ s : S, Measurable (g s) := fun s ↦ hg.comp (measurable_const.prodMk measurable_id)
  have heq : {p : TauCeti.WassersteinSpace 2 ℝ × S |
      MemLp (fun x ↦ g p.2 x - x) 2 ((p.1 : ProbabilityMeasure ℝ) : Measure ℝ)} =
      pushforwardSubSqLintegral g ⁻¹' Iio ⊤ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]
    exact (pushforwardSubSqLintegral_lt_top_iff g p.1 p.2 (hgs p.2)).symm
  rw [heq]
  exact measurable_pushforwardSubSqLintegral g hg measurableSet_Iio

/-- Totalized pushforward on `TauCeti.WassersteinSpace 2 ℝ` by a map `g : ℝ → ℝ`: equals
`MeasureTheory.wassersteinPushforward μ g hg` whenever `g - id ∈ L^2(μ)`, and defaults to `μ`
otherwise. -/
def safeWassersteinPushforward (μ : TauCeti.WassersteinSpace 2 ℝ) (g : ℝ → ℝ) :
    TauCeti.WassersteinSpace 2 ℝ := by
  classical
  exact if hg : MemLp (fun x ↦ g x - x) 2 ((μ : ProbabilityMeasure ℝ) : Measure ℝ) then
    MeasureTheory.wassersteinPushforward μ g hg
  else μ

/-- Unfolding of `safeWassersteinPushforward` when `g - id ∈ L^2(μ)`. -/
@[simp]
theorem safeWassersteinPushforward_of_memLp (μ : TauCeti.WassersteinSpace 2 ℝ) {g : ℝ → ℝ}
    (hg : MemLp (fun x ↦ g x - x) 2 ((μ : ProbabilityMeasure ℝ) : Measure ℝ)) :
    safeWassersteinPushforward μ g = MeasureTheory.wassersteinPushforward μ g hg := by
  classical
  rw [safeWassersteinPushforward]
  split_ifs with h
  · rfl
  · exact False.elim (h hg)

/-- Joint Borel measurability of `safeWassersteinPushforward` composed with any jointly measurable
family `g : S → ℝ → ℝ` on `TauCeti.WassersteinSpace 2 ℝ × S`. -/
theorem measurable_safeWassersteinPushforward_comp {S : Type*} [MeasurableSpace S]
    (g : S → ℝ → ℝ) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun p : TauCeti.WassersteinSpace 2 ℝ × S ↦
      safeWassersteinPushforward p.1 (g p.2)) := by
  classical
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have : BorelSpace (TauCeti.WassersteinSpace 2 ℝ) := TauCeti.WassersteinSpace.instBorelSpace
  have hsep : TopologicalSpace.SeparableSpace (TauCeti.WassersteinSpace 2 ℝ) :=
    TauCeti.WassersteinSpace.separableSpace ENNReal.ofNat_ne_top
  have : SecondCountableTopology (TauCeti.WassersteinSpace 2 ℝ) :=
    UniformSpace.secondCountable_of_separable _
  obtain ⟨D, hD_count, hD_dense⟩ := hsep.exists_countable_dense
  have : Countable D := hD_count.to_subtype
  have hgs : ∀ s : S, Measurable (g s) := fun s ↦ hg.comp (measurable_const.prodMk measurable_id)
  let M : TauCeti.WassersteinSpace 2 ℝ × S → Measure ℝ := fun p ↦
    ((p.1 : ProbabilityMeasure ℝ) : Measure ℝ).map (g p.2)
  have hM_prob : ∀ p, IsProbabilityMeasure (M p) := fun p ↦
    (Measure.isProbabilityMeasure_map_iff (hgs p.2).aemeasurable).2 inferInstance
  have hM_meas : Measurable M := by
    refine Measure.measurable_of_measurable_coe M fun A hA ↦ ?_
    have heq_set : (fun p : TauCeti.WassersteinSpace 2 ℝ × S ↦ M p A) =
        fun p ↦ ∫⁻ q, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (pushforwardQuantileFn g p q)
          ∂unitIntervalMeasure := by
      ext p
      let m : Measure ℝ := ((p.1 : ProbabilityMeasure ℝ) : Measure ℝ)
      have hmap1 : M p A = (unitIntervalMeasure.map (g p.2 ∘ m.quantile)) A := by
        dsimp only [M]
        rw [← Measure.map_map (hgs p.2) m.measurable_quantile, m.map_quantile_volume_Ioo]
      rw [hmap1, Measure.map_apply ((hgs p.2).comp m.measurable_quantile) hA]
      have hset_ind : unitIntervalMeasure ((g p.2 ∘ m.quantile) ⁻¹' A) =
          ∫⁻ q, ((g p.2 ∘ m.quantile) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ≥0∞)) q
            ∂unitIntervalMeasure := by
        rw [lintegral_indicator (measurableSet_preimage ((hgs p.2).comp m.measurable_quantile) hA)]
        simp
      rw [hset_ind]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
      simp only [Set.indicator_apply, Set.mem_preimage, Function.comp_apply,
        pushforwardQuantileFn, quantileEvalPair, hq, ↓reduceDIte, m]
    rw [heq_set]
    have hint : Measurable (fun z : (TauCeti.WassersteinSpace 2 ℝ × S) × ℝ ↦
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (pushforwardQuantileFn g z.1 z.2)) :=
      (measurable_const.indicator hA).comp (measurable_pushforwardQuantileFn g hg)
    exact hint.lintegral_prod_right'
  have hqM : Measurable (fun z : (TauCeti.WassersteinSpace 2 ℝ × S) × Ioo (0 : ℝ) 1 ↦
      (M z.1).quantile z.2) :=
    Measure.measurable_quantile_cdf_family M hM_meas hM_prob
  let resQ : (TauCeti.WassersteinSpace 2 ℝ × S) × ℝ → ℝ := fun z ↦
    if hz : z.2 ∈ Ioo (0 : ℝ) 1 then (M z.1).quantile (⟨z.2, hz⟩ : Ioo (0 : ℝ) 1) else 0
  have hresQ_meas : Measurable resQ := by
    let s : Set ((TauCeti.WassersteinSpace 2 ℝ × S) × ℝ) := Prod.snd ⁻¹' Ioo (0 : ℝ) 1
    have hs : MeasurableSet s := measurable_snd measurableSet_Ioo
    have hsub : Measurable (fun z : s ↦
        (M z.1.1).quantile (⟨z.1.2, z.2⟩ : Ioo (0 : ℝ) 1)) :=
      hqM.comp ((measurable_fst.comp measurable_subtype_coe).prodMk
        ((measurable_snd.comp measurable_subtype_coe).subtype_mk))
    have heq : resQ = fun z ↦
        if hz : z ∈ s then (M z.1).quantile (⟨z.2, hz⟩ : Ioo (0 : ℝ) 1) else 0 := by
      ext z
      dsimp only [resQ]
      by_cases hz : z ∈ s
      · have hz' : z.2 ∈ Ioo (0 : ℝ) 1 := hz
        rw [dite_eq_left_of_eq_true (eq_true hz), dite_eq_left_of_eq_true (eq_true hz')]
      · have hz' : z.2 ∉ Ioo (0 : ℝ) 1 := hz
        rw [dite_eq_right_of_eq_false (eq_false hz), dite_eq_right_of_eq_false (eq_false hz')]
    rw [heq]
    exact Measurable.dite hsub measurable_const hs
  let G : TauCeti.WassersteinSpace 2 ℝ × S → TauCeti.WassersteinSpace 2 ℝ :=
    fun p ↦ safeWassersteinPushforward p.1 (g p.2)
  have hdist : ∀ ρ₀ : TauCeti.WassersteinSpace 2 ℝ, Measurable (fun p ↦ dist (G p) ρ₀) := by
    intro ρ₀
    let f : QuantileL2 := TauCeti.WassersteinSpace.quantileLp ρ₀
    let S_good := {p : TauCeti.WassersteinSpace 2 ℝ × S |
      MemLp (fun x ↦ g p.2 x - x) 2 ((p.1 : ProbabilityMeasure ℝ) : Measure ℝ)}
    have hS : MeasurableSet S_good := measurableSet_goodPushforward g hg
    let d₁ : TauCeti.WassersteinSpace 2 ℝ × S → ℝ := fun p ↦
      ENNReal.toReal ((∫⁻ q, ENNReal.ofReal ((resQ (p, q) - f q) ^ 2)
        ∂unitIntervalMeasure) ^ (1 / 2 : ℝ))
    let d₂ : TauCeti.WassersteinSpace 2 ℝ × S → ℝ := fun p ↦ dist p.1 ρ₀
    have hd₁ : Measurable d₁ := by
      have hint : Measurable (fun z : (TauCeti.WassersteinSpace 2 ℝ × S) × ℝ ↦
          ENNReal.ofReal ((resQ z - f z.2) ^ 2)) :=
        ENNReal.measurable_ofReal.comp
          ((hresQ_meas.sub ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).pow_const 2)
      exact ENNReal.measurable_toReal.comp
        (hint.lintegral_prod_right'.pow_const (1 / 2 : ℝ))
    have hd₂ : Measurable d₂ :=
      (continuous_dist.comp (continuous_id.prodMk continuous_const)).measurable.comp measurable_fst
    have heq_piece : (fun p ↦ dist (G p) ρ₀) = S_good.piecewise d₁ d₂ := by
      ext p
      dsimp only [S_good, Set.piecewise, G]
      split_ifs with hp
      · rw [← TauCeti.WassersteinSpace.dist_quantileLp,
          safeWassersteinPushforward_of_memLp p.1 hp]
        have hcoe : ((MeasureTheory.wassersteinPushforward p.1 (g p.2) hp :
            ProbabilityMeasure ℝ) : Measure ℝ) = M p :=
          MeasureTheory.coe_wassersteinPushforward p.1 (g p.2) hp
        have hae_q : (fun q ↦ (TauCeti.WassersteinSpace.quantileLp
            (MeasureTheory.wassersteinPushforward p.1 (g p.2) hp) : ℝ → ℝ) q - f q)
            =ᵐ[unitIntervalMeasure] fun q ↦ resQ (p, q) - f q := by
          filter_upwards [TauCeti.WassersteinSpace.coeFn_quantileLp
              (MeasureTheory.wassersteinPushforward p.1 (g p.2) hp),
            ae_restrict_mem measurableSet_Ioo] with q hq1 hq2
          rw [hq1, hcoe]
          dsimp only [resQ]
          rw [dite_eq_left_of_eq_true (eq_true hq2)]
        rw [Lp.dist_def]
        dsimp only [d₁, f]
        congr 2
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)), ENNReal.toReal_ofNat]
        congr 1
        refine lintegral_congr_ae (hae_q.mono fun q hq ↦ ?_)
        dsimp only [f] at hq ⊢
        rw [Pi.sub_apply, hq, Real.eNorm_eq_ofReal_abs]
        norm_cast
        rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      · rw [safeWassersteinPushforward]
        split_ifs with h
        · exact False.elim (hp h)
        · rfl
    rw [heq_piece]
    exact hd₁.piecewise hS hd₂
  obtain ⟨B, _, _, hB_eq⟩ :=
    TopologicalSpace.exists_countable_basis (TauCeti.WassersteinSpace 2 ℝ)
  have hB_open : ∀ u ∈ B, MeasurableSet (G ⁻¹' u) := by
    intro u hu
    have hu_open : IsOpen u := hB_eq.isOpen hu
    have hu_eq : u = ⋃ (d : {d : D // (d : TauCeti.WassersteinSpace 2 ℝ) ∈ u})
        (r : {r : ℚ // (0 : ℝ) < r ∧ Metric.ball (d : TauCeti.WassersteinSpace 2 ℝ) (r : ℝ) ⊆ u}),
        Metric.ball (d : TauCeti.WassersteinSpace 2 ℝ) (r.1 : ℝ) := by
      ext y
      simp only [Set.mem_iUnion]
      refine ⟨fun hy ↦ ?_, fun ⟨d, r, hy⟩ ↦ r.2.2 hy⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hu_open y hy
      obtain ⟨r, hr0, hrε⟩ := exists_rat_btwn (half_pos hε)
      obtain ⟨d, hdy⟩ := Metric.denseRange_iff.1 hD_dense.denseRange_val y
        (r : ℝ) (by exact_mod_cast hr0)
      have hsub_ball : Metric.ball (d : TauCeti.WassersteinSpace 2 ℝ) (r : ℝ) ⊆ u := by
        intro z hz
        apply hball
        rw [Metric.mem_ball] at hz ⊢
        have hr_lt : (r : ℝ) < ε / 2 := by exact_mod_cast hrε
        calc dist z y ≤ dist z (d : TauCeti.WassersteinSpace 2 ℝ) +
              dist (d : TauCeti.WassersteinSpace 2 ℝ) y := dist_triangle z _ y
          _ < (r : ℝ) + (r : ℝ) := add_lt_add hz (by rwa [dist_comm])
          _ < ε := by linarith
      have hd_mem : (d : TauCeti.WassersteinSpace 2 ℝ) ∈ u :=
        hsub_ball (Metric.mem_ball_self (by exact_mod_cast hr0))
      exact ⟨⟨d, hd_mem⟩, ⟨r, hr0, hsub_ball⟩,
        by simpa [Metric.mem_ball, dist_comm] using hdy⟩
    have hpre : G ⁻¹' u = ⋃ (d : {d : D // (d : TauCeti.WassersteinSpace 2 ℝ) ∈ u})
        (r : {r : ℚ // (0 : ℝ) < r ∧ Metric.ball (d : TauCeti.WassersteinSpace 2 ℝ) (r : ℝ) ⊆ u}),
        (fun p ↦ dist (G p) (d : TauCeti.WassersteinSpace 2 ℝ)) ⁻¹' Iio (r.1 : ℝ) := by
      conv_lhs => rw [hu_eq]
      rw [Set.preimage_iUnion]
      refine Set.iUnion_congr fun d ↦ ?_
      rw [Set.preimage_iUnion]
      refine Set.iUnion_congr fun r ↦ ?_
      ext p
      simp [Metric.mem_ball]
    rw [hpre]
    refine MeasurableSet.iUnion fun d ↦ MeasurableSet.iUnion fun r ↦ ?_
    exact hdist (d : TauCeti.WassersteinSpace 2 ℝ) measurableSet_Iio
  rw [measurable_iff_comap_le]
  calc MeasurableSpace.comap G TauCeti.WassersteinSpace.instMeasurableSpace
      = MeasurableSpace.comap G (borel (TauCeti.WassersteinSpace 2 ℝ)) := by
          rw [BorelSpace.measurable_eq (α := TauCeti.WassersteinSpace 2 ℝ)]
    _ = MeasurableSpace.comap G (MeasurableSpace.generateFrom B) := by
          rw [borel_eq_generateFrom_of_subbasis hB_eq.eq_generateFrom]
    _ = MeasurableSpace.generateFrom ((fun u ↦ G ⁻¹' u) '' B) :=
          MeasurableSpace.comap_generateFrom
    _ ≤ Prod.instMeasurableSpace :=
          MeasurableSpace.generateFrom_le (by rintro _ ⟨u, hu, rfl⟩; exact hB_open u hu)

/-- Joint Borel measurability of `MeasureTheory.wassersteinInterp` on
`TauCeti.WassersteinSpace 2 ℝ × TauCeti.WassersteinSpace 2 ℝ` for any fixed `θ ∈ [0, 1]`. -/
theorem measurable_wassersteinInterp {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    Measurable (fun p : TauCeti.WassersteinSpace 2 ℝ × TauCeti.WassersteinSpace 2 ℝ ↦
      MeasureTheory.wassersteinInterp p.1 p.2 θ) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have : BorelSpace (TauCeti.WassersteinSpace 2 ℝ) := TauCeti.WassersteinSpace.instBorelSpace
  let mLp : MeasurableSpace QuantileL2 := borel QuantileL2
  have : @BorelSpace QuantileL2 _ mLp := ⟨rfl⟩
  rw [MeasureTheory.measurable_iff_measurable_quantileLp]
  have heq : (fun p : TauCeti.WassersteinSpace 2 ℝ × TauCeti.WassersteinSpace 2 ℝ ↦
      TauCeti.WassersteinSpace.quantileLp (MeasureTheory.wassersteinInterp p.1 p.2 θ)) =
      fun p ↦ (1 - θ) • TauCeti.WassersteinSpace.quantileLp p.1 +
        θ • TauCeti.WassersteinSpace.quantileLp p.2 :=
    funext fun p ↦ MeasureTheory.quantileLp_wassersteinInterp p.1 p.2 hθ
  rw [heq]
  have hq : Continuous (TauCeti.WassersteinSpace.quantileLp :
      TauCeti.WassersteinSpace 2 ℝ → QuantileL2) :=
    TauCeti.WassersteinSpace.isometry_quantileLp.continuous
  have hcont : Continuous (fun p : TauCeti.WassersteinSpace 2 ℝ × TauCeti.WassersteinSpace 2 ℝ ↦
      (1 - θ) • TauCeti.WassersteinSpace.quantileLp p.1 +
        θ • TauCeti.WassersteinSpace.quantileLp p.2) :=
    ((hq.comp continuous_fst).const_smul (1 - θ)).add
      ((hq.comp continuous_snd).const_smul θ)
  exact hcont.measurable

/-! ### 3. WES Process (`\label{def:wesp}`), WES Filter, and Quantile Residuals -/

private structure SigmaCarrier {Ω : Type*} (m : MeasurableSpace Ω) where
  val : Ω

private instance instMeasurableSpaceSigmaCarrier {Ω : Type*} (m : MeasurableSpace Ω) :
    MeasurableSpace (SigmaCarrier m) :=
  m.comap SigmaCarrier.val

private lemma measurable_sigmaCarrier_mk_sub {Ω : Type*} (m : MeasurableSpace Ω) :
    @Measurable Ω (SigmaCarrier m) m (instMeasurableSpaceSigmaCarrier m) SigmaCarrier.mk := by
  rintro s ⟨t, ht, rfl⟩
  exact ht

private lemma measurable_sigmaCarrier_val {Ω : Type*} (m : MeasurableSpace Ω) :
    @Measurable (SigmaCarrier m) Ω (instMeasurableSpaceSigmaCarrier m) m SigmaCarrier.val :=
  fun _ hs ↦ ⟨_, hs, rfl⟩

/-- Recursive pair `(μ_t, ν_t)` of the WES process (`\label{def:wesp}`, `main.tex:334-341`),
where `μ_0 = ν_0 = μ₀` and for `t ≥ 0`:
`ν_{t+1} = (E_{t+1})_# μ_t` and `μ_{t+1} = wassersteinInterp μ_t ν_{t+1} θ_*`. -/
@[expose] def wesState {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) (θ_star : ℝ)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) :
    ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ × TauCeti.WassersteinSpace 2 ℝ
  | 0, _ => (μ₀, μ₀)
  | t + 1, ω =>
      let prev := wesState E θ_star μ₀ t ω
      let ν_next := safeWassersteinPushforward prev.1 (E (t + 1) ω)
      let μ_next := MeasureTheory.wassersteinInterp prev.1 ν_next θ_star
      (μ_next, ν_next)

/-- Random predictor sequence `{μ_t}_{t ≥ 0}` of the WES process (`\label{def:wesp}`). -/
@[expose] def wesPredictor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) (θ_star : ℝ)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) (t : ℕ) (ω : Ω) :
    TauCeti.WassersteinSpace 2 ℝ :=
  (wesState E θ_star μ₀ t ω).1

/-- Random observable sequence `{ν_t}_{t ≥ 1}` of the WES process (`\label{def:wesp}`). -/
@[expose] def wesObservable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) (θ_star : ℝ)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) (t : ℕ) (ω : Ω) :
    TauCeti.WassersteinSpace 2 ℝ :=
  (wesState E θ_star μ₀ t ω).2

@[simp]
theorem wesPredictor_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) (θ_star : ℝ)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) (ω : Ω) :
    wesPredictor E θ_star μ₀ 0 ω = μ₀ := rfl

@[simp]
theorem wesObservable_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) (θ_star : ℝ)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) (ω : Ω) :
    wesObservable E θ_star μ₀ 0 ω = μ₀ := rfl

@[simp]
theorem wesObservable_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) (θ_star : ℝ)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) (t : ℕ) (ω : Ω) :
    wesObservable E θ_star μ₀ (t + 1) ω =
      safeWassersteinPushforward (wesPredictor E θ_star μ₀ t ω) (E (t + 1) ω) := rfl

@[simp]
theorem wesPredictor_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) (θ_star : ℝ)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) (t : ℕ) (ω : Ω) :
    wesPredictor E θ_star μ₀ (t + 1) ω =
      MeasureTheory.wassersteinInterp (wesPredictor E θ_star μ₀ t ω)
        (wesObservable E θ_star μ₀ (t + 1) ω) θ_star := rfl

/-- Adaptedness of `wesPredictor` and `wesObservable` to `wesHistorySigma E t`
for `θ_* ∈ [0, 1]`. -/
theorem measurable_wesPredictor_and_wesObservable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) {θ_star : ℝ} (hθ : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) (t : ℕ) :
    Measurable[wesHistorySigma E t] (wesPredictor E θ_star μ₀ t) ∧
      Measurable[wesHistorySigma E t] (wesObservable E θ_star μ₀ t) := by
  induction t with
  | zero =>
      exact ⟨measurable_const, measurable_const⟩
  | succ t ih =>
      have hμ_t : Measurable[wesHistorySigma E (t + 1)]
          (wesPredictor E θ_star μ₀ t) :=
        ih.1.mono (wesHistorySigma_mono E (Nat.le_succ t)) le_rfl
      let g : SigmaCarrier (E (t + 1)).σAlg → ℝ → ℝ := fun s x ↦ (E (t + 1)).map s.val x
      have hg_unc : Measurable (Function.uncurry g) := by
        have hcoord : @Measurable (SigmaCarrier (E (t + 1)).σAlg × ℝ) (Ω × ℝ)
            inferInstance ((E (t + 1)).σAlg.prod inferInstance)
            (fun p ↦ (p.1.val, p.2)) :=
          ((measurable_sigmaCarrier_val (E (t + 1)).σAlg).comp measurable_fst).prodMk
            measurable_snd
        exact (E (t + 1)).measurable_map.comp hcoord
      have hmk : Measurable[wesHistorySigma E (t + 1)]
          (fun ω : Ω ↦ (⟨ω⟩ : SigmaCarrier (E (t + 1)).σAlg)) :=
        (measurable_sigmaCarrier_mk_sub (E (t + 1)).σAlg).mono
          (le_wesHistorySigma E (by omega) le_rfl) le_rfl
      have hpair : Measurable[wesHistorySigma E (t + 1)]
          (fun ω ↦ (wesPredictor E θ_star μ₀ t ω, (⟨ω⟩ : SigmaCarrier (E (t + 1)).σAlg))) :=
        hμ_t.prodMk hmk
      have hν_t1 : Measurable[wesHistorySigma E (t + 1)]
          (wesObservable E θ_star μ₀ (t + 1)) :=
        (measurable_safeWassersteinPushforward_comp g hg_unc).comp hpair
      have hμ_t1 : Measurable[wesHistorySigma E (t + 1)]
          (wesPredictor E θ_star μ₀ (t + 1)) :=
        (measurable_wassersteinInterp hθ).comp (hμ_t.prodMk hν_t1)
      exact ⟨hμ_t1, hν_t1⟩

/-- `wesPredictor E θ_* μ₀ t` is measurable with respect to `wesHistorySigma E t`. -/
theorem measurable_wesPredictor_history {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) {θ_star : ℝ} (hθ : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) (t : ℕ) :
    Measurable[wesHistorySigma E t] (wesPredictor E θ_star μ₀ t) :=
  (measurable_wesPredictor_and_wesObservable E hθ μ₀ t).1

/-- `wesObservable E θ_* μ₀ t` is measurable with respect to `wesHistorySigma E t`. -/
theorem measurable_wesObservable_history {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) {θ_star : ℝ} (hθ : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) (t : ℕ) :
    Measurable[wesHistorySigma E t] (wesObservable E θ_star μ₀ t) :=
  (measurable_wesPredictor_and_wesObservable E hθ μ₀ t).2

/-- `wesPredictor E θ_* μ₀ t` is measurable with respect to the ambient σ-algebra. -/
theorem measurable_wesPredictor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) {θ_star : ℝ} (hθ : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) (t : ℕ) :
    Measurable (wesPredictor E θ_star μ₀ t) :=
  (measurable_wesPredictor_history E hθ μ₀ t).mono (wesHistorySigma_le E t) le_rfl

/-- `wesObservable E θ_* μ₀ t` is measurable with respect to the ambient σ-algebra. -/
theorem measurable_wesObservable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) {θ_star : ℝ} (hθ : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) (t : ℕ) :
    Measurable (wesObservable E θ_star μ₀ t) :=
  (measurable_wesObservable_history E hθ μ₀ t).mono (wesHistorySigma_le E t) le_rfl

/-- Product-disintegration formula for `ENNReal` integrands depending on a history-measurable
variable `X` and an `(E t).σAlg`-measurable variable `Y`. -/
theorem WesStandingAssumption.lintegral_comp_history {Ω S₁ S₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S₁] [MeasurableSpace S₂]
    {P : Measure Ω} {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E)
    {t : ℕ} (ht : 1 ≤ t) {X : Ω → S₁} {Y : Ω → S₂}
    (hX : Measurable[wesHistorySigma E (t - 1)] X) (hY : Measurable[(E t).σAlg] Y)
    {φ : S₁ × S₂ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ ω, φ (X ω, Y ω) ∂P = ∫⁻ x, ∫⁻ ω', φ (x, Y ω') ∂P ∂(P.map X) := by
  have := hE.isProbabilityMeasure
  have hX_amb : Measurable X := hX.mono (wesHistorySigma_le E (t - 1)) le_rfl
  have hY_amb : Measurable Y := hY.mono (E t).σAlg_le le_rfl
  have hind := hE.indepFun_sub_one ht hX hY
  have h_map : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX_amb.aemeasurable hY_amb.aemeasurable).1 hind
  have h1 : ∫⁻ ω, φ (X ω, Y ω) ∂P = ∫⁻ z, φ z ∂(P.map (fun ω ↦ (X ω, Y ω))) :=
    (lintegral_map hφ (hX_amb.prodMk hY_amb)).symm
  rw [h1, h_map, lintegral_prod φ hφ.aemeasurable]
  refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  exact lintegral_map (hφ.comp measurable_prodMk_left) hY_amb

/-- Under `WesStandingAssumption`, for any `t ≥ 1` and any random measure
`μ : Ω → TauCeti.WassersteinSpace 2 ℝ` measurable with respect to `wesHistorySigma E (t - 1)`,
the displacement `x ↦ E t ω x - x` lies in `L^2(μ(ω))` for `P`-almost every `ω`. -/
theorem WesStandingAssumption.ae_memLp_sub_of_measurable_history {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E)
    {t : ℕ} (ht : 1 ≤ t) {μ : Ω → TauCeti.WassersteinSpace 2 ℝ}
    (hμ : Measurable[wesHistorySigma E (t - 1)] μ) :
    ∀ᵐ ω ∂P, MemLp (fun x ↦ E t ω x - x) 2 ((μ ω : ProbabilityMeasure ℝ) : Measure ℝ) := by
  have := hE.isProbabilityMeasure
  have hμ_amb : Measurable μ := hμ.mono (wesHistorySigma_le E (t - 1)) le_rfl
  let S := SigmaCarrier (E t).σAlg
  let Y : Ω → S := SigmaCarrier.mk
  let g : S → ℝ → ℝ := fun s x ↦ (E t).map s.val x
  have hg_unc : Measurable (Function.uncurry g) := by
    have hcoord : @Measurable (S × ℝ) (Ω × ℝ)
        inferInstance ((E t).σAlg.prod inferInstance) (fun p ↦ (p.1.val, p.2)) :=
      ((measurable_sigmaCarrier_val (E t).σAlg).comp measurable_fst).prodMk measurable_snd
    exact (E t).measurable_map.comp hcoord
  have hY_sub : Measurable[(E t).σAlg] Y := measurable_sigmaCarrier_mk_sub (E t).σAlg
  have hY_amb : Measurable Y := hY_sub.mono (E t).σAlg_le le_rfl
  have hΦ_meas : Measurable (pushforwardSubSqLintegral g) :=
    measurable_pushforwardSubSqLintegral g hg_unc
  have hslice : ∀ ρ : TauCeti.WassersteinSpace 2 ℝ,
      ∫⁻ ω', pushforwardSubSqLintegral g (ρ, Y ω') ∂P = ENNReal.ofReal (hE.σ t ^ 2) := by
    intro ρ
    let ψ : Ω × ℝ → ℝ≥0∞ := fun z ↦
      ENNReal.ofReal ((pushforwardQuantileFn g (ρ, Y z.1) z.2 - quantileEvalPair (ρ, z.2)) ^ 2)
    have hψ_prod : Measurable ψ :=
      ENNReal.measurable_ofReal.comp
        ((((measurable_pushforwardQuantileFn g hg_unc).comp
            ((measurable_const.prodMk (hY_amb.comp measurable_fst)).prodMk measurable_snd)).sub
          (measurable_quantileEvalPair.comp (measurable_const.prodMk measurable_snd))).pow_const 2)
    have hswap : ∫⁻ ω', (∫⁻ q, ψ (ω', q) ∂unitIntervalMeasure) ∂P =
        ∫⁻ q, (∫⁻ ω', ψ (ω', q) ∂P) ∂unitIntervalMeasure :=
      (lintegral_prod ψ hψ_prod.aemeasurable).symm.trans (lintegral_prod_symm' ψ hψ_prod)
    change ∫⁻ ω', (∫⁻ q, ψ (ω', q) ∂unitIntervalMeasure) ∂P = _
    rw [hswap]
    have hinner : ∀ q : ℝ, ∫⁻ ω', ψ (ω', q) ∂P = ENNReal.ofReal (hE.σ t ^ 2) := by
      intro q
      let x := quantileEvalPair (ρ, q)
      have hψ_x : (fun ω' ↦ ψ (ω', q)) = fun ω' ↦ ENNReal.ofReal ((E t ω' x - x) ^ 2) :=
        rfl
      rw [hψ_x, ← ofReal_integral_eq_lintegral_ofReal (hE.integrable_sq_sub ht x)
        (Eventually.of_forall fun _ ↦ sq_nonneg _), hE.sq_sub_eq t ht x]
    simp_rw [hinner]
    simp
  have htotal : ∫⁻ ω, pushforwardSubSqLintegral g (μ ω, Y ω) ∂P =
      ENNReal.ofReal (hE.σ t ^ 2) := by
    rw [hE.lintegral_comp_history ht hμ hY_sub hΦ_meas]
    simp_rw [hslice]
    have : IsProbabilityMeasure (P.map μ) :=
      (Measure.isProbabilityMeasure_map_iff hμ_amb.aemeasurable).2 inferInstance
    simp
  have hlt_top : ∫⁻ ω, pushforwardSubSqLintegral g (μ ω, Y ω) ∂P < ⊤ := by
    rw [htotal]
    exact ENNReal.ofReal_lt_top
  have hΦ_amb : Measurable (fun ω ↦ pushforwardSubSqLintegral g (μ ω, Y ω)) :=
    hΦ_meas.comp (hμ_amb.prodMk hY_amb)
  filter_upwards [ae_lt_top hΦ_amb hlt_top.ne] with ω hω
  exact (pushforwardSubSqLintegral_lt_top_iff g (μ ω) (Y ω) ((E t).measurable_apply ω)).1 hω

/-- Under `WesStandingAssumption`, for any `t ≥ 1` and deterministic `μ`, `x ↦ E t ω x - x`
lies in `L^2(μ)` almost surely. -/
theorem WesStandingAssumption.ae_memLp_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E)
    {t : ℕ} (ht : 1 ≤ t) (μ : TauCeti.WassersteinSpace 2 ℝ) :
    ∀ᵐ ω ∂P, MemLp (fun x ↦ E t ω x - x) 2 ((μ : ProbabilityMeasure ℝ) : Measure ℝ) :=
  hE.ae_memLp_sub_of_measurable_history ht measurable_const

/-- Under `WesStandingAssumption`, at every time `t ≥ 1`, `wesObservable E θ_* μ₀ t ω` equals the
genuine monotone pushforward `MeasureTheory.wassersteinPushforward (wesPredictor E θ_* μ₀ (t - 1) ω)
(E t ω) _` for `P`-almost every `ω`. -/
theorem WesStandingAssumption.ae_wesObservable_eq_wassersteinPushforward {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {E : ℕ → RandomPushforwardMap P}
    (hE : WesStandingAssumption P E) {θ_star : ℝ} (hθ : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) {t : ℕ} (ht : 1 ≤ t) :
    ∀ᵐ ω ∂P, ∃ hg : MemLp (fun x ↦ E t ω x - x) 2
      ((wesPredictor E θ_star μ₀ (t - 1) ω : ProbabilityMeasure ℝ) : Measure ℝ),
      Monotone (E t ω) ∧
        wesObservable E θ_star μ₀ t ω =
          MeasureTheory.wassersteinPushforward (wesPredictor E θ_star μ₀ (t - 1) ω)
            (E t ω) hg := by
  have hmem := hE.ae_memLp_sub_of_measurable_history ht
    (measurable_wesPredictor_history E hθ μ₀ (t - 1))
  filter_upwards [(E t).ae_monotone, hmem] with ω hmono hlp
  refine ⟨hlp, hmono, ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  simp only [wesObservable_succ]
  exact safeWassersteinPushforward_of_memLp _ hlp

/-- Upper quantile bound for pushforward by any monotone map `g : ℝ → ℝ`:
`((μ.map g).quantile q) ≤ g (μ.quantile q)` for every `q ∈ (0, 1)`. -/
theorem quantile_wassersteinPushforward_le (μ : TauCeti.WassersteinSpace 2 ℝ) {g : ℝ → ℝ}
    (hg_mono : Monotone g)
    (hg : MemLp (fun x ↦ g x - x) 2 ((μ : ProbabilityMeasure ℝ) : Measure ℝ))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ((MeasureTheory.wassersteinPushforward μ g hg : ProbabilityMeasure ℝ) :
        Measure ℝ).quantile q ≤
      g (((μ : ProbabilityMeasure ℝ) : Measure ℝ).quantile q) := by
  let m : Measure ℝ := ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
  rw [MeasureTheory.coe_wassersteinPushforward,
    Measure.quantile_le_iff _ hq0 hq1,
    ProbabilityTheory.cdf_eq_real, measureReal_def,
    Measure.map_apply hg_mono.measurable measurableSet_Iic, ← measureReal_def]
  have hq_le : q ≤ cdf m (m.quantile q) := Measure.le_cdf_quantile m hq1
  rw [ProbabilityTheory.cdf_eq_real] at hq_le
  have hsub : Iic (m.quantile q) ⊆ g ⁻¹' Iic (g (m.quantile q)) :=
    fun _ hx ↦ hg_mono hx
  exact hq_le.trans (measureReal_mono hsub)

/-- Lower quantile bound for pushforward by any monotone map `g : ℝ → ℝ`:
for any `x₁ < μ.quantile q`, `g x₁ ≤ (μ.map g).quantile q`. -/
theorem le_quantile_wassersteinPushforward_of_lt (μ : TauCeti.WassersteinSpace 2 ℝ) {g : ℝ → ℝ}
    (hg_mono : Monotone g)
    (hg : MemLp (fun x ↦ g x - x) 2 ((μ : ProbabilityMeasure ℝ) : Measure ℝ))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x₁ : ℝ}
    (hx₁ : x₁ < ((μ : ProbabilityMeasure ℝ) : Measure ℝ).quantile q) :
    g x₁ ≤ ((MeasureTheory.wassersteinPushforward μ g hg : ProbabilityMeasure ℝ) :
        Measure ℝ).quantile q := by
  let m : Measure ℝ := ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
  have hcdf_lt : cdf m x₁ < q := (Measure.lt_quantile_iff m hq0 hq1).1 hx₁
  rw [MeasureTheory.coe_wassersteinPushforward]
  by_contra! hlt
  obtain ⟨y, hy1, hy2⟩ := exists_between hlt
  have hsub : g ⁻¹' Iic y ⊆ Iic x₁ := fun z hz ↦ by
    by_contra hnot
    have hzx : x₁ ≤ z := not_lt.1 (fun hzlt ↦ hnot (hzlt.le))
    exact not_le.2 hy2 (hz.trans' (hg_mono hzx))
  have hcdf_y : cdf (m.map g) y < q := by
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def,
      Measure.map_apply hg_mono.measurable measurableSet_Iic, ← measureReal_def]
    have h1 : m.real (g ⁻¹' Iic y) ≤ m.real (Iic x₁) := measureReal_mono hsub
    rw [← ProbabilityTheory.cdf_eq_real] at h1
    exact h1.trans_lt hcdf_lt
  have hy_lt := (Measure.lt_quantile_iff (m.map g) hq0 hq1).2 hcdf_y
  exact not_lt.2 hy_lt.le hy1

/-- Pointwise quantile formula on `(0, 1)` for `MeasureTheory.wassersteinPushforward` when `g` is
monotone and left-continuous at `μ.quantile q`. -/
theorem quantile_wassersteinPushforward_eq_of_continuousWithinAt_Iio
    (μ : TauCeti.WassersteinSpace 2 ℝ) {g : ℝ → ℝ} (hg_mono : Monotone g)
    (hg : MemLp (fun x ↦ g x - x) 2 ((μ : ProbabilityMeasure ℝ) : Measure ℝ))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hg_lc : ContinuousWithinAt g
      (Iio (((μ : ProbabilityMeasure ℝ) : Measure ℝ).quantile q))
      (((μ : ProbabilityMeasure ℝ) : Measure ℝ).quantile q)) :
    ((MeasureTheory.wassersteinPushforward μ g hg : ProbabilityMeasure ℝ) :
        Measure ℝ).quantile q =
      g (((μ : ProbabilityMeasure ℝ) : Measure ℝ).quantile q) := by
  refine le_antisymm (quantile_wassersteinPushforward_le μ hg_mono hg hq0 hq1) ?_
  let x₀ : ℝ := ((μ : ProbabilityMeasure ℝ) : Measure ℝ).quantile q
  have htend_x : Tendsto (fun n : ℕ ↦ x₀ - 1 / ((n : ℝ) + 1)) atTop (nhdsWithin x₀ (Iio x₀)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
    · have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.sub h0
    · exact sub_lt_self x₀ (one_div_pos.2 (Nat.cast_add_one_pos n))
  have htend_g : Tendsto (fun n : ℕ ↦ g (x₀ - 1 / ((n : ℝ) + 1))) atTop (nhds (g x₀)) :=
    hg_lc.tendsto.comp htend_x
  exact le_of_tendsto htend_g (Eventually.of_forall fun n ↦
    le_quantile_wassersteinPushforward_of_lt μ hg_mono hg hq0 hq1
      (sub_lt_self x₀ (one_div_pos.2 (Nat.cast_add_one_pos n))))

/-- Simultaneous pointwise quantile identity on `(0, 1)` for `wesObservable` under left-continuity
of `E t ω`: for `t ≥ 1` and `P`-almost every `ω`, `V_t(ω)(q) = E_t(ω)(U_{t-1}(ω)(q))` for every
`q ∈ (0, 1)`. -/
theorem WesStandingAssumption.ae_quantile_wesObservable_eq_of_leftContinuous {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {E : ℕ → RandomPushforwardMap P}
    (hE : WesStandingAssumption P E) {θ_star : ℝ} (hθ : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) {t : ℕ} (ht : 1 ≤ t)
    (hlc : ∀ᵐ ω ∂P, ∀ x : ℝ, ContinuousWithinAt (E t ω) (Iio x) x) :
    ∀ᵐ ω ∂P, ∀ {q : ℝ}, 0 < q → q < 1 →
      ((wesObservable E θ_star μ₀ t ω : ProbabilityMeasure ℝ) : Measure ℝ).quantile q =
        E t ω (((wesPredictor E θ_star μ₀ (t - 1) ω : ProbabilityMeasure ℝ) :
          Measure ℝ).quantile q) := by
  filter_upwards [hE.ae_wesObservable_eq_wassersteinPushforward hθ μ₀ ht, hlc]
    with ω ⟨hg, hmono, heq⟩ hω_lc q hq0 hq1
  rw [heq]
  exact quantile_wassersteinPushforward_eq_of_continuousWithinAt_Iio _ hmono hg hq0 hq1 (hω_lc _)

/-- WES Filter (`main.tex:433-439`): given smoothing parameter `θ`, initial predictor `μ₀`, and
observable sequence `ν : ℕ → TauCeti.WassersteinSpace 2 ℝ`, defines `{μ_t^θ}_{t ≥ 0}` by
`μ_0^θ = μ₀` and `μ_{t+1}^θ = wassersteinInterp μ_t^θ ν_{t+1} θ`. -/
@[expose] def wesFilter (μ₀ : TauCeti.WassersteinSpace 2 ℝ) (θ : ℝ)
    (ν : ℕ → TauCeti.WassersteinSpace 2 ℝ) : ℕ → TauCeti.WassersteinSpace 2 ℝ
  | 0 => μ₀
  | t + 1 => MeasureTheory.wassersteinInterp (wesFilter μ₀ θ ν t) (ν (t + 1)) θ

@[simp]
theorem wesFilter_zero (μ₀ : TauCeti.WassersteinSpace 2 ℝ) (θ : ℝ)
    (ν : ℕ → TauCeti.WassersteinSpace 2 ℝ) :
    wesFilter μ₀ θ ν 0 = μ₀ := rfl

@[simp]
theorem wesFilter_succ (μ₀ : TauCeti.WassersteinSpace 2 ℝ) (θ : ℝ)
    (ν : ℕ → TauCeti.WassersteinSpace 2 ℝ) (t : ℕ) :
    wesFilter μ₀ θ ν (t + 1) =
      MeasureTheory.wassersteinInterp (wesFilter μ₀ θ ν t) (ν (t + 1)) θ := rfl

/-- When `ν` is adapted to `wesHistorySigma E t` and `θ ∈ [0, 1]`, `wesFilter μ₀ θ (ν · ω) t` is
measurable with respect to `wesHistorySigma E t`. -/
theorem measurable_wesFilter_history {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) (μ₀ : TauCeti.WassersteinSpace 2 ℝ)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ}
    (hν : ∀ s, Measurable[wesHistorySigma E s] (ν s)) (t : ℕ) :
    Measurable[wesHistorySigma E t]
      (fun ω ↦ wesFilter μ₀ θ (fun s ↦ ν s ω) t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
      have hprev : Measurable[wesHistorySigma E (t + 1)]
          (fun ω ↦ wesFilter μ₀ θ (fun s ↦ ν s ω) t) :=
        ih.mono (wesHistorySigma_mono E (Nat.le_succ t)) le_rfl
      exact (measurable_wassersteinInterp hθ).comp (hprev.prodMk (hν (t + 1)))

/-- Quantile residual function `F_t(ω)(q) := V_t(ω)(q) - U_{t-1}(ω)(q)`
(`\label{def:quantile_residual}`, `main.tex:399-405`). -/
@[expose] def quantileResidual {Ω : Type*} (μ ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ)
    (t : ℕ) (ω : Ω) (q : ℝ) : ℝ :=
  ((ν t ω : ProbabilityMeasure ℝ) : Measure ℝ).quantile q -
    ((μ (t - 1) ω : ProbabilityMeasure ℝ) : Measure ℝ).quantile q

/-- Quantile residual `F_t(ω) := quantileLp (ν_t(ω)) - quantileLp (μ_{t-1}(ω))` as a random
element in $L^2((0, 1))$ (`\label{def:quantile_residual}`). -/
@[expose] def quantileResidualLp {Ω : Type*} (μ ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ)
    (t : ℕ) (ω : Ω) : QuantileL2 :=
  TauCeti.WassersteinSpace.quantileLp (ν t ω) -
    TauCeti.WassersteinSpace.quantileLp (μ (t - 1) ω)

@[simp]
theorem quantileResidual_apply {Ω : Type*} (μ ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ)
    (t : ℕ) (ω : Ω) (q : ℝ) :
    quantileResidual μ ν t ω q =
      ((ν t ω : ProbabilityMeasure ℝ) : Measure ℝ).quantile q -
        ((μ (t - 1) ω : ProbabilityMeasure ℝ) : Measure ℝ).quantile q := rfl

@[simp]
theorem quantileResidualLp_def {Ω : Type*} (μ ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ)
    (t : ℕ) (ω : Ω) :
    quantileResidualLp μ ν t ω =
      TauCeti.WassersteinSpace.quantileLp (ν t ω) -
        TauCeti.WassersteinSpace.quantileLp (μ (t - 1) ω) := rfl

/-- Almost-everywhere agreement on `(0, 1)` between `quantileResidualLp` and `quantileResidual`. -/
theorem quantileResidualLp_ae_eq {Ω : Type*} (μ ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ)
    (t : ℕ) (ω : Ω) :
    (quantileResidualLp μ ν t ω : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
      quantileResidual μ ν t ω := by
  filter_upwards [Lp.coeFn_sub (TauCeti.WassersteinSpace.quantileLp (ν t ω))
    (TauCeti.WassersteinSpace.quantileLp (μ (t - 1) ω)),
    TauCeti.WassersteinSpace.coeFn_quantileLp (ν t ω),
    TauCeti.WassersteinSpace.coeFn_quantileLp (μ (t - 1) ω)] with q hsub hV hU
  simp only [quantileResidualLp_def, quantileResidual_apply, Pi.sub_apply] at hsub ⊢
  rw [hsub, hV, hU]

/-- Simultaneous pointwise quantile-residual representation under left-continuity of `E t ω`:
for `t ≥ 1` and `P`-almost every `ω`, `F_t(ω)(q) = E_t(ω)(U_{t-1}(ω)(q)) - U_{t-1}(ω)(q)` for
every `q ∈ (0, 1)`. -/
theorem WesStandingAssumption.ae_quantileResidual_wesProcess_eq_of_leftContinuous {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {E : ℕ → RandomPushforwardMap P}
    (hE : WesStandingAssumption P E) {θ_star : ℝ} (hθ : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) {t : ℕ} (ht : 1 ≤ t)
    (hlc : ∀ᵐ ω ∂P, ∀ x : ℝ, ContinuousWithinAt (E t ω) (Iio x) x) :
    ∀ᵐ ω ∂P, ∀ {q : ℝ}, 0 < q → q < 1 →
      quantileResidual (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) t ω q =
        E t ω (((wesPredictor E θ_star μ₀ (t - 1) ω : ProbabilityMeasure ℝ) :
          Measure ℝ).quantile q) -
          ((wesPredictor E θ_star μ₀ (t - 1) ω : ProbabilityMeasure ℝ) :
            Measure ℝ).quantile q := by
  filter_upwards [hE.ae_quantile_wesObservable_eq_of_leftContinuous hθ μ₀ ht hlc]
    with ω hω q hq0 hq1
  simp [hω hq0 hq1]

/-! ### 4. Error-Correction Form of the WES Process (`\label{lem:quantile_process}`) -/

/-- **Error-Correction Form of WES (forward direction, `\label{lem:quantile_process}`)**:
the quantile functions $V_t = \mathrm{quantileLp}(\nu_t)$ and $U_t = \mathrm{quantileLp}(\mu_t)$ of
the WES process satisfy $V_t = U_{t-1} + F_t$ and $U_t = U_{t-1} + \theta_* F_t$ in $L^2((0, 1))$
for all $t \ge 1$, with $U_0 = \mathrm{quantileLp}(\mu_0)$. -/
theorem quantileLp_wesProcess_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) {θ_star : ℝ} (hθ : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) (ω : Ω) :
    TauCeti.WassersteinSpace.quantileLp (wesPredictor E θ_star μ₀ 0 ω) =
        TauCeti.WassersteinSpace.quantileLp μ₀ ∧
      ∀ t : ℕ, 1 ≤ t →
        TauCeti.WassersteinSpace.quantileLp (wesObservable E θ_star μ₀ t ω) =
          TauCeti.WassersteinSpace.quantileLp (wesPredictor E θ_star μ₀ (t - 1) ω) +
            quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) t ω ∧
        TauCeti.WassersteinSpace.quantileLp (wesPredictor E θ_star μ₀ t ω) =
          TauCeti.WassersteinSpace.quantileLp (wesPredictor E θ_star μ₀ (t - 1) ω) +
            θ_star •
              quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) t ω := by
  refine ⟨rfl, fun t ht ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  let U_k := TauCeti.WassersteinSpace.quantileLp (wesPredictor E θ_star μ₀ k ω)
  let V_k1 := TauCeti.WassersteinSpace.quantileLp (wesObservable E θ_star μ₀ (k + 1) ω)
  have hV : V_k1 = U_k +
      quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) (k + 1) ω := by
    simp only [quantileResidualLp_def, Nat.add_sub_cancel, V_k1, U_k]
    abel
  have hU : TauCeti.WassersteinSpace.quantileLp (wesPredictor E θ_star μ₀ (k + 1) ω) =
      U_k + θ_star •
        quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) (k + 1) ω := by
    rw [wesPredictor_succ, MeasureTheory.quantileLp_wassersteinInterp _ _ hθ]
    change (1 - θ_star) • U_k + θ_star • V_k1 = _
    rw [hV, sub_smul, one_smul, smul_add]
    abel
  exact ⟨hV, hU⟩

/-- **Error-Correction Form of WES (converse direction, `\label{lem:quantile_process}`)**:
if a pair of processes `(μ', ν')` in $W_2(\mathbb{R})$ starts at `μ' 0 ω = μ₀`, generates
observations via `ν' (t + 1) ω = safeWassersteinPushforward (μ' t ω) (E (t + 1) ω)`, and
satisfies the error-correction quantile recursion `U_t = U_{t-1} + θ_* F_t` in $L^2((0, 1))$ for
`θ_* ∈ [0, 1]`, then `(μ', ν')` coincides with `(wesPredictor E θ_* μ₀, wesObservable E θ_* μ₀)`. -/
theorem wesProcess_of_quantileLp_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) {θ_star : ℝ} (hθ : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ)
    {μ' ν' : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ}
    (h0 : ∀ ω, μ' 0 ω = μ₀ ∧ ν' 0 ω = μ₀)
    (hobs : ∀ t ω, ν' (t + 1) ω = safeWassersteinPushforward (μ' t ω) (E (t + 1) ω))
    (hpred_q : ∀ t ω,
      TauCeti.WassersteinSpace.quantileLp (μ' (t + 1) ω) =
        TauCeti.WassersteinSpace.quantileLp (μ' t ω) +
          θ_star • quantileResidualLp μ' ν' (t + 1) ω) (t : ℕ) (ω : Ω) :
    μ' t ω = wesPredictor E θ_star μ₀ t ω ∧ ν' t ω = wesObservable E θ_star μ₀ t ω := by
  induction t with
  | zero => exact h0 ω
  | succ t ih =>
      have hν_eq : ν' (t + 1) ω = wesObservable E θ_star μ₀ (t + 1) ω := by
        rw [hobs t ω, ih.1, wesObservable_succ]
      have hμ_eq : μ' (t + 1) ω = wesPredictor E θ_star μ₀ (t + 1) ω := by
        apply TauCeti.WassersteinSpace.isometry_quantileLp.injective
        rw [hpred_q t ω, wesPredictor_succ, MeasureTheory.quantileLp_wassersteinInterp _ _ hθ]
        simp only [quantileResidualLp_def, Nat.add_sub_cancel, ih.1, hν_eq]
        rw [sub_smul, one_smul, smul_sub]
        abel
      exact ⟨hμ_eq, hν_eq⟩

end Papers.arxiv_2606_05560

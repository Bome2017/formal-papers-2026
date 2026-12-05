module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Hallberg Szabadváry, "Betting on
   Moments: Legendre Jumper Martingales for Online Exchangeability Testing", arXiv:2606.20859
   (v2), https://arxiv.org/abs/2606.20859. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.CoinBetting.MixtureMartingale
public import Papers.arxiv_2606_20859.BettingMartingales

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# General Jumper Framework and Simple Jumper Conformal Test Martingale

This module formalizes the second half of Section 2 (Preliminaries) of Hallberg Szabadváry
(`arXiv:2606.20859v2`):

1. **General Jumper framework and Markov chain path equivalence**:
   Recursive expert-weight updates (`jumperInitWeights`, `jumperJumpWeights`,
   `jumperStepWeights`, `jumperWeights`, `jumperMartingale`), the Markov chain path measure
   `jumperMarkovMeasure`, the dynamic-programming equivalence
   `jumperMartingale_eq_mixtureBettingTrajectory`, and `isTestMartingale_jumperMartingale`.
2. **Simple Jumper and standard parameter grids**:
   The five-point grids `sjGrid` and `stdGrid`, the linear betting function `sjBettingFun`, and
   the Simple Jumper conformal test martingale `sjMartingale` (`\label{alg:SJ}`).
-/

public section

open Filter Function Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory intervalIntegral

namespace Papers.arxiv_2606_20859

/-! ### 1. General Jumper framework and Markov chain path equivalence -/

/-- Uniform initial expert weights `1 / |E|`. -/
@[expose] noncomputable def jumperInitWeights {α : Type*} (E : Finset α) : α → ℝ :=
  fun _ ↦ 1 / (E.card : ℝ)

/-- Definitional expansion of `jumperInitWeights`. -/
theorem jumperInitWeights_def {α : Type*} (E : Finset α) :
    jumperInitWeights E = fun _ ↦ 1 / (E.card : ℝ) :=
  rfl

/-- Pointwise evaluation of `jumperInitWeights`. -/
@[simp]
theorem jumperInitWeights_apply {α : Type*} (E : Finset α) (e : α) :
    jumperInitWeights E e = 1 / (E.card : ℝ) :=
  rfl

/-- Markov jump redistribution step `C_e ↦ (1 - J) * C_e + (J / |E|) * ∑_{e' ∈ E} C_{e'}`. -/
@[expose] noncomputable def jumperJumpWeights {α : Type*} (E : Finset α) (J : ℝ) (C : α → ℝ) :
    α → ℝ :=
  fun e ↦ (1 - J) * C e + (J / (E.card : ℝ)) * ∑ e' ∈ E, C e'

/-- Definitional expansion of `jumperJumpWeights`. -/
theorem jumperJumpWeights_def {α : Type*} (E : Finset α) (J : ℝ) (C : α → ℝ) :
    jumperJumpWeights E J C = fun e ↦ (1 - J) * C e + (J / (E.card : ℝ)) * ∑ e' ∈ E, C e' :=
  rfl

/-- Pointwise evaluation of `jumperJumpWeights`. -/
@[simp]
theorem jumperJumpWeights_apply {α : Type*} (E : Finset α) (J : ℝ) (C : α → ℝ) (e : α) :
    jumperJumpWeights E J C e = (1 - J) * C e + (J / (E.card : ℝ)) * ∑ e' ∈ E, C e' :=
  rfl

/-- At jumping rate `J = 1`, `jumperJumpWeights` resets every state to the uniform average
`(1 / |E|) * ∑_{e' ∈ E} C_{e'}`. -/
theorem jumperJumpWeights_at_rate_one {α : Type*} (E : Finset α) (C : α → ℝ) (e : α) :
    jumperJumpWeights E 1 C e = (1 / (E.card : ℝ)) * ∑ e' ∈ E, C e' := by
  simp

/-- The jump redistribution step preserves total weight over any nonempty state space `E`. -/
theorem sum_jumperJumpWeights {α : Type*} {E : Finset α} (hE : E.Nonempty) (J : ℝ) (C : α → ℝ) :
    ∑ e ∈ E, jumperJumpWeights E J C e = ∑ e ∈ E, C e := by
  have hcard : (E.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE.card_pos.ne'
  simp only [jumperJumpWeights_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul]
  field_simp [hcard]
  ring

/-- One full Jumper iteration combining Markov redistribution with betting multiplication. -/
@[expose] noncomputable def jumperStepWeights {α : Type*} (E : Finset α) (g : α → ℝ → ℝ)
    (J : ℝ) (C : α → ℝ) (p : ℝ) : α → ℝ :=
  fun e ↦ jumperJumpWeights E J C e * g e p

/-- Definitional expansion of `jumperStepWeights`. -/
theorem jumperStepWeights_def {α : Type*} (E : Finset α) (g : α → ℝ → ℝ)
    (J : ℝ) (C : α → ℝ) (p : ℝ) :
    jumperStepWeights E g J C p = fun e ↦ jumperJumpWeights E J C e * g e p :=
  rfl

/-- Pointwise evaluation of `jumperStepWeights`. -/
@[simp]
theorem jumperStepWeights_apply {α : Type*} (E : Finset α) (g : α → ℝ → ℝ)
    (J : ℝ) (C : α → ℝ) (p : ℝ) (e : α) :
    jumperStepWeights E g J C p e = jumperJumpWeights E J C e * g e p :=
  rfl

/-- Recursive expert weights `C_{n, e}` maintained by the Jumper algorithm. -/
@[expose] noncomputable def jumperWeights {α : Type*} (E : Finset α) (g : α → ℝ → ℝ)
    (J : ℝ) (p : ℕ → ℝ) : ℕ → α → ℝ
  | 0 => jumperInitWeights E
  | n + 1 => jumperStepWeights E g J (jumperWeights E g J p n) (p n)

/-- Initial expert weights `jumperWeights E g J p 0 = jumperInitWeights E`. -/
@[simp]
theorem jumperWeights_zero {α : Type*} (E : Finset α) (g : α → ℝ → ℝ)
    (J : ℝ) (p : ℕ → ℝ) :
    jumperWeights E g J p 0 = jumperInitWeights E :=
  rfl

/-- Recursive expert-weight update at step `n + 1`. -/
@[simp]
theorem jumperWeights_succ {α : Type*} (E : Finset α) (g : α → ℝ → ℝ)
    (J : ℝ) (p : ℕ → ℝ) (n : ℕ) :
    jumperWeights E g J p (n + 1) =
      jumperStepWeights E g J (jumperWeights E g J p n) (p n) :=
  rfl

/-- Jumper martingale wealth `S_n = ∑_{e ∈ E} C_{n, e}`. -/
@[expose] noncomputable def jumperMartingale {α : Type*} (E : Finset α) (g : α → ℝ → ℝ)
    (J : ℝ) (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ e ∈ E, jumperWeights E g J p n e

/-- Definitional expansion of `jumperMartingale`. -/
theorem jumperMartingale_def {α : Type*} (E : Finset α) (g : α → ℝ → ℝ)
    (J : ℝ) (p : ℕ → ℝ) :
    jumperMartingale E g J p = fun n ↦ ∑ e ∈ E, jumperWeights E g J p n e :=
  rfl

/-- Pointwise evaluation of `jumperMartingale`. -/
@[simp]
theorem jumperMartingale_apply {α : Type*} (E : Finset α) (g : α → ℝ → ℝ)
    (J : ℝ) (p : ℕ → ℝ) (n : ℕ) :
    jumperMartingale E g J p n = ∑ e ∈ E, jumperWeights E g J p n e :=
  rfl

/-- Initial value `jumperMartingale E g J p 0 = 1` whenever `E` is nonempty. -/
theorem jumperMartingale_zero {α : Type*} {E : Finset α} (hE : E.Nonempty)
    (g : α → ℝ → ℝ) (J : ℝ) (p : ℕ → ℝ) :
    jumperMartingale E g J p 0 = 1 := by
  have hcard : (E.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE.card_pos.ne'
  simp only [jumperMartingale_apply, jumperWeights_zero, jumperInitWeights_apply,
    Finset.sum_const, nsmul_eq_mul]
  exact mul_one_div_cancel hcard

/-- Nonnegativity of `jumperWeights` on `E` when `J ∈ [0, 1]`, `p_k ∈ [0, 1]`, and `g e` is
nonnegative on `[0, 1]` for all `e ∈ E`. -/
theorem jumperWeights_nonneg {α : Type*} {E : Finset α} {g : α → ℝ → ℝ}
    (hg : ∀ e ∈ E, ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g e p)
    {J : ℝ} (hJ0 : 0 ≤ J) (hJ1 : J ≤ 1) {p : ℕ → ℝ} {n : ℕ}
    (hp : ∀ k < n, p k ∈ Set.Icc (0 : ℝ) 1) {e : α} (he : e ∈ E) :
    0 ≤ jumperWeights E g J p n e := by
  induction n generalizing e with
  | zero =>
    simp only [jumperWeights_zero, jumperInitWeights_apply]
    positivity
  | succ n ih =>
    simp only [jumperWeights_succ, jumperStepWeights_apply, jumperJumpWeights_apply]
    refine mul_nonneg ?_ (hg e he (p n) (hp n (Nat.lt_succ_self n)))
    refine add_nonneg (mul_nonneg (sub_nonneg.mpr hJ1)
      (ih (fun k hk ↦ hp k (Nat.lt_succ_of_lt hk)) he)) ?_
    refine mul_nonneg (div_nonneg hJ0 (Nat.cast_nonneg _)) ?_
    exact Finset.sum_nonneg fun e' he' ↦ ih (fun k hk ↦ hp k (Nat.lt_succ_of_lt hk)) he'

/-- Nonnegativity of `jumperMartingale` when `J ∈ [0, 1]`, `p_k ∈ [0, 1]`, and `g e` is
nonnegative on `[0, 1]` for all `e ∈ E`. -/
theorem jumperMartingale_nonneg {α : Type*} {E : Finset α} {g : α → ℝ → ℝ}
    (hg : ∀ e ∈ E, ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g e p)
    {J : ℝ} (hJ0 : 0 ≤ J) (hJ1 : J ≤ 1) {p : ℕ → ℝ} {n : ℕ}
    (hp : ∀ k < n, p k ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ jumperMartingale E g J p n :=
  Finset.sum_nonneg fun _ he ↦ jumperWeights_nonneg hg hJ0 hJ1 hp he

/-- Predictability: `jumperWeights E g J p n` depends only on `p k` for `k < n`. -/
theorem jumperWeights_congr {α : Type*} (E : Finset α) (g : α → ℝ → ℝ) (J : ℝ)
    {p₁ p₂ : ℕ → ℝ} {n : ℕ} (hp : ∀ k < n, p₁ k = p₂ k) :
    jumperWeights E g J p₁ n = jumperWeights E g J p₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [jumperWeights_succ]
    rw [ih (fun k hk ↦ hp k (Nat.lt_succ_of_lt hk)), hp n (Nat.lt_succ_self n)]

/-- Predictability: `jumperMartingale E g J p n` depends only on `p k` for `k < n`. -/
theorem jumperMartingale_congr {α : Type*} (E : Finset α) (g : α → ℝ → ℝ) (J : ℝ)
    {p₁ p₂ : ℕ → ℝ} {n : ℕ} (hp : ∀ k < n, p₁ k = p₂ k) :
    jumperMartingale E g J p₁ n = jumperMartingale E g J p₂ n := by
  simp only [jumperMartingale_apply, jumperWeights_congr E g J hp]

/-- Trajectory of a path-mixture betting functional `∫ ∏_{i < n} g(ω_i)(p_i) dμ(ω)`. -/
@[expose] noncomputable def mixtureBettingTrajectory {β : Type*} [MeasurableSpace β]
    (μ : Measure (ℕ → β)) (g : β → ℝ → ℝ) (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∫ ω, (∏ i ∈ Finset.range n, g (ω i) (p i)) ∂μ

/-- Definitional expansion of `mixtureBettingTrajectory`. -/
theorem mixtureBettingTrajectory_def {β : Type*} [MeasurableSpace β]
    (μ : Measure (ℕ → β)) (g : β → ℝ → ℝ) (p : ℕ → ℝ) (n : ℕ) :
    mixtureBettingTrajectory μ g p n = ∫ ω, (∏ i ∈ Finset.range n, g (ω i) (p i)) ∂μ :=
  rfl

/-- Stochastic path-mixture betting process `F_n(X_0(ω), ..., X_{n-1}(ω))`. -/
@[expose] noncomputable def mixtureBettingMartingale {Ω β : Type*} [MeasurableSpace β]
    (μ : Measure (ℕ → β)) (g : β → ℝ → ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  mixtureBettingTrajectory μ g (fun k ↦ X k ω) n

/-- Definitional expansion of `mixtureBettingMartingale`. -/
theorem mixtureBettingMartingale_def {Ω β : Type*} [MeasurableSpace β]
    (μ : Measure (ℕ → β)) (g : β → ℝ → ℝ) (X : ℕ → Ω → ℝ) :
    mixtureBettingMartingale μ g X = fun n ω ↦ mixtureBettingTrajectory μ g (fun k ↦ X k ω) n :=
  rfl

/-- Pointwise evaluation of `mixtureBettingMartingale`. -/
@[simp]
theorem mixtureBettingMartingale_apply {Ω β : Type*} [MeasurableSpace β]
    (μ : Measure (ℕ → β)) (g : β → ℝ → ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    mixtureBettingMartingale μ g X n ω = mixtureBettingTrajectory μ g (fun k ↦ X k ω) n :=
  rfl

/-- Under `IsIIDUniformUnit`, any probability mixture of path-dependent betting functions is a
conformal test martingale (`\label{eq:SJ-betting-martingale}`). -/
theorem isTestMartingale_mixtureBettingMartingale {Ω β : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace β] {μ : Measure (ℕ → β)} [IsProbabilityMeasure μ]
    {g : β → ℝ → ℝ} (hg_meas : Measurable (Function.uncurry g))
    (hg_bet : ∀ b, IsBettingFunction (g b))
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    (hX : IsIIDUniformUnit X ℱ P) :
    ProbabilityTheory.IsTestMartingale (mixtureBettingMartingale μ g X) ℱ P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let strat : (ℕ → β) → (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ := fun θ n _ p ↦ g (θ n) p
  have hstrat : ∀ θ, IsSequentialBettingStrategy (strat θ) := fun θ ↦
    ⟨fun n ↦ hg_meas.comp (measurable_const.prodMk measurable_snd),
      fun n _ _ ↦ hg_bet (θ n)⟩
  have hM : ∀ θ, ProbabilityTheory.IsTestMartingale (bettingMartingale (strat θ) X) ℱ P :=
    fun θ ↦ isTestMartingale_bettingMartingale hX (hstrat θ)
  have hM_meas : ∀ n, @Measurable ((ℕ → β) × Ω) ℝ
      (@MeasurableSpace.prod (ℕ → β) Ω MeasurableSpace.pi (ℱ n)) inferInstance
      (Function.uncurry fun (θ : ℕ → β) (ω : Ω) ↦ bettingMartingale (strat θ) X n ω) := by
    intro n
    simp only [bettingMartingale_apply, bettingTrajectory_eq_prod]
    let _ : MeasurableSpace Ω := ℱ n
    refine Finset.measurable_prod (Finset.range n) fun k hk ↦ ?_
    have hθk : Measurable (fun p : (ℕ → β) × Ω ↦ p.1 k) :=
      (measurable_pi_apply k).comp measurable_fst
    have hXk : Measurable (fun p : (ℕ → β) × Ω ↦ X k p.2) :=
      (@Measurable.mono Ω ℝ (ℱ (k + 1)) (ℱ n) inferInstance inferInstance (X k)
        (hX.measurable_succ k)
        (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))) le_rfl).comp measurable_snd
    exact hg_meas.comp (hθk.prodMk hXk)
  have hmix := ProbabilityTheory.isTestMartingale_mixtureProcess (π := μ) hM_meas hM
  have hae_eq : ∀ n, ProbabilityTheory.mixtureProcess μ
      (fun θ ↦ bettingMartingale (strat θ) X) n =ᵐ[P] mixtureBettingMartingale μ g X n := by
    intro n
    filter_upwards [ProbabilityTheory.ae_mixtureProcess_eq_integral (π := μ)
      (M := fun θ ↦ bettingMartingale (strat θ) X) hM_meas
      (fun θ ↦ (hM θ).isTestSupermartingale) n] with ω hω
    rw [hω.2, mixtureBettingMartingale_apply, mixtureBettingTrajectory_def]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    simp only [bettingMartingale_apply, bettingTrajectory_eq_prod, strat]
  have hadp : StronglyAdapted ℱ (mixtureBettingMartingale μ g X) := by
    intro n
    have hsm : @StronglyMeasurable ((ℕ → β) × Ω) ℝ _
        (@MeasurableSpace.prod (ℕ → β) Ω MeasurableSpace.pi (ℱ n))
        (Function.uncurry fun (θ : ℕ → β) (ω : Ω) ↦ bettingMartingale (strat θ) X n ω) :=
      (hM_meas n).stronglyMeasurable
    have hint_sm := @StronglyMeasurable.integral_prod_left (ℕ → β) Ω ℝ MeasurableSpace.pi
      (ℱ n) μ _ _ _ (fun θ ω ↦ bettingMartingale (strat θ) X n ω) hsm
    have h_eq_fn : mixtureBettingMartingale μ g X n = fun ω ↦
        ∫ θ : ℕ → β, bettingMartingale (strat θ) X n ω ∂μ := by
      ext ω
      simp only [mixtureBettingMartingale_apply, mixtureBettingTrajectory_def,
        bettingMartingale_apply, bettingTrajectory_eq_prod, strat]
    rw [h_eq_fn]
    exact hint_sm
  refine ⟨hmix.martingale.congr hadp (fun n ↦ hae_eq n), fun n ↦ ?_, ?_⟩
  · filter_upwards [hmix.ae_nonneg n, hae_eq n] with ω hnn heq
    rw [← heq]
    exact hnn
  · rw [← integral_congr_ae (hae_eq 0)]
    exact hmix.integral_zero_eq_one

/-- Discrete measurable space on the elements of a finite set `E : Finset α`. -/
scoped instance instMeasurableSpaceFinsetElem {α : Type*} (E : Finset α) :
    MeasurableSpace ↥E := ⊤

/-- Every subset of `↥E` is measurable under `instMeasurableSpaceFinsetElem`. -/
scoped instance instDiscreteMeasurableSpaceFinsetElem {α : Type*} (E : Finset α) :
    DiscreteMeasurableSpace ↥E :=
  ⟨fun _ ↦ trivial⟩

private noncomputable def jumperStepBoolMeasure (J : ℝ) : Measure Bool :=
  ENNReal.ofReal J • Measure.dirac true + ENNReal.ofReal (1 - J) • Measure.dirac false

private theorem isProbabilityMeasure_jumperStepBoolMeasure {J : ℝ} (hJ0 : 0 ≤ J) (hJ1 : J ≤ 1) :
    IsProbabilityMeasure (jumperStepBoolMeasure J) where
  measure_univ := by
    simp [jumperStepBoolMeasure, ← ENNReal.ofReal_add hJ0 (sub_nonneg.mpr hJ1)]

private theorem integral_jumperStepBoolMeasure {J : ℝ} (hJ0 : 0 ≤ J) (hJ1 : J ≤ 1)
    (φ : Bool → ℝ) :
    ∫ b, φ b ∂(jumperStepBoolMeasure J) = J * φ true + (1 - J) * φ false := by
  have h1 : IsFiniteMeasure (ENNReal.ofReal J • Measure.dirac true) :=
    ⟨by simp⟩
  have h2 : IsFiniteMeasure (ENNReal.ofReal (1 - J) • Measure.dirac false) :=
    ⟨by simp⟩
  rw [jumperStepBoolMeasure, integral_add_measure
    Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hJ0, ENNReal.toReal_ofReal (sub_nonneg.mpr hJ1),
    smul_eq_mul, smul_eq_mul]

private noncomputable def jumperUniformMeasure {α : Type*} (E : Finset α) : Measure ↥E :=
  ∑ e : ↥E, ENNReal.ofReal (1 / (E.card : ℝ)) • Measure.dirac e

private theorem isProbabilityMeasure_jumperUniformMeasure {α : Type*} (E : Finset α)
    (hE : E.Nonempty) :
    IsProbabilityMeasure (jumperUniformMeasure E) where
  measure_univ := by
    classical
    have hcard : (0 : ℝ) < E.card := Nat.cast_pos.mpr hE.card_pos
    have hsum : ∀ s : Finset ↥E,
        (∑ e ∈ s, ENNReal.ofReal (1 / (E.card : ℝ)) • Measure.dirac e) Set.univ =
          ∑ e ∈ s, ENNReal.ofReal (1 / (E.card : ℝ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, add_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _),
          Pi.one_apply, mul_one, ih, Finset.sum_insert ha]
    rw [jumperUniformMeasure, hsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      mul_one_div_cancel hcard.ne', ENNReal.ofReal_one]

private theorem integral_jumperUniformMeasure {α : Type*} (E : Finset α) (hE : E.Nonempty)
    (φ : ↥E → ℝ) :
    ∫ e : ↥E, φ e ∂(jumperUniformMeasure E) = (1 / (E.card : ℝ)) * ∑ e : ↥E, φ e := by
  classical
  have hcard : (0 : ℝ) < E.card := Nat.cast_pos.mpr hE.card_pos
  have hsum : ∀ s : Finset ↥E,
      (∫ e : ↥E, φ e ∂(∑ x ∈ s, ENNReal.ofReal (1 / (E.card : ℝ)) • Measure.dirac x)) =
        ∑ x ∈ s, (1 / (E.card : ℝ)) * φ x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have ha_fin : IsFiniteMeasure (ENNReal.ofReal (1 / (E.card : ℝ)) • Measure.dirac a) :=
        ⟨by simp⟩
      have hs_fin : IsFiniteMeasure
          (∑ x ∈ s, ENNReal.ofReal (1 / (E.card : ℝ)) • Measure.dirac x) := by
        refine ⟨?_⟩
        have hlt : (∑ x ∈ s, ENNReal.ofReal (1 / (E.card : ℝ)) • Measure.dirac x) Set.univ ≤
            (jumperUniformMeasure E) Set.univ := by
          rw [jumperUniformMeasure]
          exact Measure.le_iff'.mp
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
              (fun _ _ _ ↦ Measure.zero_le _)) _
        have : IsProbabilityMeasure (jumperUniformMeasure E) :=
          isProbabilityMeasure_jumperUniformMeasure E hE
        exact hlt.trans_lt (by simp)
      rw [Finset.sum_insert ha, integral_add_measure Integrable.of_finite Integrable.of_finite,
        integral_smul_measure, integral_dirac,
        ENNReal.toReal_ofReal (one_div_nonneg.mpr hcard.le), smul_eq_mul, ih,
        Finset.sum_insert ha]
  rw [jumperUniformMeasure, hsum, ← Finset.mul_sum]

private noncomputable def jumperMarkovStep {α : Type*} (E : Finset α)
    (ω : ℕ → Bool × ↥E) : ℕ → ↥E
  | 0 => (ω 0).2
  | n + 1 => if (ω (n + 1)).1 then (ω (n + 1)).2 else jumperMarkovStep E ω n

private theorem measurable_jumperMarkovStep_coord {α : Type*} (E : Finset α) (n : ℕ) :
    Measurable[⨆ (k : ℕ) (_ : k ≤ n),
      MeasurableSpace.comap (fun ω : ℕ → Bool × ↥E ↦ ω k) inferInstance]
      (fun ω : ℕ → Bool × ↥E ↦ jumperMarkovStep E ω n) := by
  induction n with
  | zero =>
    have h0 : Measurable[MeasurableSpace.comap (fun ω : ℕ → Bool × ↥E ↦ ω 0) inferInstance]
        (fun ω : ℕ → Bool × ↥E ↦ (ω 0).2) :=
      measurable_snd.comp (Measurable.of_comap_le le_rfl)
    exact h0.mono (le_iSup₂_of_le 0 le_rfl le_rfl) le_rfl
  | succ n ih =>
    have hsucc : Measurable[MeasurableSpace.comap (fun ω : ℕ → Bool × ↥E ↦ ω (n + 1)) inferInstance]
        (fun ω : ℕ → Bool × ↥E ↦ ω (n + 1)) :=
      Measurable.of_comap_le le_rfl
    have hle : (⨆ (k : ℕ) (_ : k ≤ n),
        MeasurableSpace.comap (fun ω : ℕ → Bool × ↥E ↦ ω k) inferInstance) ≤
        ⨆ (k : ℕ) (_ : k ≤ n + 1),
          MeasurableSpace.comap (fun ω : ℕ → Bool × ↥E ↦ ω k) inferInstance :=
      iSup₂_mono' fun k hk ↦ ⟨k, Nat.le_succ_of_le hk, le_rfl⟩
    have htop : MeasurableSpace.comap (fun ω : ℕ → Bool × ↥E ↦ ω (n + 1)) inferInstance ≤
        ⨆ (k : ℕ) (_ : k ≤ n + 1),
          MeasurableSpace.comap (fun ω : ℕ → Bool × ↥E ↦ ω k) inferInstance :=
      le_iSup₂_of_le (n + 1) le_rfl le_rfl
    have hcond : MeasurableSet[⨆ (k : ℕ) (_ : k ≤ n + 1),
        MeasurableSpace.comap (fun ω : ℕ → Bool × ↥E ↦ ω k) inferInstance]
        {ω : ℕ → Bool × ↥E | (ω (n + 1)).1 = true} :=
      (measurable_fst.comp (hsucc.mono htop le_rfl)) (measurableSet_singleton true)
    exact Measurable.ite hcond
      (measurable_snd.comp (hsucc.mono htop le_rfl))
      (ih.mono hle le_rfl)

private theorem measurable_jumperMarkovStep {α : Type*} (E : Finset α) :
    Measurable (jumperMarkovStep E) := by
  refine Measurable.of_eval fun n ↦ ?_
  refine (measurable_jumperMarkovStep_coord E n).mono ?_ le_rfl
  exact iSup₂_le fun k _ ↦ measurable_iff_comap_le.mp (measurable_pi_apply k)

/-- Path distribution on `ℕ → ↥E` of the Jumper Markov chain with uniform initial state and
jump probability `J ∈ [0, 1]`. -/
noncomputable def jumperMarkovMeasure {α : Type*} (E : Finset α) (_hE : E.Nonempty)
    (J : ℝ) (_hJ0 : 0 ≤ J) (_hJ1 : J ≤ 1) :
    @Measure (ℕ → ↥E) (@MeasurableSpace.pi ℕ (fun _ ↦ ↥E) (fun _ ↦ ⊤)) :=
  (Measure.infinitePi (fun _ : ℕ ↦
    (jumperStepBoolMeasure J).prod (jumperUniformMeasure E))).map (jumperMarkovStep E)

/-- The Jumper Markov chain path distribution is a probability measure. -/
theorem isProbabilityMeasure_jumperMarkovMeasure {α : Type*} (E : Finset α) (hE : E.Nonempty)
    (J : ℝ) (hJ0 : 0 ≤ J) (hJ1 : J ≤ 1) :
    IsProbabilityMeasure (jumperMarkovMeasure E hE J hJ0 hJ1) := by
  have : IsProbabilityMeasure (jumperStepBoolMeasure J) :=
    isProbabilityMeasure_jumperStepBoolMeasure hJ0 hJ1
  have : IsProbabilityMeasure (jumperUniformMeasure E) :=
    isProbabilityMeasure_jumperUniformMeasure E hE
  refine ⟨?_⟩
  rw [jumperMarkovMeasure, Measure.map_apply (measurable_jumperMarkovStep E) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

@[instance_reducible]
private def jumperCoordSigma {α : Type*} (E : Finset α) (n : ℕ) :
    MeasurableSpace (ℕ → Bool × ↥E) :=
  ⨆ (k : ℕ) (_ : k ≤ n), MeasurableSpace.comap (fun ω : ℕ → Bool × ↥E ↦ ω k) inferInstance

private theorem integral_jumperMarkovStep_prod_mul {α : Type*} (E : Finset α) (hE : E.Nonempty)
    {J : ℝ} (hJ0 : 0 ≤ J) (hJ1 : J ≤ 1) (g : α → ℝ → ℝ) (p : ℕ → ℝ) (n : ℕ)
    (φ : ↥E → ℝ) :
    ∫ ω, (∏ i ∈ Finset.range n, g (jumperMarkovStep E ω i).1 (p i)) *
        φ (jumperMarkovStep E ω n)
      ∂(Measure.infinitePi (fun _ : ℕ ↦
        (jumperStepBoolMeasure J).prod (jumperUniformMeasure E))) =
      ∑ e : ↥E, jumperJumpWeights E J (jumperWeights E g J p n) e.1 * φ e := by
  have : IsProbabilityMeasure (jumperStepBoolMeasure J) :=
    isProbabilityMeasure_jumperStepBoolMeasure hJ0 hJ1
  have : IsProbabilityMeasure (jumperUniformMeasure E) :=
    isProbabilityMeasure_jumperUniformMeasure E hE
  have hcard : (E.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE.card_pos.ne'
  let ν : Measure (Bool × ↥E) := (jumperStepBoolMeasure J).prod (jumperUniformMeasure E)
  let μ_prod : Measure (ℕ → Bool × ↥E) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  induction n generalizing φ with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, one_mul, jumperMarkovStep]
    have h0 : μ_prod.map (fun ω : ℕ → Bool × ↥E ↦ ω 0) = ν :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) 0
    have h_int_map : ∫ ω : ℕ → Bool × ↥E, φ (ω 0).2 ∂μ_prod =
        ∫ z : Bool × ↥E, φ z.2 ∂(μ_prod.map (fun ω : ℕ → Bool × ↥E ↦ ω 0)) :=
      (integral_map (φ := fun ω : ℕ → Bool × ↥E ↦ ω 0) (measurable_pi_apply 0).aemeasurable
        ((Measurable.of_discrete (f := fun e : ↥E ↦ φ e)).comp
          measurable_snd).aestronglyMeasurable).symm
    rw [h_int_map, h0, integral_prod _ Integrable.of_finite]
    simp only [integral_const, probReal_univ, one_smul, integral_jumperUniformMeasure E hE φ,
      Finset.mul_sum, jumperJumpWeights_apply, jumperWeights_zero, jumperInitWeights_apply,
      Finset.sum_const, nsmul_eq_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    field_simp [hcard]
    ring
  | succ n ih =>
    have h𝒢_le : jumperCoordSigma E n ≤ MeasurableSpace.pi :=
      iSup₂_le fun k _ ↦ measurable_iff_comap_le.mp (measurable_pi_apply k)
    let F : (ℕ → Bool × ↥E) → ℝ × ↥E := fun ω ↦
      (∏ i ∈ Finset.range n, g (jumperMarkovStep E ω i).1 (p i), jumperMarkovStep E ω n)
    have hF_𝒢 : Measurable[jumperCoordSigma E n] F := by
      refine Measurable.prodMk ?_ (measurable_jumperMarkovStep_coord E n)
      refine Finset.measurable_prod (Finset.range n) fun i hi ↦ ?_
      have hle : jumperCoordSigma E i ≤ jumperCoordSigma E n :=
        iSup₂_mono' fun k hk ↦ ⟨k, le_trans hk (Nat.le_of_lt (Finset.mem_range.mp hi)), le_rfl⟩
      exact (Measurable.of_discrete (f := fun e : ↥E ↦ g e.1 (p i))).comp
        ((measurable_jumperMarkovStep_coord E i).mono hle le_rfl)
    have hF_meas : Measurable F :=
      hF_𝒢.mono h𝒢_le le_rfl
    have hind : ProbabilityTheory.iIndep
        (fun k ↦ MeasurableSpace.comap (fun ω : ℕ → Bool × ↥E ↦ ω k) inferInstance) μ_prod :=
      (ProbabilityTheory.iIndepFun_infinitePi (X := fun (_ : ℕ) (z : Bool × ↥E) ↦ z)
        fun _ ↦ measurable_id).iIndep
    have hdisj : Disjoint (Set.Iic n) ({n + 1} : Set ℕ) :=
      Set.disjoint_singleton_right.mpr (Nat.not_succ_le_self n)
    have h_indep_step : ProbabilityTheory.Indep
        (MeasurableSpace.comap (fun ω : ℕ → Bool × ↥E ↦ ω (n + 1)) inferInstance)
        (jumperCoordSigma E n) μ_prod := by
      have h := ProbabilityTheory.indep_iSup_of_disjoint
        (fun k ↦ measurable_iff_comap_le.mp (measurable_pi_apply k)) hind hdisj
      rw [iSup_singleton] at h
      exact h.symm
    have hmap : μ_prod.map (fun ω ↦ (F ω, ω (n + 1))) = (μ_prod.map F).prod ν := by
      have heval : μ_prod.map (fun ω : ℕ → Bool × ↥E ↦ ω (n + 1)) = ν :=
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) (n + 1)
      have hcoord : Measurable (fun ω : ℕ → Bool × ↥E ↦ ω (n + 1)) := measurable_pi_apply (n + 1)
      have h_indep_fun : ProbabilityTheory.IndepFun F (fun ω ↦ ω (n + 1)) μ_prod :=
        (ProbabilityTheory.IndepFun_iff_Indep F (fun ω ↦ ω (n + 1)) μ_prod).mpr
          (ProbabilityTheory.indep_of_indep_of_le_left h_indep_step.symm hF_𝒢.comap_le)
      rw [← heval]
      exact (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        hF_meas.aemeasurable hcoord.aemeasurable).mp h_indep_fun
    let Ψ : (ℝ × ↥E) × (Bool × ↥E) → ℝ := fun q ↦
      q.1.1 * (g q.1.2.1 (p n) * φ (if q.2.1 then q.2.2 else q.1.2))
    have hΨ_meas : Measurable Ψ := by
      refine measurable_fst.fst.mul ?_
      exact (Measurable.of_discrete (f := fun p2 : ↥E × (Bool × ↥E) ↦
        g p2.1.1 (p n) * φ (if p2.2.1 then p2.2.2 else p2.1))).comp
        (measurable_fst.snd.prodMk measurable_snd)
    have hΨ_bdd : ∀ q, ‖Ψ q‖ ≤ ‖q.1.1‖ *
        (∑ e' : ↥E, ‖g e'.1 (p n)‖) * (∑ e' : ↥E, ‖φ e'‖) := fun q ↦ by
      simp only [Ψ, norm_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact mul_le_mul
        (Finset.single_le_sum (f := fun e' : ↥E ↦ ‖g e'.1 (p n)‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ _))
        (Finset.single_le_sum (f := fun e' : ↥E ↦ ‖φ e'‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ _))
        (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hint_F : Integrable (fun u : ℝ × ↥E ↦ u.1) (μ_prod.map F) := by
      rw [integrable_map_measure
        (measurable_fst (α := ℝ) (β := ↥E)).aestronglyMeasurable hF_meas.aemeasurable]
      let B0 : ℝ := ∏ i ∈ Finset.range n, ∑ e : ↥E, ‖g e.1 (p i)‖
      refine Integrable.of_bound
        ((measurable_fst.comp hF_meas).aestronglyMeasurable) B0 (Eventually.of_forall fun ω ↦ ?_)
      simp only [comp_apply, F, Real.norm_eq_abs]
      rw [Finset.abs_prod]
      dsimp only [B0]
      gcongr with i _
      exact Finset.single_le_sum (f := fun e : ↥E ↦ |g e.1 (p i)|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ _)
    have hΨ_int : Integrable Ψ ((μ_prod.map F).prod ν) := by
      refine ((Integrable.comp_fst (ν := ν) hint_F.norm).mul_const
        ((∑ e' : ↥E, ‖g e'.1 (p n)‖) * (∑ e' : ↥E, ‖φ e'‖))).mono'
        hΨ_meas.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
      exact (hΨ_bdd q).trans_eq (mul_assoc _ _ _)
    have hstep_eq : (fun ω : ℕ → Bool × ↥E ↦
        (∏ i ∈ Finset.range (n + 1), g (jumperMarkovStep E ω i).1 (p i)) *
          φ (jumperMarkovStep E ω (n + 1))) =
        fun ω ↦ Ψ (F ω, ω (n + 1)) := by
      ext ω
      simp only [Ψ, F, Finset.prod_range_succ, jumperMarkovStep, mul_assoc]
    have hcoord : Measurable (fun ω : ℕ → Bool × ↥E ↦ ω (n + 1)) := measurable_pi_apply (n + 1)
    rw [hstep_eq, ← integral_map (φ := fun ω : ℕ → Bool × ↥E ↦ (F ω, ω (n + 1)))
      (hF_meas.prodMk hcoord).aemeasurable hΨ_meas.aestronglyMeasurable, hmap,
      integral_prod _ hΨ_int]
    let φ' : ↥E → ℝ := fun e ↦
      g e.1 (p n) * ((1 - J) * φ e + (J / (E.card : ℝ)) * ∑ e' : ↥E, φ e')
    have hinner : ∀ u : ℝ × ↥E, (∫ z, Ψ (u, z) ∂ν) = u.1 * φ' u.2 := fun u ↦ by
      simp only [Ψ, ν]
      rw [integral_const_mul, integral_prod _ Integrable.of_finite]
      have h_b : ∀ b : Bool,
          (∫ e' : ↥E, (g u.2.1 (p n) * φ (if b then e' else u.2)) ∂(jumperUniformMeasure E)) =
          if b then g u.2.1 (p n) * ((1 / (E.card : ℝ)) * ∑ e' : ↥E, φ e')
          else g u.2.1 (p n) * φ u.2 := by
        intro b
        cases b
        · simp
        · simp only [↓reduceIte, integral_jumperUniformMeasure E hE, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [h_b]
      rw [integral_jumperStepBoolMeasure hJ0 hJ1]
      simp only [↓reduceIte, Bool.false_eq_true, φ']
      ring
    simp_rw [hinner]
    rw [integral_map (φ := F) (f := fun u : ℝ × ↥E ↦ u.1 * φ' u.2) hF_meas.aemeasurable
      ((measurable_fst (α := ℝ) (β := ↥E)).mul
        ((Measurable.of_discrete (f := φ')).comp measurable_snd)).aestronglyMeasurable,
      ih φ']
    simp only [φ', jumperWeights_succ, mul_add, Finset.sum_add_distrib]
    have h1 : (∑ e : ↥E, jumperJumpWeights E J (jumperWeights E g J p n) e.1 *
        (g e.1 (p n) * ((1 - J) * φ e))) =
        ∑ e' : ↥E, (1 - J) * (jumperJumpWeights E J (jumperWeights E g J p n) e'.1 *
          g e'.1 (p n)) * φ e' := by
      refine Finset.sum_congr rfl fun e _ ↦ by ring
    have h2 : (∑ e : ↥E, jumperJumpWeights E J (jumperWeights E g J p n) e.1 *
        (g e.1 (p n) * ((J / (E.card : ℝ)) * ∑ e' : ↥E, φ e'))) =
        ∑ e' : ↥E, ((J / (E.card : ℝ)) *
          ∑ e ∈ E, jumperJumpWeights E J (jumperWeights E g J p n) e * g e (p n)) * φ e' := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      rw [← Finset.sum_attach E
        (fun i ↦ (J / (E.card : ℝ)) *
          (jumperJumpWeights E J (jumperWeights E g J p n) i * g i (p n))),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ ↦ by ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    simp only [jumperJumpWeights_apply, jumperStepWeights_apply]
    refine Finset.sum_congr rfl fun e' _ ↦ by ring

/-- Dynamic-programming equivalence (`\label{eq:betting-martignale}`, `\label{alg:SJ}`):
the recursive Jumper algorithm computes the exact integral of path products under the Markov
chain path distribution `jumperMarkovMeasure`. -/
theorem jumperMartingale_eq_mixtureBettingTrajectory {α : Type*} (E : Finset α) (hE : E.Nonempty)
    {J : ℝ} (hJ0 : 0 ≤ J) (hJ1 : J ≤ 1) (g : α → ℝ → ℝ) (p : ℕ → ℝ) (n : ℕ) :
    jumperMartingale E g J p n =
      mixtureBettingTrajectory (jumperMarkovMeasure E hE J hJ0 hJ1) (fun e : ↥E ↦ g e.1) p n := by
  have hmeas_prod : Measurable (fun ω : ℕ → ↥E ↦ ∏ i ∈ Finset.range n, g (ω i).1 (p i)) :=
    Finset.measurable_prod (Finset.range n) fun i _ ↦
      (Measurable.of_discrete (f := fun e : ↥E ↦ g e.1 (p i))).comp (measurable_pi_apply i)
  rw [mixtureBettingTrajectory_def, jumperMarkovMeasure,
    integral_map (measurable_jumperMarkovStep E).aemeasurable hmeas_prod.aestronglyMeasurable]
  have h := integral_jumperMarkovStep_prod_mul E hE hJ0 hJ1 g p n (fun _ ↦ 1)
  simp only [mul_one] at h
  rw [jumperMartingale_apply, ← sum_jumperJumpWeights hE J (jumperWeights E g J p n),
    ← Finset.sum_attach E (fun e ↦ jumperJumpWeights E J (jumperWeights E g J p n) e)]
  exact h.symm

/-- Under `IsIIDUniformUnit`, the Jumper martingale is a conformal test martingale whenever
`E` is nonempty, `J ∈ [0, 1]`, and `g e` is a betting function for every `e ∈ E`. -/
theorem isTestMartingale_jumperMartingale {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    {E : Finset α} (hE : E.Nonempty) {g : α → ℝ → ℝ}
    (hg : ∀ e ∈ E, IsBettingFunction (g e))
    {J : ℝ} (hJ0 : 0 ≤ J) (hJ1 : J ≤ 1)
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    (hX : IsIIDUniformUnit X ℱ P) :
    ProbabilityTheory.IsTestMartingale
      (fun n ω ↦ jumperMartingale E g J (fun k ↦ X k ω) n) ℱ P := by
  have : IsProbabilityMeasure (jumperMarkovMeasure E hE J hJ0 hJ1) :=
    isProbabilityMeasure_jumperMarkovMeasure E hE J hJ0 hJ1
  have hg_meas : Measurable (Function.uncurry fun (e : ↥E) (p : ℝ) ↦ g e.1 p) := by
    intro s hs
    have hpre : (Function.uncurry fun (e : ↥E) (p : ℝ) ↦ g e.1 p) ⁻¹' s =
        ⋃ e : ↥E, ({e} : Set ↥E) ×ˢ (g e.1 ⁻¹' s) := by
      ext ⟨e, p⟩; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun e ↦
      MeasurableSet.prod (MeasurableSet.of_discrete) ((hg e.1 e.2).measurable hs)
  have hmix := isTestMartingale_mixtureBettingMartingale
    (μ := jumperMarkovMeasure E hE J hJ0 hJ1) hg_meas (fun e ↦ hg e.1 e.2) hX
  have heq : (fun n ω ↦ jumperMartingale E g J (fun k ↦ X k ω) n) =
      mixtureBettingMartingale (jumperMarkovMeasure E hE J hJ0 hJ1) (fun e : ↥E ↦ g e.1) X := by
    ext n ω
    exact jumperMartingale_eq_mixtureBettingTrajectory E hE hJ0 hJ1 g (fun k ↦ X k ω) n
  rw [heq]
  exact hmix

/-! ### 2. Simple Jumper and standard parameter grids -/

/-- Five-point Simple Jumper grid `ℰ = {-1, -1/2, 0, 1/2, 1}` (`\label{eq:SJ-betting-function}`). -/
@[expose] noncomputable def sjGrid : Finset ℝ :=
  Finset.univ.map ⟨fun i : Fin 5 ↦ ((i : ℝ) - 2) / 2, fun i j h ↦ by
    have hij : (i : ℝ) = (j : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective hij)⟩

/-- `sjGrid` has cardinality `5`. -/
theorem sjGrid_card : sjGrid.card = 5 := by
  simp [sjGrid]

/-- `sjGrid` is nonempty. -/
theorem sjGrid_nonempty : sjGrid.Nonempty :=
  Finset.card_pos.mp (by rw [sjGrid_card]; norm_num)

/-- Membership characterization for `sjGrid`. -/
theorem mem_sjGrid_iff {x : ℝ} :
    x ∈ sjGrid ↔ x = -1 ∨ x = -1 / 2 ∨ x = 0 ∨ x = 1 / 2 ∨ x = 1 := by
  simp only [sjGrid, Finset.mem_map, Finset.mem_univ, true_and]
  rw [Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_succ,
    Fin.exists_fin_succ, Fin.exists_fin_succ]
  simp only [IsEmpty.exists_iff, or_false]
  change ((((0 : Fin 5) : ℝ) - 2) / 2 = x ∨ (((1 : Fin 5) : ℝ) - 2) / 2 = x ∨
    (((2 : Fin 5) : ℝ) - 2) / 2 = x ∨ (((3 : Fin 5) : ℝ) - 2) / 2 = x ∨
    (((4 : Fin 5) : ℝ) - 2) / 2 = x) ↔ _
  norm_num
  constructor <;> rintro (rfl | rfl | rfl | rfl | rfl) <;> simp

/-- Sum expansion over `sjGrid`. -/
theorem sum_sjGrid (h : ℝ → ℝ) :
    ∑ x ∈ sjGrid, h x = h (-1) + h (-1 / 2) + h 0 + h (1 / 2) + h 1 := by
  simp only [sjGrid, Finset.sum_map, Fin.sum_univ_succ, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton]
  change h ((((0 : Fin 5) : ℝ) - 2) / 2) + (h ((((1 : Fin 5) : ℝ) - 2) / 2) +
    (h ((((2 : Fin 5) : ℝ) - 2) / 2) + (h ((((3 : Fin 5) : ℝ) - 2) / 2) +
      h ((((4 : Fin 5) : ℝ) - 2) / 2)))) = _
  norm_num
  ring

/-- Symmetry of `sjGrid` under negation. -/
theorem neg_mem_sjGrid_iff {x : ℝ} : -x ∈ sjGrid ↔ x ∈ sjGrid := by
  simp only [mem_sjGrid_iff]
  constructor
  · rintro (h | h | h | h | h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inl (by linarith)
  · rintro (h | h | h | h | h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inl (by linarith)

/-- Every element of `sjGrid` lies in `[-1, 1]`. -/
theorem sjGrid_subset_Icc : (sjGrid : Set ℝ) ⊆ Set.Icc (-1) 1 := by
  intro x hx
  rcases mem_sjGrid_iff.mp (Finset.mem_coe.mp hx) with rfl | rfl | rfl | rfl | rfl <;>
    constructor <;> norm_num

/-- Standard five-point Legendre grid `ℰ_k = {-1/2, -1/4, 0, 1/4, 1/2}`
(`\label{eq:legendre-betting-function-k1}`, Section 6). -/
@[expose] noncomputable def stdGrid : Finset ℝ :=
  Finset.univ.map ⟨fun i : Fin 5 ↦ ((i : ℝ) - 2) / 4, fun i j h ↦ by
    have hij : (i : ℝ) = (j : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective hij)⟩

/-- `stdGrid` has cardinality `5`. -/
theorem stdGrid_card : stdGrid.card = 5 := by
  simp [stdGrid]

/-- `stdGrid` is nonempty. -/
theorem stdGrid_nonempty : stdGrid.Nonempty :=
  Finset.card_pos.mp (by rw [stdGrid_card]; norm_num)

/-- Membership characterization for `stdGrid`. -/
theorem mem_stdGrid_iff {x : ℝ} :
    x ∈ stdGrid ↔ x = -1 / 2 ∨ x = -1 / 4 ∨ x = 0 ∨ x = 1 / 4 ∨ x = 1 / 2 := by
  simp only [stdGrid, Finset.mem_map, Finset.mem_univ, true_and]
  rw [Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_succ,
    Fin.exists_fin_succ, Fin.exists_fin_succ]
  simp only [IsEmpty.exists_iff, or_false]
  change ((((0 : Fin 5) : ℝ) - 2) / 4 = x ∨ (((1 : Fin 5) : ℝ) - 2) / 4 = x ∨
    (((2 : Fin 5) : ℝ) - 2) / 4 = x ∨ (((3 : Fin 5) : ℝ) - 2) / 4 = x ∨
    (((4 : Fin 5) : ℝ) - 2) / 4 = x) ↔ _
  norm_num
  constructor <;> rintro (rfl | rfl | rfl | rfl | rfl) <;> simp

/-- Sum expansion over `stdGrid`. -/
theorem sum_stdGrid (h : ℝ → ℝ) :
    ∑ x ∈ stdGrid, h x = h (-1 / 2) + h (-1 / 4) + h 0 + h (1 / 4) + h (1 / 2) := by
  simp only [stdGrid, Finset.sum_map, Fin.sum_univ_succ, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton]
  change h ((((0 : Fin 5) : ℝ) - 2) / 4) + (h ((((1 : Fin 5) : ℝ) - 2) / 4) +
    (h ((((2 : Fin 5) : ℝ) - 2) / 4) + (h ((((3 : Fin 5) : ℝ) - 2) / 4) +
      h ((((4 : Fin 5) : ℝ) - 2) / 4)))) = _
  norm_num
  ring

/-- `0` belongs to `stdGrid`. -/
theorem zero_mem_stdGrid : (0 : ℝ) ∈ stdGrid :=
  mem_stdGrid_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))

/-- Symmetry of `stdGrid` under negation. -/
theorem neg_mem_stdGrid_iff {ε : ℝ} : -ε ∈ stdGrid ↔ ε ∈ stdGrid := by
  simp only [mem_stdGrid_iff]
  constructor
  · rintro (h | h | h | h | h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inl (by linarith)
  · rintro (h | h | h | h | h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inl (by linarith)

/-- Every element of `stdGrid` lies in `[-1/2, 1/2]`. -/
theorem stdGrid_subset_Icc_half : (stdGrid : Set ℝ) ⊆ Set.Icc (-1 / 2) (1 / 2) := by
  intro x hx
  rcases mem_stdGrid_iff.mp (Finset.mem_coe.mp hx) with rfl | rfl | rfl | rfl | rfl <;>
    constructor <;> norm_num

/-- Every element of `stdGrid` lies in `[-1, 1]`. -/
theorem stdGrid_subset_Icc : (stdGrid : Set ℝ) ⊆ Set.Icc (-1) 1 := by
  intro x hx
  have h := stdGrid_subset_Icc_half hx
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Simple Jumper linear betting function `f_{\tilde ε}(p) = 1 + \tilde ε (p - 1/2)`
(`\label{eq:SJ-betting-function}`). -/
@[expose] noncomputable def sjBettingFun (εtilde p : ℝ) : ℝ :=
  1 + εtilde * (p - 1 / 2)

/-- Definitional expansion of `sjBettingFun`. -/
theorem sjBettingFun_def (εtilde : ℝ) :
    sjBettingFun εtilde = fun p ↦ 1 + εtilde * (p - 1 / 2) :=
  rfl

/-- Pointwise evaluation of `sjBettingFun`. -/
@[simp]
theorem sjBettingFun_apply (εtilde p : ℝ) :
    sjBettingFun εtilde p = 1 + εtilde * (p - 1 / 2) :=
  rfl

/-- `sjBettingFun εtilde` is a valid betting function whenever `εtilde ∈ [-2, 2]`. -/
theorem isBettingFunction_sjBettingFun {εtilde : ℝ} (hε : εtilde ∈ Set.Icc (-2 : ℝ) 2) :
    IsBettingFunction (sjBettingFun εtilde) := by
  refine ⟨measurable_const.add (measurable_const.mul (measurable_id.sub measurable_const)),
    fun p hp ↦ ?_,
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
      |>.intervalIntegrable 0 1, ?_⟩
  · simp only [sjBettingFun_apply]
    nlinarith [hp.1, hp.2, hε.1, hε.2]
  · simp only [sjBettingFun_apply]
    have hsub : (∫ p in (0 : ℝ)..1, (p - 1 / 2)) =
        (∫ p in (0 : ℝ)..1, p) - ∫ _ in (0 : ℝ)..1, (1 / 2 : ℝ) :=
      intervalIntegral.integral_sub (continuous_id.intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_add (f := fun _ : ℝ ↦ (1 : ℝ))
      (g := fun p : ℝ ↦ εtilde * (p - 1 / 2))
      (continuous_const.intervalIntegrable 0 1)
      ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, hsub]
    simp

/-- Every point of `sjGrid` induces a valid Simple Jumper betting function. -/
theorem isBettingFunction_sjBettingFun_of_mem_sjGrid {εtilde : ℝ} (hε : εtilde ∈ sjGrid) :
    IsBettingFunction (sjBettingFun εtilde) := by
  have h := sjGrid_subset_Icc (Finset.mem_coe.mpr hε)
  exact isBettingFunction_sjBettingFun ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Simple Jumper martingale trajectory (`\label{alg:SJ}`). -/
@[expose] noncomputable def sjMartingale (E : Finset ℝ) (J : ℝ) (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  jumperMartingale E sjBettingFun J p n

/-- Definitional expansion of `sjMartingale`. -/
theorem sjMartingale_def (E : Finset ℝ) (J : ℝ) (p : ℕ → ℝ) :
    sjMartingale E J p = jumperMartingale E sjBettingFun J p :=
  rfl

/-- Pointwise evaluation of `sjMartingale`. -/
@[simp]
theorem sjMartingale_apply (E : Finset ℝ) (J : ℝ) (p : ℕ → ℝ) (n : ℕ) :
    sjMartingale E J p n = jumperMartingale E sjBettingFun J p n :=
  rfl

/-- The Simple Jumper martingale on `sjGrid` with `J ∈ [0, 1]` is a conformal test martingale. -/
theorem isTestMartingale_sjMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {J : ℝ} (hJ0 : 0 ≤ J) (hJ1 : J ≤ 1)
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    (hX : IsIIDUniformUnit X ℱ P) :
    ProbabilityTheory.IsTestMartingale
      (fun n ω ↦ sjMartingale sjGrid J (fun k ↦ X k ω) n) ℱ P :=
  isTestMartingale_jumperMartingale sjGrid_nonempty
    (fun _ hε ↦ isBettingFunction_sjBettingFun_of_mem_sjGrid hε) hJ0 hJ1 hX

end Papers.arxiv_2606_20859

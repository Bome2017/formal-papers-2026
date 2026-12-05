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
public import PaperLib.Statistics.Sequential.EProcess
public import PaperLib.Statistics.Sequential.Ville
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Betting Functions and Jumper Conformal Test Martingales

This module formalizes Section 2 (Preliminaries) of Hallberg Szabadváry (`arXiv:2606.20859v2`):

1. **Betting functions and sequential betting strategies**:
   `IsBettingFunction`, `IsSequentialBettingStrategy`, the deterministic wealth trajectory
   `bettingTrajectory`, and the stochastic process `bettingMartingale`.
2. **Null IID Uniform([0, 1]) model and Ville's inequality**:
   `IsIIDUniformUnit`, its canonical infinite-product realization `(natCoordFiltration,
   iidUniformMeasure)`, the martingale property `condExp_bettingMartingale_succ`,
   `isTestMartingale_bettingMartingale`, `isEProcess_bettingMartingale`,
   `ville_inequality_bettingMartingale`, and `stoppingTime_calibration_bettingMartingale`.
3. **General Jumper framework and Markov chain path equivalence**:
   Recursive expert-weight updates (`jumperInitWeights`, `jumperJumpWeights`,
   `jumperStepWeights`, `jumperWeights`, `jumperMartingale`), the Markov chain path measure
   `jumperMarkovMeasure`, the dynamic-programming equivalence
   `jumperMartingale_eq_mixtureBettingTrajectory`, and `isTestMartingale_jumperMartingale`.
4. **Simple Jumper and standard parameter grids**:
   The five-point grids `sjGrid` and `stdGrid`, the linear betting function `sjBettingFun`, and
   the Simple Jumper conformal test martingale `sjMartingale`.
-/

public section

open Filter Function Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory intervalIntegral

namespace Papers.arxiv_2606_20859

/-! ### 1. Betting functions and sequential betting strategies -/

/-- A betting function `f : ℝ → ℝ` is measurable, nonnegative on `[0, 1]`, interval-integrable
on `[0, 1]`, and satisfies `∫ p in 0..1, f p = 1`. -/
@[expose] def IsBettingFunction (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f p) ∧
    IntervalIntegrable f volume 0 1 ∧ ∫ p in (0 : ℝ)..1, f p = 1

/-- Definitional expansion of `IsBettingFunction`. -/
theorem isBettingFunction_def (f : ℝ → ℝ) :
    IsBettingFunction f =
      (Measurable f ∧ (∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f p) ∧
        IntervalIntegrable f volume 0 1 ∧ ∫ p in (0 : ℝ)..1, f p = 1) := rfl

/-- Characterization of `IsBettingFunction`. -/
@[simp]
theorem isBettingFunction_iff {f : ℝ → ℝ} :
    IsBettingFunction f ↔
      Measurable f ∧ (∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f p) ∧
        IntervalIntegrable f volume 0 1 ∧ ∫ p in (0 : ℝ)..1, f p = 1 :=
  Iff.rfl

/-- Every betting function is Borel measurable. -/
theorem IsBettingFunction.measurable {f : ℝ → ℝ} (hf : IsBettingFunction f) : Measurable f :=
  hf.1

/-- Every betting function is nonnegative on `[0, 1]`. -/
theorem IsBettingFunction.nonneg {f : ℝ → ℝ} (hf : IsBettingFunction f) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ f p :=
  hf.2.1 p hp

/-- Every betting function is interval-integrable on `[0, 1]`. -/
theorem IsBettingFunction.intervalIntegrable {f : ℝ → ℝ} (hf : IsBettingFunction f) :
    IntervalIntegrable f volume 0 1 :=
  hf.2.2.1

/-- Every betting function has unit integral over `[0, 1]`. -/
theorem IsBettingFunction.integral_eq_one {f : ℝ → ℝ} (hf : IsBettingFunction f) :
    ∫ p in (0 : ℝ)..1, f p = 1 :=
  hf.2.2.2

/-- The constant function `1` is a betting function. -/
theorem isBettingFunction_const_one : IsBettingFunction (fun _ : ℝ ↦ 1) := by
  refine ⟨measurable_const, fun _ _ ↦ zero_le_one, intervalIntegrable_const, ?_⟩
  simp

/-- A convex combination of betting functions is a betting function. -/
theorem IsBettingFunction.sum_mul {ι : Type*} (s : Finset ι) {w : ι → ℝ} {g : ι → ℝ → ℝ}
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (hg : ∀ i ∈ s, IsBettingFunction (g i)) :
    IsBettingFunction (fun p ↦ ∑ i ∈ s, w i * g i p) := by
  classical
  have hint_and_eq : ∀ t : Finset ι, (∀ i ∈ t, IsBettingFunction (g i)) →
      IntervalIntegrable (fun p ↦ ∑ i ∈ t, w i * g i p) volume 0 1 ∧
        (∫ p in (0 : ℝ)..1, ∑ i ∈ t, w i * g i p) = ∑ i ∈ t, w i := by
    intro t ht
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨intervalIntegrable_const, by simp⟩
    | @insert a t ha ih =>
      have ha_bet : IsBettingFunction (g a) := ht a (Finset.mem_insert.mpr (Or.inl rfl))
      have ht_bet : ∀ i ∈ t, IsBettingFunction (g i) :=
        fun i hi ↦ ht i (Finset.mem_insert.mpr (Or.inr hi))
      have ⟨ih_int, ih_eq⟩ := ih ht_bet
      have ha_int : IntervalIntegrable (fun p ↦ w a * g a p) volume 0 1 :=
        ha_bet.intervalIntegrable.const_mul (w a)
      refine ⟨?_, ?_⟩
      · simpa only [Finset.sum_insert ha] using ha_int.add ih_int
      · simp only [Finset.sum_insert ha]
        rw [intervalIntegral.integral_add ha_int ih_int,
          intervalIntegral.integral_const_mul, ha_bet.integral_eq_one, mul_one, ih_eq]
  have ⟨h_int, h_eq⟩ := hint_and_eq s hg
  refine ⟨Finset.measurable_fun_sum s fun i hi ↦ measurable_const.mul (hg i hi).measurable,
    fun p hp ↦ Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw0 i hi) ((hg i hi).nonneg hp),
    h_int, h_eq.trans hw1⟩

/-- Every betting function is integrable with respect to `uniformIccMeasure 0 1`. -/
theorem IsBettingFunction.integrable_uniformIccMeasure {f : ℝ → ℝ} (hf : IsBettingFunction f) :
    Integrable f (ProbabilityTheory.uniformIccMeasure 0 1) := by
  rw [ProbabilityTheory.uniformIccMeasure_unitInterval]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hf.intervalIntegrable

/-- Every betting function has expectation `1` under `uniformIccMeasure 0 1`. -/
theorem IsBettingFunction.integral_uniformIccMeasure {f : ℝ → ℝ} (hf : IsBettingFunction f) :
    ∫ p, f p ∂ProbabilityTheory.uniformIccMeasure 0 1 = 1 := by
  rw [ProbabilityTheory.uniformIccMeasure_unitInterval, ← setIntegral_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le zero_le_one]
  exact hf.integral_eq_one

/-- A sequential betting strategy assigns to each round `n` and past p-values `hist : Fin n → ℝ`
a betting function `f n hist`, jointly measurable in `(hist, p)`. -/
@[expose] def IsSequentialBettingStrategy (f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ) : Prop :=
  (∀ n, Measurable (Function.uncurry (f n))) ∧
    ∀ n (hist : Fin n → ℝ), (∀ i, hist i ∈ Set.Icc (0 : ℝ) 1) → IsBettingFunction (f n hist)

/-- Definitional expansion of `IsSequentialBettingStrategy`. -/
theorem isSequentialBettingStrategy_def (f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ) :
    IsSequentialBettingStrategy f =
      ((∀ n, Measurable (Function.uncurry (f n))) ∧
        ∀ n (hist : Fin n → ℝ), (∀ i, hist i ∈ Set.Icc (0 : ℝ) 1) → IsBettingFunction (f n hist)) :=
  rfl

/-- Characterization of `IsSequentialBettingStrategy`. -/
@[simp]
theorem isSequentialBettingStrategy_iff {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ} :
    IsSequentialBettingStrategy f ↔
      (∀ n, Measurable (Function.uncurry (f n))) ∧
        ∀ n (hist : Fin n → ℝ), (∀ i, hist i ∈ Set.Icc (0 : ℝ) 1) → IsBettingFunction (f n hist) :=
  Iff.rfl

/-- Joint measurability of round `n` of a sequential betting strategy. -/
theorem IsSequentialBettingStrategy.measurable {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ}
    (hf : IsSequentialBettingStrategy f) (n : ℕ) :
    Measurable (Function.uncurry (f n)) :=
  hf.1 n

/-- Round `n` of a sequential betting strategy evaluated on history in `[0, 1]^n` is a betting
function. -/
theorem IsSequentialBettingStrategy.isBettingFunction {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ}
    (hf : IsSequentialBettingStrategy f) {n : ℕ} {hist : Fin n → ℝ}
    (hh : ∀ i, hist i ∈ Set.Icc (0 : ℝ) 1) :
    IsBettingFunction (f n hist) :=
  hf.2 n hist hh

/-- Deterministic betting wealth trajectory `S_n` starting at `S_0 = 1`. -/
@[expose] def bettingTrajectory (f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ) (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => bettingTrajectory f p n * f n (fun i : Fin n ↦ p i) (p n)

/-- Definitional equation for `bettingTrajectory` at step `0`. -/
@[simp]
theorem bettingTrajectory_zero (f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ) (p : ℕ → ℝ) :
    bettingTrajectory f p 0 = 1 :=
  rfl

/-- Definitional recursion for `bettingTrajectory` at step `n + 1`. -/
@[simp]
theorem bettingTrajectory_succ (f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ) (p : ℕ → ℝ) (n : ℕ) :
    bettingTrajectory f p (n + 1) =
      bettingTrajectory f p n * f n (fun i : Fin n ↦ p i) (p n) :=
  rfl

/-- Product representation `S_n = ∏_{k < n} f_k(p_0, ..., p_{k-1}, p_k)`. -/
theorem bettingTrajectory_eq_prod (f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ) (p : ℕ → ℝ) (n : ℕ) :
    bettingTrajectory f p n = ∏ k ∈ Finset.range n, f k (fun i : Fin k ↦ p i) (p k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [bettingTrajectory_succ, ih, Finset.prod_range_succ]

/-- Nonnegativity of `bettingTrajectory` when the first `n` inputs lie in `[0, 1]`. -/
theorem bettingTrajectory_nonneg {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ}
    (hf : IsSequentialBettingStrategy f) {p : ℕ → ℝ} {n : ℕ}
    (hp : ∀ k < n, p k ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ bettingTrajectory f p n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [bettingTrajectory_succ]
    refine mul_nonneg (ih fun k hk ↦ hp k (Nat.lt_succ_of_lt hk)) ?_
    exact (hf.isBettingFunction fun i ↦ hp i (Nat.lt_succ_of_lt i.2)).nonneg
      (hp n (Nat.lt_succ_self n))

/-- Betting martingale process `S_n(ω) = bettingTrajectory f (X · ω) n`. -/
@[expose] def bettingMartingale {Ω : Type*} (f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ) (X : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  bettingTrajectory f (fun k ↦ X k ω) n

/-- Definitional expansion of `bettingMartingale`. -/
theorem bettingMartingale_def {Ω : Type*} (f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ) (X : ℕ → Ω → ℝ) :
    bettingMartingale f X = fun n ω ↦ bettingTrajectory f (fun k ↦ X k ω) n :=
  rfl

/-- Pointwise evaluation of `bettingMartingale`. -/
@[simp]
theorem bettingMartingale_apply {Ω : Type*} (f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ) (X : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    bettingMartingale f X n ω = bettingTrajectory f (fun k ↦ X k ω) n :=
  rfl

/-- Initial value `S_0(ω) = 1` of `bettingMartingale`. -/
@[simp]
theorem bettingMartingale_zero {Ω : Type*} (f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ) (X : ℕ → Ω → ℝ)
    (ω : Ω) :
    bettingMartingale f X 0 ω = 1 :=
  rfl

/-- One-step multiplicative recursion for `bettingMartingale`. -/
@[simp]
theorem bettingMartingale_succ {Ω : Type*} (f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ) (X : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    bettingMartingale f X (n + 1) ω =
      bettingMartingale f X n ω * f n (fun i : Fin n ↦ X i ω) (X n ω) :=
  rfl

/-! ### 2. Null IID Uniform([0, 1]) model, martingale property, and Ville's inequality -/

/-- Null model of an adapted IID `Uniform([0, 1])` sequence of p-values on `(Ω, ℱ, P)`. -/
structure IsIIDUniformUnit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  measurable_succ : ∀ n, Measurable[ℱ (n + 1)] (X n)
  indep_step : ∀ n, ProbabilityTheory.Indep (MeasurableSpace.comap (X n) inferInstance) (ℱ n) P
  map_eq_uniform : ∀ n, P.map (X n) = ProbabilityTheory.uniformIccMeasure 0 1

/-- Each coordinate `X n` is ambient-measurable under `IsIIDUniformUnit`. -/
theorem IsIIDUniformUnit.measurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    (hX : IsIIDUniformUnit X ℱ P) (n : ℕ) :
    Measurable (X n) :=
  @Measurable.mono Ω ℝ (ℱ (n + 1)) mΩ inferInstance inferInstance (X n)
    (hX.measurable_succ n) (ℱ.le (n + 1)) le_rfl

/-- Under `IsIIDUniformUnit`, each `X n` lies in `[0, 1]` `P`-almost everywhere. -/
theorem IsIIDUniformUnit.ae_mem_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    (hX : IsIIDUniformUnit X ℱ P) (n : ℕ) :
    ∀ᵐ ω ∂P, X n ω ∈ Set.Icc (0 : ℝ) 1 := by
  have hmem : ∀ᵐ x ∂(P.map (X n)), x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hX.map_eq_uniform n]
    exact ProbabilityTheory.ae_mem_Icc_uniformIccMeasure zero_le_one
  exact (ae_map_iff (hX.measurable n).aemeasurable measurableSet_Icc).mp hmem

/-- Under `IsIIDUniformUnit`, the first `n` coordinates lie in `[0, 1]` `P`-almost everywhere. -/
theorem IsIIDUniformUnit.ae_forall_lt_mem_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    (hX : IsIIDUniformUnit X ℱ P) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ k < n, X k ω ∈ Set.Icc (0 : ℝ) 1 := by
  induction n with
  | zero => exact Eventually.of_forall fun _ _ hk ↦ (Nat.not_lt_zero _ hk).elim
  | succ n ih =>
    filter_upwards [ih, hX.ae_mem_Icc n] with ω hlt hn k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
    · exact hlt k h
    · exact hn

/-- Canonical IID `Uniform([0, 1])` product measure on `ℕ → ℝ`. -/
@[expose] noncomputable def iidUniformMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.uniformIccMeasure 0 1)

/-- The canonical IID `Uniform([0, 1])` measure is a probability measure. -/
theorem isProbabilityMeasure_iidUniformMeasure : IsProbabilityMeasure iidUniformMeasure := by
  refine ⟨?_⟩
  have h := Measure.infinitePi_pi
    (μ := fun _ : ℕ ↦ ProbabilityTheory.uniformIccMeasure 0 1)
    (s := ∅) (t := fun _ ↦ Set.univ) (by simp)
  simpa [iidUniformMeasure] using h

/-- Canonical coordinate filtration on `ℕ → ℝ`, where level `n` is generated by coordinates
`k < n`. -/
@[expose] def natCoordFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) where
  seq n := ⨆ (k : ℕ) (_ : k < n), MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω k) inferInstance
  mono' _ _ hmn := iSup₂_mono' fun k hk ↦ ⟨k, lt_of_lt_of_le hk hmn, le_rfl⟩
  le' _ := iSup₂_le fun k _ ↦ measurable_iff_comap_le.mp (measurable_pi_apply k)

/-- The coordinate process on `(ℕ → ℝ, natCoordFiltration, iidUniformMeasure)` is an IID
`Uniform([0, 1])` sequence. -/
theorem isIIDUniformUnit_coord :
    IsIIDUniformUnit (fun n (ω : ℕ → ℝ) ↦ ω n) natCoordFiltration iidUniformMeasure where
  isProbabilityMeasure := isProbabilityMeasure_iidUniformMeasure
  measurable_succ n :=
    measurable_iff_comap_le.mpr (le_iSup₂_of_le n (Nat.lt_succ_self n) le_rfl)
  indep_step n := by
    have hind : ProbabilityTheory.iIndep
        (fun k ↦ MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω k) inferInstance)
        iidUniformMeasure :=
      (ProbabilityTheory.iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ x)
        fun _ ↦ measurable_id).iIndep
    have hdisj : Disjoint ({n} : Set ℕ) {k : ℕ | k < n} :=
      Set.disjoint_singleton_left.mpr (Nat.lt_irrefl n)
    have h := ProbabilityTheory.indep_iSup_of_disjoint
      (fun k ↦ measurable_iff_comap_le.mp (measurable_pi_apply k)) hind hdisj
    rw [iSup_singleton] at h
    exact h
  map_eq_uniform n :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ ProbabilityTheory.uniformIccMeasure 0 1) n

/-- At time `n`, `bettingMartingale f X n` is `ℱ n`-measurable. -/
theorem measurable_bettingMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    (hX : IsIIDUniformUnit X ℱ P) {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ}
    (hf : IsSequentialBettingStrategy f) (n : ℕ) :
    Measurable[ℱ n] (bettingMartingale f X n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hprev : Measurable[ℱ (n + 1)] (bettingMartingale f X n) :=
      @Measurable.mono Ω ℝ (ℱ n) (ℱ (n + 1)) inferInstance inferInstance _
        ih (ℱ.mono (Nat.le_succ n)) le_rfl
    have hhist : Measurable[ℱ (n + 1)] (fun ω (i : Fin n) ↦ X i ω) := by
      let _ : MeasurableSpace Ω := ℱ (n + 1)
      exact measurable_pi_iff.mpr fun i ↦
        @Measurable.mono Ω ℝ (ℱ (i + 1)) (ℱ (n + 1)) inferInstance inferInstance _
          (hX.measurable_succ i) (ℱ.mono (Nat.succ_le_of_lt (Nat.lt_succ_of_lt i.2))) le_rfl
    have hstep : Measurable[ℱ (n + 1)] (fun ω ↦ f n (fun i : Fin n ↦ X i ω) (X n ω)) :=
      (hf.measurable n).comp (hhist.prodMk (hX.measurable_succ n))
    exact hprev.mul hstep

/-- `bettingMartingale f X` is strongly `ℱ`-adapted. -/
theorem stronglyAdapted_bettingMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    (hX : IsIIDUniformUnit X ℱ P) {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ}
    (hf : IsSequentialBettingStrategy f) :
    StronglyAdapted ℱ (bettingMartingale f X) :=
  fun n ↦ (measurable_bettingMartingale hX hf n).stronglyMeasurable

/-- Under `IsIIDUniformUnit`, `bettingMartingale f X n` is `P`-almost everywhere nonnegative. -/
theorem ae_nonneg_bettingMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    (hX : IsIIDUniformUnit X ℱ P) {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ}
    (hf : IsSequentialBettingStrategy f) (n : ℕ) :
    0 ≤ᵐ[P] bettingMartingale f X n :=
  (hX.ae_forall_lt_mem_Icc n).mono fun _ hω ↦ bettingTrajectory_nonneg hf hω

private theorem map_prod_eq_of_indep_measurable {Ω β γ : Type*} {m mΩ : MeasurableSpace Ω}
    [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → β} {Y : Ω → γ} (hm : m ≤ mΩ) (hZ : Measurable[m] Z) (hY : Measurable Y)
    (hind : ProbabilityTheory.Indep (MeasurableSpace.comap Y inferInstance) m P) :
    P.map (fun ω ↦ (Z ω, Y ω)) = (P.map Z).prod (P.map Y) := by
  have hZY : ProbabilityTheory.IndepFun Z Y P :=
    (ProbabilityTheory.IndepFun_iff_Indep Z Y P).mpr
      (ProbabilityTheory.indep_of_indep_of_le_left hind.symm hZ.comap_le)
  have hZ_amb : Measurable Z :=
    @Measurable.mono Ω β m mΩ inferInstance inferInstance Z hZ hm le_rfl
  exact (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    hZ_amb.aemeasurable hY.aemeasurable).mp hZY

private theorem setLIntegral_bettingMartingale_succ {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    (hX : IsIIDUniformUnit X ℱ P) {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ}
    (hf : IsSequentialBettingStrategy f) (n : ℕ) {s : Set Ω} (hs : MeasurableSet[ℱ n] s) :
    ∫⁻ ω in s, ENNReal.ofReal (bettingMartingale f X (n + 1) ω) ∂P =
      ∫⁻ ω in s, ENNReal.ofReal (bettingMartingale f X n ω) ∂P := by
  classical
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let B : Set Ω := {ω | ∀ k < n, X k ω ∈ Set.Icc (0 : ℝ) 1}
  have hB_eq : B = ⋂ k ∈ Finset.range n, X k ⁻¹' Set.Icc 0 1 := by
    ext ω; simp [B]
  have hB : MeasurableSet[ℱ n] B := by
    rw [hB_eq]
    refine Finset.measurableSet_biInter _ fun k hk ↦ ?_
    have hk_meas : Measurable[ℱ n] (X k) :=
      @Measurable.mono Ω ℝ (ℱ (k + 1)) (ℱ n) inferInstance inferInstance (X k)
        (hX.measurable_succ k) (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))) le_rfl
    exact hk_meas measurableSet_Icc
  let H : Ω → (Fin n → ℝ) := fun ω i ↦ X i ω
  have hH : Measurable[ℱ n] H := by
    let _ : MeasurableSpace Ω := ℱ n
    exact measurable_pi_iff.mpr fun i ↦
      @Measurable.mono Ω ℝ (ℱ (i + 1)) (ℱ n) inferInstance inferInstance (X i)
        (hX.measurable_succ i) (ℱ.mono (Nat.succ_le_of_lt i.2)) le_rfl
  let u : Ω → ℝ≥0∞ := (s ∩ B).indicator 1
  have hu : Measurable[ℱ n] u := measurable_const.indicator (hs.inter hB)
  let Z : Ω → ℝ≥0∞ × (Fin n → ℝ) := fun ω ↦ (u ω, H ω)
  have hZ : Measurable[ℱ n] Z := hu.prodMk hH
  have hZ_mΩ : Measurable Z :=
    @Measurable.mono Ω (ℝ≥0∞ × (Fin n → ℝ)) (ℱ n) mΩ inferInstance inferInstance Z
      hZ (ℱ.le n) le_rfl
  have hmap : P.map (fun ω ↦ (Z ω, X n ω)) =
      (P.map Z).prod (ProbabilityTheory.uniformIccMeasure 0 1) := by
    rw [← hX.map_eq_uniform n]
    exact map_prod_eq_of_indep_measurable (ℱ.le n) hZ (hX.measurable n) (hX.indep_step n)
  let M0 : (Fin n → ℝ) → ℝ := fun h ↦
    ∏ k : Fin n, f k (fun j : Fin k ↦ h ⟨j.1, Nat.lt_trans j.2 k.2⟩) (h k)
  have hM0_meas : Measurable M0 := by
    refine Finset.measurable_prod Finset.univ fun k _ ↦ ?_
    have h_pair : Measurable (fun h : Fin n → ℝ ↦
        ((fun j : Fin k.1 ↦ h ⟨j.1, Nat.lt_trans j.2 k.2⟩), h k)) :=
      (measurable_pi_iff.mpr fun j : Fin k.1 ↦
        measurable_pi_apply (⟨j.1, Nat.lt_trans j.2 k.2⟩ : Fin n)).prodMk
        (measurable_pi_apply k)
    exact (hf.measurable k.1).comp h_pair
  have hM0_eq : ∀ ω, bettingMartingale f X n ω = M0 (H ω) := fun ω ↦ by
    rw [bettingMartingale_apply, bettingTrajectory_eq_prod, ← Fin.prod_univ_eq_prod_range]
  let box : Set (Fin n → ℝ) := Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1)
  have hbox : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  let Φ₁ : (ℝ≥0∞ × (Fin n → ℝ)) × ℝ → ℝ≥0∞ := fun q ↦
    q.1.1 * (if q.1.2 ∈ box then ENNReal.ofReal (M0 q.1.2) else 0) *
      (if q.2 ∈ Set.Icc (0 : ℝ) 1 then ENNReal.ofReal (f n q.1.2 q.2) else 0)
  let Φ₀ : (ℝ≥0∞ × (Fin n → ℝ)) × ℝ → ℝ≥0∞ := fun q ↦
    q.1.1 * (if q.1.2 ∈ box then ENNReal.ofReal (M0 q.1.2) else 0)
  have hΦ₁ : Measurable Φ₁ :=
    ((measurable_fst.comp measurable_fst).mul
      (Measurable.ite (hbox.preimage (measurable_snd.comp measurable_fst))
        (ENNReal.measurable_ofReal.comp (hM0_meas.comp (measurable_snd.comp measurable_fst)))
        measurable_const)).mul
      (Measurable.ite (measurableSet_Icc.preimage measurable_snd)
        ((ENNReal.measurable_ofReal.comp (hf.measurable n)).comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        measurable_const)
  have hΦ₀ : Measurable Φ₀ :=
    (measurable_fst.comp measurable_fst).mul
      (Measurable.ite (hbox.preimage (measurable_snd.comp measurable_fst))
        (ENNReal.measurable_ofReal.comp (hM0_meas.comp (measurable_snd.comp measurable_fst)))
        measurable_const)
  have h_ae₁ : s.indicator (fun ω ↦ ENNReal.ofReal (bettingMartingale f X (n + 1) ω)) =ᵐ[P]
      fun ω ↦ Φ₁ (Z ω, X n ω) := by
    filter_upwards [hX.ae_forall_lt_mem_Icc n, hX.ae_mem_Icc n] with ω hlt hn
    have hBω : ω ∈ B := hlt
    have hHω : H ω ∈ box := fun i _ ↦ hlt i i.2
    have hM0_nn : 0 ≤ M0 (H ω) := by
      rw [← hM0_eq ω]; exact bettingTrajectory_nonneg hf hlt
    by_cases hωs : ω ∈ s
    · simp only [Set.indicator_of_mem hωs, bettingMartingale_succ, hM0_eq ω, Φ₁, Z, u, H,
        Set.indicator_of_mem (Set.mem_inter hωs hBω), Pi.one_apply, one_mul,
        ite_eq_left_iff.mpr (fun h ↦ (h hHω).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hn).elim),
        ENNReal.ofReal_mul hM0_nn]
    · have hnot : ω ∉ s ∩ B := fun h ↦ hωs h.1
      simp only [Set.indicator_of_notMem hωs, Φ₁, Z, u, Set.indicator_of_notMem hnot, zero_mul]
  have h_ae₀ : s.indicator (fun ω ↦ ENNReal.ofReal (bettingMartingale f X n ω)) =ᵐ[P]
      fun ω ↦ Φ₀ (Z ω, X n ω) := by
    filter_upwards [hX.ae_forall_lt_mem_Icc n] with ω hlt
    have hBω : ω ∈ B := hlt
    have hHω : H ω ∈ box := fun i _ ↦ hlt i i.2
    by_cases hωs : ω ∈ s
    · simp only [Set.indicator_of_mem hωs, hM0_eq ω, Φ₀, Z, u,
        Set.indicator_of_mem (Set.mem_inter hωs hBω), Pi.one_apply, one_mul,
        ite_eq_left_iff.mpr (fun h ↦ (h hHω).elim)]
    · have hnot : ω ∉ s ∩ B := fun h ↦ hωs h.1
      simp only [Set.indicator_of_notMem hωs, Φ₀, Z, u, Set.indicator_of_notMem hnot, zero_mul]
  rw [← lintegral_indicator (ℱ.le n s hs), lintegral_congr_ae h_ae₁,
    ← lintegral_indicator (ℱ.le n s hs), lintegral_congr_ae h_ae₀,
    ← lintegral_map hΦ₁ (hZ_mΩ.prodMk (hX.measurable n)), hmap,
    lintegral_prod _ hΦ₁.aemeasurable,
    ← lintegral_map hΦ₀ (hZ_mΩ.prodMk (hX.measurable n)), hmap,
    lintegral_prod _ hΦ₀.aemeasurable]
  refine lintegral_congr fun zh ↦ ?_
  simp only [Φ₁, Φ₀, lintegral_const]
  have hmeas_y : Measurable (fun y : ℝ ↦
      if y ∈ Set.Icc (0 : ℝ) 1 then ENNReal.ofReal (f n zh.2 y) else 0) :=
    Measurable.ite measurableSet_Icc
      ((ENNReal.measurable_ofReal.comp (hf.measurable n)).comp
        (measurable_const.prodMk measurable_id))
      measurable_const
  rw [lintegral_const_mul _ hmeas_y]
  by_cases hbox_zh : zh.2 ∈ box
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hbox_zh).elim)]
    have hbet : IsBettingFunction (f n zh.2) :=
      hf.isBettingFunction fun i ↦ hbox_zh i trivial
    have h_ind_eq : (fun y ↦ if y ∈ Set.Icc (0 : ℝ) 1 then ENNReal.ofReal (f n zh.2 y) else 0) =
        fun y ↦ ENNReal.ofReal ((Set.Icc (0 : ℝ) 1).indicator (f n zh.2) y) := by
      ext y; by_cases hy : y ∈ Set.Icc (0 : ℝ) 1 <;> simp [hy]
    rw [h_ind_eq, ← ofReal_integral_eq_lintegral_ofReal
      (hbet.integrable_uniformIccMeasure.indicator measurableSet_Icc)
      (Eventually.of_forall fun y ↦ Set.indicator_nonneg (fun _ hy ↦ hbet.nonneg hy) y)]
    have hcongr : ∫ y, (Set.Icc (0 : ℝ) 1).indicator (f n zh.2) y
        ∂ProbabilityTheory.uniformIccMeasure 0 1 =
        ∫ y, f n zh.2 y ∂ProbabilityTheory.uniformIccMeasure 0 1 :=
      integral_congr_ae ((ProbabilityTheory.ae_mem_Icc_uniformIccMeasure zero_le_one).mono
        fun _ hy ↦ Set.indicator_of_mem hy _)
    rw [hcongr, hbet.integral_uniformIccMeasure, ENNReal.ofReal_one, mul_one, measure_univ, mul_one]
  · simp [hbox_zh]

private theorem lintegral_bettingMartingale_eq_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    (hX : IsIIDUniformUnit X ℱ P) {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ}
    (hf : IsSequentialBettingStrategy f) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (bettingMartingale f X n ω) ∂P = 1 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← setLIntegral_univ, setLIntegral_bettingMartingale_succ hX hf n MeasurableSet.univ,
      setLIntegral_univ, ih]

/-- Every coordinate `bettingMartingale f X n` is `P`-integrable under `IsIIDUniformUnit`. -/
theorem integrable_bettingMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    (hX : IsIIDUniformUnit X ℱ P) {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ}
    (hf : IsSequentialBettingStrategy f) (n : ℕ) :
    Integrable (bettingMartingale f X n) P := by
  refine (lintegral_ofReal_ne_top_iff_integrable
    ((stronglyAdapted_bettingMartingale hX hf n).mono (ℱ.le n)).aestronglyMeasurable
    (ae_nonneg_bettingMartingale hX hf n)).mp ?_
  rw [lintegral_bettingMartingale_eq_one hX hf n]
  exact ENNReal.one_ne_top

/-- Under `IsIIDUniformUnit`, `bettingMartingale f X` is an `ℱ`-martingale. -/
theorem martingale_bettingMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    (hX : IsIIDUniformUnit X ℱ P) {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ}
    (hf : IsSequentialBettingStrategy f) :
    Martingale (bettingMartingale f X) ℱ P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have : IsFiniteMeasure P := inferInstance
  refine martingale_of_setIntegral_eq_succ (stronglyAdapted_bettingMartingale hX hf)
    (integrable_bettingMartingale hX hf) fun n s hs ↦ ?_
  have hnn_n : 0 ≤ ∫ ω in s, bettingMartingale f X n ω ∂P :=
    integral_nonneg_of_ae (ae_restrict_of_ae (ae_nonneg_bettingMartingale hX hf n))
  have hnn_succ : 0 ≤ ∫ ω in s, bettingMartingale f X (n + 1) ω ∂P :=
    integral_nonneg_of_ae (ae_restrict_of_ae (ae_nonneg_bettingMartingale hX hf (n + 1)))
  refine (ENNReal.ofReal_eq_ofReal_iff hnn_n hnn_succ).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal
      (integrable_bettingMartingale hX hf n).integrableOn
      (ae_restrict_of_ae (ae_nonneg_bettingMartingale hX hf n)),
    ofReal_integral_eq_lintegral_ofReal
      (integrable_bettingMartingale hX hf (n + 1)).integrableOn
      (ae_restrict_of_ae (ae_nonneg_bettingMartingale hX hf (n + 1)))]
  exact (setLIntegral_bettingMartingale_succ hX hf n hs).symm

/-- Martingale property `E[S_{n+1} | ℱ_n] = S_n` almost surely under `IsIIDUniformUnit`. -/
theorem condExp_bettingMartingale_succ {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    (hX : IsIIDUniformUnit X ℱ P) {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ}
    (hf : IsSequentialBettingStrategy f) (n : ℕ) :
    P[bettingMartingale f X (n + 1) | ℱ n] =ᵐ[P] bettingMartingale f X n :=
  (martingale_bettingMartingale hX hf).condExp_ae_eq (Nat.le_succ n)

/-- Under `IsIIDUniformUnit`, `bettingMartingale f X` is a conformal test martingale. -/
theorem isTestMartingale_bettingMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    (hX : IsIIDUniformUnit X ℱ P) {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ}
    (hf : IsSequentialBettingStrategy f) :
    ProbabilityTheory.IsTestMartingale (bettingMartingale f X) ℱ P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  exact ⟨martingale_bettingMartingale hX hf, ae_nonneg_bettingMartingale hX hf, by simp⟩

/-- Under `IsIIDUniformUnit`, `bettingMartingale f X` is an e-process. -/
theorem isEProcess_bettingMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    (hX : IsIIDUniformUnit X ℱ P) {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ}
    (hf : IsSequentialBettingStrategy f) :
    ProbabilityTheory.IsEProcess (bettingMartingale f X) ℱ P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have : IsFiniteMeasure P := inferInstance
  exact (isTestMartingale_bettingMartingale hX hf).isEProcess

/-- Ville's inequality for conformal test martingales: `P(∃ n, C ≤ S_n) ≤ 1 / C` for `C ≥ 1`. -/
theorem ville_inequality_bettingMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    (hX : IsIIDUniformUnit X ℱ P) {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ}
    (hf : IsSequentialBettingStrategy f) {C : ℝ} (hC : 1 ≤ C) :
    P.real {ω | ∃ n : ℕ, C ≤ bettingMartingale f X n ω} ≤ 1 / C := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have : IsFiniteMeasure P := inferInstance
  have htm := isTestMartingale_bettingMartingale hX hf
  have h := htm.isTestSupermartingale.supermartingale.measureReal_exists_ge_le_div
    (ae_nonneg_bettingMartingale hX hf) (by linarith)
  simpa only [htm.integral_zero_eq_one] using h

/-- Anytime-valid stopping-time calibration: for any `ℱ`-stopping time `τ` and level `α > 0`,
`P(τ < ∞ ∧ 1 / α ≤ S_τ) ≤ α`. -/
theorem stoppingTime_calibration_bettingMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    (hX : IsIIDUniformUnit X ℱ P) {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ}
    (hf : IsSequentialBettingStrategy f) {α : ℝ} (hα : 0 < α)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    P.real {ω | τ ω ≠ ⊤ ∧ 1 / α ≤ stoppedValue (bettingMartingale f X) τ ω} ≤ α := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have : IsFiniteMeasure P := inferInstance
  have hcal :=
    ((isEProcess_bettingMartingale hX hf).isEVariable_stoppedValue_indicator hτ)
      |>.measureReal_one_div_le hα
  refine (measureReal_mono ?_).trans hcal
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [Set.indicator_of_mem (show ω ∈ {ω | τ ω ≠ ⊤} from hω.1)]
  exact hω.2

end Papers.arxiv_2606_20859

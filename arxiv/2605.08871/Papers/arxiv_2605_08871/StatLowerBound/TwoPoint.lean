module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhirayr Tovmasyan, Artavazd Maranjyan, and Peter
Richtárik, "Rennala MVR: Improved Time Complexity for Parallel Stochastic Optimization via
Momentum-Based Variance Reduction", arXiv:2605.08871 (v1), https://arxiv.org/abs/2605.08871.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2605_08871/README.md.
-/

public import Papers.arxiv_2605_08871.Protocol

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.Probability.Independence.InfinitePi

/-!
# Two-Point Statistical Counterexamples and Gaussian Single-Output Repair

Shared smooth quadratic helper lemmas, literal counterexamples to the two-point best-iterate
formulation of `\label{lem:stat_lower_bound_time}` in `arXiv:2605.08871v1`, a zero-respecting
counterexample on the paper's Gaussian quadratic pair, and the Gaussian two-point single-output
repair via Le Cam's method and Pinsker's inequality under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2605_08871`:

* `inFuncClass_quadObj`, `map_infinitePi_prefix`: shared quadratic function-class membership and
  finite-prefix pushforward of `Measure.infinitePi`.
* `exists_grad_norm_sq_lt_of_inFuncClass`, `counterexample_stat_lower_bound_two_point`,
  `not_literal_stat_lower_bound_time`: existence of arbitrarily small gradients in
  `InFuncClass d Δ Lbar` and refutation of any two-point best-iterate lower bound at time
  $t \ge 2 \tau_0(1)$.
* `statQuadCenter`, `statQuadObj`, `statQuadGrad`, `statQuadStochGrad`, `statQuadVar`,
  `statQuadMeasure`, `statQuadRadius`, `inFuncClass_statQuadObj`, `inOracleClass_statQuadStochGrad`,
  `counterexample_gaussian_pair_zero_respecting`: the Gaussian quadratic pair, membership in
  `InFuncClass` and `InOracleClass`, and a zero-respecting algorithm achieving exact zero expected
  infimal squared gradient norm on both instances by time $3 \tau_0(1)$.
* `stat_lower_bound_single_output`, `histByTime`, `stat_lower_bound_protocol_single_output`:
  Gaussian two-point Le Cam / Pinsker lower bound for single-point estimators from $N$ i.i.d.
  samples and from causal time-$t$ protocol transcripts.

## Source correspondence

From `arXiv:2605.08871v1`:

* `\label{lem:stat_lower_bound_time}` (`paper.tex` lines 2704–2919): counterexamples
  (`not_literal_stat_lower_bound_time`, `counterexample_gaussian_pair_zero_respecting`) and
  single-output Gaussian two-point repair (`stat_lower_bound_single_output`,
  `stat_lower_bound_protocol_single_output`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set Finset
open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2605_08871

/-! ### Shared Smooth Quadratic Helper -/

section QuadHelper

private lemma hasFDerivAt_quadObj {d : ℕ} (Lbar : ℝ) (θ x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (Lbar / 2) * ‖y - θ‖ ^ 2)
      (innerSL ℝ (Lbar • (x - θ))) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - θ‖ ^ 2 / 2)
      (innerSL ℝ (x - θ)) x := by
    have hcomp :=
      (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin d))).hasFDerivAt
        (x - θ) |>.comp x ((hasFDerivAt_id x).sub (hasFDerivAt_const θ x))
    refine hcomp.congr_fderiv ?_
    ext v; simp
  have h2 := h1.const_mul Lbar
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ Lbar * (‖y - θ‖ ^ 2 / 2)) =
      fun y ↦ (Lbar / 2) * ‖y - θ‖ ^ 2 := funext fun y ↦ by ring
  rw [hfun] at h2
  refine h2.congr_fderiv ?_
  ext v; simp

/-- Any shifted quadratic `x ↦ (Lbar / 2) * ‖x - θ‖ ^ 2` with `(Lbar / 2) * ‖θ‖ ^ 2 ≤ Δ`
belongs to `InFuncClass d Δ Lbar`. -/
theorem inFuncClass_quadObj {d : ℕ} {Δ Lbar : ℝ} (hL : 0 ≤ Lbar)
    (θ : EuclideanSpace ℝ (Fin d)) (hθ : (Lbar / 2) * ‖θ‖ ^ 2 ≤ Δ) :
    InFuncClass d Δ Lbar (fun x ↦ (Lbar / 2) * ‖x - θ‖ ^ 2) (fun x ↦ Lbar • (x - θ)) := by
  refine ⟨⟨hL, hasFDerivAt_quadObj Lbar θ, fun x y ↦ ?_⟩, 0, fun x ↦ by positivity, ?_⟩
  · have hsub : Lbar • (x - θ) - Lbar • (y - θ) = Lbar • (x - y) := by
      rw [← smul_sub]; congr 1; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg hL]
  · simpa using hθ

/-- Projecting an infinite i.i.d. product measure onto the first `N` coordinates yields the
finite `N`-fold product measure. -/
theorem map_infinitePi_prefix {Ξ : Type*} [MeasurableSpace Ξ] (μ₀ : Measure Ξ)
    [IsProbabilityMeasure μ₀] (N : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ μ₀).map (fun pool (m : Fin N) ↦ pool m.1) =
      Measure.pi fun _ : Fin N ↦ μ₀ := by
  have hm : Measurable (fun (pool : ℕ → Ξ) (m : Fin N) ↦ pool m.1) :=
    measurable_pi_iff.mpr fun m ↦ measurable_pi_apply m.1
  symm; refine Measure.pi_eq fun A hA ↦ ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hA)]
  let I : Finset ℕ := Finset.range N
  let S : ℕ → Set Ξ := fun k ↦ if hk : k < N then A ⟨k, hk⟩ else Set.univ
  have hpre : (fun (pool : ℕ → Ξ) (m : Fin N) ↦ pool m.1) ⁻¹' Set.univ.pi A =
      (I : Set ℕ).pi S := by
    ext pool; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe,
      I, Finset.mem_range, S]
    exact ⟨fun h k hk ↦ by simpa [hk] using h ⟨k, hk⟩, fun h m ↦ by simpa [m.2] using h m.1 m.2⟩
  rw [hpre, Measure.infinitePi_pi _ fun k _ ↦ by
    dsimp only [S]
    split_ifs with hk
    · exact hA ⟨k, hk⟩
    · exact MeasurableSet.univ]
  rw [Finset.prod_range]
  exact Finset.prod_congr rfl fun m _ ↦ by simp [S, m.2]

end QuadHelper

/-! ### Part 1: Literal Counterexample to Two-Point Best-Iterate Lower Bound -/

section LiteralCounterexample

/-- Every function in `InFuncClass d Δ Lbar` (`Lbar > 0`) has points with arbitrarily small
squared gradient norm, by iterating gradient descent with step size `1 / Lbar`. -/
theorem exists_grad_norm_sq_lt_of_inFuncClass {d : ℕ} {Δ Lbar η : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : InFuncClass d Δ Lbar f gradF) (hL : 0 < Lbar) (hη : 0 < η) :
    ∃ x : EuclideanSpace ℝ (Fin d), ‖gradF x‖ ^ 2 < η := by
  by_contra hall
  push Not at hall
  obtain ⟨fStar, hlb, _⟩ := hf.2
  let step : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ x - Lbar⁻¹ • gradF x
  have hdesc : ∀ x, f (step x) ≤ f x - η / (2 * Lbar) := fun x ↦ by
    have hq := hf.1.apply_le_add_inner_add_div_norm_sq x (step x)
    have hdiff : step x - x = -(Lbar⁻¹ • gradF x) := by dsimp [step]; abel
    rw [hdiff, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)] at hq
    have halg : f x + -(Lbar⁻¹ * ‖gradF x‖ ^ 2) + Lbar / 2 * (Lbar⁻¹ * ‖gradF x‖) ^ 2 =
        f x - ‖gradF x‖ ^ 2 / (2 * Lbar) := by field_simp [hL.ne']; ring
    rw [halg] at hq
    have hdiv : η / (2 * Lbar) ≤ ‖gradF x‖ ^ 2 / (2 * Lbar) :=
      div_le_div_of_nonneg_right (hall x) (by positivity)
    linarith
  let seq : ℕ → EuclideanSpace ℝ (Fin d) := Nat.rec 0 fun _ x ↦ step x
  have hseq : ∀ k : ℕ, f (seq k) ≤ f 0 - (k : ℝ) * (η / (2 * Lbar)) := fun k ↦ by
    induction k with
    | zero => simp [seq]
    | succ k ih =>
      have hs : f (seq (k + 1)) ≤ f (seq k) - η / (2 * Lbar) := hdesc (seq k)
      push_cast; linarith
  have hpos : 0 < η / (2 * Lbar) := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt ((f 0 - fStar) / (η / (2 * Lbar)))
  have hmul : f 0 - fStar < (k : ℝ) * (η / (2 * Lbar)) := (div_lt_iff₀ hpos).mp hk
  linarith [hseq k, hlb (seq k)]

private def twoPointQueryTime (τ₀ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => τ₀
  | 2 => τ₀
  | _ => 2 * τ₀

private def twoPointProbeAlg {d n B : ℕ} [NeZero n] (τ₀ : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) : ProtocolAlg d n B where
  queryTime k _ := twoPointQueryTime τ₀ k
  worker _ _ := 0
  batchSize _ _ := 1
  queryPoints k _ j :=
    if (j : ℕ) = 0 then (if k = 0 then x₀ else if k = 2 then x₁ else 0) else 0

private lemma isProtocolAlg_twoPointProbeAlg {d n B : ℕ} [NeZero n] (hB : 1 ≤ B) {τ₀ : ℝ}
    (hτ₀ : 0 < τ₀) (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    IsProtocolAlg (twoPointProbeAlg (n := n) (B := B) τ₀ x₀ x₁) := by
  refine ⟨fun _ ↦ measurable_const,
    fun _ ↦ measurable_const, fun _ ↦ measurable_const,
    fun _ ↦ measurable_const,
    fun k _ ↦ ?_, fun k _ ↦ ?_, fun _ _ ↦ le_rfl, fun _ _ ↦ hB,
    fun _ _ j hj ↦ ?_⟩
  · match k with
    | 0 => exact le_rfl
    | 1 => exact hτ₀.le
    | 2 => exact hτ₀.le
    | _ + 3 => change 0 ≤ 2 * τ₀; linarith
  · match k with
    | 0 => exact hτ₀.le
    | 1 => exact le_rfl
    | 2 => change τ₀ ≤ 2 * τ₀; linarith
    | _ + 3 => exact le_rfl
  · dsimp [twoPointProbeAlg] at hj ⊢; simp [show (j : ℕ) ≠ 0 by omega]

private lemma twoPointProbeAlg_completed {d n B : ℕ} [NeZero n] (hB : 1 ≤ B)
    {τ : Fin n → ℕ → ℝ} (hτ : IsBatchTimeModel τ) (x₀ x₁ : EuclideanSpace ℝ (Fin d))
    {Ξ : Type*} (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → Ξ) {t : ℝ} (ht : 2 * τ 0 1 ≤ t) :
    let alg := twoPointProbeAlg (n := n) (B := B) (τ 0 1) x₀ x₁
    ((1, ⟨0, hB⟩) ∈ completedPointsByTime alg τ sg ξ t ∧
      protocolCompletedPoints alg τ sg ξ 1 ⟨0, hB⟩ = x₀) ∧
    ((3, ⟨0, hB⟩) ∈ completedPointsByTime alg τ sg ξ t ∧
      protocolCompletedPoints alg τ sg ξ 3 ⟨0, hB⟩ = x₁) := by
  intro alg
  have hτ₀ : 0 < τ 0 1 := hτ.unitTime_pos 0
  have hst1 : protocolWorkerStates alg τ sg ξ 1 0 =
      ⟨0, alg.queryPoints 0 (protocolHistory alg τ sg ξ 0), 1, true⟩ := by
    have hstep := congrArg Prod.fst (protocolStep_eq_oracleStep alg τ sg ξ 0)
    rw [protocolWorker_def, protocolQueryTime_def, protocolBatchSize_def,
      protocolQueryPoints_def] at hstep
    have hw0 : alg.worker 0 (protocolHistory alg τ sg ξ 0) = 0 := rfl
    have hqt0 : alg.queryTime 0 (protocolHistory alg τ sg ξ 0) = 0 := rfl
    have hbs0 : alg.batchSize 0 (protocolHistory alg τ sg ξ 0) = 1 := rfl
    have hst0 : protocolWorkerStates alg τ sg ξ 0 0 = oracleStateInit d B := rfl
    rw [hw0, hqt0, hbs0, hst0, variableBatchOracleStep_idle (τ 0) (sg 0) _ _ _ _ rfl] at hstep
    exact hstep
  have hc1 : protocolIsCompletion alg τ sg ξ 1 = true := by
    rw [protocolIsCompletion_iff]
    have hw1 : protocolWorker alg τ sg ξ 1 = 0 := rfl
    have hqt1 : protocolQueryTime alg τ sg ξ 1 = τ 0 1 := rfl
    rw [hw1, hqt1, hst1]; exact ⟨rfl, by linarith⟩
  have hst2 : protocolWorkerStates alg τ sg ξ 2 0 = oracleStateInit d B := by
    have hstep := congrArg Prod.fst (protocolStep_eq_oracleStep alg τ sg ξ 1)
    rw [protocolWorker_def, protocolQueryTime_def, protocolBatchSize_def,
      protocolQueryPoints_def] at hstep
    have hw1 : alg.worker 1 (protocolHistory alg τ sg ξ 1) = 0 := rfl
    have hqt1 : alg.queryTime 1 (protocolHistory alg τ sg ξ 1) = τ 0 1 := rfl
    have hbs1 : alg.batchSize 1 (protocolHistory alg τ sg ξ 1) = 1 := rfl
    rw [hw1, hqt1, hbs1, hst1, variableBatchOracleStep_busy_ge (τ 0) (sg 0) _ _ _ _ rfl
      (by simp : (0 : ℝ) + τ 0 1 ≤ τ 0 1)] at hstep
    exact hstep
  have hst3 : protocolWorkerStates alg τ sg ξ 3 0 =
      ⟨τ 0 1, alg.queryPoints 2 (protocolHistory alg τ sg ξ 2), 1, true⟩ := by
    have hstep := congrArg Prod.fst (protocolStep_eq_oracleStep alg τ sg ξ 2)
    rw [protocolWorker_def, protocolQueryTime_def, protocolBatchSize_def,
      protocolQueryPoints_def] at hstep
    have hw2 : alg.worker 2 (protocolHistory alg τ sg ξ 2) = 0 := rfl
    have hqt2 : alg.queryTime 2 (protocolHistory alg τ sg ξ 2) = τ 0 1 := rfl
    have hbs2 : alg.batchSize 2 (protocolHistory alg τ sg ξ 2) = 1 := rfl
    rw [hw2, hqt2, hbs2, hst2, variableBatchOracleStep_idle (τ 0) (sg 0) _ _ _ _ rfl] at hstep
    exact hstep
  have hc3 : protocolIsCompletion alg τ sg ξ 3 = true := by
    rw [protocolIsCompletion_iff]
    have hw3 : protocolWorker alg τ sg ξ 3 = 0 := rfl
    have hqt3 : protocolQueryTime alg τ sg ξ 3 = 2 * τ 0 1 := rfl
    rw [hw3, hqt3, hst3]; exact ⟨rfl, by linarith⟩
  refine ⟨⟨⟨hc1, ?_, ?_⟩, ?_⟩, ⟨⟨hc3, ?_, ?_⟩, ?_⟩⟩
  · change τ 0 1 ≤ t; linarith
  · have hw1 : protocolWorker alg τ sg ξ 1 = 0 := rfl
    rw [protocolCompletedBatchSize_def, hc1, hw1, hst1]; simp
  · have hw1 : protocolWorker alg τ sg ξ 1 = 0 := rfl
    rw [protocolCompletedPoints_def, hc1, hw1, hst1]; simp [alg, twoPointProbeAlg]
  · change 2 * τ 0 1 ≤ t; linarith
  · have hw3 : protocolWorker alg τ sg ξ 3 = 0 := rfl
    rw [protocolCompletedBatchSize_def, hc3, hw3, hst3]; simp
  · have hw3 : protocolWorker alg τ sg ξ 3 = 0 := rfl
    rw [protocolCompletedPoints_def, hc3, hw3, hst3]; simp [alg, twoPointProbeAlg]

/-- For ANY two smooth lower-bounded functions `f 0, f 1` in `InFuncClass d Δ Lbar`, ANY valid
oracles, and ANY `η > 0`, there is a valid deterministic protocol algorithm whose expected infimal
squared gradient norm by time `t ≥ 2 * τ 0 1` is at most `η` on BOTH instances simultaneously. -/
theorem counterexample_stat_lower_bound_two_point {d n B : ℕ} [NeZero n] (hB : 1 ≤ B)
    {τ : Fin n → ℕ → ℝ} (hτ : IsBatchTimeModel τ) {Δ Lbar σ t η : ℝ}
    (hL : 0 < Lbar) (ht : 2 * τ 0 1 ≤ t) (hη : 0 < η)
    {Ξ : Fin 2 → Type*} [∀ s, MeasurableSpace (Ξ s)]
    (f : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin 2 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : ∀ s : Fin 2, Fin n → Measure (Ξ s))
    (sg : ∀ s : Fin 2, Fin n → EuclideanSpace ℝ (Fin d) → Ξ s → EuclideanSpace ℝ (Fin d))
    (hf : ∀ s, InFuncClass d Δ Lbar (f s) (gradF s))
    (ho : ∀ s, InOracleClass d n B τ σ Lbar (gradF s) (μ s) (sg s)) :
    ∃ alg : ProtocolAlg d n B, IsProtocolAlg alg ∧
      ∀ s : Fin 2,
        ∫⁻ ξ, infGradNormSqByTime alg τ (gradF s) (sg s) ξ t
          ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi (μ s)) ≤ ENNReal.ofReal η := by
  obtain ⟨x₀, hx₀⟩ := exists_grad_norm_sq_lt_of_inFuncClass (hf 0) hL hη
  obtain ⟨x₁, hx₁⟩ := exists_grad_norm_sq_lt_of_inFuncClass (hf 1) hL hη
  refine ⟨twoPointProbeAlg (τ 0 1) x₀ x₁,
    isProtocolAlg_twoPointProbeAlg hB (hτ.unitTime_pos 0) x₀ x₁, fun s ↦ ?_⟩
  have : ∀ i, IsProbabilityMeasure (μ s i) := fun i ↦ ((ho s).2.2.1 i).isProbabilityMeasure
  have hpt : ∀ ξ, infGradNormSqByTime (twoPointProbeAlg (τ 0 1) x₀ x₁) τ (gradF s) (sg s) ξ t ≤
      ENNReal.ofReal η := fun ξ ↦ by
    have hcomp := twoPointProbeAlg_completed hB hτ x₀ x₁ (sg s) ξ ht
    fin_cases s
    · refine (infGradNormSqByTime_le_of_mem _ _ _ _ _ _ hcomp.1.1).trans ?_
      rw [hcomp.1.2]; exact ENNReal.ofReal_le_ofReal hx₀.le
    · refine (infGradNormSqByTime_le_of_mem _ _ _ _ _ _ hcomp.2.1).trans ?_
      rw [hcomp.2.2]; exact ENNReal.ofReal_le_ofReal hx₁.le
  calc
    ∫⁻ ξ, infGradNormSqByTime (twoPointProbeAlg (τ 0 1) x₀ x₁) τ (gradF s) (sg s) ξ t
        ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi (μ s))
      ≤ ∫⁻ _ξ, ENNReal.ofReal η ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi (μ s)) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal η := by simp

/-- Refutation of the literal two-point best-iterate claim of `\label{lem:stat_lower_bound_time}`
at any time `t ≥ 2 * τ 0 1`. -/
theorem not_literal_stat_lower_bound_time {d n B : ℕ} [NeZero n] (hB : 1 ≤ B)
    {τ : Fin n → ℕ → ℝ} (hτ : IsBatchTimeModel τ) {Δ Lbar σ t : ℝ}
    (hΔ : 0 < Δ) (hL : 0 < Lbar) (hσ : 0 < σ) (ht : 2 * τ 0 1 ≤ t)
    {Ξ : Fin 2 → Type*} [∀ s, MeasurableSpace (Ξ s)] :
    ¬ ∃ (f : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ)
        (gradF : Fin 2 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (μ : ∀ s : Fin 2, Fin n → Measure (Ξ s))
        (sg : ∀ s : Fin 2, Fin n → EuclideanSpace ℝ (Fin d) → Ξ s → EuclideanSpace ℝ (Fin d)),
        (∀ s, InFuncClass d Δ Lbar (f s) (gradF s) ∧
          InOracleClass d n B τ σ Lbar (gradF s) (μ s) (sg s)) ∧
        ∀ alg : ProtocolAlg d n B, IsProtocolAlg alg →
          ENNReal.ofReal (min (if completedSampleBudget (fun i ↦ τ i 1) t = 0 then
              Lbar * Δ / 8
            else σ ^ 2 / (64 * (completedSampleBudget (fun i ↦ τ i 1) t : ℝ)))
            (Lbar * Δ / 8)) ≤
            max (∫⁻ ξ, infGradNormSqByTime alg τ (gradF 0) (sg 0) ξ t
                  ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi (μ 0)))
                (∫⁻ ξ, infGradNormSqByTime alg τ (gradF 1) (sg 1) ξ t
                  ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi (μ 1))) := by
  rintro ⟨f, gradF, μ, sg, hcl, hlb⟩
  set rhs : ℝ := min (if completedSampleBudget (fun i ↦ τ i 1) t = 0 then Lbar * Δ / 8
    else σ ^ 2 / (64 * (completedSampleBudget (fun i ↦ τ i 1) t : ℝ))) (Lbar * Δ / 8)
  have hrhs_pos : 0 < rhs := by
    refine lt_min ?_ (by positivity)
    split_ifs with h0
    · positivity
    · have hpos : (0 : ℝ) < (completedSampleBudget (fun i ↦ τ i 1) t : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      positivity
  obtain ⟨alg, halg, hub⟩ := counterexample_stat_lower_bound_two_point hB hτ hL ht
    (half_pos hrhs_pos) f gradF μ sg (fun s ↦ (hcl s).1) (fun s ↦ (hcl s).2)
  have hmax : max (∫⁻ ξ, infGradNormSqByTime alg τ (gradF 0) (sg 0) ξ t
      ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi (μ 0)))
      (∫⁻ ξ, infGradNormSqByTime alg τ (gradF 1) (sg 1) ξ t
      ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi (μ 1))) ≤ ENNReal.ofReal (rhs / 2) :=
    max_le (hub 0) (hub 1)
  have hle := (hlb alg halg).trans hmax
  have hlt : ENNReal.ofReal (rhs / 2) < ENNReal.ofReal rhs :=
    ENNReal.ofReal_lt_ofReal_iff hrhs_pos |>.mpr (half_lt_self hrhs_pos)
  exact hlt.not_ge hle

end LiteralCounterexample

/-! ### Part 2: Gaussian Quadratic Pair, Zero-Respecting Counterexample, and Single-Output Repair -/

section GaussianTwoPoint

/-- Center vector `θ_s = (s * r) • e₀` of the Gaussian two-point quadratic instance. -/
def statQuadCenter (d : ℕ) (hd : 1 ≤ d) (r s : ℝ) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single ⟨0, hd⟩ (s * r)

theorem statQuadCenter_def (d : ℕ) (hd : 1 ≤ d) (r s : ℝ) :
    statQuadCenter d hd r s = EuclideanSpace.single ⟨0, hd⟩ (s * r) := by rfl

private lemma norm_euclideanSingle {d : ℕ} (i : Fin d) (a : ℝ) :
    ‖EuclideanSpace.single i a‖ = |a| := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ j : Fin d, ‖(EuclideanSpace.single i a).ofLp j‖ ^ 2 = a ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum, Real.sqrt_sq_eq_abs]

@[simp, grind =]
theorem statQuadCenter_apply (d : ℕ) (hd : 1 ≤ d) (r s : ℝ) (j : Fin d) :
    statQuadCenter d hd r s j = if j = ⟨0, hd⟩ then s * r else 0 := by
  simp [statQuadCenter_def]

/-- Quadratic objective `f_s(x) = (Lbar / 2) * ‖x - θ_s‖ ^ 2` of the Gaussian two-point instance. -/
def statQuadObj (d : ℕ) (hd : 1 ≤ d) (Lbar r s : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Lbar / 2) * ‖x - statQuadCenter d hd r s‖ ^ 2

theorem statQuadObj_def (d : ℕ) (hd : 1 ≤ d) (Lbar r s : ℝ) :
    statQuadObj d hd Lbar r s = fun x ↦ (Lbar / 2) * ‖x - statQuadCenter d hd r s‖ ^ 2 := by rfl

@[simp, grind =]
theorem statQuadObj_apply (d : ℕ) (hd : 1 ≤ d) (Lbar r s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    statQuadObj d hd Lbar r s x = (Lbar / 2) * ‖x - statQuadCenter d hd r s‖ ^ 2 := by rfl

/-- Exact gradient `∇ f_s(x) = Lbar • (x - θ_s)` of the Gaussian two-point quadratic instance. -/
def statQuadGrad (d : ℕ) (hd : 1 ≤ d) (Lbar r s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  Lbar • (x - statQuadCenter d hd r s)

theorem statQuadGrad_def (d : ℕ) (hd : 1 ≤ d) (Lbar r s : ℝ) :
    statQuadGrad d hd Lbar r s = fun x ↦ Lbar • (x - statQuadCenter d hd r s) := by rfl

@[simp, grind =]
theorem statQuadGrad_apply (d : ℕ) (hd : 1 ≤ d) (Lbar r s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    statQuadGrad d hd Lbar r s x = Lbar • (x - statQuadCenter d hd r s) := by rfl

/-- Stochastic gradient `g(x, z) = Lbar • (x - z • e₀)` of the Gaussian two-point instance. -/
def statQuadStochGrad (d : ℕ) (hd : 1 ≤ d) (Lbar : ℝ) (x : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  Lbar • (x - EuclideanSpace.single ⟨0, hd⟩ z)

theorem statQuadStochGrad_def (d : ℕ) (hd : 1 ≤ d) (Lbar : ℝ) :
    statQuadStochGrad d hd Lbar = fun x z ↦ Lbar • (x - EuclideanSpace.single ⟨0, hd⟩ z) := by rfl

@[simp, grind =]
theorem statQuadStochGrad_apply (d : ℕ) (hd : 1 ≤ d) (Lbar : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    statQuadStochGrad d hd Lbar x z = Lbar • (x - EuclideanSpace.single ⟨0, hd⟩ z) := by rfl

/-- Noise variance `(σ / Lbar) ^ 2` of the Gaussian two-point oracle. -/
def statQuadVar (Lbar σ : ℝ) : ℝ≥0 := ⟨(σ / Lbar) ^ 2, sq_nonneg _⟩

theorem statQuadVar_def (Lbar σ : ℝ) :
    statQuadVar Lbar σ = ⟨(σ / Lbar) ^ 2, sq_nonneg _⟩ := by rfl

/-- One-dimensional Gaussian sample distribution `N(m, (σ / Lbar) ^ 2)`. -/
def statQuadMeasure (Lbar σ m : ℝ) : Measure ℝ := gaussianReal m (statQuadVar Lbar σ)

theorem statQuadMeasure_def (Lbar σ m : ℝ) :
    statQuadMeasure Lbar σ m = gaussianReal m (statQuadVar Lbar σ) := by rfl

/-- Radius parameter `r = min (σ / (2 * Lbar * √N), √(2 * Δ / Lbar))` (with `√(2 * Δ / Lbar)` for
`N = 0`) used in the Gaussian two-point Le Cam lower bound. -/
def statQuadRadius (N : ℕ) (Δ Lbar σ : ℝ) : ℝ :=
  if N = 0 then Real.sqrt (2 * Δ / Lbar)
  else min (σ / (2 * Lbar * Real.sqrt N)) (Real.sqrt (2 * Δ / Lbar))

theorem statQuadRadius_def (N : ℕ) (Δ Lbar σ : ℝ) :
    statQuadRadius N Δ Lbar σ =
      if N = 0 then Real.sqrt (2 * Δ / Lbar)
      else min (σ / (2 * Lbar * Real.sqrt N)) (Real.sqrt (2 * Δ / Lbar)) := by rfl

theorem inFuncClass_statQuadObj {d : ℕ} (hd : 1 ≤ d) {Δ Lbar r s : ℝ} (hL : 0 < Lbar)
    (hs : |s| ≤ 1) (hr : (Lbar / 2) * r ^ 2 ≤ Δ) :
    InFuncClass d Δ Lbar (statQuadObj d hd Lbar r s) (statQuadGrad d hd Lbar r s) := by
  have hnorm : ‖statQuadCenter d hd r s‖ ^ 2 ≤ r ^ 2 := by
    rw [statQuadCenter_def, norm_euclideanSingle, sq_abs, mul_pow]
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [sq_abs s, abs_nonneg s]
    nlinarith [sq_nonneg r]
  exact inFuncClass_quadObj hL.le (statQuadCenter d hd r s)
    (le_trans (mul_le_mul_of_nonneg_left hnorm (by positivity)) hr)

theorem inOracleClass_statQuadStochGrad {d n B : ℕ} (hd : 1 ≤ d) (hB : 1 ≤ B)
    {τ : Fin n → ℕ → ℝ} (hτ : IsBatchTimeModel τ) {Lbar σ r s : ℝ} (hL : 0 < Lbar) (hσ : 0 < σ) :
    InOracleClass d n B τ σ Lbar (statQuadGrad d hd Lbar r s)
      (fun _ ↦ statQuadMeasure Lbar σ (s * r)) (fun _ ↦ statQuadStochGrad d hd Lbar) := by
  set μ := statQuadMeasure Lbar σ (s * r)
  have : IsProbabilityMeasure μ := by dsimp [μ, statQuadMeasure]; infer_instance
  have hcont_single : Continuous (fun z : ℝ ↦ EuclideanSpace.single (⟨0, hd⟩ : Fin d) z) := by
    have hsingle : (fun z : ℝ ↦ EuclideanSpace.single (⟨0, hd⟩ : Fin d) z) =
        fun z ↦ z • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) := by
      ext z j; simp
    rw [hsingle]
    exact continuous_id.smul continuous_const
  have hsm : StronglyMeasurable (Function.uncurry (statQuadStochGrad d hd Lbar)) := by
    have hfun : Function.uncurry (statQuadStochGrad d hd Lbar) =
        fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
          Lbar • (p.1 - EuclideanSpace.single (⟨0, hd⟩ : Fin d) p.2) := by
      ext ⟨x, z⟩ j; rfl
    rw [hfun]
    exact ((continuous_fst.sub (hcont_single.comp continuous_snd)).const_smul Lbar)
      |>.stronglyMeasurable
  have hmem_id : MemLp (id : ℝ → ℝ) 2 μ := memLp_id_gaussianReal 2
  have hmem : ∀ x, MemLp (statQuadStochGrad d hd Lbar x) 2 μ := fun x ↦ by
    have h1 : MemLp (fun _ : ℝ ↦ Lbar • x) 2 μ := memLp_const _
    have hlin : statQuadStochGrad d hd Lbar x =
        fun z ↦ Lbar • x - (Lbar * z) • EuclideanSpace.single (⟨0, hd⟩ : Fin d) 1 := by
      ext z j
      simp [statQuadStochGrad_apply]
      split_ifs <;> ring
    rw [hlin]
    refine h1.sub ?_
    exact (hmem_id.const_mul Lbar).smul
      (memLp_top_const (EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)))
  have hunb : ∀ x, ∫ z, statQuadStochGrad d hd Lbar x z ∂μ = statQuadGrad d hd Lbar r s x := by
    intro x
    have heq : (fun z : ℝ ↦ statQuadStochGrad d hd Lbar x z) =
        fun z ↦ Lbar • x - id z • (Lbar • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)) := by
      ext z j
      simp [statQuadStochGrad_apply]
      split_ifs <;> ring
    rw [heq, integral_sub (integrable_const _)
        ((hmem_id.integrable one_le_two).smul_const _),
      integral_const, probReal_univ, one_smul, integral_smul_const]
    have hmean : ∫ z : ℝ, id z ∂μ = s * r := integral_id_gaussianReal
    rw [hmean]; ext j
    simp [statQuadGrad_apply, statQuadCenter_apply]
    split_ifs <;> ring
  have hvar : ∀ x,
      ∫ z, ‖statQuadStochGrad d hd Lbar x z - statQuadGrad d hd Lbar r s x‖ ^ 2 ∂μ ≤ σ ^ 2 :=
    fun x ↦ by
      have hdiff : ∀ z : ℝ,
          ‖statQuadStochGrad d hd Lbar x z - statQuadGrad d hd Lbar r s x‖ ^ 2 =
            Lbar ^ 2 * (z - s * r) ^ 2 := fun z ↦ by
        have hv : statQuadStochGrad d hd Lbar x z - statQuadGrad d hd Lbar r s x =
            EuclideanSpace.single (⟨0, hd⟩ : Fin d) (Lbar * (s * r - z)) := by
          ext j
          simp [statQuadStochGrad_apply, statQuadGrad_apply, statQuadCenter_apply]
          split_ifs <;> ring
        rw [hv, norm_euclideanSingle, sq_abs]
        ring
      simp_rw [hdiff]
      rw [integral_const_mul, InformationTheory.integral_sub_sq_eq_variance_add_sq hmem_id (s * r)]
      have hmean : ∫ z : ℝ, z ∂μ = s * r := integral_id_gaussianReal
      have hv_eq : Var[id; μ] = (statQuadVar Lbar σ : ℝ) := variance_id_gaussianReal
      have hvar_coe : ((statQuadVar Lbar σ : ℝ≥0) : ℝ) = (σ / Lbar) ^ 2 := by
        rw [statQuadVar_def]; rfl
      rw [hmean, hv_eq, hvar_coe]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      have hcancel : Lbar ^ 2 * (σ / Lbar) ^ 2 = σ ^ 2 := by field_simp [hL.ne']
      linarith
  have hmss : IsMeanSquaredSmooth μ (statQuadStochGrad d hd Lbar) Lbar := by
    have hc : ∀ x y (z : ℝ),
        ‖statQuadStochGrad d hd Lbar x z - statQuadStochGrad d hd Lbar y z‖ ^ 2 =
          Lbar ^ 2 * ‖x - y‖ ^ 2 := fun x y z ↦ by
      have hsub : statQuadStochGrad d hd Lbar x z - statQuadStochGrad d hd Lbar y z =
          Lbar • (x - y) := by
        simp only [statQuadStochGrad_apply, ← smul_sub]; congr 1; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg hL.le, mul_pow]
    refine ⟨hL, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · simp_rw [hc x y]; exact integrable_const _
    · simp_rw [hc x y]; simp
  exact ⟨hB, hτ, fun _ ↦ ⟨inferInstance, hσ.le, hsm, hmem, hunb, hvar⟩, fun _ ↦ hmss⟩

private def zrGaussianQueryTime (τ₀ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => τ₀
  | 2 => τ₀
  | 3 => 2 * τ₀
  | 4 => 2 * τ₀
  | _ => 3 * τ₀

private def zrGaussianProbeAlg {d n B : ℕ} [NeZero n] (hd : 1 ≤ d) (hB : 1 ≤ B) (τ₀ r : ℝ) :
    ProtocolAlg d n B where
  queryTime k _ := zrGaussianQueryTime τ₀ k
  worker _ _ := 0
  batchSize _ _ := 1
  queryPoints k hist j :=
    if (j : ℕ) = 0 then
      match k with
      | 2 => if hist ⟨1, by omega⟩ ⟨0, hB⟩ ⟨0, hd⟩ ≠ 0 then statQuadCenter d hd r 1 else 0
      | 4 => if hist ⟨1, by omega⟩ ⟨0, hB⟩ ⟨0, hd⟩ ≠ 0 then statQuadCenter d hd r (-1) else 0
      | _ => 0
    else 0

private lemma isProtocolAlg_zrGaussianProbeAlg {d n B : ℕ} [NeZero n] (hd : 1 ≤ d) (hB : 1 ≤ B)
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (r : ℝ) :
    IsProtocolAlg (zrGaussianProbeAlg (n := n) hd hB τ₀ r) := by
  have hm_ev : ∀ {k : ℕ} (hk : 1 < k),
      Measurable (fun hist : Fin k → Fin B → EuclideanSpace ℝ (Fin d) ↦
        hist ⟨1, hk⟩ ⟨0, hB⟩ ⟨0, hd⟩) := fun hk ↦
    ((EuclideanSpace.proj (⟨0, hd⟩ : Fin d)).continuous.measurable).comp
      ((measurable_pi_apply (⟨0, hB⟩ : Fin B)).comp (measurable_pi_apply (⟨1, hk⟩ : Fin _)))
  refine ⟨fun _ ↦ measurable_const,
    fun _ ↦ measurable_const, fun _ ↦ measurable_const,
    fun k ↦ ?_, fun k _ ↦ ?_, fun k _ ↦ ?_, fun _ _ ↦ le_rfl, fun _ _ ↦ hB,
    fun _ _ j hj ↦ ?_⟩
  · refine measurable_pi_iff.mpr fun j ↦ ?_
    by_cases hj0 : (j : ℕ) = 0
    · match k with
      | 0 | 1 | 3 | _ + 5 => simp [zrGaussianProbeAlg, hj0, measurable_const]
      | 2 =>
        dsimp [zrGaussianProbeAlg]; simp only [hj0, ↓reduceIte]
        exact Measurable.ite ((hm_ev (by omega)) (measurableSet_singleton 0)).compl
          measurable_const measurable_const
      | 4 =>
        dsimp [zrGaussianProbeAlg]; simp only [hj0, ↓reduceIte]
        exact Measurable.ite ((hm_ev (by omega)) (measurableSet_singleton 0)).compl
          measurable_const measurable_const
    · simp [zrGaussianProbeAlg, hj0, measurable_const]
  · match k with
    | 0 => exact le_rfl
    | 1 | 2 => exact hτ₀.le
    | 3 | 4 => change 0 ≤ 2 * τ₀; linarith
    | _ + 5 => change 0 ≤ 3 * τ₀; linarith
  · match k with
    | 0 => exact hτ₀.le
    | 1 | 3 | _ + 5 => exact le_rfl
    | 2 => change τ₀ ≤ 2 * τ₀; linarith
    | 4 => change 2 * τ₀ ≤ 3 * τ₀; linarith
  · dsimp [zrGaussianProbeAlg] at hj ⊢; simp [show (j : ℕ) ≠ 0 by omega]

private lemma isZeroRespecting_zrGaussianProbeAlg {d n B : ℕ} [NeZero n] (hd : 1 ≤ d) (hB : 1 ≤ B)
    (τ₀ r : ℝ) : IsZeroRespecting (zrGaussianProbeAlg (n := n) hd hB τ₀ r) := by
  intro k hist j c hnz
  dsimp [zrGaussianProbeAlg] at hnz
  split_ifs at hnz with hj0
  · match k with
    | 0 | 1 | 3 | _ + 5 => simp at hnz
    | 2 =>
      change (if hist ⟨1, by omega⟩ ⟨0, hB⟩ ⟨0, hd⟩ ≠ 0 then
        statQuadCenter d hd r 1 else 0) c ≠ 0 at hnz
      split_ifs at hnz with h1
      · rw [statQuadCenter_apply] at hnz
        by_cases hc : c = ⟨0, hd⟩
        · subst hc; exact ⟨⟨1, by omega⟩, ⟨0, hB⟩, h1⟩
        · simp [hc] at hnz
      · simp at hnz
    | 4 =>
      change (if hist ⟨1, by omega⟩ ⟨0, hB⟩ ⟨0, hd⟩ ≠ 0 then
        statQuadCenter d hd r (-1) else 0) c ≠ 0 at hnz
      split_ifs at hnz with h1
      · rw [statQuadCenter_apply] at hnz
        by_cases hc : c = ⟨0, hd⟩
        · subst hc; exact ⟨⟨1, by omega⟩, ⟨0, hB⟩, h1⟩
        · simp [hc] at hnz
      · simp at hnz
  · simp at hnz

/-- Even for the paper's specific Gaussian quadratic pair, there exists a valid **zero-respecting**
protocol algorithm whose expected infimal squared gradient norm by time `t ≥ 3 * τ 0 1` is `0` on
BOTH instances `s = 1` and `s = -1`. -/
theorem counterexample_gaussian_pair_zero_respecting {d n B : ℕ} [NeZero n] (hd : 1 ≤ d)
    (hB : 1 ≤ B) {τ : Fin n → ℕ → ℝ} (hτ : IsBatchTimeModel τ) {Lbar σ r t : ℝ}
    (hL : 0 < Lbar) (hσ : 0 < σ) (ht : 3 * τ 0 1 ≤ t) :
    ∃ alg : ProtocolAlg d n B, IsProtocolAlg alg ∧ IsZeroRespecting alg ∧
      ∀ s : ℝ, (s = 1 ∨ s = -1) →
        ∫⁻ ξ, infGradNormSqByTime alg τ (statQuadGrad d hd Lbar r s)
            (fun _ ↦ statQuadStochGrad d hd Lbar) ξ t
          ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦
            statQuadMeasure Lbar σ (s * r)) = 0 := by
  let alg := zrGaussianProbeAlg (n := n) hd hB (τ 0 1) r
  refine ⟨alg, isProtocolAlg_zrGaussianProbeAlg hd hB (hτ.unitTime_pos 0) r,
    isZeroRespecting_zrGaussianProbeAlg hd hB (τ 0 1) r, fun s hs ↦ ?_⟩
  have hτ₀ : 0 < τ 0 1 := hτ.unitTime_pos 0
  set μs := statQuadMeasure Lbar σ (s * r)
  have : IsProbabilityMeasure μs := by dsimp [μs, statQuadMeasure]; infer_instance
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ μs) := inferInstance
  set P := Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦ μs
  have hv_ne : statQuadVar Lbar σ ≠ 0 := by
    intro h
    have h0 : ((statQuadVar Lbar σ : ℝ≥0) : ℝ) = 0 := congrArg NNReal.toReal h
    rw [statQuadVar_def] at h0
    exact (by positivity : (0 : ℝ) < (σ / Lbar) ^ 2).ne' h0
  have hae : ∀ᵐ ξ ∂P, ξ 1 0 ≠ 0 := by
    have hnull : P {ξ : ℕ → Fin n → ℝ | ξ 1 0 = 0} = 0 := by
      have hev : Measurable (fun ξ : ℕ → Fin n → ℝ ↦ ξ 1 0) :=
        (measurable_pi_apply (0 : Fin n)).comp (measurable_pi_apply 1)
      have hmap : P.map (fun ξ : ℕ → Fin n → ℝ ↦ ξ 1 0) = μs := by
        rw [show (fun ξ : ℕ → Fin n → ℝ ↦ ξ 1 0) =
            (fun v : Fin n → ℝ ↦ v 0) ∘ (fun ξ ↦ ξ 1) from rfl,
          ← Measure.map_map (measurable_pi_apply (0 : Fin n)) (measurable_pi_apply 1),
          Measure.infinitePi_map_eval,
          (measurePreserving_eval (fun _ : Fin n ↦ μs) 0).map_eq]
      have hpre : {ξ : ℕ → Fin n → ℝ | ξ 1 0 = 0} = (fun ξ ↦ ξ 1 0) ⁻¹' {0} := rfl
      rw [hpre, ← Measure.map_apply hev (measurableSet_singleton 0), hmap]
      exact ProbabilityTheory.gaussianReal_absolutelyContinuous (s * r) hv_ne (by simp)
    exact (ae_iff.mpr (by simpa [not_not] using hnull))
  refine lintegral_eq_zero_iff' ?_ |>.mpr ?_
  · exact (measurable_infGradNormSqByTime
      (isProtocolAlg_zrGaussianProbeAlg hd hB hτ₀ r) τ
      ((inFuncClass_statQuadObj hd hL (by rcases hs with rfl | rfl <;> norm_num)
        (le_refl _)).measurable_grad)
      (fun i ↦ ((inOracleClass_statQuadStochGrad hd hB hτ hL hσ (r := r) (s := s)).2.2.1 i
        |>.stronglyMeasurable_uncurry)) t).aemeasurable
  · filter_upwards [hae] with ξ hξ
    set sg := fun (_ : Fin n) ↦ statQuadStochGrad d hd Lbar
    have hst1 : protocolWorkerStates alg τ sg ξ 1 0 = ⟨0, 0, 1, true⟩ := by
      have hstep := congrArg Prod.fst (protocolStep_eq_oracleStep alg τ sg ξ 0)
      rw [protocolWorker_def, protocolQueryTime_def, protocolBatchSize_def,
        protocolQueryPoints_def] at hstep
      have hw0 : alg.worker 0 (protocolHistory alg τ sg ξ 0) = 0 := rfl
      have hqt0 : alg.queryTime 0 (protocolHistory alg τ sg ξ 0) = 0 := rfl
      have hbs0 : alg.batchSize 0 (protocolHistory alg τ sg ξ 0) = 1 := rfl
      have hqp0 : alg.queryPoints 0 (protocolHistory alg τ sg ξ 0) = 0 := by
        ext j c; simp [alg, zrGaussianProbeAlg]
      have hst0 : protocolWorkerStates alg τ sg ξ 0 0 = oracleStateInit d B := rfl
      rw [hw0, hqt0, hbs0, hqp0, hst0,
        variableBatchOracleStep_idle (τ 0) (sg 0) _ _ _ _ rfl] at hstep
      exact hstep
    have hrep1 : protocolReply alg τ sg ξ 1 ⟨0, hB⟩ ⟨0, hd⟩ = -(Lbar * ξ 1 0) := by
      have hstep := congrArg Prod.snd (protocolStep_eq_oracleStep alg τ sg ξ 1)
      rw [protocolWorker_def, protocolQueryTime_def, protocolBatchSize_def,
        protocolQueryPoints_def] at hstep
      have hw1 : alg.worker 1 (protocolHistory alg τ sg ξ 1) = 0 := rfl
      have hqt1 : alg.queryTime 1 (protocolHistory alg τ sg ξ 1) = τ 0 1 := rfl
      have hbs1 : alg.batchSize 1 (protocolHistory alg τ sg ξ 1) = 1 := rfl
      rw [hw1, hqt1, hbs1, hst1] at hstep
      have hge := variableBatchOracleStep_busy_ge (τ 0) (sg 0) (τ 0 1) 1
        (alg.queryPoints 1 (protocolHistory alg τ sg ξ 1)) (ξ 1 0)
        (s := ⟨0, 0, 1, true⟩) rfl (by simp)
      rw [hge] at hstep
      have hvec := congrFun hstep ⟨0, hB⟩
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ⟨0, hd⟩) hvec
      simp only [sg, statQuadStochGrad_apply, Pi.zero_apply, zero_sub, smul_neg,
        PiLp.neg_apply, PiLp.smul_apply, ↓reduceIte,
        smul_eq_mul, Nat.lt_one_iff] at h0
      exact h0
    have hnz1 : protocolHistory alg τ sg ξ 2 ⟨1, by omega⟩ ⟨0, hB⟩ ⟨0, hd⟩ ≠ 0 := by
      have heq : protocolHistory alg τ sg ξ 2 ⟨1, by omega⟩ = protocolReply alg τ sg ξ 1 := rfl
      rw [heq, hrep1]; exact neg_ne_zero.mpr (mul_ne_zero hL.ne' hξ)
    have hnz1' : protocolHistory alg τ sg ξ 4 ⟨1, by omega⟩ ⟨0, hB⟩ ⟨0, hd⟩ ≠ 0 := by
      have h43 := protocolHistory_castSucc alg τ sg ξ 3 (⟨1, by omega⟩ : Fin 3)
      have h32 := protocolHistory_castSucc alg τ sg ξ 2 (⟨1, by omega⟩ : Fin 2)
      have hstep4 : protocolHistory alg τ sg ξ 4 ⟨1, by omega⟩ =
          protocolHistory alg τ sg ξ 3 ⟨1, by omega⟩ := h43
      have hstep3 : protocolHistory alg τ sg ξ 3 ⟨1, by omega⟩ =
          protocolHistory alg τ sg ξ 2 ⟨1, by omega⟩ := h32
      rw [hstep4, hstep3]
      exact hnz1
    have hst2 : protocolWorkerStates alg τ sg ξ 2 0 = oracleStateInit d B := by
      have hstep := congrArg Prod.fst (protocolStep_eq_oracleStep alg τ sg ξ 1)
      rw [protocolWorker_def, protocolQueryTime_def, protocolBatchSize_def,
        protocolQueryPoints_def] at hstep
      have hw1 : alg.worker 1 (protocolHistory alg τ sg ξ 1) = 0 := rfl
      have hqt1 : alg.queryTime 1 (protocolHistory alg τ sg ξ 1) = τ 0 1 := rfl
      have hbs1 : alg.batchSize 1 (protocolHistory alg τ sg ξ 1) = 1 := rfl
      rw [hw1, hqt1, hbs1, hst1, variableBatchOracleStep_busy_ge (τ 0) (sg 0) _ _ _ _ rfl
        (by simp : (0 : ℝ) + τ 0 1 ≤ τ 0 1)] at hstep
      exact hstep
    have hst3 : protocolWorkerStates alg τ sg ξ 3 0 =
        ⟨τ 0 1, alg.queryPoints 2 (protocolHistory alg τ sg ξ 2), 1, true⟩ := by
      have hstep := congrArg Prod.fst (protocolStep_eq_oracleStep alg τ sg ξ 2)
      rw [protocolWorker_def, protocolQueryTime_def, protocolBatchSize_def,
        protocolQueryPoints_def] at hstep
      have hw2 : alg.worker 2 (protocolHistory alg τ sg ξ 2) = 0 := rfl
      have hqt2 : alg.queryTime 2 (protocolHistory alg τ sg ξ 2) = τ 0 1 := rfl
      have hbs2 : alg.batchSize 2 (protocolHistory alg τ sg ξ 2) = 1 := rfl
      rw [hw2, hqt2, hbs2, hst2, variableBatchOracleStep_idle (τ 0) (sg 0) _ _ _ _ rfl] at hstep
      exact hstep
    have hc3 : protocolIsCompletion alg τ sg ξ 3 = true := by
      rw [protocolIsCompletion_iff]
      have hw3 : protocolWorker alg τ sg ξ 3 = 0 := rfl
      have hqt3 : protocolQueryTime alg τ sg ξ 3 = 2 * τ 0 1 := rfl
      rw [hw3, hqt3, hst3]; exact ⟨rfl, by linarith⟩
    have hst4 : protocolWorkerStates alg τ sg ξ 4 0 = oracleStateInit d B := by
      have hstep := congrArg Prod.fst (protocolStep_eq_oracleStep alg τ sg ξ 3)
      rw [protocolWorker_def, protocolQueryTime_def, protocolBatchSize_def,
        protocolQueryPoints_def] at hstep
      have hw3 : alg.worker 3 (protocolHistory alg τ sg ξ 3) = 0 := rfl
      have hqt3 : alg.queryTime 3 (protocolHistory alg τ sg ξ 3) = 2 * τ 0 1 := rfl
      have hbs3 : alg.batchSize 3 (protocolHistory alg τ sg ξ 3) = 1 := rfl
      rw [hw3, hqt3, hbs3, hst3, variableBatchOracleStep_busy_ge (τ 0) (sg 0) _ _ _ _ rfl
        (by linarith : τ 0 1 + τ 0 1 ≤ 2 * τ 0 1)] at hstep
      exact hstep
    have hst5 : protocolWorkerStates alg τ sg ξ 5 0 =
        ⟨2 * τ 0 1, alg.queryPoints 4 (protocolHistory alg τ sg ξ 4), 1, true⟩ := by
      have hstep := congrArg Prod.fst (protocolStep_eq_oracleStep alg τ sg ξ 4)
      rw [protocolWorker_def, protocolQueryTime_def, protocolBatchSize_def,
        protocolQueryPoints_def] at hstep
      have hw4 : alg.worker 4 (protocolHistory alg τ sg ξ 4) = 0 := rfl
      have hqt4 : alg.queryTime 4 (protocolHistory alg τ sg ξ 4) = 2 * τ 0 1 := rfl
      have hbs4 : alg.batchSize 4 (protocolHistory alg τ sg ξ 4) = 1 := rfl
      rw [hw4, hqt4, hbs4, hst4, variableBatchOracleStep_idle (τ 0) (sg 0) _ _ _ _ rfl] at hstep
      exact hstep
    have hc5 : protocolIsCompletion alg τ sg ξ 5 = true := by
      rw [protocolIsCompletion_iff]
      have hw5 : protocolWorker alg τ sg ξ 5 = 0 := rfl
      have hqt5 : protocolQueryTime alg τ sg ξ 5 = 3 * τ 0 1 := rfl
      rw [hw5, hqt5, hst5]; exact ⟨rfl, by linarith⟩
    rcases hs with rfl | rfl
    · have hmem3 : (3, ⟨0, hB⟩) ∈ completedPointsByTime alg τ sg ξ t := by
        refine ⟨hc3, ?_, ?_⟩
        · change 2 * τ 0 1 ≤ t; linarith
        · have hw3 : protocolWorker alg τ sg ξ 3 = 0 := rfl
          rw [protocolCompletedBatchSize_def, hc3, hw3, hst3]; simp
      have hpt3 : protocolCompletedPoints alg τ sg ξ 3 ⟨0, hB⟩ = statQuadCenter d hd r 1 := by
        have hw3 : protocolWorker alg τ sg ξ 3 = 0 := rfl
        rw [protocolCompletedPoints_def, hc3, hw3, hst3]
        simp only [↓reduceIte]
        have hqp : alg.queryPoints 2 (protocolHistory alg τ sg ξ 2) ⟨0, hB⟩ =
            if (protocolHistory alg τ sg ξ 2 ⟨1, by omega⟩ ⟨0, hB⟩).ofLp ⟨0, hd⟩ ≠ 0 then
              statQuadCenter d hd r 1
            else 0 := rfl
        rw [hqp]
        simp only [hnz1, ne_eq, not_false_eq_true, ↓reduceIte]
      have hle := infGradNormSqByTime_le_of_mem alg τ (statQuadGrad d hd Lbar r 1) sg ξ t hmem3
      rw [hpt3, statQuadGrad_apply, sub_self, smul_zero, norm_zero, zero_pow two_ne_zero,
        ENNReal.ofReal_zero] at hle
      exact le_antisymm hle bot_le
    · have hmem5 : (5, ⟨0, hB⟩) ∈ completedPointsByTime alg τ sg ξ t := by
        refine ⟨hc5, ?_, ?_⟩
        · change 3 * τ 0 1 ≤ t; linarith
        · have hw5 : protocolWorker alg τ sg ξ 5 = 0 := rfl
          rw [protocolCompletedBatchSize_def, hc5, hw5, hst5]; simp
      have hpt5 : protocolCompletedPoints alg τ sg ξ 5 ⟨0, hB⟩ = statQuadCenter d hd r (-1) := by
        have hw5 : protocolWorker alg τ sg ξ 5 = 0 := rfl
        rw [protocolCompletedPoints_def, hc5, hw5, hst5]
        simp only [↓reduceIte]
        have hqp : alg.queryPoints 4 (protocolHistory alg τ sg ξ 4) ⟨0, hB⟩ =
            if (protocolHistory alg τ sg ξ 4 ⟨1, by omega⟩ ⟨0, hB⟩).ofLp ⟨0, hd⟩ ≠ 0 then
              statQuadCenter d hd r (-1)
            else 0 := rfl
        rw [hqp]
        simp only [hnz1', ne_eq, not_false_eq_true, ↓reduceIte]
      have hle := infGradNormSqByTime_le_of_mem alg τ (statQuadGrad d hd Lbar r (-1)) sg ξ t hmem5
      rw [hpt5, statQuadGrad_apply, sub_self, smul_zero, norm_zero, zero_pow two_ne_zero,
        ENNReal.ofReal_zero] at hle
      exact le_antisymm hle bot_le

/-- Single-output repair of `\label{lem:stat_lower_bound_time}` via Le Cam's two-point method,
Pinsker's inequality, and the Gaussian KL divergence formula: any measurable single-point
estimator `xHat` from `N` i.i.d. draws of `statQuadMeasure` suffers expected squared gradient norm
at least `min (σ ^ 2 / (64 * N), Lbar * Δ / 8)` on at least one of the two instances `s = ±1`. -/
theorem stat_lower_bound_single_output {d N : ℕ} (hd : 1 ≤ d) {Δ Lbar σ : ℝ}
    (hΔ : 0 < Δ) (hL : 0 < Lbar) (hσ : 0 < σ)
    (xHat : (Fin N → ℝ) → EuclideanSpace ℝ (Fin d)) (hxHat : Measurable xHat) :
    let r := statQuadRadius N Δ Lbar σ
    let P_pos := Measure.pi fun _ : Fin N ↦ statQuadMeasure Lbar σ r
    let P_neg := Measure.pi fun _ : Fin N ↦ statQuadMeasure Lbar σ (-r)
    ENNReal.ofReal (min (if N = 0 then Lbar * Δ / 8 else σ ^ 2 / (64 * (N : ℝ)))
        (Lbar * Δ / 8)) ≤
      max (∫⁻ z, ENNReal.ofReal (‖statQuadGrad d hd Lbar r 1 (xHat z)‖ ^ 2) ∂P_pos)
          (∫⁻ z, ENNReal.ofReal (‖statQuadGrad d hd Lbar r (-1) (xHat z)‖ ^ 2) ∂P_neg) := by
  intro r P_pos P_neg
  have hr_pos : 0 < r := by
    dsimp [r, statQuadRadius]; split_ifs with hN
    · positivity
    · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      exact lt_min (by positivity) (by positivity)
  have : IsProbabilityMeasure (statQuadMeasure Lbar σ r) := by
    dsimp [statQuadMeasure]; infer_instance
  have : IsProbabilityMeasure (statQuadMeasure Lbar σ (-r)) := by
    dsimp [statQuadMeasure]; infer_instance
  have : IsProbabilityMeasure P_pos := inferInstance
  have : IsProbabilityMeasure P_neg := inferInstance
  have : IsProbabilityMeasure (P_pos.map xHat) :=
    (Measure.isProbabilityMeasure_map_iff hxHat.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P_neg.map xHat) :=
    (Measure.isProbabilityMeasure_map_iff hxHat.aemeasurable).mpr inferInstance
  let E : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ‖statQuadGrad d hd Lbar r 1 x‖ ≤ ‖statQuadGrad d hd Lbar r (-1) x‖}
  have hcont_g : ∀ s : ℝ, Continuous (fun x ↦ ‖statQuadGrad d hd Lbar r s x‖) := fun s ↦ by
    have hfun : statQuadGrad d hd Lbar r s = fun x ↦ Lbar • (x - statQuadCenter d hd r s) :=
      funext fun x ↦ statQuadGrad_apply d hd Lbar r s x
    rw [hfun]
    exact continuous_norm.comp ((continuous_id.sub continuous_const).const_smul Lbar)
  have hE : MeasurableSet E :=
    measurableSet_le (hcont_g 1).measurable (hcont_g (-1)).measurable
  have htri : ∀ x : EuclideanSpace ℝ (Fin d),
      2 * (Lbar * r) ≤ ‖statQuadGrad d hd Lbar r 1 x‖ + ‖statQuadGrad d hd Lbar r (-1) x‖ := by
    intro x
    have hcoord : (statQuadGrad d hd Lbar r (-1) x - statQuadGrad d hd Lbar r 1 x).ofLp ⟨0, hd⟩ =
        2 * (Lbar * r) := by
      simp [statQuadGrad_apply, statQuadCenter_apply]
      ring
    calc
      2 * (Lbar * r)
        = ‖(statQuadGrad d hd Lbar r (-1) x - statQuadGrad d hd Lbar r 1 x).ofLp ⟨0, hd⟩‖ := by
          rw [hcoord, Real.norm_of_nonneg (by positivity)]
      _ ≤ ‖statQuadGrad d hd Lbar r (-1) x - statQuadGrad d hd Lbar r 1 x‖ :=
          PiLp.norm_apply_le _ (⟨0, hd⟩ : Fin d)
      _ ≤ ‖statQuadGrad d hd Lbar r (-1) x‖ + ‖statQuadGrad d hd Lbar r 1 x‖ := norm_sub_le _ _
      _ = ‖statQuadGrad d hd Lbar r 1 x‖ + ‖statQuadGrad d hd Lbar r (-1) x‖ := add_comm _ _
  have hmarkov_pos : ENNReal.ofReal ((Lbar * r) ^ 2) * (P_pos.map xHat) Eᶜ ≤
      ∫⁻ z, ENNReal.ofReal (‖statQuadGrad d hd Lbar r 1 (xHat z)‖ ^ 2) ∂P_pos := by
    have hf1 : Measurable (fun x ↦ ENNReal.ofReal (‖statQuadGrad d hd Lbar r 1 x‖ ^ 2)) :=
      ENNReal.continuous_ofReal.measurable.comp ((hcont_g 1).measurable.pow_const 2)
    rw [← lintegral_map hf1 hxHat]
    calc
      ENNReal.ofReal ((Lbar * r) ^ 2) * (P_pos.map xHat) Eᶜ
        = ∫⁻ x in Eᶜ, ENNReal.ofReal ((Lbar * r) ^ 2) ∂(P_pos.map xHat) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in Eᶜ, ENNReal.ofReal (‖statQuadGrad d hd Lbar r 1 x‖ ^ 2) ∂(P_pos.map xHat) := by
          refine setLIntegral_mono' hE.compl fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
          have hlt : ‖statQuadGrad d hd Lbar r (-1) x‖ < ‖statQuadGrad d hd Lbar r 1 x‖ :=
            not_le.mp hx
          have h1 : Lbar * r ≤ ‖statQuadGrad d hd Lbar r 1 x‖ := by linarith [htri x]
          exact pow_le_pow_left₀ (by positivity) h1 2
      _ ≤ ∫⁻ x, ENNReal.ofReal (‖statQuadGrad d hd Lbar r 1 x‖ ^ 2) ∂(P_pos.map xHat) :=
          setLIntegral_le_lintegral _ _
  have hmarkov_neg : ENNReal.ofReal ((Lbar * r) ^ 2) * (P_neg.map xHat) E ≤
      ∫⁻ z, ENNReal.ofReal (‖statQuadGrad d hd Lbar r (-1) (xHat z)‖ ^ 2) ∂P_neg := by
    have hf2 : Measurable (fun x ↦ ENNReal.ofReal (‖statQuadGrad d hd Lbar r (-1) x‖ ^ 2)) :=
      ENNReal.continuous_ofReal.measurable.comp ((hcont_g (-1)).measurable.pow_const 2)
    rw [← lintegral_map hf2 hxHat]
    calc
      ENNReal.ofReal ((Lbar * r) ^ 2) * (P_neg.map xHat) E
        = ∫⁻ x in E, ENNReal.ofReal ((Lbar * r) ^ 2) ∂(P_neg.map xHat) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in E, ENNReal.ofReal (‖statQuadGrad d hd Lbar r (-1) x‖ ^ 2) ∂(P_neg.map xHat) := by
          refine setLIntegral_mono' hE fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
          have hle : ‖statQuadGrad d hd Lbar r 1 x‖ ≤ ‖statQuadGrad d hd Lbar r (-1) x‖ := hx
          have h1 : Lbar * r ≤ ‖statQuadGrad d hd Lbar r (-1) x‖ := by linarith [htri x]
          exact pow_le_pow_left₀ (by positivity) h1 2
      _ ≤ ∫⁻ x, ENNReal.ofReal (‖statQuadGrad d hd Lbar r (-1) x‖ ^ 2) ∂(P_neg.map xHat) :=
          setLIntegral_le_lintegral _ _
  have hv_ne : statQuadVar Lbar σ ≠ 0 := by
    intro h
    have h0 : ((statQuadVar Lbar σ : ℝ≥0) : ℝ) = 0 := congrArg NNReal.toReal h
    rw [statQuadVar_def] at h0
    exact (by positivity : (0 : ℝ) < (σ / Lbar) ^ 2).ne' h0
  have hvar : ((statQuadVar Lbar σ : ℝ≥0) : ℝ) = (σ / Lbar) ^ 2 := by
    rw [statQuadVar_def]; rfl
  have hkl_pi : klDiv P_pos P_neg =
      ENNReal.ofReal ((N : ℝ) * (2 * r ^ 2 * Lbar ^ 2 / σ ^ 2)) := by
    dsimp [P_pos, P_neg, statQuadMeasure]
    rw [InformationTheory.klDiv_pi_gaussianReal (fun _ ↦ r) (fun _ ↦ -r)
      (fun _ ↦ hv_ne) (fun _ ↦ hv_ne)]
    congr 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hvar,
      div_self (pow_ne_zero 2 (div_ne_zero hσ.ne' hL.ne')), Real.log_one, zero_add]
    field_simp [hσ.ne', hL.ne']; ring
  have hkl_le : 2 * ((P_pos.map xHat).real E - (P_neg.map xHat).real E) ^ 2 ≤
      (N : ℝ) * (2 * r ^ 2 * Lbar ^ 2 / σ ^ 2) := by
    have h1 := (TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := P_pos.map xHat)
      (ν := P_neg.map xHat) hE).trans (InformationTheory.klDiv_map_le P_pos P_neg hxHat)
    rw [hkl_pi] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have htv : |(P_pos.map xHat).real E - (P_neg.map xHat).real E| ≤ 1 / 2 := by
    have hsq : ((P_pos.map xHat).real E - (P_neg.map xHat).real E) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      by_cases hN : N = 0
      · subst hN; simp only [Nat.cast_zero, zero_mul] at hkl_le; nlinarith
      · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
        have hr_le : r ≤ σ / (2 * Lbar * Real.sqrt N) := by
          dsimp [r, statQuadRadius]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hN]
          exact min_le_left _ _
        have hr_sq : r ^ 2 ≤ σ ^ 2 / (4 * Lbar ^ 2 * (N : ℝ)) := by
          calc
            r ^ 2 ≤ (σ / (2 * Lbar * Real.sqrt N)) ^ 2 := pow_le_pow_left₀ hr_pos.le hr_le 2
            _ = σ ^ 2 / (4 * Lbar ^ 2 * (N : ℝ)) := by
              rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hNpos.le]; ring
        have hrhs : (N : ℝ) * (2 * r ^ 2 * Lbar ^ 2 / σ ^ 2) ≤ 1 / 2 := by
          have hmul := mul_le_mul_of_nonneg_left hr_sq
            (by positivity : 0 ≤ (N : ℝ) * (2 * Lbar ^ 2 / σ ^ 2))
          have h1 : (N : ℝ) * (2 * r ^ 2 * Lbar ^ 2 / σ ^ 2) =
              (N : ℝ) * (2 * Lbar ^ 2 / σ ^ 2) * r ^ 2 := by ring
          have h2 : (N : ℝ) * (2 * Lbar ^ 2 / σ ^ 2) *
              (σ ^ 2 / (4 * Lbar ^ 2 * (N : ℝ))) = 1 / 2 := by
            field_simp [hNpos.ne', hL.ne', hσ.ne']; ring
          linarith
        linarith
    have habs_sq : |(P_pos.map xHat).real E - (P_neg.map xHat).real E| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rwa [sq_abs]
    nlinarith [abs_nonneg ((P_pos.map xHat).real E - (P_neg.map xHat).real E)]
  have hcompl : (P_pos.map xHat).real Eᶜ = 1 - (P_pos.map xHat).real E := by
    rw [measureReal_compl hE, probReal_univ]
  have hsum_prob : 1 / 2 ≤ (P_pos.map xHat).real Eᶜ + (P_neg.map xHat).real E := by
    rw [hcompl]; linarith [(abs_le.mp htv).2]
  have hmax_prob : ENNReal.ofReal (1 / 4) ≤ max ((P_pos.map xHat) Eᶜ) ((P_neg.map xHat) E) := by
    rcases le_or_gt (1 / 4 : ℝ) ((P_pos.map xHat).real Eᶜ) with h1 | h1
    · refine le_trans ?_ (le_max_left _ _)
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal h1
    · refine le_trans ?_ (le_max_right _ _)
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (by
        have h2 : (1 / 4 : ℝ) ≤ (P_neg.map xHat).real E := by linarith
        exact h2)
  have hbound_r : ENNReal.ofReal ((Lbar * r) ^ 2 / 4) ≤
      max (∫⁻ z, ENNReal.ofReal (‖statQuadGrad d hd Lbar r 1 (xHat z)‖ ^ 2) ∂P_pos)
          (∫⁻ z, ENNReal.ofReal (‖statQuadGrad d hd Lbar r (-1) (xHat z)‖ ^ 2) ∂P_neg) := by
    calc
      ENNReal.ofReal ((Lbar * r) ^ 2 / 4)
        = ENNReal.ofReal ((Lbar * r) ^ 2) * ENNReal.ofReal (1 / 4) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]; ring_nf
      _ ≤ ENNReal.ofReal ((Lbar * r) ^ 2) * max ((P_pos.map xHat) Eᶜ) ((P_neg.map xHat) E) := by
          gcongr
      _ = max (ENNReal.ofReal ((Lbar * r) ^ 2) * (P_pos.map xHat) Eᶜ)
              (ENNReal.ofReal ((Lbar * r) ^ 2) * (P_neg.map xHat) E) := mul_max _ _ _
      _ ≤ _ := max_le_max hmarkov_pos hmarkov_neg
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hbound_r
  dsimp [r, statQuadRadius]
  split_ifs with hN
  · rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Δ / Lbar)]
    have hval : Lbar ^ 2 * (2 * Δ / Lbar) / 4 = Lbar * Δ / 2 := by field_simp [hL.ne']; ring
    rw [hval, min_self]; linarith [mul_pos hL hΔ]
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rcases le_total (σ / (2 * Lbar * Real.sqrt N)) (Real.sqrt (2 * Δ / Lbar)) with hle | hle
    · rw [min_eq_left hle, mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hNpos.le]
      have hval :
          Lbar ^ 2 * (σ ^ 2 / (2 ^ 2 * Lbar ^ 2 * (N : ℝ))) / 4 = σ ^ 2 / (16 * (N : ℝ)) := by
        field_simp [hL.ne', hNpos.ne']; ring
      rw [hval]
      exact (min_le_left _ _).trans (by
        have : σ ^ 2 / (64 * (N : ℝ)) ≤ σ ^ 2 / (16 * (N : ℝ)) :=
          div_le_div_of_nonneg_left (sq_nonneg σ) (by positivity) (by linarith)
        exact this)
    · rw [min_eq_right hle, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Δ / Lbar)]
      have hval : Lbar ^ 2 * (2 * Δ / Lbar) / 4 = Lbar * Δ / 2 := by field_simp [hL.ne']; ring
      rw [hval]
      exact (min_le_right _ _).trans (by linarith [mul_pos hL hΔ])

/-- Causal truncation of a reply history `H` to steps whose query timestamp is at most `t`. -/
def histByTime {d n B : ℕ} (alg : ProtocolAlg d n B) (t : ℝ)
    (H : ℕ → Fin B → EuclideanSpace ℝ (Fin d)) (k : ℕ) : Fin B → EuclideanSpace ℝ (Fin d) :=
  if alg.queryTime k (histPrefix H k) ≤ t then H k else 0

theorem histByTime_def {d n B : ℕ} (alg : ProtocolAlg d n B) (t : ℝ)
    (H : ℕ → Fin B → EuclideanSpace ℝ (Fin d)) :
    histByTime alg t H =
      fun k ↦ if alg.queryTime k (histPrefix H k) ≤ t then H k else 0 := by rfl

@[simp, grind =]
theorem histByTime_apply {d n B : ℕ} (alg : ProtocolAlg d n B) (t : ℝ)
    (H : ℕ → Fin B → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    histByTime alg t H k = if alg.queryTime k (histPrefix H k) ≤ t then H k else 0 := by rfl

private lemma measurable_histByTime {d n B : ℕ} {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg)
    (t : ℝ) : Measurable (histByTime alg t) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  have hpre : Measurable (fun (H : ℕ → Fin B → EuclideanSpace ℝ (Fin d)) ↦ histPrefix H k) :=
    measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1
  exact Measurable.ite
    (measurableSet_le ((halg.measurable_queryTime k).comp hpre) measurable_const)
    (measurable_pi_apply k) measurable_const

private lemma histByTime_fullHistoryFromPool_congr {d n B : ℕ} {Ξ : Type*}
    {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg) {τ : Fin n → ℕ → ℝ}
    (hτ : IsBatchTimeModel τ)
    (sg : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    {pool₁ pool₂ : ℕ → Ξ} (t : ℝ)
    (hagree : ∀ m < completedSampleBudget (fun i ↦ τ i 1) t, pool₁ m = pool₂ m) :
    histByTime alg t (fullHistoryFromPool alg τ sg pool₁) =
      histByTime alg t (fullHistoryFromPool alg τ sg pool₂) := by
  have hpre_eq : ∀ pool k, histPrefix (fullHistoryFromPool alg τ sg pool) k =
      protocolHistoryFromPool alg τ sg pool k := fun pool k ↦ by
    ext r j c
    have h1 : histPrefix (fullHistoryFromPool alg τ sg pool) k r j =
        protocolReplyFromPool alg τ sg pool r.1 j := rfl
    have h2 : protocolHistoryFromPool alg τ sg pool k r j =
        protocolHistory alg τ sg (protocolPoolSamples alg τ sg pool) k r j := by
      rw [protocolHistoryFromPool_eq_protocolHistory]
    have h3 : protocolReplyFromPool alg τ sg pool r.1 j =
        protocolReply alg τ sg (protocolPoolSamples alg τ sg pool) r.1 j := by
      rw [protocolReplyFromPool_def, protocolHistoryFromPool_eq_protocolHistory, protocolReply_def]
    have h4 : protocolHistory alg τ sg (protocolPoolSamples alg τ sg pool) k r j =
        protocolReply alg τ sg (protocolPoolSamples alg τ sg pool) r.1 j := by
      rw [← histPrefix_fullHistory, histPrefix_apply, fullHistory_apply]
    rw [h1, h2, h3, h4]
  have hdir : ∀ p₁ p₂ : ℕ → Ξ,
      (∀ m < completedSampleBudget (fun i ↦ τ i 1) t, p₁ m = p₂ m) → ∀ k,
        alg.queryTime k (protocolHistoryFromPool alg τ sg p₁ k) ≤ t →
          protocolHistoryFromPool alg τ sg p₁ (k + 1) =
            protocolHistoryFromPool alg τ sg p₂ (k + 1) := by
    intro p₁ p₂ h12 k hkt
    set ξ₁ := protocolPoolSamples alg τ sg p₁
    have hused_le : protocolUsedFromPool alg τ sg p₁ k ≤
        completedSampleBudget (fun i ↦ τ i 1) t := by
      rw [protocolUsedFromPool_eq_card]
      have hsub : (Finset.range k).filter (fun r ↦ protocolIsCompletion alg τ sg ξ₁ r = true) ⊆
          (Finset.range k).filter (fun r ↦
            protocolIsCompletion alg τ sg ξ₁ r = true ∧ protocolQueryTime alg τ sg ξ₁ r ≤ t) := by
        intro r hr
        have hrp := Finset.mem_filter.mp hr
        have hrk := Finset.mem_range.mp hrp.1
        have hm := halg.queryTime_mono_of_le hrk.le (protocolHistory alg τ sg ξ₁ k)
        have heq : (fun i : Fin r ↦ protocolHistory alg τ sg ξ₁ k
            ⟨i.1, lt_of_lt_of_le i.2 hrk.le⟩) = protocolHistory alg τ sg ξ₁ r := by
          ext i j c; simp [← histPrefix_fullHistory]
        rw [heq] at hm
        have hkt' : alg.queryTime k (protocolHistory alg τ sg ξ₁ k) ≤ t := by
          rwa [← protocolHistoryFromPool_eq_protocolHistory]
        exact Finset.mem_filter.mpr ⟨hrp.1, hrp.2, hm.trans hkt'⟩
      exact (Finset.card_le_card hsub).trans (card_total_completions_range_le halg hτ sg ξ₁ t k)
    have hk_eq := protocolHistoryFromPool_congr_lt alg τ sg h12 hused_le
    rw [protocolHistoryFromPool_snoc, protocolHistoryFromPool_snoc, hk_eq]
    by_cases hc : isCompAtHistory alg τ k (protocolHistoryFromPool alg τ sg p₁ k) = true
    · have hc' : protocolIsCompletion alg τ sg ξ₁ k = true := by
        rw [protocolIsCompletion_def, ← protocolHistoryFromPool_eq_protocolHistory]; exact hc
      have hqt' : protocolQueryTime alg τ sg ξ₁ k ≤ t := by
        rw [protocolQueryTime_def, ← protocolHistoryFromPool_eq_protocolHistory]; exact hkt
      have hlt := protocolUsedFromPool_lt_budget halg hτ sg p₁ t hc' hqt'
      have hpeq : p₁ (usedAtHistory alg τ k (protocolHistoryFromPool alg τ sg p₁ k)) =
          p₂ (usedAtHistory alg τ k (protocolHistoryFromPool alg τ sg p₁ k)) :=
        h12 _ hlt
      congr 1
      rw [protocolReplyFromPool_def, protocolReplyFromPool_def, protocolHistoryFromPool_succ,
        protocolHistoryFromPool_succ, Fin.snoc_last, Fin.snoc_last, ← hk_eq, hpeq]
    · have hcf := Bool.eq_false_iff.mpr hc
      congr 1
      rw [protocolReplyFromPool_def, protocolReplyFromPool_def, protocolHistoryFromPool_succ,
        protocolHistoryFromPool_succ, Fin.snoc_last, Fin.snoc_last, ← hk_eq,
        histReply_eq_zero_of_not_isComp alg τ sg k _ _ hcf,
        histReply_eq_zero_of_not_isComp alg τ sg k _ _ hcf]
  ext k j c
  simp only [histByTime_apply, hpre_eq]
  by_cases h1 : alg.queryTime k (protocolHistoryFromPool alg τ sg pool₁ k) ≤ t
  · have hsucc := hdir pool₁ pool₂ hagree k h1
    have hpre : protocolHistoryFromPool alg τ sg pool₁ k =
        protocolHistoryFromPool alg τ sg pool₂ k := by
      ext r j' c'
      have hvec := congrFun (congrFun hsucc r.castSucc) j'
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp c') hvec
      simpa [protocolHistoryFromPool_snoc] using hcoord
    have h2 : alg.queryTime k (protocolHistoryFromPool alg τ sg pool₂ k) ≤ t := hpre ▸ h1
    simp only [h1, h2, ↓reduceIte]
    have hvec := congrFun (congrFun hsucc (Fin.last k)) j
    have hlast := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp c) hvec
    simpa [protocolReplyFromPool_def] using hlast
  · have h2 : ¬ alg.queryTime k (protocolHistoryFromPool alg τ sg pool₂ k) ≤ t := by
      intro h2
      have hsucc := hdir pool₂ pool₁ (fun m hm ↦ (hagree m hm).symm) k h2
      have hpre : protocolHistoryFromPool alg τ sg pool₂ k =
          protocolHistoryFromPool alg τ sg pool₁ k := by
        ext r j' c'
        have hvec := congrFun (congrFun hsucc r.castSucc) j'
        have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp c') hvec
        simpa [protocolHistoryFromPool_snoc] using hcoord
      exact h1 (hpre ▸ h2)
    simp only [h1, h2, ↓reduceIte]

/-- Protocol-transcript single-output repair of `\label{lem:stat_lower_bound_time}`: for any valid
protocol algorithm `alg` and any measurable readout `out` applied to the time-`t` transcript
`histByTime alg t (fullHistory alg τ sg ξ)`, the expected squared gradient norm at the output is
at least `min (σ ^ 2 / (64 * N(t)), Lbar * Δ / 8)` on at least one of the two Gaussian instances. -/
theorem stat_lower_bound_protocol_single_output {d n B : ℕ} (hd : 1 ≤ d) (hB : 1 ≤ B)
    {τ : Fin n → ℕ → ℝ} (hτ : IsBatchTimeModel τ) {Δ Lbar σ t : ℝ}
    (hΔ : 0 < Δ) (hL : 0 < Lbar) (hσ : 0 < σ)
    {alg : ProtocolAlg d n B} (halg : IsProtocolAlg alg)
    (out : (ℕ → Fin B → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (hout : Measurable out) :
    let N := completedSampleBudget (fun i ↦ τ i 1) t
    let r := statQuadRadius N Δ Lbar σ
    let sg := fun (_ : Fin n) ↦ statQuadStochGrad d hd Lbar
    ENNReal.ofReal (min (if N = 0 then Lbar * Δ / 8 else σ ^ 2 / (64 * (N : ℝ)))
        (Lbar * Δ / 8)) ≤
      max (∫⁻ ξ, ENNReal.ofReal
              (‖statQuadGrad d hd Lbar r 1 (out (histByTime alg t (fullHistory alg τ sg ξ)))‖ ^ 2)
            ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦
              statQuadMeasure Lbar σ r))
          (∫⁻ ξ, ENNReal.ofReal
              (‖statQuadGrad d hd Lbar r (-1)
                (out (histByTime alg t (fullHistory alg τ sg ξ)))‖ ^ 2)
            ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦
              statQuadMeasure Lbar σ (-r))) := by
  intro N r sg
  have hsg : ∀ i : Fin n, StronglyMeasurable (Function.uncurry (sg i)) := fun i ↦
    ((inOracleClass_statQuadStochGrad hd hB hτ hL hσ (r := r) (s := 1)).2.2.1 i
      |>.stronglyMeasurable_uncurry)
  have hm_trunc : Measurable (poolTrunc N (0 : ℝ)) := measurable_pi_iff.mpr fun m ↦ by
    by_cases hm : m < N
    · simpa [hm] using measurable_pi_apply (⟨m, hm⟩ : Fin N)
    · simp [hm, measurable_const]
  have hm_pool : Measurable (fullHistoryFromPool alg τ sg) := measurable_pi_iff.mpr fun k ↦
    (measurable_pi_apply (Fin.last k)).comp (measurable_protocolHistoryFromPool halg τ hsg (k + 1))
  let xHat : (Fin N → ℝ) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ out (histByTime alg t (fullHistoryFromPool alg τ sg (poolTrunc N 0 z)))
  have hxHat : Measurable xHat :=
    hout.comp ((measurable_histByTime halg t).comp (hm_pool.comp hm_trunc))
  have hcont_g : ∀ s : ℝ, Continuous (fun x ↦ ‖statQuadGrad d hd Lbar r s x‖) := fun s ↦ by
    have hfun : statQuadGrad d hd Lbar r s = fun x ↦ Lbar • (x - statQuadCenter d hd r s) :=
      funext fun x ↦ statQuadGrad_apply d hd Lbar r s x
    rw [hfun]
    exact continuous_norm.comp ((continuous_id.sub continuous_const).const_smul Lbar)
  have hred : ∀ (s m : ℝ),
      ∫⁻ ξ, ENNReal.ofReal
          (‖statQuadGrad d hd Lbar r s (out (histByTime alg t (fullHistory alg τ sg ξ)))‖ ^ 2)
        ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦
          statQuadMeasure Lbar σ m) =
      ∫⁻ z, ENNReal.ofReal (‖statQuadGrad d hd Lbar r s (xHat z)‖ ^ 2)
        ∂(Measure.pi fun _ : Fin N ↦ statQuadMeasure Lbar σ m) := fun s m ↦ by
    have : IsProbabilityMeasure (statQuadMeasure Lbar σ m) := by
      dsimp [statQuadMeasure]; infer_instance
    have hm_f : Measurable (fun H : ℕ → Fin B → EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (‖statQuadGrad d hd Lbar r s (out (histByTime alg t H))‖ ^ 2)) :=
      ENNReal.continuous_ofReal.measurable.comp (((hcont_g s).measurable.comp
        (hout.comp (measurable_histByTime halg t))).pow_const 2)
    rw [← lintegral_map hm_f (measurable_fullHistory halg τ hsg),
      map_fullHistory_eq_fromPool halg τ hsg (statQuadMeasure Lbar σ m),
      lintegral_map hm_f hm_pool]
    have hcongr : ∀ pool : ℕ → ℝ,
        histByTime alg t (fullHistoryFromPool alg τ sg pool) =
          histByTime alg t (fullHistoryFromPool alg τ sg (poolTrunc N 0 (fun j ↦ pool j.1))) :=
      fun pool ↦ histByTime_fullHistoryFromPool_congr halg hτ sg t fun k hk ↦ by
        have hkN : k < N := hk
        simp [hkN]
    have hlint_eq :
        ∫⁻ pool, ENNReal.ofReal
            (‖statQuadGrad d hd Lbar r s
              (out (histByTime alg t (fullHistoryFromPool alg τ sg pool)))‖ ^ 2)
          ∂(Measure.infinitePi fun _ : ℕ ↦ statQuadMeasure Lbar σ m) =
        ∫⁻ pool, ENNReal.ofReal (‖statQuadGrad d hd Lbar r s (xHat (fun j ↦ pool j.1))‖ ^ 2)
          ∂(Measure.infinitePi fun _ : ℕ ↦ statQuadMeasure Lbar σ m) :=
      lintegral_congr fun pool ↦ by dsimp only [xHat]; rw [hcongr pool]
    rw [hlint_eq]
    have hm_z : Measurable (fun z : Fin N → ℝ ↦
        ENNReal.ofReal (‖statQuadGrad d hd Lbar r s (xHat z)‖ ^ 2)) :=
      ENNReal.continuous_ofReal.measurable.comp (((hcont_g s).measurable.comp hxHat).pow_const 2)
    have hm_proj : Measurable (fun (pool : ℕ → ℝ) (j : Fin N) ↦ pool j.1) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1
    rw [← map_infinitePi_prefix (statQuadMeasure Lbar σ m) N, lintegral_map hm_z hm_proj]
  rw [hred 1 r, hred (-1) (-r)]
  exact stat_lower_bound_single_output hd hΔ hL hσ xHat hxHat

end GaussianTwoPoint

end Papers.arxiv_2605_08871

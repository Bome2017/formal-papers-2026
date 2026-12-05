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

public import Papers.arxiv_2605_08871.ChainLowerBound.Supermartingale

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Zero-Chain Parallel Time Lower Bound and Source-Errata Counterexamples

Expected infimal squared gradient lower bound and intermediate minimax time lower bound deduced from
the repaired Tyurin–Richtárik epoch-hitting tail bound in
`Papers.arxiv_2605_08871.ChainLowerBound.Supermartingale`, together with explicit genuine-carrier
counterexamples to the two compiled source discrepancies in `\label{def:zr}` and
`\label{eq:lb-time-raw}`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2605_08871` (re-exporting
`Papers.arxiv_2605_08871.ChainLowerBound.Supermartingale`):

* `chain_exp_infGradNormSq_gt_of_le`, `chain_minimaxTime_ge`: expected infimal squared gradient
  norm lower bound and intermediate minimax time lower bound.
* `counterexample_literal_zero_respecting`, `counterexample_eq_lb_time_raw_plus_sign`: explicit
  genuine-carrier counterexamples to the `\label{def:zr}` and `\label{eq:lb-time-raw}` errata.

## Source correspondence

From `arXiv:2605.08871v1`:

* `\label{def:zr}` (`paper.tex` lines 774–796): `counterexample_literal_zero_respecting`.
* `\label{eq:lb-time-raw}` (`paper.tex` lines 2607–2625):
  `prob_exists_completedPoint_coordProg_ge_le` (re-exported),
  `counterexample_eq_lb_time_raw_plus_sign`.
* `\label{eq:time-lb-intermediate}` (`paper.tex` lines 2625–2655):
  `chain_exp_infGradNormSq_gt_of_le`, `chain_minimaxTime_ge`.

## Formalization Notes

* `\label{def:zr}` (`arXiv:2605.08871v1`, `paper.tex` lines 774–796): the literal phrasing
  (`IsLiteralZeroRespecting`) refers to eventual completed batch gradients $G_{\mathrm{comp}}^s$
  for $s < r$ rather than replies received strictly before step $r$.
  `counterexample_literal_zero_respecting` exhibits a valid protocol algorithm and smooth oracle
  satisfying `IsLiteralZeroRespecting` everywhere while violating `IsZeroRespecting`.
* `\label{eq:lb-time-raw}` (`arXiv:2605.08871v1`, `paper.tex` lines 2617–2623): the displayed
  bound prints $\frac{T}{2} + \log\frac{1}{\delta}$ instead of
  $\frac{T}{2} - \log\frac{1}{\delta}$. `counterexample_eq_lb_time_raw_plus_sign` refutes the
  printed `+` sign on the exact rescaled zero-chain oracle (`inFuncClass_rescaledChain`,
  `inOracleClass_rescaledChain`, `IsZeroRespecting`), while
  `prob_exists_completedPoint_coordProg_ge_le` proves the repaired `-` form.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2605_08871

/-! ### Expected Infimal Gradient Bound and Intermediate Minimax Time Bound -/

section MinimaxBound

/-- Expected infimal squared gradient norm exceeds `ε` whenever `t` lies below the zero-chain
time threshold `(1 / 24) * (T / 2 - 1) * T(1 / p)`. -/
theorem chain_exp_infGradNormSq_gt_of_le {d n B : ℕ} [NeZero n]
    {τ : Fin n → ℕ → ℝ} {Δ Lbar σ ε t : ℝ}
    (hB : 1 ≤ B) (hτ : IsBatchTimeModel τ) (hLbar : 0 < Lbar) (hσ : 0 < σ) (hε : 0 < ε)
    (hTd : chainDim Δ Lbar σ ε ≤ d) {alg : ProtocolAlg d n B}
    (halg : IsProtocolAlg alg) (hzr : IsZeroRespecting alg) (ht0 : 0 ≤ t)
    (ht : t ≤ (1 / 24 : ℝ) * ((chainDim Δ Lbar σ ε : ℝ) / 2 - 1) *
      parallelBatchTime (fun i ↦ τ i 1) (1 / chainProb σ ε)) :
    let gradF := rescaledChainGrad hTd (chainL Lbar σ ε) (chainLambda Lbar σ ε)
    let sg := fun _ : Fin n ↦
      rescaledChainStochGrad hTd (chainL Lbar σ ε) (chainLambda Lbar σ ε) (chainProb σ ε)
    ENNReal.ofReal ε <
      ∫⁻ ξ, infGradNormSqByTime alg τ gradF sg ξ t
        ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦
          Optimization.zeroChainBernoulliMeasure (chainProb σ ε)) := by
  intro gradF sg
  let P := Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦
    Optimization.zeroChainBernoulliMeasure (chainProb σ ε)
  have hp0 : 0 < chainProb σ ε := chainProb_pos hσ hε
  have hp1 : chainProb σ ε ≤ 1 := chainProb_le_one σ ε
  have : IsProbabilityMeasure (Optimization.zeroChainBernoulliMeasure (chainProb σ ε)) :=
    Optimization.isProbabilityMeasure_zeroChainBernoulliMeasure hp0.le hp1
  set δ := Real.exp (-1 : ℝ)
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ_half : δ < 1 / 2 := by
    dsimp only [δ]
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hδ1 : δ < 1 := by linarith
  have hlogδ : Real.log (1 / δ) = 1 := by
    dsimp only [δ]; rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have htail := prob_exists_completedPoint_coordProg_ge_le hB hτ hLbar hσ hε hTd halg hzr
    hδ0 hδ1 ht0 (by rwa [hlogδ])
  let A : Set (ℕ → Fin n → ℝ) :=
    {ξ | ENNReal.ofReal (2 * ε) ≤ infGradNormSqByTime alg τ gradF sg ξ t}
  have ho := inOracleClass_rescaledChain hB hτ hLbar hσ hε hTd
  have hgrad_meas : Measurable gradF := by
    have hcont : Continuous gradF := by
      have hfun : gradF = fun x ↦
          (chainL Lbar σ ε * chainLambda Lbar σ ε / Optimization.zeroChainEll1) •
            liftFin hTd (Optimization.zeroChainGrad (chainDim Δ Lbar σ ε)
              ((chainLambda Lbar σ ε)⁻¹ • projFin hTd x)) := by
        ext x i
        dsimp only [gradF]
        rw [rescaledChainGrad_def]
      rw [hfun]
      exact ((continuous_liftFin hTd).comp
        ((Optimization.hasLipschitzGrad_zeroChainFn _).continuous_grad.comp
          ((continuous_projFin hTd).const_smul (chainLambda Lbar σ ε)⁻¹))).const_smul
        (chainL Lbar σ ε * chainLambda Lbar σ ε / Optimization.zeroChainEll1)
    exact hcont.measurable
  have hinf_meas : Measurable (fun ξ ↦ infGradNormSqByTime alg τ gradF sg ξ t) :=
    measurable_infGradNormSqByTime halg τ hgrad_meas
      (fun i ↦ (ho.2.2.1 i).stronglyMeasurable_uncurry) t
  have hA_meas : MeasurableSet A := measurableSet_le measurable_const hinf_meas
  have hAc_sub : Aᶜ ⊆ {ξ | ∃ k : ℕ, ∃ j : Fin B,
      (k, j) ∈ completedPointsByTime alg τ sg ξ t ∧
        chainDim Δ Lbar σ ε ≤
          Optimization.zeroChainProg 0 (protocolCompletedPoints alg τ sg ξ k j)} := by
    intro ξ hξ
    by_contra hno
    simp only [mem_ofPred_eq, not_exists, not_and, not_le] at hno
    apply hξ
    refine (le_infGradNormSqByTime_iff alg τ gradF sg ξ t).mpr fun k j hkj ↦ ?_
    exact ENNReal.ofReal_le_ofReal
      (norm_rescaledChainGrad_sq_gt_of_coordProg_lt hTd hLbar hσ hε (hno k j hkj)).le
  have hPAc_le : P Aᶜ ≤ ENNReal.ofReal δ := (measure_mono hAc_sub).trans htail
  have hPA_ge : ENNReal.ofReal (1 - δ) ≤ P A := by
    have hsum : P A + P Aᶜ = 1 := by
      rw [measure_add_measure_compl hA_meas, measure_univ]
    have h1 : ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ = 1 := by
      rw [← ENNReal.ofReal_add (by linarith) hδ0.le, sub_add_cancel, ENNReal.ofReal_one]
    have htop : ENNReal.ofReal δ ≠ ⊤ := ENNReal.ofReal_ne_top
    have hle : ENNReal.ofReal (1 - δ) + P Aᶜ ≤ P A + P Aᶜ := by
      rw [hsum, ← h1]
      exact add_le_add_right hPAc_le _
    exact (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top htop hPAc_le)).mp hle
  have hmarkov :=
    mul_meas_ge_le_lintegral₀ (μ := P) hinf_meas.aemeasurable (ENNReal.ofReal (2 * ε))
  have hstrict : ENNReal.ofReal ε < ENNReal.ofReal (2 * ε * (1 - δ)) :=
    (ENNReal.ofReal_lt_ofReal_iff (by nlinarith)).mpr (by nlinarith)
  calc ENNReal.ofReal ε
      < ENNReal.ofReal (2 * ε * (1 - δ)) := hstrict
    _ = ENNReal.ofReal (2 * ε) * ENNReal.ofReal (1 - δ) :=
        ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal (2 * ε) * P A := mul_le_mul_right hPA_ge _
    _ ≤ ∫⁻ ξ, infGradNormSqByTime alg τ gradF sg ξ t ∂P := hmarkov

/-- Intermediate minimax time complexity lower bound on the rescaled smoothed zero-chain
instance. -/
theorem chain_minimaxTime_ge {d n B : ℕ} [NeZero n] {τ : Fin n → ℕ → ℝ} {Δ Lbar σ ε : ℝ}
    (hB : 1 ≤ B) (hτ : IsBatchTimeModel τ) (hΔ : 0 < Δ) (hLbar : 0 < Lbar) (hσ : 0 < σ)
    (hε : 0 < ε) (hTd : chainDim Δ Lbar σ ε ≤ d) :
    ENNReal.ofReal ((1 / 24 : ℝ) * ((chainDim Δ Lbar σ ε : ℝ) / 2 - 1) *
      parallelBatchTime (fun i ↦ τ i 1) (1 / chainProb σ ε)) ≤
      minimaxTime d n B τ Δ Lbar σ ε := by
  by_cases hT2 : chainDim Δ Lbar σ ε ≤ 2
  · have hnonpos : (1 / 24 : ℝ) * ((chainDim Δ Lbar σ ε : ℝ) / 2 - 1) *
        parallelBatchTime (fun i ↦ τ i 1) (1 / chainProb σ ε) ≤ 0 := by
      have h1 : (chainDim Δ Lbar σ ε : ℝ) ≤ 2 := by exact_mod_cast hT2
      have hpt : 0 ≤ parallelBatchTime (fun i ↦ τ i 1) (1 / chainProb σ ε) :=
        parallelBatchTime_nonneg hτ.unitTime_pos (by have := chainProb_pos hσ hε; positivity)
      nlinarith
    rw [ENNReal.ofReal_eq_zero.mpr hnonpos]
    exact bot_le
  · have hd_pos : 0 < d := by omega
    let i₀ : Fin d := ⟨0, hd_pos⟩
    let e : ℝ → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ WithLp.toLp 2 fun j : Fin d ↦ if j = i₀ then z else 0
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ x i₀
    have he : Measurable e := by
      have hcont : Continuous e := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp ?_
        refine continuous_pi fun j ↦ ?_
        by_cases hj : j = i₀
        · simp only [hj, ↓reduceIte]; exact continuous_id
        · simp only [hj, ↓reduceIte]; exact continuous_const
      exact hcont.measurable
    have hg : Measurable g :=
      ((continuous_apply i₀).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))).measurable
    have hge : ∀ z : ℝ, g (e z) = z := fun z ↦ by simp [e, g]
    refine le_minimaxTime_of_retract_single
      (rescaledChainObj hTd (chainL Lbar σ ε) (chainLambda Lbar σ ε))
      (rescaledChainGrad hTd (chainL Lbar σ ε) (chainLambda Lbar σ ε))
      (fun _ ↦ Optimization.zeroChainBernoulliMeasure (chainProb σ ε))
      (fun _ ↦ rescaledChainStochGrad hTd (chainL Lbar σ ε) (chainLambda Lbar σ ε)
        (chainProb σ ε))
      (inFuncClass_rescaledChain hΔ hLbar hσ hε hTd)
      (inOracleClass_rescaledChain hB hτ hLbar hσ hε hTd)
      he hg hge (le_mixtureTimeToEps fun alg halg hzr ↦ le_algTimeToEps_of_lt fun t _ht_top ht_lt
          ↦ ?_)
    have hT0_pos : 0 < (1 / 24 : ℝ) * ((chainDim Δ Lbar σ ε : ℝ) / 2 - 1) *
        parallelBatchTime (fun i ↦ τ i 1) (1 / chainProb σ ε) := by
      have h1 : (2 : ℝ) < (chainDim Δ Lbar σ ε : ℝ) := by exact_mod_cast not_le.mp hT2
      have hpt : 0 < parallelBatchTime (fun i ↦ τ i 1) (1 / chainProb σ ε) :=
        parallelBatchTime_pos hτ.unitTime_pos (by have := chainProb_pos hσ hε; positivity)
      nlinarith
    have ht_real_lt : t.toReal < (1 / 24 : ℝ) * ((chainDim Δ Lbar σ ε : ℝ) / 2 - 1) *
        parallelBatchTime (fun i ↦ τ i 1) (1 / chainProb σ ε) := by
      have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top ht_lt
      rwa [ENNReal.toReal_ofReal hT0_pos.le] at this
    simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul] using
      chain_exp_infGradNormSq_gt_of_le hB hτ hLbar hσ hε hTd halg hzr
        ENNReal.toReal_nonneg ht_real_lt.le

end MinimaxBound

/-! ### Source-Errata Counterexamples -/

section SourceErrataCounterexamples

/-- Counterexample to the literal zero-respecting phrasing in `\label{def:zr}`: on a genuine
smooth function-oracle pair in `InFuncClass 1 1 1` and `InOracleClass 1 1 1`, there exists a
valid deterministic protocol algorithm satisfying `IsLiteralZeroRespecting` for every sample
realization `ξ`, yet querying a nonzero coordinate before any reply has been received and hence
violating `IsZeroRespecting`. -/
theorem counterexample_literal_zero_respecting :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (sg : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (alg : ProtocolAlg 1 1 1),
      InFuncClass 1 1 1 f gradF ∧
      InOracleClass 1 1 1 (fun _ _ ↦ 1) 1 1 gradF (fun _ ↦ Measure.dirac 0) sg ∧
      IsProtocolAlg alg ∧
      (∀ ξ : ℕ → Fin 1 → ℝ, IsLiteralZeroRespecting alg (fun _ _ ↦ 1) sg ξ) ∧
      ¬ IsZeroRespecting alg := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x - e₀‖ ^ 2
  let gradF : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ x - e₀
  let sg : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ x _ ↦ x - e₀
  let τ : Fin 1 → ℕ → ℝ := fun _ _ ↦ 1
  let qt : ℕ → ℝ := fun k ↦ match k with
    | 0 => 0
    | 1 => 0
    | k + 2 => (k + 1 : ℝ)
  let alg : ProtocolAlg 1 1 1 :=
    { queryTime := fun k _ ↦ qt k
      worker := fun _ _ ↦ 0
      batchSize := fun _ _ ↦ 1
      queryPoints := fun k _ _ ↦ if k = 1 then e₀ else 0 }
  have hτ : IsBatchTimeModel τ :=
    isBatchTimeModel_const ⟨fun _ ↦ zero_lt_one, fun _ _ _ ↦ le_rfl⟩
  have hf_deriv : ∀ x, HasFDerivAt f (innerSL ℝ (gradF x)) x := fun x ↦ by
    have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y - e₀)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x :=
      (hasFDerivAt_id x).sub_const e₀
    have hinner := hsub.inner ℝ hsub
    have hmul := hinner.const_mul (1 / 2 : ℝ)
    have hfeq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ⟪y - e₀, y - e₀⟫) = f := by
      ext y; simp [f]
    rw [hfeq] at hmul
    refine hmul.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      innerSL_apply_apply, smul_eq_mul, gradF]
    rw [real_inner_comm v (x - e₀)]
    ring
  have hf_cls : InFuncClass 1 1 1 f gradF := by
    rw [inFuncClass_iff]
    refine ⟨⟨zero_le_one, hf_deriv, fun x y ↦ ?_⟩, 0, fun x ↦ by dsimp [f]; positivity, ?_⟩
    · simp [gradF]
    · have he0 : ‖e₀‖ ^ 2 = 1 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [e₀]
      dsimp [f]; rw [zero_sub, norm_neg, he0]; norm_num
  have ho_cls : InOracleClass 1 1 1 τ 1 1 gradF (fun _ ↦ Measure.dirac 0) sg := by
    rw [inOracleClass_iff]
    refine ⟨le_rfl, hτ, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · rw [isUnbiasedBoundedVar_iff]
      refine ⟨inferInstance, zero_le_one,
        ((continuous_fst.sub continuous_const).stronglyMeasurable),
        fun x ↦ memLp_const _, fun x ↦ by simp [sg, gradF], fun x ↦ by simp [sg, gradF]⟩
    · rw [isMeanSquaredSmooth_iff]
      refine ⟨zero_lt_one, fun x y ↦ by simp only [sg]; exact integrable_const _,
        fun x y ↦ by simp [sg]⟩
  have halg : IsProtocolAlg alg := by
    rw [isProtocolAlg_iff]
    refine ⟨fun _ ↦ measurable_const, fun _ ↦ measurable_const, fun _ ↦ measurable_const,
      fun _ ↦ measurable_const, fun k _ ↦ ?_, fun k _ ↦ ?_, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun _ _ j hj ↦ absurd j.2 (not_lt.mpr hj)⟩
    · cases k with
      | zero => exact le_rfl
      | succ k => cases k <;> dsimp [alg, qt] <;> positivity
    · cases k with
      | zero => dsimp [alg, qt]; exact le_rfl
      | succ k => cases k <;> dsimp [alg, qt] <;> (push_cast; linarith)
  have hnot_zr : ¬ IsZeroRespecting alg := by
    intro hzr
    have hnz : alg.queryPoints 1 (fun _ _ ↦ 0) 0 0 ≠ 0 := by
      simp [alg, e₀]
    obtain ⟨s, j', hsj⟩ := hzr 1 (fun _ _ ↦ 0) 0 0 hnz
    exact hsj rfl
  have hlit : ∀ ξ : ℕ → Fin 1 → ℝ, IsLiteralZeroRespecting alg τ sg ξ := by
    intro ξ
    rw [isLiteralZeroRespecting_def]
    intro r j c hnz
    have hr1 : r = 1 := by
      by_contra hne
      apply hnz
      simp [protocolQueryPoints_def, alg, hne]
    subst hr1
    have hcomp0 : protocolIsCompletion alg τ sg ξ 0 = false := protocolIsCompletion_zero alg τ sg ξ
    have hst1 : replayWorkerStates alg τ 1 (protocolHistory alg τ sg ξ 1) =
        (fun _ ↦ ⟨0, fun _ ↦ 0, 1, true⟩, fun _ ↦ 0) := by
      rw [replayWorkerStates_succ]
      have hprev0 : (fun r : Fin 0 ↦ protocolHistory alg τ sg ξ 1 r.castSucc) = Fin.elim0 :=
        funext fun r ↦ Fin.elim0 r
      simp only [hprev0, replayWorkerStates_zero, oracleStateInit_busy, Bool.not_false, ↓reduceIte]
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · fin_cases i; simp [alg, qt]
      · fin_cases i; simp [alg]
    have hcomp1 : protocolIsCompletion alg τ sg ξ 1 = false := by
      rw [protocolIsCompletion_def, isCompAtHistory_eq, hst1]
      norm_num [alg, qt, τ]
    have hst2 : replayWorkerStates alg τ 2 (protocolHistory alg τ sg ξ 2) =
        (fun _ ↦ ⟨0, fun _ ↦ 0, 1, true⟩, fun _ ↦ 0) := by
      rw [replayWorkerStates_succ]
      have hprev1 : (fun r : Fin 1 ↦ protocolHistory alg τ sg ξ 2 r.castSucc) =
          protocolHistory alg τ sg ξ 1 := funext (protocolHistory_castSucc alg τ sg ξ 1)
      rw [hprev1]
      dsimp only
      rw [hst1]
      norm_num [alg, qt, τ]
    have hcomp2 : protocolIsCompletion alg τ sg ξ 2 = true := by
      rw [protocolIsCompletion_def, isCompAtHistory_eq, hst2]
      norm_num [alg, qt, τ]
    have hsub2 : protocolCompletedSubmitStep alg τ sg ξ 2 = 0 := by
      simp only [protocolCompletedSubmitStep_eq, hcomp2, ↓reduceIte,
        protocolWorkerSubmitStep_eq, hst2]
    have hex : ∃ k, protocolIsCompletion alg τ sg ξ k = true ∧
        protocolCompletedSubmitStep alg τ sg ξ k = 0 := ⟨2, hcomp2, hsub2⟩
    have hfind : ∀ (inst : DecidablePred fun k ↦
        protocolIsCompletion alg τ sg ξ k = true ∧
          protocolCompletedSubmitStep alg τ sg ξ k = 0),
        @Nat.find _ inst hex = 2 := fun inst ↦ by
      refine le_antisymm (@Nat.find_min' _ inst hex 2 ⟨hcomp2, hsub2⟩) ?_
      by_contra hlt; push Not at hlt
      have hspec := (@Nat.find_spec _ inst hex).1
      interval_cases h : @Nat.find _ inst hex
      · rw [hcomp0] at hspec; cases hspec
      · rw [hcomp1] at hspec; cases hspec
    refine ⟨0, Nat.zero_lt_one, 0, ?_⟩
    rw [protocolSubmittedBatchGrad_eq]
    simp only [hex, ↓reduceDIte]
    rw [hfind, protocolReply_eq, histReply_def]
    have hcomp2' : isCompAtHistory alg τ 2 (protocolHistory alg τ sg ξ 2) = true := by
      rwa [← protocolIsCompletion_def]
    simp only [hcomp2', ↓reduceIte, hst2]
    fin_cases c
    simp [sg, e₀]
  exact ⟨f, gradF, sg, alg, hf_cls, ho_cls, halg, hlit, hnot_zr⟩

/-- Counterexample to the printed `+ Real.log (1 / δ)` sign in `\label{eq:lb-time-raw}`: on the
exact rescaled zero-chain instance (`Δ = 24`, `Lbar = 328`, `σ = 1`, `ε = 1`, `n = B = d = 1`,
`τ = 1`, `T = 1`, `p = 1`) with `δ = exp (-24)`, a valid zero-respecting algorithm reaches
`zeroChainProg 0 ≥ T` within the printed `+ log (1 / δ)` time budget with probability `1 > δ`. -/
theorem counterexample_eq_lb_time_raw_plus_sign :
    let Δ : ℝ := 24
    let Lbar : ℝ := 328
    let σ : ℝ := 1
    let ε : ℝ := 1
    let τ : Fin 1 → ℕ → ℝ := fun _ _ ↦ 1
    let δ : ℝ := Real.exp (-24 : ℝ)
    ∃ (hTd : chainDim Δ Lbar σ ε ≤ 1) (alg : ProtocolAlg 1 1 1),
      InFuncClass 1 Δ Lbar
        (rescaledChainObj hTd (chainL Lbar σ ε) (chainLambda Lbar σ ε))
        (rescaledChainGrad hTd (chainL Lbar σ ε) (chainLambda Lbar σ ε)) ∧
      InOracleClass 1 1 1 τ σ Lbar
        (rescaledChainGrad hTd (chainL Lbar σ ε) (chainLambda Lbar σ ε))
        (fun _ ↦ Optimization.zeroChainBernoulliMeasure (chainProb σ ε))
        (fun _ ↦ rescaledChainStochGrad hTd (chainL Lbar σ ε) (chainLambda Lbar σ ε)
          (chainProb σ ε)) ∧
      IsProtocolAlg alg ∧
      IsZeroRespecting alg ∧
      0 < δ ∧ δ < 1 ∧
      let t := (1 / 24 : ℝ) * ((chainDim Δ Lbar σ ε : ℝ) / 2 + Real.log (1 / δ)) *
        parallelBatchTime (fun i ↦ τ i 1) (1 / chainProb σ ε)
      let sg := fun _ : Fin 1 ↦
        rescaledChainStochGrad hTd (chainL Lbar σ ε) (chainLambda Lbar σ ε) (chainProb σ ε)
      ENNReal.ofReal δ <
        (Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin 1 ↦
            Optimization.zeroChainBernoulliMeasure (chainProb σ ε))
          {ξ | ∃ k : ℕ, ∃ j : Fin 1,
            (k, j) ∈ completedPointsByTime alg τ sg ξ t ∧
              chainDim Δ Lbar σ ε ≤
                Optimization.zeroChainProg 0 (protocolCompletedPoints alg τ sg ξ k j)} := by
  intro Δ Lbar σ ε τ δ
  have hΔ : 0 < Δ := by norm_num [Δ]
  have hLbar : 0 < Lbar := by norm_num [Lbar]
  have hσ : 0 < σ := by norm_num [σ]
  have hε : 0 < ε := by norm_num [ε]
  have hp_eq : chainProb σ ε = 1 := by
    rw [chainProb_def, Optimization.zeroChainVarsigma_def]
    norm_num [σ, ε]
  have hT_eq : chainDim Δ Lbar σ ε = 1 := by
    rw [chainDim_eq_floor, hp_eq, Optimization.zeroChainDelta0_def,
      Optimization.zeroChainEll1Bar_def]
    norm_num [Δ, Lbar, ε]
  have hTd : chainDim Δ Lbar σ ε ≤ 1 := by omega
  have hτ : IsBatchTimeModel τ :=
    isBatchTimeModel_const ⟨fun _ ↦ zero_lt_one, fun _ _ _ ↦ le_rfl⟩
  let qt : ℕ → ℝ := fun k ↦ match k with
    | 0 => 0
    | 1 => 1
    | 2 => 1
    | k + 3 => (k + 2 : ℝ)
  let alg : ProtocolAlg 1 1 1 :=
    { queryTime := fun k _ ↦ qt k
      worker := fun _ _ ↦ 0
      batchSize := fun _ _ ↦ 1
      queryPoints := fun k hist _ ↦ if hk : k = 2 then hist ⟨1, by omega⟩ 0 else 0 }
  have halg : IsProtocolAlg alg := by
    rw [isProtocolAlg_iff]
    refine ⟨fun _ ↦ measurable_const, fun _ ↦ measurable_const, fun _ ↦ measurable_const,
      fun k ↦ ?_, fun k _ ↦ ?_, fun k _ ↦ ?_, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun _ _ j hj ↦ absurd j.2 (not_lt.mpr hj)⟩
    · refine measurable_pi_iff.mpr fun _ ↦ ?_
      by_cases hk : k = 2
      · subst hk
        exact (measurable_pi_apply (0 : Fin 1)).comp
          (measurable_pi_apply (⟨1, by omega⟩ : Fin 2))
      · simp [alg, hk, measurable_const]
    · cases k with
      | zero => exact le_rfl
      | succ k =>
        cases k with
        | zero => dsimp [alg, qt]; norm_num
        | succ k => cases k <;> dsimp [alg, qt] <;> positivity
    · cases k with
      | zero => dsimp [alg, qt]; norm_num
      | succ k =>
        cases k with
        | zero => dsimp [alg, qt]; norm_num
        | succ k => cases k <;> dsimp [alg, qt] <;> (push_cast; linarith)
  have hzr : IsZeroRespecting alg := by
    rw [isZeroRespecting_iff]
    intro k hist j c hnz
    by_cases hk : k = 2
    · subst hk
      refine ⟨⟨1, by omega⟩, 0, ?_⟩
      simpa [alg] using hnz
    · exfalso; apply hnz; simp [alg, hk]
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ1 : δ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  refine ⟨hTd, alg, inFuncClass_rescaledChain hΔ hLbar hσ hε hTd,
    inOracleClass_rescaledChain le_rfl hτ hLbar hσ hε hTd, halg, hzr, hδ0, hδ1, ?_⟩
  set t := (1 / 24 : ℝ) * ((chainDim Δ Lbar σ ε : ℝ) / 2 + Real.log (1 / δ)) *
    parallelBatchTime (fun i ↦ τ i 1) (1 / chainProb σ ε)
  set sg := fun _ : Fin 1 ↦
    rescaledChainStochGrad hTd (chainL Lbar σ ε) (chainLambda Lbar σ ε) (chainProb σ ε)
  have ht_ge_two : (2 : ℝ) ≤ t := by
    have hlog : Real.log (1 / δ) = 24 := by
      dsimp only [δ]; rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    have hpbt : parallelBatchTime (fun i ↦ τ i 1) (1 / chainProb σ ε) = 2 := by
      rw [hp_eq, div_one]
      have hconst := parallelBatchTime_const (n := 1) (τ₀ := (1 : ℝ)) (S := 1)
        zero_lt_one zero_le_one
      dsimp only [τ]
      rw [hconst]
      norm_num
    dsimp only [t]; rw [hT_eq, hlog, hpbt]; norm_num
  have hgrad0_ne : rescaledChainStochGrad hTd (chainL Lbar σ ε) (chainLambda Lbar σ ε)
      (chainProb σ ε) 0 1 ≠ 0 := by
    have heq : rescaledChainStochGrad hTd (chainL Lbar σ ε) (chainLambda Lbar σ ε)
        (chainProb σ ε) 0 1 =
        rescaledChainGrad hTd (chainL Lbar σ ε) (chainLambda Lbar σ ε) 0 := by
      rw [rescaledChainStochGrad_def, rescaledChainGrad_def,
        Optimization.zeroChainSmoothedGrad_def, hp_eq, div_one, sub_self, zero_smul, add_zero]
    rw [heq]
    have hgt := norm_rescaledChainGrad_sq_gt_of_coordProg_lt hTd hLbar hσ hε (x := 0)
      (by rw [Optimization.zeroChainProg_zero_right le_rfl, hT_eq]; exact zero_lt_one)
    intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero] at hgt
    linarith
  have hprog_g0 : 1 ≤ Optimization.zeroChainProg 0
      (rescaledChainStochGrad hTd (chainL Lbar σ ε) (chainLambda Lbar σ ε)
        (chainProb σ ε) 0 1) := by
    have hc0 : rescaledChainStochGrad hTd (chainL Lbar σ ε) (chainLambda Lbar σ ε)
        (chainProb σ ε) 0 1 0 ≠ 0 := by
      intro h0
      apply hgrad0_ne
      ext i; fin_cases i; exact h0
    have hlt := Optimization.lt_zeroChainProg_of_lt_abs (α := 0) (i :=
      (0 : Fin 1)) (abs_pos.mpr hc0)
    exact hlt
  let P := Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin 1 ↦
    Optimization.zeroChainBernoulliMeasure (chainProb σ ε)
  have hμ1 : Optimization.zeroChainBernoulliMeasure (chainProb σ ε) = Measure.dirac (1 : ℝ) := by
    rw [hp_eq, Optimization.zeroChainBernoulliMeasure_def]; simp
  have hξ1_prob : P {ξ | ξ 1 0 = 1} = 1 := by
    have hmeas1 : Measurable (fun ξ : ℕ → Fin 1 → ℝ ↦ ξ 1 0) :=
      (measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply 1)
    have hmap1 : P.map (fun ξ : ℕ → Fin 1 → ℝ ↦ ξ 1 0) = Measure.dirac (1 : ℝ) := by
      have : IsProbabilityMeasure (Optimization.zeroChainBernoulliMeasure (chainProb σ ε)) := by
        rw [hμ1]; infer_instance
      rw [show (fun ξ : ℕ → Fin 1 → ℝ ↦ ξ 1 0) =
          (Function.eval (0 : Fin 1) : (Fin 1 → ℝ) → ℝ) ∘
            (Function.eval (1 : ℕ) : (ℕ → Fin 1 → ℝ) → Fin 1 → ℝ) from rfl,
        ← Measure.map_map (measurable_pi_apply 0) (measurable_pi_apply 1),
        Measure.infinitePi_map_eval,
        (measurePreserving_eval _ (0 : Fin 1)).map_eq, hμ1]
    have hset : {ξ : ℕ → Fin 1 → ℝ | ξ 1 0 = 1} = (fun ξ ↦ ξ 1 0) ⁻¹' {1} := rfl
    rw [hset, ← Measure.map_apply hmeas1 (measurableSet_singleton 1), hmap1]
    simp
  have hsub : {ξ | ξ 1 0 = 1} ⊆ {ξ | ∃ k : ℕ, ∃ j : Fin 1,
      (k, j) ∈ completedPointsByTime alg τ sg ξ t ∧
        chainDim Δ Lbar σ ε ≤
          Optimization.zeroChainProg 0 (protocolCompletedPoints alg τ sg ξ k j)} := by
    intro ξ hξ1
    have hst1 : replayWorkerStates alg τ 1 (protocolHistory alg τ sg ξ 1) =
        (fun _ ↦ ⟨0, fun _ ↦ 0, 1, true⟩, fun _ ↦ 0) := by
      rw [replayWorkerStates_succ]
      have hprev0 : (fun r : Fin 0 ↦ protocolHistory alg τ sg ξ 1 r.castSucc) = Fin.elim0 :=
        funext fun r ↦ Fin.elim0 r
      simp only [hprev0, replayWorkerStates_zero, oracleStateInit_busy, Bool.not_false, ↓reduceIte]
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · fin_cases i; simp [alg, qt]
      · fin_cases i; simp [alg]
    have hcomp1 : isCompAtHistory alg τ 1 (protocolHistory alg τ sg ξ 1) = true := by
      rw [isCompAtHistory_eq, hst1]; norm_num [alg, qt, τ]
    have hrep1 : protocolHistory alg τ sg ξ 2 ⟨1, by omega⟩ 0 =
        rescaledChainStochGrad hTd (chainL Lbar σ ε) (chainLambda Lbar σ ε)
          (chainProb σ ε) 0 1 := by
      change protocolReply alg τ sg ξ 1 0 = _
      have hw : protocolWorker alg τ sg ξ 1 = 0 := Subsingleton.elim _ _
      simp only [protocolReply_eq, histReply_def, hcomp1, ↓reduceIte, hst1, hw]
      have hξ1' : ξ 1 0 = 1 := hξ1
      simp [sg, hξ1']
    have hst2 : replayWorkerStates alg τ 2 (protocolHistory alg τ sg ξ 2) =
        (fun _ ↦ oracleStateInit 1 1, fun _ ↦ 0) := by
      rw [replayWorkerStates_succ]
      have hprev1 : (fun r : Fin 1 ↦ protocolHistory alg τ sg ξ 2 r.castSucc) =
          protocolHistory alg τ sg ξ 1 := funext (protocolHistory_castSucc alg τ sg ξ 1)
      rw [hprev1]
      dsimp only
      rw [hst1]
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · fin_cases i; norm_num [alg, qt, τ]
      · fin_cases i; norm_num [alg, qt, τ]
    have hst3 : replayWorkerStates alg τ 3 (protocolHistory alg τ sg ξ 3) =
        (fun _ ↦ ⟨1, fun _ ↦ rescaledChainStochGrad hTd (chainL Lbar σ ε)
          (chainLambda Lbar σ ε) (chainProb σ ε) 0 1, 1, true⟩, fun _ ↦ 2) := by
      rw [replayWorkerStates_succ]
      have hprev2 : (fun r : Fin 2 ↦ protocolHistory alg τ sg ξ 3 r.castSucc) =
          protocolHistory alg τ sg ξ 2 := funext (protocolHistory_castSucc alg τ sg ξ 2)
      rw [hprev2]
      dsimp only
      rw [hst2]
      simp only [oracleStateInit_busy, Bool.not_false, ↓reduceIte]
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · fin_cases i
        change (Function.update (fun _ : Fin 1 ↦ oracleStateInit 1 1)
          (alg.worker 2 (protocolHistory alg τ sg ξ 2))
          ⟨qt 2, alg.queryPoints 2 (protocolHistory alg τ sg ξ 2), 1, true⟩) 0 = _
        have hw2 : alg.worker 2 (protocolHistory alg τ sg ξ 2) = 0 := Subsingleton.elim _ _
        rw [hw2, Function.update_self]
        simp only [alg, qt, ↓reduceDIte, hrep1]
      · fin_cases i; simp [alg]
    have hcomp3 : protocolIsCompletion alg τ sg ξ 3 = true := by
      rw [protocolIsCompletion_def, isCompAtHistory_eq, hst3]; norm_num [alg, qt, τ]
    refine ⟨3, 0, ⟨hcomp3, ?_, ?_⟩, ?_⟩
    · rw [protocolQueryTime_def]; simpa [alg, qt] using ht_ge_two
    · simp only [protocolCompletedBatchSize_def, hcomp3, ↓reduceIte,
        protocolWorkerStates_def, hst3]
      exact zero_lt_one
    · simp only [protocolCompletedPoints_def, hcomp3, ↓reduceIte,
        protocolWorkerStates_def, hst3]
      calc chainDim Δ Lbar σ ε = 1 := hT_eq
        _ ≤ Optimization.zeroChainProg 0 _ := hprog_g0
  have hprob_one : (1 : ℝ≥0∞) ≤ P {ξ | ∃ k : ℕ, ∃ j : Fin 1,
      (k, j) ∈ completedPointsByTime alg τ sg ξ t ∧
        chainDim Δ Lbar σ ε ≤
          Optimization.zeroChainProg 0 (protocolCompletedPoints alg τ sg ξ k j)} := by
    rw [← hξ1_prob]; exact measure_mono hsub
  have hlt_one : ENNReal.ofReal δ < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hδ1
  exact lt_of_lt_of_le hlt_one hprob_one

end SourceErrataCounterexamples

end Papers.arxiv_2605_08871

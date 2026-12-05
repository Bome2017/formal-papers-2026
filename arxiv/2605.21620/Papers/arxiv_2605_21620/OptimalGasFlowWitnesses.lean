module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhant Misra, Marc Vuffray, Anatoly
   Zlotnik, Aleksandr M. Rudkevich, "General Revenue Adequacy Conditions for Energy Transport
   Networks", arXiv:2605.21620, https://arxiv.org/abs/2605.21620. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21620.OptimalGasFlow

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Steady-State Optimal Gas Flow Counterexamples and Active-Compressor Witness

Explicit two-node counterexamples and active-compressor witness accompanying Section 3.2 of Misra,
Vuffray, Zlotnik, and Rudkevich (`arXiv:2605.21620`).

## Main declarations

1. **`theorem3_counterexample`**: demonstrates that nodal common-pressure
   (`SatisfiesNodalCommonPressure`) without pipe pressure bound compatibility
   (`SatisfiesCommonPressure`) fails star-shapedness, lifted local star-shapedness, and revenue
   adequacy even under MFCQ (`netRevenue = -2`).
2. **`theorem3_compCost_counterexample`**: demonstrates that non-monotone decreasing compressor
   operating costs invalidate revenue adequacy even under `SatisfiesCommonPressure`, MFCQ, and
   `C¹` smoothness (`netRevenue = -2`).
3. **`theorem3_positive_witness`**: active-compressor witness (`α = 5 / 2 > 1`) verifying joint
   satisfiability of all hypotheses of `gasOptimal_isRevenueAdequate` with strictly positive net
   revenue (`netRevenue = 4 > 0`).

## Source correspondence

Anchored to `main.tex` (`\label{sec:ssogf}`):
- `\label{as:common_pressure_point}` and `\label{thm:gas_ss_star}` (`theorem3_counterexample`,
  `theorem3_compCost_counterexample`, `theorem3_positive_witness`).
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2605_21620

section CounterexamplesAndWitnesses

private lemma hasDerivAt_mul_abs (t₀ : ℝ) : HasDerivAt (fun t : ℝ ↦ t * |t|) (2 * |t₀|) t₀ := by
  rcases lt_trichotomy t₀ 0 with ht | rfl | ht
  · have hev : (fun t : ℝ ↦ t * |t|) =ᶠ[𝓝 t₀] (fun t ↦ -(t * t)) := by
      filter_upwards [Iio_mem_nhds ht] with t ht'; rw [abs_of_neg ht']; ring
    have hd0 : HasDerivAt (fun t : ℝ ↦ t * t) (1 * t₀ + t₀ * 1) t₀ :=
      (hasDerivAt_id t₀).mul (hasDerivAt_id t₀)
    have hd : HasDerivAt (fun t : ℝ ↦ -(t * t)) (-(1 * t₀ + t₀ * 1)) t₀ := hd0.neg
    rw [abs_of_neg ht]; convert hd.congr_of_eventuallyEq hev using 1; ring
  · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope]
    have hlim : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using (continuous_abs.continuousWithinAt (s := ({0} : Set ℝ)ᶜ) (x := (0 : ℝ))).tendsto
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ)] with t (ht : t ≠ 0)
    simp [slope_def_field, ht]
  · have hev : (fun t : ℝ ↦ t * |t|) =ᶠ[𝓝 t₀] (fun t ↦ t * t) := by
      filter_upwards [Ioi_mem_nhds ht] with t ht'; rw [abs_of_pos ht']
    have hd : HasDerivAt (fun t : ℝ ↦ t * t) (1 * t₀ + t₀ * 1) t₀ :=
      (hasDerivAt_id t₀).mul (hasDerivAt_id t₀)
    rw [abs_of_pos ht]; convert hd.congr_of_eventuallyEq hev using 1; ring

private abbrev twoNodeGraph : SimpleGraph (Fin 2) := SimpleGraph.completeGraph (Fin 2)
private abbrev e01 : twoNodeGraph.edgeSet := ⟨s(0, 1), by simp⟩

private lemma twoNode_edge_eq (e : twoNodeGraph.edgeSet) : e = e01 := by
  obtain ⟨z, hz⟩ := e; refine Sym2.inductionOn z (fun a b hz ↦ ?_) hz
  fin_cases a <;> fin_cases b <;> [exact absurd hz (by decide); rfl;
    exact Subtype.ext Sym2.eq_swap; exact absurd hz (by decide)]

private structure TwoNodeSpec where
  comps : Finset twoNodeGraph.edgeSet
  piNMin : Fin 2 → ℝ
  piNMax : Fin 2 → ℝ
  piIMin : ℝ
  piIMax : ℝ
  piOMin : ℝ
  piOMax : ℝ
  aMax : ℝ
  gCost : Fin 2 → ℝ
  cCost : ℝ → ℝ

private abbrev TwoNodeSpec.toNet (S : TwoNodeSpec) : GasPipelineNetwork 2 where
  graph := twoNodeGraph; isForward _ := true; compressors := S.comps; resistance _ := 1
  piNodeMin := S.piNMin; piNodeMax := S.piNMax; piInMin _ := S.piIMin; piInMax _ := S.piIMax
  piOutMin _ := S.piOMin; piOutMax _ := S.piOMax; alphaMax _ := S.aMax
  demand := ![0, 0]; qMin := ![-3, -3]; qMax := ![3, 3]; gasCost := S.gCost; compCost _ := S.cCost

private lemma twoNode_bal0 (S : TwoNodeSpec) (phi : twoNodeGraph.edgeSet → ℝ) :
    (∑ j ∈ twoNodeGraph.neighborFinset 0, gasEdgeFlow S.toNet phi 0 j) = phi e01 := by
  have hnf : twoNodeGraph.neighborFinset 0 = {1} := by decide
  rw [hnf, Finset.sum_singleton, show (0 : Fin 2) = pipeIn S.toNet e01 from rfl,
    show (1 : Fin 2) = pipeOut S.toNet e01 from rfl, gasEdgeFlow_pipeIn_pipeOut]

private lemma twoNode_bal1 (S : TwoNodeSpec) (phi : twoNodeGraph.edgeSet → ℝ) :
    (∑ j ∈ twoNodeGraph.neighborFinset 1, gasEdgeFlow S.toNet phi 1 j) = -phi e01 := by
  have hnf : twoNodeGraph.neighborFinset 1 = {0} := by decide
  rw [hnf, Finset.sum_singleton, show (1 : Fin 2) = pipeOut S.toNet e01 from rfl,
    show (0 : Fin 2) = pipeIn S.toNet e01 from rfl, gasEdgeFlow_pipeOut_pipeIn]

private lemma twoNode_netRevenue (S : TwoNodeSpec) {phi0 : ℝ} (hlo : -3 < phi0) (hhi : phi0 < 3)
    {μLow μHigh lam : Fin 2 → ℝ}
    (hμL : ∀ k, μLow k * (S.toNet.qMin k - WithLp.toLp 2 ![phi0, -phi0] k) = 0)
    (hμH : ∀ k, μHigh k * (WithLp.toLp 2 ![phi0, -phi0] k - S.toNet.qMax k) = 0)
    (hstat : fderiv ℝ S.toNet.toTransportMarket.cost (WithLp.toLp 2 ![phi0, -phi0]) -
      (∑ k, μLow k • EuclideanSpace.proj (𝕜 := ℝ) k) +
      (∑ k, μHigh k • EuclideanSpace.proj (𝕜 := ℝ) k) -
      (∑ k, lam k • EuclideanSpace.proj (𝕜 := ℝ) k) = 0) :
    netRevenue (WithLp.toLp 2 lam) (WithLp.toLp 2 S.toNet.demand) (WithLp.toLp 2 ![phi0, -phi0]) =
      -(S.gCost 0 * phi0 - S.gCost 1 * phi0) := by
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![phi0, -phi0]
  have hμL0 : μLow 0 = 0 :=
    (mul_eq_zero.1 (hμL 0)).resolve_right (by change (-3 : ℝ) - phi0 ≠ 0; linarith)
  have hμL1 : μLow 1 = 0 :=
    (mul_eq_zero.1 (hμL 1)).resolve_right (by change (-3 : ℝ) - (-phi0) ≠ 0; linarith)
  have hμH0 : μHigh 0 = 0 :=
    (mul_eq_zero.1 (hμH 0)).resolve_right (by change phi0 - (3 : ℝ) ≠ 0; linarith)
  have hμH1 : μHigh 1 = 0 :=
    (mul_eq_zero.1 (hμH 1)).resolve_right (by change (-phi0) - (3 : ℝ) ≠ 0; linarith)
  have hcost : fderiv ℝ S.toNet.toTransportMarket.cost q =
      ∑ i : Fin 2, S.gCost i • EuclideanSpace.proj (𝕜 := ℝ) i := by
    rw [show S.toNet.toTransportMarket.cost =
      ∑ i : Fin 2, S.gCost i • EuclideanSpace.proj (𝕜 := ℝ) i from by
        ext q'; simp [TwoNodeSpec.toNet, GasPipelineNetwork.toTransportMarket_cost]]
    exact ContinuousLinearMap.fderiv _
  change fderiv ℝ S.toNet.toTransportMarket.cost q -
    (∑ k, μLow k • EuclideanSpace.proj (𝕜 := ℝ) k) +
    (∑ k, μHigh k • EuclideanSpace.proj (𝕜 := ℝ) k) -
    (∑ k, lam k • EuclideanSpace.proj (𝕜 := ℝ) k) = 0 at hstat
  have h0 := congr_arg
    (fun φ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦ φ (WithLp.toLp 2 ![1, 0])) hstat
  have h1 := congr_arg
    (fun φ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦ φ (WithLp.toLp 2 ![0, 1])) hstat
  have hproj : ∀ (k : Fin 2) (v : EuclideanSpace ℝ (Fin 2)),
      (EuclideanSpace.proj (𝕜 := ℝ) k) v = v.ofLp k := fun _ _ ↦ rfl
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, zero_apply, hcost, Fin.sum_univ_two,
    hμL0, hμL1, hμH0, hμH1, hproj, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hl0 : lam 0 = S.gCost 0 := by linarith
  have hl1 : lam 1 = S.gCost 1 := by linarith
  rw [netRevenue_def, PiLp.inner_apply, Fin.sum_univ_two]
  simp [hl0, hl1]; ring

private lemma twoNode_hasMFCQ (S : TwoNodeSpec) (phi0 pi0 pi1 piIn0 piOut0 alpha0 : ℝ)
    (hphi0 : 0 < phi0) (halpha0 : 0 < alpha0) (hhi : phi0 < 3)
    (dq0 dq1 dx0 dx1 dpi0 dpi1 dpiIn dpiOut dphi dalpha : ℝ)
    (hdq0 : dx0 - dq0 = 0) (hdq1 : dx1 - dq1 = 0) (hdb0 : dphi - dx0 = 0) (hdb1 : -dphi - dx1 = 0)
    (hdw : dpiIn - dpiOut - 2 * phi0 * dphi = 0)
    (hdin : (if e01 ∈ S.comps then alpha0 * dpi0 + pi0 * dalpha - dpiIn else dpi0 - dpiIn) = 0)
    (hdout : dpi1 - dpiOut = 0) (hda1 : e01 ∉ S.comps → dalpha = 0)
    (hn0L : S.piNMin 0 - pi0 = 0 → 0 < dpi0) (hn0U : pi0 - S.piNMax 0 = 0 → dpi0 < 0)
    (hn1L : S.piNMin 1 - pi1 = 0 → 0 < dpi1) (hn1U : pi1 - S.piNMax 1 = 0 → dpi1 < 0)
    (hiL : S.piIMin - piIn0 = 0 → 0 < dpiIn) (hiU : piIn0 - S.piIMax = 0 → dpiIn < 0)
    (hoL : S.piOMin - piOut0 = 0 → 0 < dpiOut) (hoU : piOut0 - S.piOMax = 0 → dpiOut < 0)
    (haL : e01 ∈ S.comps → 1 - alpha0 = 0 → 0 < dalpha)
    (haU : e01 ∈ S.comps → alpha0 - S.aMax = 0 → dalpha < 0) :
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![phi0, -phi0]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![phi0, -phi0]
    let y := packGasState S.toNet ![pi0, pi1] (fun _ ↦ piIn0) (fun _ ↦ piOut0)
      (fun _ ↦ phi0) (fun _ ↦ alpha0)
    S.toNet.toNonlinearProgram.HasMFCQ (q, x, y) ∧
      SatisfiesSystemMFCQ (gasEqCon S.toNet) (gasIneqCon S.toNet) x y := by
  intro q x y
  have hproj : ∀ (k : Fin 2) (v : EuclideanSpace ℝ (Fin 2)),
      (EuclideanSpace.proj (𝕜 := ℝ) k) v = v.ofLp k := fun _ _ ↦ rfl
  let fstQ := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (gasStateDim S.toNet)))
  let sndXY := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (gasStateDim S.toNet)))
  let fstX := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin (gasStateDim S.toNet)))
  let sndY := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin (gasStateDim S.toNet)))
  let xCLM : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin (gasStateDim S.toNet))) :=
    fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).comp fstX
  let cCLM : GasStateIdx S.toNet → StrongDual ℝ (EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin (gasStateDim S.toNet))) :=
    fun idx ↦ (gasStateCoordCLM S.toNet idx).comp sndY
  let eqCLM : Fin (gasEqDim S.toNet) →
      StrongDual ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (gasStateDim S.toNet))) :=
    fun j ↦ match (gasEqEquiv S.toNet).symm j with
    | Sum.inl 0 => cCLM (Sum.inr (Sum.inr (Sum.inr (Sum.inl e01)))) - xCLM 0
    | Sum.inl 1 => -cCLM (Sum.inr (Sum.inr (Sum.inr (Sum.inl e01)))) - xCLM 1
    | Sum.inr (Sum.inl _) => cCLM (Sum.inr (Sum.inl e01)) - cCLM (Sum.inr (Sum.inr (Sum.inl e01))) -
        (2 * phi0) • cCLM (Sum.inr (Sum.inr (Sum.inr (Sum.inl e01))))
    | Sum.inr (Sum.inr (Sum.inl e)) =>
        if e ∈ S.comps then
          alpha0 • cCLM (Sum.inl 0) + pi0 • cCLM (Sum.inr (Sum.inr (Sum.inr (Sum.inr e01)))) -
            cCLM (Sum.inr (Sum.inl e01))
        else cCLM (Sum.inl 0) - cCLM (Sum.inr (Sum.inl e01))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) =>
        cCLM (Sum.inl 1) - cCLM (Sum.inr (Sum.inr (Sum.inl e01)))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => cCLM (Sum.inr (Sum.inr (Sum.inr (Sum.inr e01))))
  let ineqCLM : Fin (gasIneqDim S.toNet) →
      StrongDual ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (gasStateDim S.toNet))) :=
    fun i ↦ match (gasIneqEquiv S.toNet).symm i with
    | Sum.inl k => -cCLM (Sum.inl k)
    | Sum.inr (Sum.inl k) => cCLM (Sum.inl k)
    | Sum.inr (Sum.inr (Sum.inl _)) => -cCLM (Sum.inr (Sum.inl e01))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => cCLM (Sum.inr (Sum.inl e01))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => -cCLM (Sum.inr (Sum.inr (Sum.inl e01)))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))) =>
        cCLM (Sum.inr (Sum.inr (Sum.inl e01)))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))))) =>
        -cCLM (Sum.inr (Sum.inr (Sum.inr (Sum.inr e01))))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))))) =>
        cCLM (Sum.inr (Sum.inr (Sum.inr (Sum.inr e01))))
  have hEqHas : ∀ j, HasFDerivAt (fun p ↦ gasEqCon S.toNet p.1 p.2 j) (eqCLM j) (x, y) := by
    intro j; rcases hidx : (gasEqEquiv S.toNet).symm j with k | e | e | e | ⟨e, he⟩ <;>
      try (obtain rfl := twoNode_edge_eq e)
    · fin_cases k
      · have heq : (fun p ↦ gasEqCon S.toNet p.1 p.2 j) =
            (cCLM (Sum.inr (Sum.inr (Sum.inr (Sum.inl e01)))) - xCLM 0) := by
          ext p; simp only [gasEqCon_def, hidx]
          exact congrArg (· - p.1 0) (twoNode_bal0 S (gasPhi S.toNet p.2))
        rw [heq, show eqCLM j = cCLM (Sum.inr (Sum.inr (Sum.inr (Sum.inl e01)))) - xCLM 0
          from by simp [eqCLM, hidx]]; exact ContinuousLinearMap.hasFDerivAt _
      · have heq : (fun p ↦ gasEqCon S.toNet p.1 p.2 j) =
            (-cCLM (Sum.inr (Sum.inr (Sum.inr (Sum.inl e01)))) - xCLM 1) := by
          ext p; simp only [gasEqCon_def, hidx]
          exact congrArg (· - p.1 1) (twoNode_bal1 S (gasPhi S.toNet p.2))
        rw [heq, show eqCLM j = -cCLM (Sum.inr (Sum.inr (Sum.inr (Sum.inl e01)))) - xCLM 1
          from by simp [eqCLM, hidx]]; exact ContinuousLinearMap.hasFDerivAt _
    · have hval : (cCLM (Sum.inr (Sum.inr (Sum.inr (Sum.inl e01))))) (x, y) = phi0 :=
        gasStateCoordCLM_inrinrinrinl_pack S.toNet _ _ _ _ _ e01
      have hd : HasDerivAt (fun t : ℝ ↦ t * |t|) (2 * phi0)
          ((cCLM (Sum.inr (Sum.inr (Sum.inr (Sum.inl e01))))) (x, y)) := by
        rw [hval]; simpa [abs_of_pos hphi0] using hasDerivAt_mul_abs phi0
      have hmul := hd.comp_hasFDerivAt (x, y)
        (cCLM (Sum.inr (Sum.inr (Sum.inr (Sum.inl e01))))).hasFDerivAt
      convert ((cCLM (Sum.inr (Sum.inl e01))).hasFDerivAt.sub
        ((cCLM (Sum.inr (Sum.inr (Sum.inl e01)))).hasFDerivAt)).sub hmul using 1
      · ext p; simp [gasEqCon_def, hidx, cCLM, sndY, gasPiIn_apply,
          gasPiOut_apply, gasPhi_apply]
      · simp [eqCLM, hidx]
    · by_cases he : e01 ∈ S.comps
      · have hmul := ((cCLM (Sum.inl 0)).hasFDerivAt (x := (x, y))).mul
          ((cCLM (Sum.inr (Sum.inr (Sum.inr (Sum.inr e01))))).hasFDerivAt (x := (x, y)))
        have hpi0 : cCLM (Sum.inl 0) (x, y) = pi0 :=
          gasStateCoordCLM_inl_pack S.toNet _ _ _ _ _ 0
        have ha0 : cCLM (Sum.inr (Sum.inr (Sum.inr (Sum.inr e01)))) (x, y) = alpha0 :=
          gasStateCoordCLM_inrinrinrinr_pack S.toNet _ _ _ _ _ e01
        rw [hpi0, ha0, add_comm] at hmul
        convert hmul.sub (cCLM (Sum.inr (Sum.inl e01))).hasFDerivAt using 1
        · ext p; simp [gasEqCon_def, hidx, he, cCLM, sndY, gasPiNode_apply,
            gasAlpha_apply, gasPiIn_apply, pipeIn_of_isForward]
        · simp [eqCLM, hidx, he]
      · convert (cCLM (Sum.inl 0)).hasFDerivAt.sub (cCLM (Sum.inr (Sum.inl e01))).hasFDerivAt
          using 1
        · ext p; simp [gasEqCon_def, hidx, he, cCLM, sndY, gasPiNode_apply,
            gasPiIn_apply, pipeIn_of_isForward]
        · simp [eqCLM, hidx, he]
    · convert (cCLM (Sum.inl 1)).hasFDerivAt.sub
        (cCLM (Sum.inr (Sum.inr (Sum.inl e01)))).hasFDerivAt using 1
      · ext p; simp [gasEqCon_def, hidx, cCLM, sndY, gasPiNode_apply,
          gasPiOut_apply, pipeOut_of_isForward]
      · simp [eqCLM, hidx]
    · convert (cCLM (Sum.inr (Sum.inr (Sum.inr (Sum.inr e01))))).hasFDerivAt.sub_const 1 using 1
      · ext p; simp [gasEqCon_def, hidx, cCLM, sndY, gasAlpha_apply]
      · simp [eqCLM, hidx]
  have hsub1 : ∀ (c : ℝ) (idx : GasStateIdx S.toNet),
      HasFDerivAt (fun p ↦ c - cCLM idx p) (-cCLM idx) (x, y) := fun c idx ↦ by
    rw [← zero_sub (cCLM idx)]
    exact (hasFDerivAt_const c (x, y)).sub ((cCLM idx).hasFDerivAt (x := (x, y)))
  have hsub2 : ∀ (idx : GasStateIdx S.toNet) (c : ℝ),
      HasFDerivAt (fun p ↦ cCLM idx p - c) (cCLM idx) (x, y) :=
    fun idx c ↦ (cCLM idx).hasFDerivAt.sub_const c
  have hIneqHas : ∀ i, HasFDerivAt (fun p ↦ gasIneqCon S.toNet p.1 p.2 i) (ineqCLM i) (x, y) := by
    intro i
    rcases hidx : (gasIneqEquiv S.toNet).symm i with k | k | e | e | e | e | ⟨e, he⟩ | ⟨e, he⟩ <;>
      try (obtain rfl := twoNode_edge_eq e)
    · convert hsub1 (S.toNet.piNodeMin k) (Sum.inl k) using 1
      · ext p; simp [gasIneqCon_def, hidx, cCLM, sndY, gasPiNode_apply]
      · simp [ineqCLM, hidx]
    · convert hsub2 (Sum.inl k) (S.toNet.piNodeMax k) using 1
      · ext p; simp [gasIneqCon_def, hidx, cCLM, sndY, gasPiNode_apply]
      · simp [ineqCLM, hidx]
    · convert hsub1 (S.toNet.piInMin e01) (Sum.inr (Sum.inl e01)) using 1
      · ext p; simp [gasIneqCon_def, hidx, cCLM, sndY, gasPiIn_apply]
      · simp [ineqCLM, hidx]
    · convert hsub2 (Sum.inr (Sum.inl e01)) (S.toNet.piInMax e01) using 1
      · ext p; simp [gasIneqCon_def, hidx, cCLM, sndY, gasPiIn_apply]
      · simp [ineqCLM, hidx]
    · convert hsub1 (S.toNet.piOutMin e01) (Sum.inr (Sum.inr (Sum.inl e01))) using 1
      · ext p; simp [gasIneqCon_def, hidx, cCLM, sndY, gasPiOut_apply]
      · simp [ineqCLM, hidx]
    · convert hsub2 (Sum.inr (Sum.inr (Sum.inl e01))) (S.toNet.piOutMax e01) using 1
      · ext p; simp [gasIneqCon_def, hidx, cCLM, sndY, gasPiOut_apply]
      · simp [ineqCLM, hidx]
    · convert hsub1 (1 : ℝ) (Sum.inr (Sum.inr (Sum.inr (Sum.inr e01)))) using 1
      · ext p; simp [gasIneqCon_def, hidx, cCLM, sndY, gasAlpha_apply]
      · simp [ineqCLM, hidx]
    · convert hsub2 (Sum.inr (Sum.inr (Sum.inr (Sum.inr e01)))) (S.toNet.alphaMax e01) using 1
      · ext p; simp [gasIneqCon_def, hidx, cCLM, sndY, gasAlpha_apply]
      · simp [ineqCLM, hidx]
  let dyv (p0 p1 pi pi_o ph al : ℝ) : EuclideanSpace ℝ (Fin (gasStateDim S.toNet)) :=
    packGasState S.toNet ![p0, p1] (fun _ ↦ pi) (fun _ ↦ pi_o) (fun _ ↦ ph) (fun _ ↦ al)
  have hc_n0 : ∀ vx p0 p1 pi pi_o ph al,
      cCLM (Sum.inl 0) (vx, dyv p0 p1 pi pi_o ph al) = p0 := fun _ _ _ _ _ _ _ ↦
    gasStateCoordCLM_inl_pack S.toNet _ _ _ _ _ 0
  have hc_n1 : ∀ vx p0 p1 pi pi_o ph al,
      cCLM (Sum.inl 1) (vx, dyv p0 p1 pi pi_o ph al) = p1 := fun _ _ _ _ _ _ _ ↦
    gasStateCoordCLM_inl_pack S.toNet _ _ _ _ _ 1
  have hc_pi : ∀ vx p0 p1 pi pi_o ph al,
      cCLM (Sum.inr (Sum.inl e01)) (vx, dyv p0 p1 pi pi_o ph al) = pi := fun _ _ _ _ _ _ _ ↦
    gasStateCoordCLM_inrinl_pack S.toNet _ _ _ _ _ e01
  have hc_po : ∀ vx p0 p1 pi pi_o ph al,
      cCLM (Sum.inr (Sum.inr (Sum.inl e01))) (vx, dyv p0 p1 pi pi_o ph al) = pi_o :=
    fun _ _ _ _ _ _ _ ↦ gasStateCoordCLM_inrinrinl_pack S.toNet _ _ _ _ _ e01
  have hc_ph : ∀ vx p0 p1 pi pi_o ph al,
      cCLM (Sum.inr (Sum.inr (Sum.inr (Sum.inl e01)))) (vx, dyv p0 p1 pi pi_o ph al) = ph :=
    fun _ _ _ _ _ _ _ ↦ gasStateCoordCLM_inrinrinrinl_pack S.toNet _ _ _ _ _ e01
  have hc_al : ∀ vx p0 p1 pi pi_o ph al,
      cCLM (Sum.inr (Sum.inr (Sum.inr (Sum.inr e01)))) (vx, dyv p0 p1 pi pi_o ph al) = al :=
    fun _ _ _ _ _ _ _ ↦ gasStateCoordCLM_inrinrinrinr_pack S.toNet _ _ _ _ _ e01
  have hsum_edge : ∀ (f : twoNodeGraph.edgeSet → ℝ), (∑ e : twoNodeGraph.edgeSet, f e) = f e01 :=
    fun f ↦ Finset.sum_eq_single e01 (fun e _ he ↦ absurd (twoNode_edge_eq e) he)
      (fun h ↦ absurd (Finset.mem_univ e01) h)
  have hsum_nocomp : ∀ (f : {e // e ∉ S.toNet.compressors} → ℝ),
      (∑ e : {e // e ∉ S.toNet.compressors}, f e) =
        if h : e01 ∉ S.toNet.compressors then f ⟨e01, h⟩ else 0 := by
    intro f; by_cases h : e01 ∉ S.toNet.compressors
    · rw [dite_eq_left h]
      exact Finset.sum_eq_single (s := Finset.univ) (f := f) ⟨e01, h⟩
        (fun e _ he ↦ absurd (Subtype.ext (twoNode_edge_eq e.1)) he)
        (fun hm ↦ absurd (Finset.mem_univ _) hm)
    · rw [dite_eq_right h]
      exact Finset.sum_eq_zero fun e _ ↦ absurd (twoNode_edge_eq e.1 ▸ e.2) h
  have hcSys_zero : ∀ cSys : Fin (gasEqDim S.toNet) → ℝ,
      (∑ j, cSys j • eqCLM j) = 0 → ∀ j, cSys j = 0 := by
    intro cSys hcSys; rw [← (gasEqEquiv S.toNet).sum_comp] at hcSys
    have hev : ∀ dx dy, (∑ idx : GasEqIdx S.toNet,
        cSys (gasEqEquiv S.toNet idx) • eqCLM (gasEqEquiv S.toNet idx)) (dx, dy) = 0 :=
      fun dx dy ↦ by rw [hcSys]; rfl
    have heval : ∀ dx dy,
        (cCLM (Sum.inr (Sum.inr (Sum.inr (Sum.inl e01)))) (dx, dy) - xCLM 0 (dx, dy)) *
          cSys (gasEqEquiv S.toNet (Sum.inl 0)) +
        (-cCLM (Sum.inr (Sum.inr (Sum.inr (Sum.inl e01)))) (dx, dy) - xCLM 1 (dx, dy)) *
          cSys (gasEqEquiv S.toNet (Sum.inl 1)) +
        eqCLM (gasEqEquiv S.toNet (Sum.inr (Sum.inl e01))) (dx, dy) *
          cSys (gasEqEquiv S.toNet (Sum.inr (Sum.inl e01))) +
        eqCLM (gasEqEquiv S.toNet (Sum.inr (Sum.inr (Sum.inl e01)))) (dx, dy) *
          cSys (gasEqEquiv S.toNet (Sum.inr (Sum.inr (Sum.inl e01)))) +
        eqCLM (gasEqEquiv S.toNet (Sum.inr (Sum.inr (Sum.inr (Sum.inl e01))))) (dx, dy) *
          cSys (gasEqEquiv S.toNet (Sum.inr (Sum.inr (Sum.inr (Sum.inl e01))))) +
        (if h : e01 ∉ S.toNet.compressors then
          eqCLM (gasEqEquiv S.toNet (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨e01, h⟩))))) (dx, dy) *
            cSys (gasEqEquiv S.toNet (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨e01, h⟩))))) else 0) =
        0 := by
      intro dx dy; have h := hev dx dy; simp only [FunLike.coe_sum, Finset.sum_apply] at h
      rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_sum_type, hsum_edge,
        Fintype.sum_sum_type, hsum_edge, Fintype.sum_sum_type, hsum_edge, hsum_nocomp] at h
      simp only [smul_apply, sub_apply, neg_apply, smul_eq_mul, eqCLM,
        Equiv.symm_apply_apply] at h ⊢
      split_ifs at h ⊢ <;> linarith
    have hx0 : ∀ (a b : ℝ) vy, xCLM 0 (WithLp.toLp 2 ![a, b], vy) = a := fun _ _ _ ↦ rfl
    have hx1 : ∀ (a b : ℝ) vy, xCLM 1 (WithLp.toLp 2 ![a, b], vy) = b := fun _ _ _ ↦ rfl
    have h0 : cSys (gasEqEquiv S.toNet (Sum.inl 0)) = 0 := by
      have h := heval (WithLp.toLp 2 ![1, 0]) (dyv 0 0 0 0 0 0)
      simp only [eqCLM, Equiv.symm_apply_apply, sub_apply, smul_apply, smul_eq_mul,
        hx0, hx1, hc_n1, hc_pi, hc_po, hc_ph, hc_al] at h
      split_ifs at h
      · simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, hc_n0, hc_pi, hc_al] at h
        linarith
      · simp only [sub_apply, hc_n0, hc_pi] at h
        linarith
    have h1 : cSys (gasEqEquiv S.toNet (Sum.inl 1)) = 0 := by
      have h := heval (WithLp.toLp 2 ![0, 1]) (dyv 0 0 0 0 0 0)
      simp only [eqCLM, Equiv.symm_apply_apply, sub_apply, smul_apply, smul_eq_mul,
        hx0, hx1, hc_n1, hc_pi, hc_po, hc_ph, hc_al] at h
      split_ifs at h
      · simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, hc_n0, hc_pi, hc_al] at h
        linarith
      · simp only [sub_apply, hc_n0, hc_pi] at h
        linarith
    have hin_pi0 : cSys (gasEqEquiv S.toNet (Sum.inr (Sum.inr (Sum.inl e01)))) = 0 := by
      have h := heval 0 (dyv 1 0 0 0 0 0)
      simp only [eqCLM, Equiv.symm_apply_apply, sub_apply, smul_apply,
        smul_eq_mul, hc_n1, hc_pi, hc_po, hc_ph, hc_al, h0, h1] at h
      have h' : (if e01 ∈ S.comps then alpha0 else 1) *
          cSys (gasEqEquiv S.toNet (Sum.inr (Sum.inr (Sum.inl e01)))) = 0 := by
        split_ifs at h ⊢
        · simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, hc_n0, hc_pi, hc_al] at h
          linarith
        · simp only [sub_apply, hc_n0, hc_pi] at h
          linarith
      exact (mul_eq_zero.1 h').resolve_left (by split_ifs <;> linarith)
    have hwey : cSys (gasEqEquiv S.toNet (Sum.inr (Sum.inl e01))) = 0 := by
      have h := heval 0 (dyv 0 0 1 0 0 0)
      simp only [eqCLM, Equiv.symm_apply_apply, sub_apply, smul_apply,
        smul_eq_mul, hc_n1, hc_pi, hc_po, hc_ph, hc_al, h0, h1, hin_pi0] at h
      split_ifs at h <;> linarith
    have hout : cSys (gasEqEquiv S.toNet (Sum.inr (Sum.inr (Sum.inr (Sum.inl e01))))) = 0 := by
      have h := heval 0 (dyv 0 0 0 1 0 0)
      simp only [eqCLM, Equiv.symm_apply_apply, sub_apply, smul_apply,
        smul_eq_mul, hc_n1, hc_pi, hc_po, hc_ph, hc_al, h0, h1, hin_pi0, hwey] at h
      split_ifs at h <;> linarith
    intro j; obtain ⟨idx, rfl⟩ := (gasEqEquiv S.toNet).surjective j
    rcases idx with k | e | e | e | ⟨e, he⟩ <;> try (obtain rfl := twoNode_edge_eq e)
    · fin_cases k <;> assumption
    · exact hwey
    · exact hin_pi0
    · exact hout
    · have h := heval 0 (dyv 0 0 0 0 0 1)
      simp only [eqCLM, Equiv.symm_apply_apply, sub_apply, smul_apply,
        smul_eq_mul, hc_n1, hc_pi, hc_po, hc_ph, hc_al, h0, h1, hin_pi0, hwey, hout] at h
      rw [dite_eq_left he] at h
      linarith
  have hSysIndep : LinearIndependent ℝ
      (fun j ↦ fderiv ℝ (fun p ↦ gasEqCon S.toNet p.1 p.2 j) (x, y)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    refine hcSys_zero c (ContinuousLinearMap.ext fun p ↦ ?_)
    simpa [(hEqHas _).fderiv] using congr_arg (fun φ : StrongDual ℝ _ ↦ φ p) hc
  have hEqInl : ∀ k : Fin 2, HasFDerivAt (S.toNet.toNonlinearProgram.eqCon (Sum.inl k))
      (((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fstX.comp sndXY)) -
        ((EuclideanSpace.proj (𝕜 := ℝ) k).comp fstQ)) (q, x, y) := fun k ↦ by
    convert ((((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fstX.comp sndXY)) -
      ((EuclideanSpace.proj (𝕜 := ℝ) k).comp fstQ)).hasFDerivAt).sub_const
      (S.toNet.demand k) using 1
    ext p; fin_cases k <;> simp [GasPipelineNetwork.toNonlinearProgram_eqCon,
      TransportMarket.toNonlinearProgram_eqCon, GasPipelineNetwork.toTransportMarket_demand,
      fstX, sndXY, fstQ]
  have hEqInr : ∀ j : Fin (gasEqDim S.toNet),
      HasFDerivAt (S.toNet.toNonlinearProgram.eqCon (Sum.inr j))
        ((eqCLM j).comp sndXY) (q, x, y) := by
    intro j; have heq : S.toNet.toNonlinearProgram.eqCon (Sum.inr j) =
        (fun p ↦ gasEqCon S.toNet p.1 p.2 j) ∘ sndXY := rfl
    rw [heq]; exact (hEqHas j).comp (q, x, y) sndXY.hasFDerivAt
  have hPIndep : LinearIndependent ℝ
      (fun i : Fin 2 ⊕ Fin (gasEqDim S.toNet) ↦
        fderiv ℝ (S.toNet.toNonlinearProgram.eqCon i) (q, x, y)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hev : ∀ v, (∑ i, c i • fderiv ℝ (S.toNet.toNonlinearProgram.eqCon i) (q, x, y)) v = 0 :=
      fun v ↦ by rw [hc]; rfl
    have h00 : ∀ j, eqCLM j (0, 0) = 0 := fun j ↦ (eqCLM j).map_zero
    have hc0 : c (Sum.inl 0) = 0 := by
      have h := hev (WithLp.toLp 2 ![1, 0], 0, 0)
      rw [FunLike.coe_sum, Finset.sum_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        (hEqInl 0).fderiv, (hEqInl 1).fderiv] at h
      simp only [(hEqInr _).fderiv] at h
      simp [fstQ, sndXY, fstX, hproj] at h
      simp only [h00, mul_zero, Finset.sum_const_zero, add_zero] at h
      linarith
    have hc1 : c (Sum.inl 1) = 0 := by
      have h := hev (WithLp.toLp 2 ![0, 1], 0, 0)
      rw [FunLike.coe_sum, Finset.sum_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        (hEqInl 0).fderiv, (hEqInl 1).fderiv] at h
      simp only [(hEqInr _).fderiv] at h
      simp [fstQ, sndXY, fstX, hproj] at h
      simp only [h00, mul_zero, Finset.sum_const_zero, add_zero] at h
      linarith
    have hcr : ∀ j, c (Sum.inr j) = 0 := by
      refine hcSys_zero (fun j ↦ c (Sum.inr j)) (ContinuousLinearMap.ext fun p ↦ ?_)
      have h := hev (0, p)
      rw [FunLike.coe_sum, Finset.sum_apply, Fintype.sum_sum_type, Fin.sum_univ_two] at h
      simp only [hc0, hc1, zero_smul, zero_apply, zero_add,
        smul_apply, (hEqInr _).fderiv, ContinuousLinearMap.comp_apply, sndXY] at h
      simpa [Finset.sum_apply] using h
    intro idx
    cases idx with
    | inl k => fin_cases k <;> assumption
    | inr j => exact hcr j
  let dq : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![dq0, dq1]
  let dx : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![dx0, dx1]
  let dy := dyv dpi0 dpi1 dpiIn dpiOut dphi dalpha
  have hEqZero : ∀ j, eqCLM j (dx, dy) = 0 := by
    intro j; rcases hidx : (gasEqEquiv S.toNet).symm j with k | e | e | e | ⟨e, he⟩ <;>
      try (obtain rfl := twoNode_edge_eq e)
    · fin_cases k <;>
        simp [eqCLM, hidx, xCLM, fstX, dx, dy, hc_ph, hproj] <;> linarith
    · simp [eqCLM, hidx, dy, hc_pi, hc_po, hc_ph]; linarith
    · by_cases he : e01 ∈ S.comps <;>
        simp [eqCLM, hidx, he, dy, hc_n0, hc_al, hc_pi] at hdin ⊢ <;> linarith
    · simp [eqCLM, hidx, dy, hc_n1, hc_po]; linarith
    · simp [eqCLM, hidx, dy, hc_al, hda1 he]
  have hIneqNeg : ∀ i, gasIneqCon S.toNet x y i = 0 → ineqCLM i (dx, dy) < 0 := by
    intro i hi; dsimp only [y] at hi
    rcases hidx : (gasIneqEquiv S.toNet).symm i with k | k | e | e | e | e | ⟨e, he⟩ | ⟨e, he⟩ <;>
      try (obtain rfl := twoNode_edge_eq e)
    · fin_cases k
      · simpa [ineqCLM, hidx, dy, hc_n0] using
          hn0L (by simpa [gasIneqCon_def, hidx, gasStateCoordCLM_inl_pack] using hi)
      · simpa [ineqCLM, hidx, dy, hc_n1] using
          hn1L (by simpa [gasIneqCon_def, hidx, gasStateCoordCLM_inl_pack] using hi)
    · fin_cases k
      · simpa [ineqCLM, hidx, dy, hc_n0] using
          hn0U (by simpa [gasIneqCon_def, hidx, gasStateCoordCLM_inl_pack] using hi)
      · simpa [ineqCLM, hidx, dy, hc_n1] using
          hn1U (by simpa [gasIneqCon_def, hidx, gasStateCoordCLM_inl_pack] using hi)
    · simpa [ineqCLM, hidx, dy, hc_pi] using
        hiL (by simpa [gasIneqCon_def, hidx, gasStateCoordCLM_inrinl_pack] using hi)
    · simpa [ineqCLM, hidx, dy, hc_pi] using
        hiU (by simpa [gasIneqCon_def, hidx, gasStateCoordCLM_inrinl_pack] using hi)
    · simpa [ineqCLM, hidx, dy, hc_po] using
        hoL (by simpa [gasIneqCon_def, hidx, gasStateCoordCLM_inrinrinl_pack] using hi)
    · simpa [ineqCLM, hidx, dy, hc_po] using
        hoU (by simpa [gasIneqCon_def, hidx, gasStateCoordCLM_inrinrinl_pack] using hi)
    · simpa [ineqCLM, hidx, dy, hc_al] using
        haL he (by simpa [gasIneqCon_def, hidx, gasStateCoordCLM_inrinrinrinr_pack] using hi)
    · simpa [ineqCLM, hidx, dy, hc_al] using
        haU he (by simpa [gasIneqCon_def, hidx, gasStateCoordCLM_inrinrinrinr_pack] using hi)
  refine ⟨⟨hPIndep, ⟨(dq, dx, dy), ?_, ?_⟩⟩, ⟨hSysIndep, ⟨(dx, dy), ?_, ?_⟩⟩⟩
  · rintro (k | j)
    · rw [(hEqInl k).fderiv]; fin_cases k <;> simp [fstX, sndXY, fstQ, dx, dq] <;> linarith
    · rw [(hEqInr j).fderiv]; exact hEqZero j
  · rintro (k | (k | i)) hj
    · fin_cases k
      · change q 0 - S.toNet.qMin 0 = 0 at hj
        have h0 : q 0 = phi0 := rfl; have hm0 : S.toNet.qMin 0 = -3 := rfl; linarith
      · change q 1 - S.toNet.qMin 1 = 0 at hj
        have h1 : q 1 = -phi0 := rfl; have hm1 : S.toNet.qMin 1 = -3 := rfl; linarith
    · fin_cases k
      · change S.toNet.qMax 0 - q 0 = 0 at hj
        have h0 : q 0 = phi0 := rfl; have hM0 : S.toNet.qMax 0 = 3 := rfl; linarith
      · change S.toNet.qMax 1 - q 1 = 0 at hj
        have h1 : q 1 = -phi0 := rfl; have hM1 : S.toNet.qMax 1 = 3 := rfl; linarith
    · have hfd : HasFDerivAt (S.toNet.toNonlinearProgram.ineqCon (Sum.inr (Sum.inr i)))
          (-(ineqCLM i).comp sndXY) (q, x, y) :=
        ((hIneqHas i).comp (q, x, y) sndXY.hasFDerivAt).neg
      change -gasIneqCon S.toNet x y i = 0 at hj
      rw [hfd.fderiv]; simpa [sndXY] using hIneqNeg i (by linarith)
  · intro i hi; rw [(hIneqHas i).fderiv]; exact hIneqNeg i hi
  · intro j; rw [(hEqHas j).fderiv]; exact hEqZero j

private lemma twoNode_isPrimalFeasible (S : TwoNodeSpec) (phi0 pi0 pi1 piIn0 piOut0 alpha0 : ℝ)
    (hq : -3 ≤ phi0 ∧ phi0 ≤ 3) (hwey : piIn0 - piOut0 = phi0 * |phi0|)
    (hcomp : e01 ∈ S.comps → pi0 * alpha0 = piIn0) (hnocomp : e01 ∉ S.comps → pi0 = piIn0)
    (hout : pi1 = piOut0)
    (hpipe : S.piIMin ≤ piIn0 ∧ piIn0 ≤ S.piIMax ∧ S.piOMin ≤ piOut0 ∧ piOut0 ≤ S.piOMax)
    (halpha : 1 ≤ alpha0 ∧ alpha0 ≤ S.aMax)
    (hnode : S.piNMin 0 ≤ pi0 ∧ pi0 ≤ S.piNMax 0 ∧ S.piNMin 1 ≤ pi1 ∧ pi1 ≤ S.piNMax 1)
    (hnoComp : ∀ e ∉ S.toNet.compressors, S.toNet.alphaMax e = 1) :
    S.toNet.toTransportMarket.IsPrimalFeasible (WithLp.toLp 2 ![phi0, -phi0])
      (WithLp.toLp 2 ![phi0, -phi0])
      (packGasState S.toNet ![pi0, pi1] (fun _ ↦ piIn0) (fun _ ↦ piOut0)
        (fun _ ↦ phi0) (fun _ ↦ alpha0)) := by
  rw [TransportMarket.isPrimalFeasible_iff, mem_marketFeasibleSet_iff,
    GasPipelineNetwork.mem_systemFeasibleSet_toTransportMarket_iff S.toNet hnoComp,
    mem_gasSystemSet_iff]
  refine ⟨⟨by ext i; fin_cases i <;>
      simp [TwoNodeSpec.toNet, GasPipelineNetwork.toTransportMarket_demand],
    fun i ↦ by fin_cases i <;>
      simp [TwoNodeSpec.toNet, GasPipelineNetwork.toTransportMarket_qMin,
        GasPipelineNetwork.toTransportMarket_qMax, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> constructor <;> linarith⟩,
    fun i ↦ by fin_cases i <;>
      [simpa [WithLp.ofLp_toLp] using twoNode_bal0 S (fun _ ↦ phi0);
       simpa [WithLp.ofLp_toLp] using twoNode_bal1 S (fun _ ↦ phi0)],
    fun e ↦ by obtain rfl := twoNode_edge_eq e; simpa [TwoNodeSpec.toNet] using hwey,
    fun e he ↦ by obtain rfl := twoNode_edge_eq e
                  simp only [TwoNodeSpec.toNet, gasPiNode_packGasState, gasAlpha_packGasState,
                    gasPiIn_packGasState, gasPiOut_packGasState, pipeIn_of_isForward,
                    pipeOut_of_isForward, twoNodeGraph]
                  exact ⟨hcomp he, hout⟩,
    fun e he ↦ by obtain rfl := twoNode_edge_eq e
                  simp only [TwoNodeSpec.toNet, gasPiNode_packGasState, gasPiIn_packGasState,
                    gasPiOut_packGasState, pipeIn_of_isForward, pipeOut_of_isForward, twoNodeGraph]
                  exact ⟨hnocomp he, hout⟩,
    fun e ↦ by obtain rfl := twoNode_edge_eq e; simpa [TwoNodeSpec.toNet] using hpipe,
    fun e ↦ by obtain rfl := twoNode_edge_eq e; simpa [TwoNodeSpec.toNet] using halpha,
    fun i ↦ by
      fin_cases i
      · simp only [TwoNodeSpec.toNet, gasPiNode_packGasState]; exact ⟨hnode.1, hnode.2.1⟩
      · simp only [TwoNodeSpec.toNet, gasPiNode_packGasState]; exact ⟨hnode.2.2.1, hnode.2.2.2⟩⟩

private lemma twoNode_weymouth_eq (S : TwoNodeSpec)
    (hnoComp : ∀ e ∉ S.toNet.compressors, S.toNet.alphaMax e = 1)
    {q x : EuclideanSpace ℝ (Fin 2)} {y : EuclideanSpace ℝ (Fin (gasStateDim S.toNet))}
    (hp : (q, x, y) ∈ S.toNet.toNonlinearProgram.feasibleSet) :
    gasPhi S.toNet y e01 = q 0 ∧
    gasPiIn S.toNet y e01 - gasPiOut S.toNet y e01 = q 0 * |q 0| ∧
    (e01 ∈ S.comps → gasPiNode S.toNet y 0 * gasAlpha S.toNet y e01 = gasPiIn S.toNet y e01) ∧
    S.piIMin ≤ gasPiIn S.toNet y e01 ∧ S.piOMin ≤ gasPiOut S.toNet y e01 ∧
    gasPiOut S.toNet y e01 ≤ S.piOMax ∧
    1 ≤ gasAlpha S.toNet y e01 ∧ gasAlpha S.toNet y e01 ≤ S.aMax ∧
    S.piNMin 0 ≤ gasPiNode S.toNet y 0 ∧ gasPiNode S.toNet y 0 ≤ S.piNMax 0 := by
  have hp' : S.toNet.toTransportMarket.IsPrimalFeasible q x y :=
    (S.toNet.toTransportMarket.isPrimalFeasible_iff_nonlinearProgram q x y).2 hp
  rw [TransportMarket.isPrimalFeasible_iff, mem_marketFeasibleSet_iff,
    GasPipelineNetwork.mem_systemFeasibleSet_toTransportMarket_iff S.toNet hnoComp,
    mem_gasSystemSet_iff] at hp'
  rcases hp' with ⟨⟨hx, _⟩, hbal, hwey, hcomp, _, hpipe, halpha, hnode⟩
  have hxq0 : x 0 = q 0 := by
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hx
    simpa [TwoNodeSpec.toNet, GasPipelineNetwork.toTransportMarket_demand] using this
  have hphi : gasPhi S.toNet y e01 = q 0 :=
    (twoNode_bal0 S (gasPhi S.toNet y)).symm.trans ((hbal 0).trans hxq0)
  have hw : gasPiIn S.toNet y e01 - gasPiOut S.toNet y e01 = q 0 * |q 0| := by
    simpa [TwoNodeSpec.toNet, hphi] using hwey e01
  exact ⟨hphi, hw, fun he ↦ (hcomp e01 he).1, (hpipe e01).1, (hpipe e01).2.2.1,
    (hpipe e01).2.2.2, (halpha e01).1, (halpha e01).2, (hnode 0).1, (hnode 0).2⟩

/-- Counterexample showing that nodal common-pressure (`SatisfiesNodalCommonPressure`) without
pipe pressure compatibility (`SatisfiesCommonPressure`) fails star-shapedness, lifted local
star-shapedness, and revenue adequacy even under MFCQ. -/
theorem theorem3_counterexample :
    ∃ (net : GasPipelineNetwork 2) (qStar xStar : EuclideanSpace ℝ (Fin 2))
      (yStar : EuclideanSpace ℝ (Fin (gasStateDim net))),
      net.IsLocalOptimal qStar xStar yStar ∧
      net.toNonlinearProgram.HasMFCQ (qStar, xStar, yStar) ∧
      SatisfiesSystemMFCQ (gasEqCon net) (gasIneqCon net) xStar yStar ∧
      SatisfiesNodalCommonPressure net ∧ ¬ SatisfiesCommonPressure net ∧
      ¬ IsGloballyStarShaped net.toTransportMarket.eqCon net.toTransportMarket.ineqCon ∧
      ¬ IsLiftedLocallyStarShaped net.toTransportMarket.eqCon net.toTransportMarket.ineqCon
        xStar yStar ∧
      (∀ (μLow μHigh lam : Fin 2 → ℝ) (νIneq : Fin (gasIneqDim net) → ℝ)
        (νEq : Fin (gasEqDim net) → ℝ),
        net.IsKKTPoint qStar xStar yStar μLow μHigh lam νIneq νEq →
        netRevenue (WithLp.toLp 2 lam) (WithLp.toLp 2 net.demand) qStar = -2 ∧
          ¬ IsRevenueAdequate (WithLp.toLp 2 lam) (WithLp.toLp 2 net.demand) qStar) ∧
      (∀ (μLow μHigh lam : Fin 2 → ℝ) (νIneq : Fin (gasIneqDim net) → ℝ)
        (νEq : Fin (gasEqDim net) → ℝ),
        net.toTransportMarket.IsKKTPoint qStar xStar yStar μLow μHigh lam νIneq νEq →
        netRevenue (WithLp.toLp 2 lam) (WithLp.toLp 2 net.demand) qStar = -2 ∧
          ¬ IsRevenueAdequate (WithLp.toLp 2 lam) (WithLp.toLp 2 net.demand) qStar) := by
  let S : TwoNodeSpec :=
    { comps := ∅, piNMin := ![1, 1], piNMax := ![5, 5], piIMin := 4, piIMax := 5,
      piOMin := 1, piOMax := 3, aMax := 1, gCost := ![2, 0], cCost := fun _ ↦ 0 }
  let net := S.toNet
  let qStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let yStar := packGasState net ![4, 3] (fun _ ↦ 4) (fun _ ↦ 3) (fun _ ↦ 1) (fun _ ↦ 1)
  have hnoComp : ∀ e ∉ net.compressors, net.alphaMax e = 1 := fun _ _ ↦ rfl
  have hfeas : net.toTransportMarket.IsPrimalFeasible qStar xStar yStar :=
    twoNode_isPrimalFeasible S 1 4 3 4 3 1 (by norm_num) (by norm_num)
      (fun h ↦ absurd h (Finset.notMem_empty _)) (fun _ ↦ rfl) rfl
      (by norm_num [S]) (by norm_num [S]) (by norm_num [S]) hnoComp
  have hopt : net.IsLocalOptimal qStar xStar yStar := by
    refine ⟨hfeas, IsMinOn.isLocalMinOn fun p hp ↦ ?_⟩; rcases p with ⟨q, x, y⟩
    obtain ⟨_, hw, _, hi4, _, ho3, _, _, _, _⟩ := twoNode_weymouth_eq S hnoComp hp
    dsimp only [S] at hi4 ho3
    have hq1 : 1 ≤ q 0 := by
      by_contra hlt; push Not at hlt
      rcases le_total (q 0) 0 with h0 | h0
      · have : q 0 * |q 0| ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 (abs_nonneg _); linarith
      · rw [abs_of_nonneg h0] at hw; nlinarith
    change net.toNonlinearProgram.obj (qStar, xStar, yStar) ≤ net.toNonlinearProgram.obj (q, x, y)
    simp only [GasPipelineNetwork.toNonlinearProgram_obj, net, TwoNodeSpec.toNet, S,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : qStar.ofLp 0 = 1 := rfl; have h1 : qStar.ofLp 1 = -1 := rfl
    rw [h0, h1]; linarith
  have hmfcq := twoNode_hasMFCQ S 1 4 3 4 3 1
    (by norm_num) (by norm_num) (by norm_num)
    1 (-1) 1 (-1) 1 (-1) 1 (-1) 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by dsimp only [S]; norm_num) (by norm_num) (fun _ ↦ by norm_num)
    (fun h ↦ by dsimp only [S] at h; norm_num at h) (fun h ↦ by dsimp only [S] at h; norm_num at h)
    (fun h ↦ by dsimp only [S] at h; norm_num at h) (fun h ↦ by dsimp only [S] at h; norm_num at h)
    (fun _ ↦ by norm_num) (fun h ↦ by dsimp only [S] at h; norm_num at h)
    (fun h ↦ by dsimp only [S] at h; norm_num at h) (fun _ ↦ by norm_num)
    (fun h ↦ absurd h (Finset.notMem_empty _)) (fun h ↦ absurd h (Finset.notMem_empty _))
  have hncp : SatisfiesNodalCommonPressure net :=
    ⟨SimpleGraph.connected_top, 2, by norm_num, fun i ↦ by
      fin_cases i <;> (dsimp only [net, S]; norm_num)⟩
  have hnotcp : ¬ SatisfiesCommonPressure net := by
    rintro ⟨_, π_c, _, _, hpipe⟩; linarith [(hpipe e01).1, (hpipe e01).2.2.2]
  have hnoshrink : ∀ s : ℝ, 0 ≤ s → s < 1 →
      s • xStar ∉
        projectedFeasibleSet net.toTransportMarket.eqCon net.toTransportMarket.ineqCon := by
    intro s hs0 hs1 hmem; rw [mem_projectedFeasibleSet_iff] at hmem; rcases hmem with ⟨y, hy⟩
    rw [GasPipelineNetwork.mem_systemFeasibleSet_toTransportMarket_iff net hnoComp,
      mem_gasSystemSet_iff] at hy
    rcases hy with ⟨hbal, hwey, _, _, hpipe, _, _⟩
    have hphi : gasPhi net y e01 = s := by
      have := hbal 0; rw [twoNode_bal0] at this; simpa [xStar] using this
    have hw : gasPiIn net y e01 - gasPiOut net y e01 = s * s := by
      simpa [net, TwoNodeSpec.toNet, hphi, abs_of_nonneg hs0] using hwey e01
    nlinarith [(hpipe e01).1, (hpipe e01).2.2.2]
  refine ⟨net, qStar, xStar, yStar, hopt, hmfcq.1, hmfcq.2, hncp, hnotcp, ?_, ?_, ?_, ?_⟩
  · intro hstar; exact hnoshrink (1 / 2) (by norm_num) (by norm_num)
      ((starConvex_zero_iff.1 hstar) ((mem_projectedFeasibleSet_iff _ _).2 ⟨yStar, hopt.1.2⟩)
        (by norm_num) (by norm_num))
  · rintro ⟨_, ε, γ, hε0, hε1, _, hmem, _⟩
    exact hnoshrink (1 - ε / 2) (by linarith) (by linarith) ((mem_projectedFeasibleSet_iff _ _).2
      ⟨γ (1 - ε / 2), hmem (1 - ε / 2) (by linarith) (by linarith)⟩)
  · intro μLow μHigh lam _ _ ⟨_, _, _, _, hμL, hμH, _, hstat, _, _⟩
    have hrev :=
      twoNode_netRevenue S (by norm_num : (-3 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3) hμL hμH hstat
    dsimp only [S] at hrev; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hrev
    refine ⟨by linarith, ?_⟩; rw [isRevenueAdequate_iff]; linarith
  · intro μLow μHigh lam _ _ ⟨_, _, _, _, hμL, hμH, _, hstat, _, _⟩
    have hrev :=
      twoNode_netRevenue S (by norm_num : (-3 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3) hμL hμH hstat
    dsimp only [S] at hrev; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hrev
    refine ⟨by linarith, ?_⟩; rw [isRevenueAdequate_iff]; linarith

/-- Counterexample showing that non-monotone decreasing compressor operating costs invalidate
revenue adequacy even when `SatisfiesCommonPressure`, `HasMFCQ`, and `ContDiffAt` hold. -/
theorem theorem3_compCost_counterexample :
    ∃ (net : GasPipelineNetwork 2) (qStar xStar : EuclideanSpace ℝ (Fin 2))
      (yStar : EuclideanSpace ℝ (Fin (gasStateDim net))),
      net.IsLocalOptimal qStar xStar yStar ∧
      net.toNonlinearProgram.HasMFCQ (qStar, xStar, yStar) ∧ SatisfiesCommonPressure net ∧
      (∀ e : net.graph.edgeSet, ContDiffAt ℝ 1 (net.compCost e) (gasAlpha net yStar e)) ∧
      (∃ e ∈ net.compressors, ¬ MonotoneOn (net.compCost e) (Set.Ici 1)) ∧
      (∀ (μLow μHigh lam : Fin 2 → ℝ) (νIneq : Fin (gasIneqDim net) → ℝ)
        (νEq : Fin (gasEqDim net) → ℝ),
        net.IsKKTPoint qStar xStar yStar μLow μHigh lam νIneq νEq →
        netRevenue (WithLp.toLp 2 lam) (WithLp.toLp 2 net.demand) qStar = -2 ∧
          ¬ IsRevenueAdequate (WithLp.toLp 2 lam) (WithLp.toLp 2 net.demand) qStar) := by
  let S : TwoNodeSpec :=
    { comps := Finset.univ, piNMin := ![2, 1], piNMax := ![3, 2], piIMin := 1, piIMax := 7,
      piOMin := 1, piOMax := 2, aMax := 3, gCost := ![1, 0], cCost := fun α ↦ -4 * α }
  let net := S.toNet
  let qStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -2]
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -2]
  let yStar := packGasState net ![2, 2] (fun _ ↦ 6) (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 3)
  have hnoComp : ∀ e ∉ net.compressors, net.alphaMax e = 1 :=
    fun e h ↦ absurd (Finset.mem_univ e) h
  have hfeas : net.toTransportMarket.IsPrimalFeasible qStar xStar yStar :=
    twoNode_isPrimalFeasible S 2 2 2 6 2 3 (by norm_num) (by norm_num)
      (fun _ ↦ by norm_num) (fun h ↦ absurd (Finset.mem_univ e01) h) rfl
      (by norm_num [S]) (by norm_num [S]) (by norm_num [S]) hnoComp
  have hopt : net.IsLocalOptimal qStar xStar yStar := by
    refine ⟨hfeas, IsMinOn.isLocalMinOn fun p hp ↦ ?_⟩; rcases p with ⟨q, x, y⟩
    obtain ⟨_, hw, hcomp, hi1, _, ho2, ha1, ha3, hn2, hn3⟩ := twoNode_weymouth_eq S hnoComp hp
    dsimp only [S] at hi1 ho2 ha3 hn2 hn3
    simp only [Matrix.cons_val_zero] at hn2 hn3
    have hin : gasPiNode S.toNet y 0 * gasAlpha S.toNet y e01 = gasPiIn S.toNet y e01 :=
      hcomp (Finset.mem_univ e01)
    have hprod2 : 2 * gasAlpha S.toNet y e01 ≤ gasPiIn S.toNet y e01 := by
      nlinarith [mul_nonneg (show 0 ≤ gasPiNode S.toNet y 0 - 2 by linarith)
        (show 0 ≤ gasAlpha S.toNet y e01 by linarith)]
    have hq0 : 0 ≤ q.ofLp 0 := by
      by_contra hlt; push Not at hlt
      have : q.ofLp 0 * |q.ofLp 0| < 0 := mul_neg_of_neg_of_pos hlt (abs_pos.2 hlt.ne)
      linarith
    rw [abs_of_nonneg hq0] at hw
    have hobj_ge : -10 ≤ q.ofLp 0 - 4 * gasAlpha S.toNet y e01 := by
      rcases le_total 2 (q.ofLp 0) with h2 | h2
      · linarith
      · nlinarith
    change net.toNonlinearProgram.obj (qStar, xStar, yStar) ≤ net.toNonlinearProgram.obj (q, x, y)
    simp only [GasPipelineNetwork.toNonlinearProgram_obj, Fin.sum_univ_two]
    have hsum : (∑ e : net.graph.edgeSet, net.compCost e (gasAlpha net y e)) =
        -4 * gasAlpha net y e01 :=
      Finset.sum_eq_single e01 (fun e _ he ↦ absurd (twoNode_edge_eq e) he)
        (fun h ↦ absurd (Finset.mem_univ e01) h)
    have hsumStar : (∑ e : net.graph.edgeSet, net.compCost e (gasAlpha net yStar e)) =
        -4 * gasAlpha net yStar e01 :=
      Finset.sum_eq_single e01 (fun e _ he ↦ absurd (twoNode_edge_eq e) he)
        (fun h ↦ absurd (Finset.mem_univ e01) h)
    have h0 : qStar.ofLp 0 = 2 := rfl; have h1 : qStar.ofLp 1 = -2 := rfl
    have haStar : gasAlpha net yStar e01 = 3 := by simp [yStar]
    rw [hsum, hsumStar, h0, h1, haStar]
    simp only [net, TwoNodeSpec.toNet, S, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  have hmfcq := twoNode_hasMFCQ S 2 2 2 6 2 3
    (by norm_num) (by norm_num) (by norm_num)
    2 (-2) 2 (-2) 2 (-4) 4 (-4) 2 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by dsimp only [S]; norm_num) (by norm_num)
    (fun h ↦ absurd (Finset.mem_univ e01) h) (fun _ ↦ by norm_num)
    (fun h ↦ by dsimp only [S] at h; norm_num at h) (fun h ↦ by dsimp only [S] at h; norm_num at h)
    (fun _ ↦ by norm_num) (fun h ↦ by dsimp only [S] at h; norm_num at h)
    (fun h ↦ by dsimp only [S] at h; norm_num at h) (fun h ↦ by dsimp only [S] at h; norm_num at h)
    (fun _ ↦ by norm_num) (fun _ h ↦ by norm_num at h)
    (fun _ _ ↦ by norm_num)
  refine ⟨net, qStar, xStar, yStar, hopt, hmfcq.1,
    ⟨SimpleGraph.connected_top, 2, by norm_num,
      fun i ↦ by fin_cases i <;> (dsimp only [net, S]; norm_num),
      fun e ↦ by obtain rfl := twoNode_edge_eq e; dsimp only [net, S]; norm_num⟩,
    fun _ ↦ contDiffAt_const.mul contDiffAt_id,
    ⟨e01, Finset.mem_univ e01, fun hmono ↦ by
      have := hmono (by norm_num : (1 : ℝ) ∈ Set.Ici 1) (by norm_num : (2 : ℝ) ∈ Set.Ici 1)
        (by norm_num)
      norm_num [net, TwoNodeSpec.toNet] at this⟩, ?_⟩
  intro μLow μHigh lam _ _ ⟨_, _, _, _, hμL, hμH, _, hstat, _, _⟩
  have hrev :=
    twoNode_netRevenue S (by norm_num : (-3 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3) hμL hμH hstat
  dsimp only [S] at hrev; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hrev
  refine ⟨by linarith, ?_⟩; rw [isRevenueAdequate_iff]; linarith

/-- Active-compressor witness (`α = 5 / 2 > 1`) verifying joint satisfiability of all hypotheses
of `gasOptimal_isRevenueAdequate` with strictly positive net revenue `4 > 0`. -/
theorem theorem3_positive_witness :
    ∃ (net : GasPipelineNetwork 2) (qStar xStar : EuclideanSpace ℝ (Fin 2))
      (yStar : EuclideanSpace ℝ (Fin (gasStateDim net))),
      net.IsLocalOptimal qStar xStar yStar ∧
      net.toNonlinearProgram.HasMFCQ (qStar, xStar, yStar) ∧ SatisfiesCommonPressure net ∧
      (∀ e ∉ net.compressors, net.alphaMax e = 1) ∧ (∀ i : Fin 2, 0 < net.piNodeMin i) ∧
      (∀ e : net.graph.edgeSet, ContDiffAt ℝ 1 (net.compCost e) (gasAlpha net yStar e)) ∧
      (∀ e ∈ net.compressors, MonotoneOn (net.compCost e) (Set.Ici 1)) ∧
      (∃ e ∈ net.compressors, 1 < gasAlpha net yStar e) ∧
      (∃ (μLow μHigh lam : Fin 2 → ℝ) (νIneq : Fin (gasIneqDim net) → ℝ)
        (νEq : Fin (gasEqDim net) → ℝ),
        net.IsKKTPoint qStar xStar yStar μLow μHigh lam νIneq νEq ∧
        IsRevenueAdequate (WithLp.toLp 2 lam) (WithLp.toLp 2 net.demand) qStar ∧
        netRevenue (WithLp.toLp 2 lam) (WithLp.toLp 2 net.demand) qStar = 4) := by
  let S : TwoNodeSpec :=
    { comps := Finset.univ, piNMin := ![1, 1], piNMax := ![2, 2], piIMin := 1, piIMax := 7,
      piOMin := 1, piOMax := 2, aMax := 5 / 2, gCost := ![-2, 0], cCost := fun α ↦ α }
  let net := S.toNet
  let qStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -2]
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -2]
  let yStar := packGasState net ![2, 1] (fun _ ↦ 5) (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 5 / 2)
  have hnoComp : ∀ e ∉ net.compressors, net.alphaMax e = 1 :=
    fun e h ↦ absurd (Finset.mem_univ e) h
  have hfeas : net.toTransportMarket.IsPrimalFeasible qStar xStar yStar :=
    twoNode_isPrimalFeasible S 2 2 1 5 1 (5 / 2) (by norm_num) (by norm_num)
      (fun _ ↦ by norm_num) (fun h ↦ absurd (Finset.mem_univ e01) h) rfl
      (by norm_num [S]) (by norm_num [S]) (by norm_num [S]) hnoComp
  have hopt : net.IsLocalOptimal qStar xStar yStar := by
    refine ⟨hfeas, IsMinOn.isLocalMinOn fun p hp ↦ ?_⟩; rcases p with ⟨q, x, y⟩
    obtain ⟨_, hw, hcomp, hi1, ho1, _, ha1, ha5, hn0, hn2⟩ := twoNode_weymouth_eq S hnoComp hp
    dsimp only [S] at hi1 ho1 ha5 hn0 hn2
    simp only [Matrix.cons_val_zero] at hn0 hn2
    have hin : gasPiNode S.toNet y 0 * gasAlpha S.toNet y e01 = gasPiIn S.toNet y e01 :=
      hcomp (Finset.mem_univ e01)
    have hprod2 : gasPiIn S.toNet y e01 ≤ 2 * gasAlpha S.toNet y e01 := by
      nlinarith [mul_nonneg (show 0 ≤ 2 - gasPiNode S.toNet y 0 by linarith)
        (show 0 ≤ gasAlpha S.toNet y e01 by linarith)]
    have hq2 : q.ofLp 0 ≤ 2 := by
      by_contra hlt; push Not at hlt
      have : 4 < q.ofLp 0 * |q.ofLp 0| := by nlinarith [le_abs_self (q.ofLp 0)]
      linarith
    have hobj_ge : -(3 / 2 : ℝ) ≤ -2 * q.ofLp 0 + gasAlpha S.toNet y e01 := by
      rcases le_total (q.ofLp 0) 1 with h1 | h1
      · linarith
      · have habs : |q.ofLp 0| = q.ofLp 0 := abs_of_nonneg (by linarith); rw [habs] at hw
        nlinarith [sq_nonneg (q.ofLp 0 - 2)]
    change net.toNonlinearProgram.obj (qStar, xStar, yStar) ≤ net.toNonlinearProgram.obj (q, x, y)
    simp only [GasPipelineNetwork.toNonlinearProgram_obj, Fin.sum_univ_two]
    have hsum : (∑ e : net.graph.edgeSet, net.compCost e (gasAlpha net y e)) =
        gasAlpha net y e01 :=
      Finset.sum_eq_single e01 (fun e _ he ↦ absurd (twoNode_edge_eq e) he)
        (fun h ↦ absurd (Finset.mem_univ e01) h)
    have hsumStar : (∑ e : net.graph.edgeSet, net.compCost e (gasAlpha net yStar e)) =
        gasAlpha net yStar e01 :=
      Finset.sum_eq_single e01 (fun e _ he ↦ absurd (twoNode_edge_eq e) he)
        (fun h ↦ absurd (Finset.mem_univ e01) h)
    have h0 : qStar.ofLp 0 = 2 := rfl; have h1 : qStar.ofLp 1 = -2 := rfl
    have haStar : gasAlpha net yStar e01 = 5 / 2 := by simp [yStar]
    rw [hsum, hsumStar, h0, h1, haStar]
    simp only [net, TwoNodeSpec.toNet, S, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  have hmfcq := twoNode_hasMFCQ S 2 2 1 5 1 (5 / 2) (by norm_num) (by norm_num)
    (by norm_num) (-2) 2 (-2) 2 (-2) 1 (-7) 1 (-2) (-1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by dsimp only [S]; norm_num) (by norm_num)
    (fun h ↦ absurd (Finset.mem_univ e01) h) (fun h ↦ by dsimp only [S] at h; norm_num at h)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun h ↦ by dsimp only [S] at h; norm_num at h)
    (fun h ↦ by dsimp only [S] at h; norm_num at h) (fun h ↦ by dsimp only [S] at h; norm_num at h)
    (fun _ ↦ by norm_num) (fun h ↦ by dsimp only [S] at h; norm_num at h)
    (fun _ h ↦ by norm_num at h)
    (fun _ _ ↦ by norm_num)
  have hcp : SatisfiesCommonPressure net :=
    ⟨SimpleGraph.connected_top, 2, by norm_num,
      fun i ↦ by fin_cases i <;> (dsimp only [net, S]; norm_num),
      fun e ↦ by obtain rfl := twoNode_edge_eq e; dsimp only [net, S]; norm_num⟩
  have hpiMin : ∀ i : Fin 2, 0 < net.piNodeMin i :=
    fun i ↦ by fin_cases i <;> (dsimp only [net, S]; norm_num)
  have hcompSmooth :
      ∀ e : net.graph.edgeSet, ContDiffAt ℝ 1 (net.compCost e) (gasAlpha net yStar e) :=
    fun _ ↦ (contDiff_id (𝕜 := ℝ)).contDiffAt
  have hcompMono : ∀ e ∈ net.compressors, MonotoneOn (net.compCost e) (Set.Ici 1) :=
    fun _ _ _ _ _ _ h ↦ h
  obtain ⟨μLow, μHigh, lam, νIneq, νEq, hkkt, hrev⟩ :=
    gasOptimal_isRevenueAdequate net hopt hmfcq.1 hcp hnoComp hpiMin hcompSmooth hcompMono
  have hrev_val := twoNode_netRevenue S (by norm_num : (-3 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)
    hkkt.2.2.2.2.1 hkkt.2.2.2.2.2.1 hkkt.2.2.2.2.2.2.2.1
  dsimp only [S] at hrev_val; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hrev_val
  refine ⟨net, qStar, xStar, yStar, hopt, hmfcq.1, hcp, hnoComp, hpiMin, hcompSmooth, hcompMono,
    ⟨e01, Finset.mem_univ e01, by simp [yStar]; norm_num⟩,
    ⟨μLow, μHigh, lam, νIneq, νEq, hkkt, hrev, by linarith⟩⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2605_21620

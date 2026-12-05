module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Fang, Jihun Kim, Sen Na, James
   Demmel, Javad Lavaei, "A Trust-Region Interior-Point Stochastic Sequential Quadratic
   Programming Method", arXiv:2603.10230, https://arxiv.org/abs/2603.10230v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10230.CounterexampleModels
public import Papers.arxiv_2603_10230.StationarityLimit

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Order.LiminfLimsup
import Papers.arxiv_2603_10230.GlobalConvergence
import Papers.arxiv_2603_10230.MeritParameter

/-!
# Section 4 Formal Counterexamples

Concrete `(d, m, n) = (2, 1, 1)` counterexamples refuting three literal claims in Section 4 of
Fang, Kim, Na, Demmel, and Lavaei (`arXiv:2603.10230v1`), formalized under standard Lean axioms:

1. **Unbounded `‖S_k⁻¹‖` under uniform `A_k A_kᵀ` Gram bounds**
   (`exists_gramBounds_large_slackDiagInv`): with `c(x) = x₀` and `h(x) = -x₁`,
   `A_k A_kᵀ = diag(1, 1 + s₀²)` satisfies
   `Optimization.HasGramBounds (augmentedJacobian c h x s) 1 2` for every `s₀ ∈ (0, 1 / 2]`,
   while `‖S⁻¹‖ = s₀⁻¹` exceeds any prescribed `B > 0` and `(Real.sqrt 1)⁻¹`.
2. **Positive lower bound on `‖∇ L_{θ_k}‖` along a valid run**
   (`exists_run_barrierKKTResidual_bounded_below`): a deterministic trajectory
   (`P = Measure.dirac ()`) with `f(x) = x₁`, `c(x) = x₀`, `h(x) = -x₁`,
   `θ_k = (1 / 4)^(k + 1)`, and `s_k^{(0)} = 2^(-k)` satisfies `BarrierRegularity`,
   `MeritStabilizes`, `HasBoundedGradError`, `IsFirstOrderOracle`, `IsZerothOrderOracle`,
   `IsLyapunovWeight`, the `p_f` threshold, and `p_g + p_f < 1 / 2`, along which
   `liminf_{k → ∞} ‖Q_k‖ = 0` yet `3 / 4 ≤ ‖barrierKKTResidual ...‖` for all `k` and
   `¬ (∀ᵐ ω ∂P, liminf_{k → ∞} ‖barrierKKTResidual ...‖ = 0)`.
3. **Pre-iteration `ℱ_{k-1}` conditioning failure at `k = KBar`**
   (`exists_run_condExp_prev_gt_zero`): on `Ω = Bool` with
   `P = (3 / 4) • dirac true + (1 / 4) • dirac false`, `KBar ≡ 0`, and `ℱ_prev 0 = ⊥`, all
   regularity, stabilization, bounded-gradient-error, oracle, Lyapunov-weight, and
   failure-probability hypotheses hold at `k = 0`, yet `μ̄_0` is not `ℱ_prev 0`-measurable and
   `P[Φ¹ | ℱ_prev 0](true) - Φ⁰(true) > 0 > ((1 - ν) / 2) (1 / γ² - 1) Δ₀(true)²`.

## Main declarations

- `Papers.arxiv_2603_10230.exists_gramBounds_large_slackDiagInv`
- `Papers.arxiv_2603_10230.exists_run_barrierKKTResidual_bounded_below`
- `Papers.arxiv_2603_10230.exists_run_condExp_prev_gt_zero`

## Source correspondence

Anchored to `arXiv:2603.10230v1` (`sec4.tex`, `sec4_global_convergence.tex`,
`sec4_fundamental_lemmas.tex`):

- `sec4.tex:14`: `exists_gramBounds_large_slackDiagInv`.
- `sec4_global_convergence.tex:7-9, 46` and
  `sec3_alg_design.tex:124-125`: `exists_run_barrierKKTResidual_bounded_below`.
- `sec4_fundamental_lemmas.tex:272-278`:
  `exists_run_condExp_prev_gt_zero`.

## Formalization notes

These three counterexamples document the exact boundaries of the literal claims in Section 4 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Unconditional `liminf ‖Q_k‖ = 0`
almost surely and sharp repaired barrier-KKT convergence under bounded `‖S_k⁻¹‖` appear in
`Papers/arxiv_2603_10230/GlobalConvergence.lean`, and repaired `ℱ_{k-1/2}` / `ℱ_{k-1}` Lyapunov
recursions and unconditional `Δ_k → 0` convergence appear in
`Papers/arxiv_2603_10230/LyapunovConvergence.lean` and
`Papers/arxiv_2603_10230/RadiusConvergence.lean`. See `Papers/arxiv_2603_10230/README.md`.
-/

public section

namespace Papers.arxiv_2603_10230

open Filter Matrix MeasureTheory Optimization Set
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator Topology

/-! ### 1. Counterexample 1a: `‖S_k⁻¹‖` Unbounded Under Uniform `A_k A_kᵀ` Gram Bounds -/

/-- Under `c(x) = x₀` and `h(x) = -x₁`, `A_k A_kᵀ = diag(1, 1 + s₀²)` satisfies
`Optimization.HasGramBounds (augmentedJacobian c h x s) 1 2` for every `s₀ ∈ (0, 1/2]`, while
`‖slackDiagInv s‖ ≥ s₀⁻¹` exceeds any prescribed threshold `B > 0` (and `(Real.sqrt 1)⁻¹`). -/
theorem exists_gramBounds_large_slackDiagInv {B : ℝ} (hB : 0 < B) :
    ∃ (c : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (x : EuclideanSpace ℝ (Fin 2)) (s : EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ 1 c ∧ ContDiff ℝ 1 h ∧ IsStrictlyPositiveSlack s ∧
        Optimization.HasGramBounds (augmentedJacobian c h x s) 1 2 ∧
        B < ‖slackDiagInv s‖ ∧ (Real.sqrt 1)⁻¹ < ‖slackDiagInv s‖ := by
  let δ : ℝ := min (1 / 2) (1 / (B + 2))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  let s : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ δ)
  have hs_pos : IsStrictlyPositiveSlack s := (isStrictlyPositiveSlack_iff s).mpr fun _ ↦ hδ_pos
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hgram := hasGramBounds_model 0 s
    (by change 1 + δ ^ 2 ≤ 2; nlinarith only [hδ_half, hδ_pos])
  have hinv_le : δ⁻¹ ≤ ‖slackDiagInv s‖ := by
    have h1 : δ⁻¹ ≤ ‖(slackDiagInv s).toEuclideanLin (onesVec 1)‖ := by
      have habs := abs_apply_le_norm ((slackDiagInv s).toEuclideanLin (onesVec 1)) (0 : Fin 1)
      simp only [toEuclideanLin_slackDiagInv_apply, onesVec_apply, mul_one, s] at habs
      rwa [abs_of_pos (inv_pos.mpr hδ_pos)] at habs
    exact h1.trans (by
      simpa [norm_onesVec] using norm_toEuclideanLin_le (slackDiagInv s) (onesVec 1))
  have hB_lt : B < δ⁻¹ := by
    have hm := inv_anti₀ hδ_pos (min_le_right (1 / 2) (1 / (B + 2)))
    rw [one_div, inv_inv] at hm; linarith
  have h1_lt : (Real.sqrt 1)⁻¹ < δ⁻¹ := by
    have hm := inv_anti₀ hδ_pos (min_le_left (1 / 2) (1 / (B + 2)))
    norm_num at hm; rw [Real.sqrt_one, inv_one]; linarith
  exact ⟨modelC, modelH, 0, s, contDiff_modelC, contDiff_modelH, hs_pos, hgram,
    hB_lt.trans_le hinv_le, h1_lt.trans_le hinv_le⟩

/-! ### 2. Shared `modelF1b` Invariant and Regularity Helper -/

private lemma modelF1b_step_invariant_aux {Ω : Type*} [MeasurableSpace Ω] (shift : ℕ)
    (run : TRIPSQPRun 2 1 1 Ω) (hc : run.c = modelC) (hh : run.h = modelH)
    (hε : run.inp.epsS = 1 / 2) (hθ : ∀ j, run.inp.theta j ≤ (1 / 4 : ℝ) ^ (j + 1 + shift))
    (hs0 : ∀ ω, (1 / 2 : ℝ) ^ (shift + 1) ≤ run.s 0 ω 0)
    (k : ℕ) (ω : Ω) (hbarH : run.barH k ω = 0)
    (hx0 : run.x k ω 0 = 0) (hu0 : 0 ≤ run.s k ω 0 - run.x k ω 1)
    (hu1 : run.s k ω 0 - run.x k ω 1 ≤ 1 / 2) (hs1 : run.s k ω 0 ≤ 1)
    (hcase : (run.s k ω 0 ≤ 1 / 2 ∧ run.delta k ω ≤ 1 / 2) ∨
      run.barG k ω = WithLp.toLp 2 ![0, 1]) :
    run.xTrial k ω 0 = 0 ∧ 0 ≤ run.sTrial k ω 0 - run.xTrial k ω 1 ∧
      run.sTrial k ω 0 - run.xTrial k ω 1 ≤ 1 / 2 ∧ run.sTrial k ω 0 ≤ 1 ∧
      (run.s k ω 0 = run.x k ω 1 → run.sTrial k ω 0 = run.xTrial k ω 1) := by
  have hs_bds := run.slack_pos_and_fraction_to_boundary k ω
  have hs_pos : 0 < run.s k ω 0 := hs_bds.1.pos 0
  by_cases hacc : run.acc1At k ω
  · have hv_def : run.vDir k ω =
        unscaledNormalDir (augmentedJacobian modelC modelH (run.x k ω) (run.s k ω))
          (run.vartheta k ω) := by rw [TRIPSQPRun.vDir_def, TRIPSQPRun.A_def, hc, hh]
    have hv_eq := unscaledNormalDir_model_apply (run.x k ω) (run.s k ω) (run.vartheta k ω)
    dsimp only at hv_eq; rw [← hv_def] at hv_eq
    have hϑ0 : run.vartheta k ω (Sum.inl 0) = 0 := by
      rw [TRIPSQPRun.vartheta_def, constraintResidual_def, vcat_inl, hc, modelC_apply]; exact hx0
    have hϑ1 : run.vartheta k ω (Sum.inr 0) = run.s k ω 0 - run.x k ω 1 := by
      rw [TRIPSQPRun.vartheta_def, constraintResidual_def, vcat_inr, PiLp.add_apply, hh,
        modelH_apply]; ring
    have hv0 : run.vDir k ω (Sum.inl 0) = 0 := by rw [hv_eq.1, hϑ0, neg_zero]
    have hv1 : run.vDir k ω (Sum.inl 1) =
        (run.s k ω 0 - run.x k ω 1) / (1 + (run.s k ω 0) ^ 2) := by rw [hv_eq.2.1, hϑ1]
    have hv2 : run.vDir k ω (Sum.inr 0) =
        -(run.s k ω 0 * (run.s k ω 0 - run.x k ω 1)) / (1 + (run.s k ω 0) ^ 2) := by
      rw [hv_eq.2.2, hϑ1]
    have hgam_bds : 0 < run.barGamma k ω ∧ run.barGamma k ω ≤ 1 := by
      rw [TRIPSQPRun.barGamma_def]
      exact normalStepScale_pos_and_le_one run.inp.hzeta.1 run.inp.hepsS.1
        (run.delta_bounds k ω).1 (run.vDir k ω)
    have hw_eq : run.wStep k ω = run.barGamma k ω • run.vDir k ω := by
      rw [TRIPSQPRun.wStep_def, rescaledNormalStep_def, ← TRIPSQPRun.vDir_def,
        ← TRIPSQPRun.barGamma_def]
    have hw_snd : ‖vsnd (run.wStep k ω)‖ ≤ run.inp.epsS := by
      rw [hw_eq, TRIPSQPRun.barGamma_def]
      have hvs : vsnd (normalStepScale run.inp.zeta run.inp.epsS (run.delta k ω) (run.vDir k ω) •
          run.vDir k ω) = normalStepScale run.inp.zeta run.inp.epsS (run.delta k ω)
            (run.vDir k ω) • vsnd (run.vDir k ω) := by ext j; simp [vsnd_apply]
      have hsc := normalStepScale_pos_and_le_one run.inp.hzeta.1 run.inp.hepsS.1
        (run.delta_bounds k ω).1 (run.vDir k ω)
      rw [hvs, norm_smul, Real.norm_of_nonneg hsc.1.le]
      exact ((normalStepScale_mul_norm_le run.inp.hzeta.1.le run.inp.hepsS.1.le
        (run.delta_bounds k ω).1.le (run.vDir k ω)).2).trans
        (mul_le_of_le_one_left run.inp.hepsS.1.le run.inp.hzeta.2.le)
    have ht_valid := run.tangentialStep_valid hacc
    rw [TRIPSQPRun.A_def, hc, hh, TRIPSQPRun.barW_def, hbarH] at ht_valid
    obtain ⟨ht0, ht1, ht_abs, hquad⟩ := tangentialStep_model_coords
      run.inp.hkappaFcd.1.le (run.delta_bounds k ω).1.le hw_snd ht_valid
    rw [vfst_apply] at ht0 ht1
    have hd_eq : run.dTilde k ω = run.wStep k ω + run.tangentialStep k ω := run.dTilde_def k ω
    have hxTr0 : run.xTrial k ω 0 = 0 := by
      rw [TRIPSQPRun.xTrial_def, TRIPSQPRun.deltaX_def]
      simp only [hacc, ↓reduceIte, PiLp.add_apply, hd_eq, vfst_apply, hw_eq, PiLp.smul_apply,
        smul_eq_mul, hv0, ht0, hx0]; ring
    have hxTr1 : run.xTrial k ω 1 =
        run.x k ω 1 + run.barGamma k ω * ((run.s k ω 0 - run.x k ω 1) /
          (1 + (run.s k ω 0) ^ 2)) + run.s k ω 0 * vsnd (run.tangentialStep k ω) 0 := by
      simp only [TRIPSQPRun.xTrial_def, TRIPSQPRun.deltaX_def, hacc, ↓reduceIte, PiLp.add_apply,
        hd_eq, vfst_apply, hw_eq, PiLp.smul_apply, smul_eq_mul, hv1, ht1]; ring
    have hsTr0 : run.sTrial k ω 0 =
        run.s k ω 0 + run.s k ω 0 * (run.barGamma k ω * (-(run.s k ω 0 * (run.s k ω 0 -
          run.x k ω 1)) / (1 + (run.s k ω 0) ^ 2)) + vsnd (run.tangentialStep k ω) 0) := by
      simp only [TRIPSQPRun.sTrial_def, TRIPSQPRun.deltaS_def, hacc, ↓reduceIte, PiLp.add_apply,
        toEuclideanLin_slackDiag_apply, hd_eq, vsnd_apply, hw_eq, PiLp.smul_apply, smul_eq_mul,
        hv2]
    have hden : (1 + (run.s k ω 0) ^ 2 : ℝ) ≠ 0 := by positivity
    have hdiff : run.sTrial k ω 0 - run.xTrial k ω 1 =
        (1 - run.barGamma k ω) * (run.s k ω 0 - run.x k ω 1) := by
      rw [hsTr0, hxTr1]; field_simp [hden]; ring
    have hw_snd_nonpos : vsnd (run.wStep k ω) 0 ≤ 0 := by
      rw [vsnd_apply, hw_eq, PiLp.smul_apply, smul_eq_mul, hv2]
      exact mul_nonpos_of_nonneg_of_nonpos hgam_bds.1.le
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hs_pos.le hu0)) (by positivity))
    have hsTr_le : run.sTrial k ω 0 ≤ 1 := by
      rcases hcase with ⟨hs_half, hδ_half⟩ | hbarG_eq
      · have ht_bd : vsnd (run.tangentialStep k ω) 0 ≤ 1 / 2 :=
          (le_abs_self _).trans (ht_abs.trans hδ_half)
        have hsum : (run.wStep k ω).ofLp (Sum.inr 0) +
            (run.tangentialStep k ω).ofLp (Sum.inr 0) ≤ 1 / 2 := by
          rw [← vsnd_apply, ← vsnd_apply]; linarith only [hw_snd_nonpos, ht_bd]
        have hsTr_lt : run.sTrial k ω 0 ≤ run.s k ω 0 * (1 + 1 / 2) := by
          simp only [TRIPSQPRun.sTrial_def, TRIPSQPRun.deltaS_def, hacc, ↓reduceIte,
            PiLp.add_apply, toEuclideanLin_slackDiag_apply, hd_eq, vsnd_apply]
          nlinarith only [hs_pos, hsum]
        linarith only [hs_half, hsTr_lt]
      · have hw_abs : |vsnd (run.wStep k ω) 0| ≤ 1 / 2 := by
          have h := (abs_apply_le_norm (vsnd (run.wStep k ω)) 0).trans hw_snd; rwa [hε] at h
        have hw_lb : -(1 / 2 : ℝ) ≤ vsnd (run.wStep k ω) 0 := (abs_le.mp hw_abs).1
        have hs_lb : (1 / 2 : ℝ) ^ (k + shift + 1) ≤ run.s k ω 0 := by
          have hftb := hs_bds.2.2 0
          have h1me : 1 - run.inp.epsS = 1 / 2 := by rw [hε]; norm_num
          rw [h1me] at hftb
          calc (1 / 2 : ℝ) ^ (k + shift + 1)
              = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (shift + 1) := by rw [← pow_add]; ring_nf
            _ ≤ (1 / 2 : ℝ) ^ k * run.s 0 ω 0 := mul_le_mul_of_nonneg_left (hs0 ω) (by positivity)
            _ ≤ run.s k ω 0 := hftb
        have hθ_lt : (3 / 2 : ℝ) * run.inp.theta k < run.s k ω 0 := by
          have hpow : (1 / 4 : ℝ) ^ (k + shift) ≤ (1 / 2) ^ (k + shift) :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) _
          have h14 : (1 / 4 : ℝ) ^ (k + 1 + shift) = (1 / 4 : ℝ) ^ (k + shift) * (1 / 4) := by
            rw [show k + 1 + shift = (k + shift) + 1 by omega, pow_succ]
          have hpos : (0 : ℝ) < (1 / 2) ^ (k + shift) := by positivity
          have h12 : (1 / 2 : ℝ) ^ (k + shift + 1) = (1 / 2 : ℝ) ^ (k + shift) * (1 / 2) :=
            pow_succ _ _
          linarith only [hpow, h14, hpos, h12, hθ k, hs_lb]
        have hpsi1 : (estPsi (n := 1) (run.barG k ω) (run.inp.theta k)) (Sum.inl 1) = 1 := by
          rw [estPsi_def, vcat_inl, hbarG_eq]; simp
        have hpsi2 : (estPsi (n := 1) (run.barG k ω) (run.inp.theta k)) (Sum.inr 0) =
            -run.inp.theta k := by rw [estPsi_def, vcat_inr]; simp
        rw [hpsi1, hpsi2] at hquad
        have hprod : -(1 / 2 : ℝ) * run.inp.theta k ≤ run.inp.theta k * vsnd (run.wStep k ω) 0 := by
          have := mul_le_mul_of_nonneg_left hw_lb (run.inp.htheta_pos k).le; linarith only [this]
        have hcoef : 0 < run.s k ω 0 * 1 + -run.inp.theta k +
            run.inp.theta k * vsnd (run.wStep k ω) 0 := by linarith only [hθ_lt, hprod]
        have hsq_nn : 0 ≤ (1 / 2 : ℝ) * run.inp.theta k *
            (vsnd (run.tangentialStep k ω) 0) ^ 2 :=
          mul_nonneg (mul_nonneg (by norm_num) (run.inp.htheta_pos k).le) (sq_nonneg _)
        have htau_nonpos : vsnd (run.tangentialStep k ω) 0 ≤ 0 :=
          nonpos_of_mul_nonpos_right (by linarith only [hquad, hsq_nn]) hcoef
        have hsum_np : (run.wStep k ω).ofLp (Sum.inr 0) +
            (run.tangentialStep k ω).ofLp (Sum.inr 0) ≤ 0 := by
          rw [← vsnd_apply, ← vsnd_apply]; linarith only [hw_snd_nonpos, htau_nonpos]
        simp only [TRIPSQPRun.sTrial_def, TRIPSQPRun.deltaS_def, hacc, ↓reduceIte,
          PiLp.add_apply, toEuclideanLin_slackDiag_apply, hd_eq, vsnd_apply]
        nlinarith only [hs_pos, hsum_np, hs1]
    refine ⟨hxTr0, ?_, ?_, hsTr_le, fun heq ↦ by
      rw [heq, sub_self, mul_zero] at hdiff; linarith only [hdiff]⟩
    · rw [hdiff]; exact mul_nonneg (sub_nonneg.mpr hgam_bds.2) hu0
    · rw [hdiff]; nlinarith only [hgam_bds.1, hu0, hu1]
  · simp only [TRIPSQPRun.xTrial_def, TRIPSQPRun.deltaX_def, TRIPSQPRun.sTrial_def,
      TRIPSQPRun.deltaS_def, hacc, ↓reduceIte, add_zero]
    exact ⟨hx0, hu0, hu1, hs1, fun heq ↦ heq⟩

private lemma modelF1b_run_invariant {Ω : Type*} [MeasurableSpace Ω] (shift : ℕ)
    (run : TRIPSQPRun 2 1 1 Ω) (hc : run.c = modelC) (hh : run.h = modelH)
    (hε : run.inp.epsS = 1 / 2) (hθ : ∀ j, run.inp.theta j ≤ (1 / 4 : ℝ) ^ (j + 1 + shift))
    (hs0 : ∀ ω, (1 / 2 : ℝ) ^ (shift + 1) ≤ run.s 0 ω 0) (hbarH : ∀ j ω, run.barH j ω = 0)
    (hinit : ∀ ω, run.x 0 ω 0 = 0 ∧ 0 ≤ run.s 0 ω 0 - run.x 0 ω 1 ∧
      run.s 0 ω 0 - run.x 0 ω 1 ≤ 1 / 2 ∧ run.s 0 ω 0 ≤ 1)
    (hcase : ∀ j ω, (run.s j ω 0 ≤ 1 / 2 ∧ run.delta j ω ≤ 1 / 2) ∨
      run.barG j ω = WithLp.toLp 2 ![0, 1]) (k : ℕ) (ω : Ω) :
    run.x k ω 0 = 0 ∧ 0 ≤ run.s k ω 0 - run.x k ω 1 ∧
      run.s k ω 0 - run.x k ω 1 ≤ 1 / 2 ∧ run.s k ω 0 ≤ 1 ∧
      run.xTrial k ω 0 = 0 ∧ 0 ≤ run.sTrial k ω 0 - run.xTrial k ω 1 ∧
      run.sTrial k ω 0 - run.xTrial k ω 1 ≤ 1 / 2 ∧ run.sTrial k ω 0 ≤ 1 ∧
      (run.s 0 ω 0 = run.x 0 ω 1 → run.s k ω 0 = run.x k ω 1) := by
  have hmain : ∀ j : ℕ, run.x j ω 0 = 0 ∧ 0 ≤ run.s j ω 0 - run.x j ω 1 ∧
      run.s j ω 0 - run.x j ω 1 ≤ 1 / 2 ∧ run.s j ω 0 ≤ 1 ∧
      (run.s 0 ω 0 = run.x 0 ω 1 → run.s j ω 0 = run.x j ω 1) := by
    intro j; induction j with
    | zero => exact ⟨(hinit ω).1, (hinit ω).2.1, (hinit ω).2.2.1, (hinit ω).2.2.2, fun h ↦ h⟩
    | succ j ih =>
        obtain ⟨hx0, hu0, hu1, hs1, heq⟩ := ih
        obtain ⟨hxTr0, huTr0, huTr1, hsTr1, heqTr⟩ :=
          modelF1b_step_invariant_aux shift run hc hh hε hθ hs0 j ω (hbarH j ω)
            hx0 hu0 hu1 hs1 (hcase j ω)
        by_cases hsucc : run.IsSuccessfulIter j ω
        · obtain ⟨hx_n, hs_n, _, _⟩ := run.step_of_successful hsucc
          rw [hx_n, hs_n]; exact ⟨hxTr0, huTr0, huTr1, hsTr1, fun h ↦ heqTr (heq h)⟩
        · obtain ⟨hx_n, hs_n, _, _⟩ := run.step_of_unsuccessful hsucc
          rw [hx_n, hs_n]; exact ⟨hx0, hu0, hu1, hs1, heq⟩
  obtain ⟨hx0, hu0, hu1, hs1, heq⟩ := hmain k
  obtain ⟨hxTr0, huTr0, huTr1, hsTr1, _⟩ := modelF1b_step_invariant_aux shift run hc hh hε hθ
    hs0 k ω (hbarH k ω) hx0 hu0 hu1 hs1 (hcase k ω)
  exact ⟨hx0, hu0, hu1, hs1, hxTr0, huTr0, huTr1, hsTr1, heq⟩

private noncomputable def mkModelF1bRegularity {Ω : Type*} [MeasurableSpace Ω]
    (run : TRIPSQPRun 2 1 1 Ω) (hf : run.f = modelF1b) (hc : run.c = modelC)
    (hh : run.h = modelH) (hbarH : ∀ k ω, run.barH k ω = 0)
    (hinv : ∀ k ω, run.x k ω 0 = 0 ∧ 0 ≤ run.s k ω 0 - run.x k ω 1 ∧
      run.s k ω 0 - run.x k ω 1 ≤ 1 / 2 ∧ run.s k ω 0 ≤ 1 ∧ run.xTrial k ω 0 = 0 ∧
      0 ≤ run.sTrial k ω 0 - run.xTrial k ω 1 ∧ run.sTrial k ω 0 - run.xTrial k ω 1 ≤ 1 / 2 ∧
      run.sTrial k ω 0 ≤ 1) : BarrierRegularity run where
  domX := modelDomX; hdomX_open := isOpen_modelDomX; hdomX_convex := convex_modelDomX
  hx_mem k ω := by
    obtain ⟨hx0, hu0, hu1, hs1, hxTr0, huTr0, huTr1, hsTr1⟩ := hinv k ω
    have hs_pos := (run.slack_pos_and_fraction_to_boundary k ω).1.pos 0
    have hsTr_pos := (mul_pos (sub_pos.mpr run.inp.hepsS.2) hs_pos).trans_le
      ((run.slack_pos_and_fraction_to_boundary k ω).2.1 0)
    rw [mem_modelDomX_iff, mem_modelDomX_iff]
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
      ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  hf_c1 := by rw [hf]; exact contDiff_modelF1b
  hc_c1 := by rw [hc]; exact contDiff_modelC
  hh_c1 := by rw [hh]; exact contDiff_modelH
  fInf := -1
  hf_lower x hx := by
    rw [mem_modelDomX_iff] at hx; rw [hf, modelF1b_apply]; linarith [hx.2.2.1]
  LGradF := 0; LG := 0; LJ := 0
  hLGradF_nonneg := le_rfl; hLG_nonneg := le_rfl; hLJ_nonneg := le_rfl
  hlip_gradF _ _ _ _ := by
    rw [hf, gradient_modelF1b, gradient_modelF1b, sub_self, norm_zero, zero_mul]
  hlip_G _ _ _ _ := by rw [hc, jacobianMatrix_modelC_sub, norm_zero, zero_mul]
  hlip_J _ _ _ _ := by rw [hh, jacobianMatrix_modelH_sub, norm_zero, zero_mul]
  kappaC := 1; kappaH := 1; kappaGradF := 1
  hkappaC_nonneg := zero_le_one; hkappaH_nonneg := zero_le_one; hkappaGradF_nonneg := zero_le_one
  hc_bdd k ω := by
    have hc0 : run.c (run.x k ω) = 0 := by
      rw [hc]; ext i; fin_cases i; simp [modelC_apply, (hinv k ω).1]
    rw [hc0, norm_zero]; exact zero_le_one
  hh_bdd k ω := by
    obtain ⟨_, hu0, hu1, hs1, _⟩ := hinv k ω
    have hs_pos := (run.slack_pos_and_fraction_to_boundary k ω).1.pos 0
    have hsq : ‖run.h (run.x k ω)‖ ^ 2 ≤ 1 ^ 2 := by
      rw [hh, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp only [modelH_apply, Real.norm_eq_abs, sq_abs]; nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  hgradF_bdd k ω := by
    rw [hf, gradient_modelF1b]
    have hsq : ‖(WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  kappa1A := 1; kappa2A := 2; hkappa1A_pos := zero_lt_one; hkappa2A_pos := by norm_num
  hgram_A k ω := by
    obtain ⟨_, _, _, hs1, _⟩ := hinv k ω
    have hs_pos := (run.slack_pos_and_fraction_to_boundary k ω).1.pos 0
    rw [TRIPSQPRun.A_def, hc, hh]; exact hasGramBounds_model _ _ (by nlinarith)
  kappaB := 1; hkappaB_ge_one := le_rfl
  hbarH_bdd k ω := by rw [hbarH k ω, norm_zero]; exact zero_le_one

/-! ### 3. Counterexample 1b: Positive Lower Bound on `‖∇ L_{θ_k}‖` Along a Valid Run -/

private noncomputable def inp1b : TRIPSQPInput :=
  mkModelInputWithShift 0 (1 / 8) 1 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    zero_lt_one

private lemma inp1b_deltaMax : inp1b.deltaMax = 1 := by
  dsimp only [inp1b]; exact mkModelInputWithShift_deltaMax _ _ _ _ _ _ _

private noncomputable def run1b : TRIPSQPRun 2 1 1 Unit :=
  mkAutoRun modelF1b modelC modelH inp1b (WithLp.toLp 2 ![0, 1]) (WithLp.toLp 2 ![1])
    (1 / 2) 1 ⟨by norm_num, by rw [inp1b_deltaMax]; norm_num⟩ zero_lt_one
    ((isStrictlyPositiveSlack_iff _).mpr fun i ↦ by fin_cases i; norm_num)
    (fun _ _ xk ↦ gradient modelF1b xk)

private lemma run1b_f : run1b.f = modelF1b := mkAutoRun_f ..
private lemma run1b_c : run1b.c = modelC := mkAutoRun_c ..
private lemma run1b_h : run1b.h = modelH := mkAutoRun_h ..
private lemma run1b_inp : run1b.inp = inp1b := mkAutoRun_inp ..
private lemma run1b_x0 : run1b.x 0 () = WithLp.toLp 2 ![0, 1] := mkAutoRun_x_zero ..
private lemma run1b_s0 : run1b.s 0 () = WithLp.toLp 2 ![1] := mkAutoRun_s_zero ..
private lemma run1b_barG (k : ℕ) (ω : Unit) :
    run1b.barG k ω = gradient modelF1b (run1b.x k ω) := mkAutoRun_barG ..
private lemma run1b_barH (k : ℕ) (ω : Unit) : run1b.barH k ω = 0 := mkAutoRun_barH ..
private lemma run1b_barF (k : ℕ) (ω : Unit) : run1b.barF k ω = modelF1b (run1b.x k ω) :=
  mkAutoRun_barF ..
private lemma run1b_barFs (k : ℕ) (ω : Unit) :
    run1b.barFs k ω = modelF1b (run1b.xTrial k ω) := by
  have h : run1b.barFs k ω = run1b.f (run1b.xTrial k ω) := mkAutoRun_barFs ..; rwa [run1b_f] at h

private lemma run1b_invariant (k : ℕ) :
    run1b.x k () 0 = 0 ∧ 0 ≤ run1b.s k () 0 - run1b.x k () 1 ∧
      run1b.s k () 0 - run1b.x k () 1 ≤ 1 / 2 ∧ run1b.s k () 0 ≤ 1 ∧
      run1b.xTrial k () 0 = 0 ∧ 0 ≤ run1b.sTrial k () 0 - run1b.xTrial k () 1 ∧
      run1b.sTrial k () 0 - run1b.xTrial k () 1 ≤ 1 / 2 ∧ run1b.sTrial k () 0 ≤ 1 ∧
      run1b.vartheta k () = 0 := by
  have hinv := modelF1b_run_invariant 0 run1b run1b_c run1b_h
    (by rw [run1b_inp]; dsimp only [inp1b]; exact mkModelInputWithShift_epsS ..)
    (fun j ↦ by rw [run1b_inp]; dsimp only [inp1b]; rw [mkModelInputWithShift_theta])
    (fun _ ↦ by rw [run1b_s0]; simp; norm_num) run1b_barH
    (fun _ ↦ by rw [run1b_x0, run1b_s0]; simp)
    (fun j ω ↦ Or.inr (by rw [run1b_barG, gradient_modelF1b])) k ()
  have hxeq := hinv.2.2.2.2.2.2.2.2 (by rw [run1b_s0, run1b_x0]; simp)
  have hϑ : run1b.vartheta k () = 0 := by
    rw [TRIPSQPRun.vartheta_def, constraintResidual_def, run1b_c, run1b_h]
    ext idx; cases idx with
    | inl i => obtain rfl : i = 0 := Subsingleton.elim i 0; simp [modelC_apply, hinv.1]
    | inr l => obtain rfl : l = 0 := Subsingleton.elim l 0; simp [modelH_apply]; linarith
  exact ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1, hinv.2.2.2.2.2.1,
    hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.1, hϑ⟩

private noncomputable def regularity1b : BarrierRegularity run1b :=
  mkModelF1bRegularity run1b run1b_f run1b_c run1b_h run1b_barH fun k ω ↦ by
    cases ω; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := run1b_invariant k
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- There exists a trajectory `run : TRIPSQPRun 2 1 1 Unit` under `P = Measure.dirac ()` satisfying
`BarrierRegularity`, `MeritStabilizes`, `HasBoundedGradError`, `IsFirstOrderOracle`,
`IsZerothOrderOracle`, and the Lyapunov-weight and failure-probability hypotheses of Section 4
along which `liminf_{k → ∞} ‖Q_k‖ = 0`, yet `3 / 4 ≤ ‖barrierKKTResidual ...‖` for every `k : ℕ`,
so `liminf_{k → ∞} ‖∇ L_{θ_k}‖ ≠ 0` and `¬ (∀ᵐ ω ∂P, liminf_{k → ∞} ‖∇ L_{θ_k}‖ = 0)`. -/
theorem exists_run_barrierKKTResidual_bounded_below :
    ∃ (run : TRIPSQPRun 2 1 1 Unit) (P : Measure Unit)
      (KBar : Unit → ℕ) (muHat M ν : ℝ),
      IsProbabilityMeasure P ∧ Nonempty (BarrierRegularity run) ∧
        WhileLoopTerminates run ∧ MeritStabilizes run KBar muHat ∧ HasBoundedGradError run M ∧
        IsFirstOrderOracle run P ∧ IsZerothOrderOracle run P ∧
        IsLyapunovWeight run.inp ν ∧
        run.inp.pf ≤ ((1 - ν) ^ 2 / (16 * ν ^ 2)) * (1 - 1 / run.inp.gamma) ^ 2 ∧
        run.inp.pg + run.inp.pf < 1 / 2 ∧
        (∀ k : ℕ, 3 / 4 ≤ ‖barrierKKTResidual run.f run.c run.h (run.inp.theta k)
          (run.x k ()) (run.s k ())
          (trueLambda run.f run.c run.h (run.inp.theta k) (run.x k ()) (run.s k ()))
          (trueTau (run.inp.theta k) (run.s k ()))‖) ∧
        Filter.liminf (fun k : ℕ ↦ ‖barrierKKTResidual run.f run.c run.h (run.inp.theta k)
          (run.x k ()) (run.s k ())
          (trueLambda run.f run.c run.h (run.inp.theta k) (run.x k ()) (run.s k ()))
          (trueTau (run.inp.theta k) (run.s k ()))‖) atTop ≠ 0 ∧
        Filter.liminf (fun k : ℕ ↦ ‖run.Q k ()‖) atTop = 0 ∧
        ¬ (∀ᵐ ω ∂P, Filter.liminf (fun k : ℕ ↦
          ‖barrierKKTResidual run.f run.c run.h (run.inp.theta k) (run.x k ω) (run.s k ω)
            (trueLambda run.f run.c run.h (run.inp.theta k) (run.x k ω) (run.s k ω))
            (trueTau (run.inp.theta k) (run.s k ω))‖) atTop = 0) := by
  let P : Measure Unit := Measure.dirac ()
  have hP : IsProbabilityMeasure P := Measure.dirac.isProbabilityMeasure
  have hmerit : MeritStabilizes run1b (fun _ ↦ 0) run1b.inp.mu0 :=
    meritStabilizes_of_vartheta_zero run1b fun k ω ↦ by
      cases ω; exact (run1b_invariant k).2.2.2.2.2.2.2.2
  have hbgrad : HasBoundedGradError run1b 1 := by
    rw [hasBoundedGradError_def]; refine ⟨zero_lt_one, fun k ω ↦ ?_⟩
    rw [run1b_barG, run1b_f, sub_self, norm_zero]; exact zero_le_one
  have hterm : WhileLoopTerminates run1b :=
    whileLoopTerminates_of_hasBoundedGradError regularity1b hbgrad
  have hfo : IsFirstOrderOracle run1b P :=
    isFirstOrderOracle_of_exact run1b P fun k ω ↦ by rw [run1b_barG, run1b_f]
  have hzo : IsZerothOrderOracle run1b P := isZerothOrderOracle_of_exact run1b P
    (fun k ω ↦ by rw [run1b_barF, run1b_f]) (fun k ω ↦ by rw [run1b_barFs, run1b_f])
  have hprops := @mkModelInputWithShift_lyapunov_and_prob 0 (1 / 8) 1 1
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ zero_lt_one
  have h1b : run1b.inp =
      mkModelInputWithShift 0 (1 / 8) 1 1 ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ zero_lt_one := run1b_inp
  dsimp only at hprops; rw [← h1b] at hprops
  obtain ⟨hlyap, hpf, hpgpf⟩ := hprops
  let res : ℕ → ℝ := fun k ↦
    ‖barrierKKTResidual run1b.f run1b.c run1b.h (run1b.inp.theta k) (run1b.x k ()) (run1b.s k ())
      (trueLambda run1b.f run1b.c run1b.h (run1b.inp.theta k) (run1b.x k ()) (run1b.s k ()))
      (trueTau (run1b.inp.theta k) (run1b.s k ()))‖
  have hkkt_bds : ∀ k : ℕ, 3 / 4 ≤ res k ∧ res k ≤ 1 := fun k ↦ by
    obtain ⟨hx0, _, _, _, _, _, _, _, hϑ0⟩ := run1b_invariant k
    have hs_bds := run1b.slack_pos_and_fraction_to_boundary k ()
    have hs_pos : 0 < run1b.s k () 0 := hs_bds.1.pos 0
    have hs_lb : (1 / 2 : ℝ) ^ k ≤ run1b.s k () 0 := by
      have h := hs_bds.2.2 0
      have heps : 1 - run1b.inp.epsS = 1 / 2 := by
        rw [run1b_inp]; dsimp only [inp1b]; rw [mkModelInputWithShift_epsS]; norm_num
      have hs0_one : run1b.s 0 () 0 = 1 := by rw [run1b_s0]; simp
      rwa [heps, hs0_one, mul_one] at h
    have hθ_pos := run1b.inp.htheta_pos k
    have hratio_pos : 0 < run1b.inp.theta k * (run1b.s k () 0)⁻¹ :=
      mul_pos hθ_pos (inv_pos.mpr hs_pos)
    have hratio_le : run1b.inp.theta k * (run1b.s k () 0)⁻¹ ≤ 1 / 4 := by
      have hθ : run1b.inp.theta k = (1 / 4 : ℝ) ^ (k + 1) := by
        rw [run1b_inp]; dsimp only [inp1b]; rw [mkModelInputWithShift_theta, add_zero]
      have hpow : (1 / 4 : ℝ) ^ k ≤ (1 / 2) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      have hle : run1b.inp.theta k ≤ (1 / 4) * run1b.s k () 0 := by rw [hθ, pow_succ']; nlinarith
      exact (mul_inv_le_iff₀ hs_pos).mpr (by linarith)
    let gVec := gradient run1b.f (run1b.x k ()) +
      (jacobianMatrix run1b.c (run1b.x k ()))ᵀ.toEuclideanLin
        (trueLambda run1b.f run1b.c run1b.h (run1b.inp.theta k) (run1b.x k ()) (run1b.s k ())) +
      (jacobianMatrix run1b.h (run1b.x k ()))ᵀ.toEuclideanLin
        (trueTau (run1b.inp.theta k) (run1b.s k ()))
    have hJt : (jacobianMatrix run1b.h (run1b.x k ()))ᵀ.toEuclideanLin
        (trueTau (run1b.inp.theta k) (run1b.s k ())) =
        WithLp.toLp 2 ![0, -(run1b.inp.theta k * (run1b.s k () 0)⁻¹)] := by
      rw [run1b_h]; ext j
      change (∑ i : Fin 1, jacobianMatrix modelH (run1b.x k ()) i j *
        trueTau (run1b.inp.theta k) (run1b.s k ()) i) = _
      fin_cases j <;> simp [jacobianMatrix_modelH_apply, trueTau_apply]
    have hlam0 : trueLambda run1b.f run1b.c run1b.h (run1b.inp.theta k)
        (run1b.x k ()) (run1b.s k ()) = 0 := by
      rw [trueLambda_def]
      let u := gradient run1b.f (run1b.x k ()) +
        (jacobianMatrix run1b.h (run1b.x k ()))ᵀ.toEuclideanLin
          (trueTau (run1b.inp.theta k) (run1b.s k ()))
      have hGu : (jacobianMatrix run1b.c (run1b.x k ())).toEuclideanLin u = 0 := by
        rw [run1b_c, toEuclideanLin_jacobianMatrix_modelC_apply]
        ext i; fin_cases i; change u 0 = 0; dsimp only [u]; rw [run1b_f, gradient_modelF1b, hJt]
        simp
      have hmul : (((jacobianMatrix run1b.c (run1b.x k ()) *
            (jacobianMatrix run1b.c (run1b.x k ()))ᵀ)⁻¹ *
            jacobianMatrix run1b.c (run1b.x k ()))).toEuclideanLin u = 0 := by
        apply WithLp.ofLp_injective 2
        have hGu' : jacobianMatrix run1b.c (run1b.x k ()) *ᵥ u.ofLp = 0 :=
          congrArg WithLp.ofLp hGu
        change ((jacobianMatrix run1b.c (run1b.x k ()) *
            (jacobianMatrix run1b.c (run1b.x k ()))ᵀ)⁻¹ *
            jacobianMatrix run1b.c (run1b.x k ())) *ᵥ u.ofLp = 0
        rw [← Matrix.mulVec_mulVec, hGu', Matrix.mulVec_zero]
      change -(toEuclideanLin _ u) = 0; rw [hmul, neg_zero]
    have hgVec_sq : ‖gVec‖ ^ 2 = (1 - run1b.inp.theta k * (run1b.s k () 0)⁻¹) ^ 2 := by
      have hg : gVec = WithLp.toLp 2 ![0, 1 - run1b.inp.theta k * (run1b.s k () 0)⁻¹] := by
        dsimp only [gVec]; rw [hlam0, map_zero, add_zero, hJt, run1b_f, gradient_modelF1b]
        ext j; fin_cases j <;> simp [sub_eq_add_neg]
      rw [hg, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hc0 : run1b.c (run1b.x k ()) = 0 := by
      rw [run1b_c]; ext i; fin_cases i; simp [modelC_apply, hx0]
    have hhs0 : run1b.h (run1b.x k ()) + run1b.s k () = 0 := by
      rw [TRIPSQPRun.vartheta_def, constraintResidual_def] at hϑ0
      have h := congrArg vsnd hϑ0; rw [vsnd_vcat, vsnd_zero_eq] at h; exact h
    have hsq := norm_barrierKKTResidual_trueMultipliers_sq run1b.f run1b.c run1b.h
      (run1b.inp.theta k) (run1b.x k ()) (run1b.s k ())
    change _ = ‖gVec‖ ^ 2 + _ + _ at hsq
    rw [hgVec_sq, hc0, hhs0, norm_zero] at hsq
    have hr_eq : res k = 1 - run1b.inp.theta k * (run1b.s k () 0)⁻¹ :=
      (sq_eq_sq₀ (norm_nonneg _) (by linarith)).mp (by dsimp only [res]; linarith)
    exact ⟨by linarith, by linarith⟩
  have hliminf_ne : Filter.liminf res atTop ≠ 0 := by
    have hbdd_above : Filter.IsBoundedUnder (· ≤ ·) atTop res :=
      Filter.isBoundedUnder_of ⟨1, fun k ↦ (hkkt_bds k).2⟩
    have hge : (3 / 4 : ℝ) ≤ Filter.liminf res atTop :=
      Filter.le_liminf_of_le hbdd_above.isCoboundedUnder_flip
        (Filter.Eventually.of_forall fun k ↦ (hkkt_bds k).1)
    linarith
  have hae_Q := ae_liminf_norm_Q_eq_zero regularity1b hmerit hfo hzo hlyap hpf hpgpf
  have hQ_liminf : Filter.liminf (fun k : ℕ ↦ ‖run1b.Q k ()‖) atTop = 0 := by
    by_contra hQ_ne
    have hzero : P {ω : Unit | ¬ Filter.liminf (fun k : ℕ ↦ ‖run1b.Q k ω‖) atTop = 0} = 0 :=
      ae_iff.mp hae_Q
    have hmem : () ∈ {ω : Unit | ¬ Filter.liminf (fun k : ℕ ↦ ‖run1b.Q k ω‖) atTop = 0} := hQ_ne
    have hdir : P {()} = 0 :=
      le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hmem)).trans_eq hzero) zero_le
    simp [P] at hdir
  have hnot_ae_res : ¬ (∀ᵐ ω ∂P, Filter.liminf (fun k : ℕ ↦
      ‖barrierKKTResidual run1b.f run1b.c run1b.h (run1b.inp.theta k) (run1b.x k ω) (run1b.s k ω)
        (trueLambda run1b.f run1b.c run1b.h (run1b.inp.theta k) (run1b.x k ω) (run1b.s k ω))
        (trueTau (run1b.inp.theta k) (run1b.s k ω))‖) atTop = 0) := by
    intro hae
    have hzero := ae_iff.mp hae
    have hmem : () ∈ {ω : Unit | ¬ Filter.liminf (fun k : ℕ ↦
        ‖barrierKKTResidual run1b.f run1b.c run1b.h (run1b.inp.theta k) (run1b.x k ω)
          (run1b.s k ω)
          (trueLambda run1b.f run1b.c run1b.h (run1b.inp.theta k) (run1b.x k ω) (run1b.s k ω))
          (trueTau (run1b.inp.theta k) (run1b.s k ω))‖) atTop = 0} := hliminf_ne
    have hdir : P {()} = 0 :=
      le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hmem)).trans_eq hzero) zero_le
    simp [P] at hdir
  exact ⟨run1b, P, fun _ ↦ 0, run1b.inp.mu0, 1, modelNu, hP, ⟨regularity1b⟩,
    hterm, hmerit, hbgrad, hfo, hzo, hlyap, hpf, hpgpf, fun k ↦ (hkkt_bds k).1, hliminf_ne,
    hQ_liminf, hnot_ae_res⟩

/-! ### 4. Counterexample 2: Pre-Iteration vs. Mid-Iteration Conditioning at `k = KBar` -/

private noncomputable def P3 : Measure Bool :=
  (3 / 4 : ℝ≥0∞) • Measure.dirac true + (1 / 4 : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_P3 : IsProbabilityMeasure P3 := by
  refine ⟨?_⟩; simp only [P3, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num]
  exact ENNReal.div_self (by norm_num) (by simp)

private lemma integral_P3 (g : Bool → ℝ) :
    ∫ ω, g ω ∂P3 = (3 / 4 : ℝ) * g true + (1 / 4 : ℝ) * g false := by
  let μ1 : Measure Bool := (3 / 4 : ℝ≥0∞) • Measure.dirac true
  let μ2 : Measure Bool := (1 / 4 : ℝ≥0∞) • Measure.dirac false
  have h1 : IsFiniteMeasure μ1 := ⟨by
    simp only [μ1, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.div_lt_top (by simp) (by simp)⟩
  have h2 : IsFiniteMeasure μ2 := ⟨by
    simp only [μ2, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.div_lt_top (by simp) (by simp)⟩
  change ∫ ω, g ω ∂(μ1 + μ2) = _
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite]
  simp only [μ1, μ2, integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_div,
    ENNReal.toReal_ofNat]
  norm_num

private noncomputable def inp3 : TRIPSQPInput :=
  mkModelInputWithShift 0 (1 / 3) (1 / 2) 20 ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (by norm_num)

private lemma inp3_deltaMax : inp3.deltaMax = 1 / 2 := by
  dsimp only [inp3]; exact mkModelInputWithShift_deltaMax ..

private noncomputable def gOracle3 (k : ℕ) (ω : Bool) (_ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if k = 0 ∧ ω = false then WithLp.toLp 2 ![0, 10000] else WithLp.toLp 2 ![0, 1]

private noncomputable def run3 : TRIPSQPRun 2 1 1 Bool :=
  mkAutoRun modelF1b modelC modelH inp3
    (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![1 / 2]) (1 / 2) 1
    ⟨by norm_num, by rw [inp3_deltaMax]⟩ zero_lt_one
    ((isStrictlyPositiveSlack_iff _).mpr fun i ↦ by fin_cases i; norm_num) gOracle3

private lemma run3_f : run3.f = modelF1b := mkAutoRun_f ..
private lemma run3_c : run3.c = modelC := mkAutoRun_c ..
private lemma run3_h : run3.h = modelH := mkAutoRun_h ..
private lemma run3_inp : run3.inp = inp3 := mkAutoRun_inp ..
private lemma run3_ℱ_prev : run3.ℱ_prev = botThenTopFiltration := mkAutoRun_ℱ_prev ..
private lemma run3_x0 (ω : Bool) : run3.x 0 ω = WithLp.toLp 2 ![0, 0] := mkAutoRun_x_zero ..
private lemma run3_s0 (ω : Bool) : run3.s 0 ω = WithLp.toLp 2 ![1 / 2] := mkAutoRun_s_zero ..
private lemma run3_delta0 (ω : Bool) : run3.delta 0 ω = 1 / 2 := mkAutoRun_delta_zero ..
private lemma run3_barEps0 (ω : Bool) : run3.barEps 0 ω = 1 := mkAutoRun_barEps_zero ..
private lemma run3_barG (k : ℕ) (ω : Bool) : run3.barG k ω = gOracle3 k ω (run3.x k ω) :=
  mkAutoRun_barG ..
private lemma run3_barH (k : ℕ) (ω : Bool) : run3.barH k ω = 0 := mkAutoRun_barH ..
private lemma run3_barF (k : ℕ) (ω : Bool) : run3.barF k ω = modelF1b (run3.x k ω) :=
  mkAutoRun_barF ..
private lemma run3_barFs (k : ℕ) (ω : Bool) :
    run3.barFs k ω = modelF1b (run3.xTrial k ω) := by
  have h : run3.barFs k ω = run3.f (run3.xTrial k ω) := mkAutoRun_barFs ..; rwa [run3_f] at h

private lemma run3_invariant (k : ℕ) (ω : Bool) :
    run3.x k ω 0 = 0 ∧ 0 ≤ run3.s k ω 0 - run3.x k ω 1 ∧
      run3.s k ω 0 - run3.x k ω 1 ≤ 1 / 2 ∧ run3.s k ω 0 ≤ 1 ∧
      run3.xTrial k ω 0 = 0 ∧ 0 ≤ run3.sTrial k ω 0 - run3.xTrial k ω 1 ∧
      run3.sTrial k ω 0 - run3.xTrial k ω 1 ≤ 1 / 2 ∧ run3.sTrial k ω 0 ≤ 1 := by
  have hinv := modelF1b_run_invariant 0 run3 run3_c run3_h
    (by rw [run3_inp]; dsimp only [inp3]; exact mkModelInputWithShift_epsS ..)
    (fun j ↦ by rw [run3_inp]; dsimp only [inp3]; rw [mkModelInputWithShift_theta])
    (fun ω' ↦ by rw [run3_s0]; simp) run3_barH
    (fun ω' ↦ by rw [run3_x0, run3_s0]; simp; norm_num)
    (fun j ω' ↦ by
      by_cases h0f : j = 0 ∧ ω' = false
      · left; obtain ⟨rfl, rfl⟩ := h0f; rw [run3_s0, run3_delta0]; simp
      · right; rw [run3_barG, gOracle3, ite_eq_right_iff.mpr fun h ↦ False.elim (h0f h)])
    k ω
  exact ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1, hinv.2.2.2.2.2.1,
    hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.1⟩

private noncomputable def regularity3 : BarrierRegularity run3 :=
  mkModelF1bRegularity run3 run3_f run3_c run3_h run3_barH run3_invariant

private lemma run3_pred_le_of_exact (k : ℕ) (ω : Bool) (hne : ¬ (k = 0 ∧ ω = false))
    (hacc : run3.acc1At k ω) {μ : ℝ} (hμ : 20 ≤ μ) :
    run3.predAt k ω μ ≤ run3.predThreshAt k ω := by
  let inpS : TRIPSQPInput := mkModelInputWithShift k (1 / 3) (1 / 2) 20
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hδ_le : run3.delta k ω ≤ inpS.deltaMax := by
    have h := (run3.delta_bounds k ω).2
    rw [run3_inp, inp3_deltaMax] at h; exact h.trans_eq (mkModelInputWithShift_deltaMax ..).symm
  let sr : TRIPSQPRun 2 1 1 Unit :=
    mkAutoRun modelF1b modelC modelH inpS (run3.x k ω) (run3.s k ω) (run3.delta k ω)
      (run3.barEps k ω) ⟨(run3.delta_bounds k ω).1, hδ_le⟩ (run3.barEps_pos k ω)
      (run3.slack_pos_and_fraction_to_boundary k ω).1 (fun _ _ _ ↦ WithLp.toLp 2 ![0, 1])
  have hsf : sr.f = modelF1b := mkAutoRun_f ..; have hsc : sr.c = modelC := mkAutoRun_c ..
  have hsh : sr.h = modelH := mkAutoRun_h ..; have hsinp : sr.inp = inpS := mkAutoRun_inp ..
  have hsx0 : sr.x 0 () = run3.x k ω := mkAutoRun_x_zero ..
  have hss0 : sr.s 0 () = run3.s k ω := mkAutoRun_s_zero ..
  have hsd0 : sr.delta 0 () = run3.delta k ω := mkAutoRun_delta_zero ..
  have hsg : ∀ j ω', sr.barG j ω' = WithLp.toLp 2 ![0, 1] := fun j ω' ↦ mkAutoRun_barG ..
  have hsh0 : ∀ j ω', sr.barH j ω' = 0 := fun j ω' ↦ mkAutoRun_barH ..
  have hsinv : ∀ j ω', sr.x j ω' 0 = 0 ∧ 0 ≤ sr.s j ω' 0 - sr.x j ω' 1 ∧
      sr.s j ω' 0 - sr.x j ω' 1 ≤ 1 / 2 ∧ sr.s j ω' 0 ≤ 1 ∧
      sr.xTrial j ω' 0 = 0 ∧ 0 ≤ sr.sTrial j ω' 0 - sr.xTrial j ω' 1 ∧
      sr.sTrial j ω' 0 - sr.xTrial j ω' 1 ≤ 1 / 2 ∧ sr.sTrial j ω' 0 ≤ 1 := fun j ω' ↦ by
    have hinv := modelF1b_run_invariant k sr hsc hsh
      (by rw [hsinp]; exact mkModelInputWithShift_epsS ..)
      (fun l ↦ by rw [hsinp, mkModelInputWithShift_theta])
      (fun _ ↦ by
        rw [hss0]
        have hftb := (run3.slack_pos_and_fraction_to_boundary k ω).2.2 0
        have heps : 1 - run3.inp.epsS = 1 / 2 := by
          rw [run3_inp]; dsimp only [inp3]; rw [mkModelInputWithShift_epsS]; norm_num
        have hs0_eq : run3.s 0 ω 0 = 1 / 2 := by rw [run3_s0]; simp
        rw [heps, hs0_eq, ← pow_succ] at hftb; exact hftb)
      hsh0 (fun _ ↦ by
        obtain ⟨hx0, hu0, hu1, hs1, _⟩ := run3_invariant k ω
        rw [hsx0, hss0]; exact ⟨hx0, hu0, hu1, hs1⟩)
      (fun l ω'' ↦ Or.inr (hsg l ω'')) j ω'
    exact ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1, hinv.2.2.2.2.2.1,
      hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.1⟩
  let regS := mkModelF1bRegularity sr hsf hsc hsh hsh0 hsinv
  have hGrad : HasBoundedGradError sr 1 := by
    rw [hasBoundedGradError_def]; refine ⟨zero_lt_one, fun j ω' ↦ ?_⟩
    rw [hsf, gradient_modelF1b, hsg j ω', sub_self, norm_zero]; exact zero_le_one
  have hthr_le : barMuThreshold regS 1 ≤ 20 := by
    rw [barMuThreshold_def, upsilon3_def, BarrierRegularity.upsilonS_def]
    have hθ0 : sr.inp.theta 0 ≤ 1 / 4 := by
      rw [hsinp, mkModelInputWithShift_theta, zero_add]
      simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
        (by omega : 1 ≤ 1 + k)
    have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hsqrt_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    have hθ_nn := (sr.inp.htheta_pos 0).le
    have hκ : regS.kappa1A = 1 ∧ regS.kappa2A = 2 ∧ regS.kappaC = 1 ∧ regS.kappaH = 1 ∧
        regS.kappaGradF = 1 ∧ regS.kappaB = 1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hκ.1, hκ.2.1, hκ.2.2.1, hκ.2.2.2.1, hκ.2.2.2.2.1, hκ.2.2.2.2.2, hsinp,
      mkModelInputWithShift_deltaMax, mkModelInputWithShift_epsS, mkModelInputWithShift_zeta]
    rw [hsinp] at hθ0 hθ_nn
    simp only [Nat.cast_one, one_mul, Real.sqrt_one, mul_one, min_self]
    nlinarith only [hsqrt2, hsqrt_nn, hθ0, hθ_nn]
  have hθ_eq : sr.inp.theta 0 = run3.inp.theta k := by
    rw [hsinp, mkModelInputWithShift_theta, run3_inp]; dsimp only [inp3]
    rw [mkModelInputWithShift_theta, zero_add, add_zero, add_comm]
  have hpar : sr.inp.eta = run3.inp.eta ∧ sr.inp.zeta = run3.inp.zeta ∧
      sr.inp.epsS = run3.inp.epsS ∧ sr.inp.kappaFcd = run3.inp.kappaFcd := by
    rw [hsinp, run3_inp]; dsimp only [inpS, inp3]; simp
  have hg_eq : sr.barG 0 () = run3.barG k ω := by
    rw [hsg, run3_barG, gOracle3, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
  have hA_eq : sr.A 0 () = run3.A k ω := by
    rw [TRIPSQPRun.A_def, TRIPSQPRun.A_def, hsc, hsh, run3_c, run3_h, hsx0, hss0]
  have hW_eq : sr.barW 0 () = run3.barW k ω := by
    rw [TRIPSQPRun.barW_def, TRIPSQPRun.barW_def, hsh0, run3_barH, hθ_eq]
  have hϑ_eq : sr.vartheta 0 () = run3.vartheta k ω := by
    rw [TRIPSQPRun.vartheta_def, TRIPSQPRun.vartheta_def, hsc, hsh, run3_c, run3_h, hsx0, hss0]
  have hQ_eq : sr.barQ 0 () = run3.barQ k ω := by
    rw [TRIPSQPRun.barQ_def, TRIPSQPRun.barQ_def, estStationarity_def, estStationarity_def,
      nullProjector_def, nullProjector_def, hsc, hsh, run3_c, run3_h, hsx0, hss0, hg_eq, hθ_eq]
  have hacc_eq : sr.acc1At 0 () ↔ run3.acc1At k ω := by
    rw [TRIPSQPRun.acc1At_def, TRIPSQPRun.acc1At_def, hQ_eq, hW_eq, hsd0, hpar.1]
  have hw_eq : sr.wStep 0 () = run3.wStep k ω := by
    rw [TRIPSQPRun.wStep_def, TRIPSQPRun.wStep_def, rescaledNormalStep_def,
      rescaledNormalStep_def, hA_eq, hϑ_eq, hsd0, hpar.2.1, hpar.2.2.1]
  have ht_eq : sr.tangentialStep 0 () = run3.tangentialStep k ω := by
    have h1 : sr.tangentialStep 0 () = subspaceCauchyStep inpS.epsS (sr.delta 0 ()) (sr.A 0 ())
        (estPsi (sr.barG 0 ()) (inpS.theta 0)) (sr.barW 0 ()) (sr.wStep 0 ()) :=
      mkAutoRun_tangentialStep ..
    have h2 : run3.tangentialStep k ω = subspaceCauchyStep inp3.epsS (run3.delta k ω)
        (run3.A k ω) (estPsi (run3.barG k ω) (inp3.theta k)) (run3.barW k ω)
        (run3.wStep k ω) := mkAutoRun_tangentialStep ..
    rw [← hsinp] at h1; rw [← run3_inp] at h2
    rw [h1, h2, hsd0, hA_eq, hg_eq, hW_eq, hw_eq, hpar.2.2.1, hθ_eq]
  have hpred_eq : sr.predAt 0 () μ = run3.predAt k ω μ := by
    rw [TRIPSQPRun.predAt_def, TRIPSQPRun.predAt_def, hsc, hsh, run3_c, run3_h, hg_eq, hsh0,
      run3_barH, hθ_eq, hsx0, hss0, TRIPSQPRun.dTilde_def, TRIPSQPRun.dTilde_def, hw_eq, ht_eq]
  have hthr_eq : sr.predThreshAt 0 () = run3.predThreshAt k ω := by
    rw [TRIPSQPRun.predThreshAt_def, TRIPSQPRun.predThreshAt_def, hsd0, hQ_eq, hW_eq,
      hpar.2.2.2, hpar.2.2.1]
  rw [← hpred_eq, ← hthr_eq]
  exact predAt_le_predThreshAt_of_ge regS hGrad (hacc_eq.mpr hacc) (hthr_le.trans hμ)

private lemma run3_false_zero_bounds :
    run3.acc1At 0 false ∧ 498 ≤ run3.barMu 0 false ∧ 3 / 16 ≤ ‖run3.vartheta 1 false‖ ∧
      (run3.acc1At 0 false → run3.predVal 0 false ≤ run3.predThreshAt 0 false) := by
  have hx0 := run3_x0 false; have hs0 := run3_s0 false; have hd0 := run3_delta0 false
  have hg0 : run3.barG 0 false = WithLp.toLp 2 ![0, 10000] := by rw [run3_barG, gOracle3]; simp
  have hθ0 : run3.inp.theta 0 = 1 / 4 := by
    rw [run3_inp]; dsimp only [inp3]; rw [mkModelInputWithShift_theta]; norm_num
  have hϑ0_eq : run3.vartheta 0 false = vcat (WithLp.toLp 2 ![0]) (WithLp.toLp 2 ![1 / 2]) := by
    rw [TRIPSQPRun.vartheta_def, constraintResidual_def, run3_c, run3_h, hx0, hs0]
    ext q; cases q with
    | inl i => obtain rfl : i = 0 := Subsingleton.elim i 0; simp [modelC_apply]
    | inr j => obtain rfl : j = 0 := Subsingleton.elim j 0; simp [modelH_apply]
  have hϑ0_norm : ‖run3.vartheta 0 false‖ = 1 / 2 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    (by rw [hϑ0_eq, norm_vcat_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_one, Fin.sum_univ_one]; norm_num)
  have hbarW_le : max 1 ‖run3.barW 0 false‖ ≤ 5 / 4 := by
    have hW := (regularity3.opNorm_barW_le 0 false).1
    have hκB : regularity3.kappaB = 1 := rfl
    rw [hκB, hθ0] at hW; exact max_le (by norm_num) (by linarith only [hW])
  have hacc : run3.acc1At 0 false := by
    rw [run3.acc1At_def, acc1Holds_iff]
    have hη : run3.inp.eta = 1 / 2 := by
      rw [run3_inp]; dsimp only [inp3]; exact mkModelInputWithShift_eta ..
    rw [hη, hd0]
    let pPsi := (Optimization.kerProjector (augmentedJacobian modelC modelH
      (run3.x 0 false) (run3.s 0 false))).toEuclideanLin (estPsi (run3.barG 0 false) (1 / 4))
    have hker := kerProjector_model_apply (run3.x 0 false) (run3.s 0 false)
      (estPsi (run3.barG 0 false) (1 / 4))
    have hα : (run3.s 0 false 0 * (estPsi (n := 1) (run3.barG 0 false) (1 / 4)) (Sum.inl 1) +
        (estPsi (n := 1) (run3.barG 0 false) (1 / 4)) (Sum.inr 0)) /
        (1 + (run3.s 0 false 0) ^ 2) = 3999.8 := by
      rw [hs0, estPsi_def, vcat_inl, vcat_inr, hg0]; norm_num
    change pPsi = _ at hker; rw [hα] at hker
    have hp_ge : (1 : ℝ) ≤ ‖pPsi‖ := by
      have h := abs_apply_le_norm pPsi (Sum.inr 0)
      have hv : pPsi (Sum.inr 0) = 3999.8 := by rw [hker, vcat_inr]; simp
      rw [hv] at h; norm_num at h; linarith
    have hq_ge : ‖pPsi‖ ≤ ‖run3.barQ 0 false‖ := by
      rw [run3.barQ_def, estStationarity_def, nullProjector_def, run3_c, run3_h, hθ0]
      let cr := constraintResidual modelC modelH (run3.x 0 false) (run3.s 0 false)
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by rw [norm_vcat_sq]; linarith [sq_nonneg ‖cr‖])
    rw [le_div_iff₀ (zero_lt_one.trans_le (le_max_left 1 _))]
    nlinarith only [hp_ge.trans hq_ge, hbarW_le]
  have hv_def : run3.vDir 0 false =
      unscaledNormalDir (augmentedJacobian modelC modelH (run3.x 0 false) (run3.s 0 false))
        (run3.vartheta 0 false) := by rw [TRIPSQPRun.vDir_def, TRIPSQPRun.A_def, run3_c, run3_h]
  have hv_eq := unscaledNormalDir_model_apply (run3.x 0 false) (run3.s 0 false)
    (run3.vartheta 0 false)
  dsimp only at hv_eq; rw [← hv_def] at hv_eq
  have hv0 : run3.vDir 0 false (Sum.inl 0) = 0 := by rw [hv_eq.1, hϑ0_eq, vcat_inl]; simp
  have hv1 : run3.vDir 0 false (Sum.inl 1) = 2 / 5 := by
    rw [hv_eq.2.1, hϑ0_eq, hs0, vcat_inr]; norm_num
  have hv2 : run3.vDir 0 false (Sum.inr 0) = -(1 / 5) := by
    rw [hv_eq.2.2, hϑ0_eq, hs0, vcat_inr]; norm_num
  have hv_sq : ‖run3.vDir 0 false‖ ^ 2 = 1 / 5 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one,
      hv0, hv1, hv2]; norm_num
  have hv_bds : 2 / 5 < ‖run3.vDir 0 false‖ ∧ ‖run3.vDir 0 false‖ < 9 / 20 := by
    have hnn := norm_nonneg (run3.vDir 0 false)
    exact ⟨(sq_lt_sq₀ (by norm_num) hnn).mp (by rw [hv_sq]; norm_num),
      (sq_lt_sq₀ hnn (by norm_num)).mp (by rw [hv_sq]; norm_num)⟩
  have hvs_norm : ‖vsnd (run3.vDir 0 false)‖ = 1 / 5 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, vsnd_apply, hv2]; norm_num)
  have hζ : run3.inp.zeta = 1 / 2 := by
    rw [run3_inp]; dsimp only [inp3]; exact mkModelInputWithShift_zeta ..
  have hε : run3.inp.epsS = 1 / 2 := by
    rw [run3_inp]; dsimp only [inp3]; exact mkModelInputWithShift_epsS ..
  have hgam_eq : run3.barGamma 0 false = (1 / 4) / ‖run3.vDir 0 false‖ := by
    rw [TRIPSQPRun.barGamma_def, normalStepScale_of_vsnd_ne_zero _ _ _ (by rw [hvs_norm]; norm_num),
      hζ, hε, hd0, hvs_norm]
    have h1 : (1 / 2 * (1 / 2) / ‖run3.vDir 0 false‖) < 1 := by
      rw [div_lt_one (by linarith [hv_bds.1])]; linarith [hv_bds.1]
    have h2 : (1 / 2 * (1 / 2) / ‖run3.vDir 0 false‖) < 1 / 2 * (1 / 2) / (1 / 5) := by
      rw [div_lt_div_iff₀ (by linarith [hv_bds.1]) (by norm_num)]; nlinarith only [hv_bds.1]
    rw [min_eq_right h2.le, min_eq_left h1.le]; ring
  have hgam_bds : 5 / 9 < run3.barGamma 0 false ∧ run3.barGamma 0 false < 5 / 8 := by
    rw [hgam_eq]; exact ⟨(lt_div_iff₀ (by linarith [hv_bds.1])).mpr (by linarith [hv_bds.2]),
      (div_lt_iff₀ (by linarith [hv_bds.1])).mpr (by linarith [hv_bds.1])⟩
  have hw_eq : run3.wStep 0 false = run3.barGamma 0 false • run3.vDir 0 false := by
    rw [TRIPSQPRun.wStep_def, rescaledNormalStep_def, ← TRIPSQPRun.vDir_def,
      ← TRIPSQPRun.barGamma_def]
  have hw_norm : ‖run3.wStep 0 false‖ = 1 / 4 := by
    rw [hw_eq, norm_smul, Real.norm_of_nonneg (by linarith [hgam_bds.1]), hgam_eq,
      div_mul_cancel₀ _ (by linarith [hv_bds.1])]
  have ht_valid := run3.tangentialStep_valid hacc
  rw [TRIPSQPRun.A_def, run3_c, run3_h, TRIPSQPRun.barW_def, run3_barH] at ht_valid
  obtain ⟨ht0_eq, ht1_eq, _, _⟩ := tangentialStep_model_coords run3.inp.hkappaFcd.1.le
    (run3.delta_bounds 0 false).1.le
    ((norm_vsnd_le (run3.wStep 0 false)).trans (by rw [hw_norm, hε]; norm_num)) ht_valid
  have ht_rad : ‖run3.tangentialStep 0 false‖ ^ 2 ≤ 3 / 16 := by
    have ht_spec := (isTangentialStep_def _ _ _ _ _ _ _ _).mp (run3.tangentialStep_valid hacc)
    rw [tangentialRadius_def] at ht_spec
    have hsq := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr ht_spec.2.1
    rw [hd0, hw_norm, Real.sq_sqrt (by norm_num)] at hsq; linarith only [hsq]
  have ht1_abs : |run3.tangentialStep 0 false (Sum.inl 1)| < 39 / 200 := by
    have h0 : run3.tangentialStep 0 false (Sum.inl 0) = 0 := by rwa [← vfst_apply]
    have h1 : run3.tangentialStep 0 false (Sum.inl 1) =
        (1 / 2 : ℝ) * run3.tangentialStep 0 false (Sum.inr 0) := by
      rw [← vfst_apply, ht1_eq, hs0, vsnd_apply]; norm_num
    have h4 : (run3.tangentialStep 0 false (Sum.inr 0)) ^ 2 =
        4 * (run3.tangentialStep 0 false (Sum.inl 1)) ^ 2 := by rw [h1]; ring
    have hsq_norm : ‖run3.tangentialStep 0 false‖ ^ 2 =
        (run3.tangentialStep 0 false (Sum.inl 1)) ^ 2 +
          (run3.tangentialStep 0 false (Sum.inr 0)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one, h0]
      simp only [Real.norm_eq_abs, sq_abs]; ring
    have hsq : 5 * (run3.tangentialStep 0 false (Sum.inl 1)) ^ 2 ≤ 3 / 16 := by
      linarith only [ht_rad, h4, hsq_norm]
    exact (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp (by rw [sq_abs]; linarith only [hsq])
  have hd_inl1 : 1 / 40 ≤ run3.dTilde 0 false (Sum.inl 1) := by
    rw [TRIPSQPRun.dTilde_def, PiLp.add_apply, hw_eq, PiLp.smul_apply, smul_eq_mul, hv1]
    linarith only [(abs_lt.mp ht1_abs).1, hgam_bds.1]
  have hd_norm : ‖run3.dTilde 0 false‖ ≤ 1 / 2 := by
    simpa only [hd0] using (run3.norm_dTilde_le_delta hacc).1
  have hpred_formula : ∀ μ : ℝ, run3.predAt 0 false μ =
      10000 * run3.dTilde 0 false (Sum.inl 1) - (1 / 4 : ℝ) * run3.dTilde 0 false (Sum.inr 0) +
        (1 / 8 : ℝ) * (run3.dTilde 0 false (Sum.inr 0)) ^ 2 -
        μ * run3.barGamma 0 false * (1 / 2) := by
    intro μ
    rw [TRIPSQPRun.predAt_def, predReduction_def, ← TRIPSQPRun.vartheta_def, ← TRIPSQPRun.A_def,
      ← TRIPSQPRun.barW_def, (regularity3.vartheta_add_mul_dTilde hacc).2, hϑ0_norm]
    have hW_d : (run3.barW 0 false).toEuclideanLin (run3.dTilde 0 false) =
        vcat 0 ((1 / 4 : ℝ) • vsnd (run3.dTilde 0 false)) := by
      rw [TRIPSQPRun.barW_def, run3_barH, hθ0]
      conv_lhs => rw [← vcat_vfst_vsnd (run3.dTilde 0 false), toEuclideanLin_augmentedHessian_vcat]
      simp
    rw [hW_d, estPsi_def, hθ0, hg0]
    simp only [PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one,
      RCLike.inner_apply, conj_trivial, vcat_inl, vcat_inr, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul, onesVec_apply, PiLp.zero_apply, vsnd_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  have hthr_np : run3.predThreshAt 0 false ≤ 0 := by
    rw [TRIPSQPRun.predThreshAt_def, predThreshold_def, cauchyRadius_def]
    have h1 := le_min (run3.delta_bounds 0 false).1.le run3.inp.hepsS.1.le
    have h2 : 0 ≤ cauchyRadius (min (run3.delta 0 false) run3.inp.epsS)
        ‖run3.barQ 0 false‖ ‖run3.barW 0 false‖ := by
      rw [cauchyRadius_def]; split_ifs
      exacts [h1, le_min h1 (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    rw [← cauchyRadius_def]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (by linarith [run3.inp.hkappaFcd.1]) (norm_nonneg _)) h2
  have hterm : ∃ l : ℕ, run3.predAt 0 false (run3.inp.rho ^ l * run3.prevMu 0 false) ≤
      run3.predThreshAt 0 false := by
    have hρ : run3.inp.rho = 2 := by
      rw [run3_inp]; dsimp only [inp3]; exact mkModelInputWithShift_rho ..
    have hμp : run3.prevMu 0 false = 20 := by
      rw [run3.prevMu_zero, run3_inp]; dsimp only [inp3]; exact mkModelInputWithShift_mu0 ..
    let pT : ℝ := run3.predThreshAt 0 false
    have hpT : pT ≤ 0 := hthr_np
    obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt ((5001 - pT) * 4 / 20) (by norm_num : (1 : ℝ) < 2)
    refine ⟨l, ?_⟩
    have hm : 4 * (5001 - pT) ≤ (2 : ℝ) ^ l * 20 := by
      have hmul := mul_lt_mul_of_pos_right hl (by norm_num : (0 : ℝ) < 20); linarith only [hmul]
    have ha1 := abs_le.mp ((abs_apply_le_norm (run3.dTilde 0 false) (Sum.inl 1)).trans hd_norm)
    have ha2 := abs_le.mp ((abs_apply_le_norm (run3.dTilde 0 false) (Sum.inr 0)).trans hd_norm)
    have hgam_lb : 5 / 9 * ((2 : ℝ) ^ l * 20) ≤ (2 : ℝ) ^ l * 20 * run3.barGamma 0 false :=
      (mul_le_mul_of_nonneg_right hgam_bds.1.le (by positivity)).trans_eq (mul_comm _ _)
    have hsq2 : (run3.dTilde 0 false (Sum.inr 0)) ^ 2 ≤ 1 / 4 := by nlinarith only [ha2.1, ha2.2]
    rw [hρ, hμp, hpred_formula]; change _ ≤ pT
    linarith only [hpT, hm, ha1.2, ha2.1, hsq2, hgam_lb]
  have hpred_spec : run3.predVal 0 false ≤ run3.predThreshAt 0 false := by
    rw [run3.predVal_of_acc1At hacc, run3.barMu_eq]
    simp only [hacc, ↓reduceIte]; exact whileUpdateMu_spec hterm
  have hmu_ge : 498 ≤ run3.barMu 0 false := by
    have hle := hpred_spec.trans hthr_np
    rw [run3.predVal_of_acc1At hacc, hpred_formula] at hle
    have ha2 := abs_le.mp ((abs_apply_le_norm (run3.dTilde 0 false) (Sum.inr 0)).trans hd_norm)
    have hsq_nn : 0 ≤ (1 / 8 : ℝ) * (run3.dTilde 0 false (Sum.inr 0)) ^ 2 := by positivity
    have hgam_ub : run3.barGamma 0 false * (run3.barMu 0 false * (1 / 2)) ≤
        5 / 8 * (run3.barMu 0 false * (1 / 2)) :=
      mul_le_mul_of_nonneg_right hgam_bds.2.le
        (mul_nonneg (run3.barMu_pos 0 false).le (by norm_num))
    linarith only [hle, hd_inl1, ha2.2, hsq_nn, hgam_ub]
  have hϑ1_ge : 3 / 16 ≤ ‖run3.vartheta 1 false‖ := by
    by_cases hsucc : run3.IsSuccessfulIter 0 false
    · obtain ⟨hx1, hs1, _, _⟩ := run3.step_of_successful hsucc
      have hxTr1 : run3.xTrial 0 false 1 = run3.barGamma 0 false * (2 / 5) +
          (1 / 2 : ℝ) * run3.tangentialStep 0 false (Sum.inr 0) := by
        rw [TRIPSQPRun.xTrial_def, TRIPSQPRun.deltaX_def]
        simp only [hacc, ↓reduceIte, PiLp.add_apply, TRIPSQPRun.dTilde_def, vfst_apply, hw_eq,
          PiLp.smul_apply, smul_eq_mul, hv1, hx0, zero_add, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        rw [← vfst_apply, ht1_eq, hs0, vsnd_apply]; simp
      have hsTr0 : run3.sTrial 0 false 0 =
          1 / 2 + (1 / 2 : ℝ) * (run3.barGamma 0 false * -(1 / 5) +
            run3.tangentialStep 0 false (Sum.inr 0)) := by
        simp only [TRIPSQPRun.sTrial_def, TRIPSQPRun.deltaS_def, hacc, ↓reduceIte, PiLp.add_apply,
          toEuclideanLin_slackDiag_apply, TRIPSQPRun.dTilde_def, vsnd_apply, hw_eq,
          PiLp.smul_apply, smul_eq_mul, hv2, hs0, Matrix.cons_val_zero]
      have hcomp : run3.vartheta 1 false (Sum.inr 0) = (1 - run3.barGamma 0 false) * (1 / 2) := by
        rw [TRIPSQPRun.vartheta_def, constraintResidual_def, vcat_inr, PiLp.add_apply, run3_h,
          modelH_apply, hx1, hs1, hxTr1, hsTr0]; ring
      have hge := abs_apply_le_norm (run3.vartheta 1 false) (Sum.inr 0)
      rw [hcomp, abs_of_nonneg (by nlinarith only [hgam_bds.2])] at hge
      linarith only [hge, hgam_bds.2]
    · obtain ⟨hx1, hs1, _, _⟩ := run3.step_of_unsuccessful hsucc
      have hϑ1_eq : run3.vartheta 1 false = run3.vartheta 0 false := by
        rw [TRIPSQPRun.vartheta_def, TRIPSQPRun.vartheta_def, hx1, hs1]
      rw [hϑ1_eq, hϑ0_norm]; norm_num
  exact ⟨hacc, hmu_ge, hϑ1_ge, fun _ ↦ hpred_spec⟩

/-- Pre-iteration conditioning failure at `k = KBar = 0` (`sec4_fundamental_lemmas.tex:272-278`):
on `Ω = Bool` with `P = (3 / 4) • dirac true + (1 / 4) • dirac false`, `run3` satisfies all
hypotheses of `condExp_prev_lyapunovPhi_diff_le` at `k = 0` (including `HasBoundedGradError`)
except `ℱ_prev 0`-measurability of `μ̄_0`, and
`P[Φ¹ | ℱ_prev 0](true) - Φ⁰(true) > 0 > ((1 - ν) / 2) (1 / γ² - 1) Δ₀²`, refuting the `≤ᵐ[P]`
inequality when conditioned on `ℱ_prev 0` instead of `ℱ_half 0`. -/
theorem exists_run_condExp_prev_gt_zero :
    ∃ (run : TRIPSQPRun 2 1 1 Bool) (P : Measure Bool)
      (reg : BarrierRegularity run) (KBar : Bool → ℕ) (muHat ν : ℝ),
      IsProbabilityMeasure P ∧ Nonempty (BarrierRegularity run) ∧
        WhileLoopTerminates run ∧ MeritStabilizes run KBar muHat ∧
        (∀ ω : Bool, KBar ω = 0) ∧
        (∃ M : ℝ, HasBoundedGradError run M) ∧
        IsFirstOrderOracle run P ∧ IsZerothOrderOracle run P ∧
        IsLyapunovWeight run.inp ν ∧
        run.inp.pf ≤ ((1 - ν) ^ 2 / (16 * ν ^ 2)) * (1 - 1 / run.inp.gamma) ^ 2 ∧
        run.inp.pg + run.inp.pf < 1 / 2 ∧
        (∀ k : ℕ, Integrable (fun ω ↦ lyapunovPhi reg ν (run.barMu (KBar ω) ω) k k ω) P) ∧
        (((1 - ν) / 2) * (1 / run.inp.gamma ^ 2 - 1) * (run.delta 0 true) ^ 2 < 0) ∧
        (0 < (P[fun ω ↦ lyapunovPhi reg ν (run.barMu (KBar ω) ω) 1 1 ω | run.ℱ_prev 0] -
            fun ω ↦ lyapunovPhi reg ν (run.barMu (KBar ω) ω) 0 0 ω) true) ∧
        ¬ (P[fun ω ↦ lyapunovPhi reg ν (run.barMu (KBar ω) ω) 1 1 ω | run.ℱ_prev 0] -
            (fun ω ↦ lyapunovPhi reg ν (run.barMu (KBar ω) ω) 0 0 ω) ≤ᵐ[P]
          fun ω ↦ ((1 - ν) / 2) * (1 / run.inp.gamma ^ 2 - 1) * (run.delta 0 ω) ^ 2) := by
  have hP : IsProbabilityMeasure P3 := isProbabilityMeasure_P3
  have hmu0_eq : run3.inp.mu0 = 20 := by
    rw [run3_inp]; dsimp only [inp3]; exact mkModelInputWithShift_mu0 ..
  have hmu_true0 : run3.barMu 0 true = 20 := by
    rw [run3.barMu_eq, run3.prevMu_zero, hmu0_eq]; classical split_ifs with hacc
    · exact whileUpdateMu_eq_prev_of_holds (run3_pred_le_of_exact 0 true (by simp) hacc le_rfl)
    · rfl
  have hmu_ge20 : ∀ ω, 20 ≤ run3.barMu 0 ω := fun ω ↦ by
    cases ω
    · linarith [run3_false_zero_bounds.2.1]
    · rw [hmu_true0]
  have hmu_const : ∀ k ω, run3.barMu k ω = run3.barMu 0 ω := fun k ω ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [run3.barMu_eq, run3.prevMu_succ, ih]; classical split_ifs with hacc
        · exact whileUpdateMu_eq_prev_of_holds
            (run3_pred_le_of_exact (k + 1) ω (by simp) hacc (hmu_ge20 ω))
        · rfl
  let muHat : ℝ := max (run3.barMu 0 true) (run3.barMu 0 false)
  have hStab : MeritStabilizes run3 (fun _ ↦ 0) muHat := by
    rw [meritStabilizes_def]
    refine ⟨lt_of_lt_of_le (by norm_num) (hmu_ge20 true |>.trans (le_max_left _ _)),
      fun ω k _ ↦ ⟨hmu_const k ω, ?_, fun hacc ↦ ?_⟩⟩
    · cases ω <;> simp [muHat]
    · rcases k with _ | k
      · cases ω
        · exact run3_false_zero_bounds.2.2.2 hacc
        · rw [run3.predVal_of_acc1At hacc]
          exact run3_pred_le_of_exact 0 true (by simp) hacc (by rw [hmu_true0])
      · rw [run3.predVal_of_acc1At hacc]
        exact run3_pred_le_of_exact (k + 1) ω (by simp) hacc
          (by rw [hmu_const (k + 1) ω]; exact hmu_ge20 ω)
  have hbgrad : HasBoundedGradError run3 10000 := by
    rw [hasBoundedGradError_def]
    refine ⟨by norm_num, fun k ω ↦ ?_⟩
    rw [run3_f, gradient_modelF1b, run3_barG, gOracle3]
    by_cases h0f : k = 0 ∧ ω = false
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h h0f)]
      have hsq : ‖(WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) -
          WithLp.toLp 2 ![0, 10000]‖ ^ 2 ≤ (10000 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h0f h), sub_self, norm_zero]
      norm_num
  have hterm : WhileLoopTerminates run3 :=
    whileLoopTerminates_of_hasBoundedGradError regularity3 hbgrad
  have hfo : IsFirstOrderOracle run3 P3 := by
    rw [isFirstOrderOracle_def]; intro k; cases k with
    | zero =>
        rw [run3_ℱ_prev, botThenTopFiltration_zero, condExp_bot]
        refine Filter.Eventually.of_forall fun _ ↦ ?_; rw [integral_P3]
        have hmem_true : true ∈ run3.eventA 0 := by
          rw [TRIPSQPRun.eventA_def, Set.mem_ofPred_eq, run3_barG, gOracle3, run3_f,
            gradient_modelF1b]
          simp only [Bool.true_eq_false, and_false, ↓reduceIte, sub_self, norm_zero]
          exact mul_nonneg run3.inp.hkappaG.le (run3.delta_bounds 0 true).1.le
        have hind_true : (run3.eventA 0).indicator (fun _ ↦ (1 : ℝ)) true = 1 :=
          Set.indicator_of_mem hmem_true _
        have hind_false_nn : 0 ≤ (run3.eventA 0).indicator (fun _ ↦ (1 : ℝ)) false :=
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        have hpg : run3.inp.pg = 1 / 3 := by
          rw [run3_inp]; dsimp only [inp3]; exact mkModelInputWithShift_pg ..
        rw [hind_true, hpg]; linarith
    | succ k =>
        have hev : run3.eventA (k + 1) = Set.univ := by
          ext ω; rw [TRIPSQPRun.eventA_def, Set.mem_ofPred_eq, run3_barG, gOracle3, run3_f,
            gradient_modelF1b]
          have hne : ¬ (k + 1 = 0 ∧ ω = false) := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h), sub_self, norm_zero]
          simp only [Set.mem_univ, iff_true]
          exact mul_nonneg run3.inp.hkappaG.le (run3.delta_bounds (k + 1) ω).1.le
        rw [hev, Set.indicator_univ, condExp_const (run3.ℱ_prev.le (k + 1)) (1 : ℝ)]
        exact Filter.Eventually.of_forall fun _ ↦ by linarith [run3.inp.hpg.1]
  have hzo : IsZerothOrderOracle run3 P3 := isZerothOrderOracle_of_exact run3 P3
    (fun k ω ↦ (run3_barF k ω).trans (by rw [run3_f]))
    (fun k ω ↦ (run3_barFs k ω).trans (by rw [run3_f]))
  have hprops := @mkModelInputWithShift_lyapunov_and_prob 0 (1 / 3) (1 / 2) 20
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have h3 : run3.inp =
      mkModelInputWithShift 0 (1 / 3) (1 / 2) 20 ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ (by norm_num) := run3_inp
  dsimp only at hprops; rw [← h3] at hprops
  obtain ⟨hlyap, hpf, hpgpf⟩ := hprops
  let Φ : ℕ → Bool → ℝ := fun k ω ↦ lyapunovPhi regularity3 modelNu (run3.barMu 0 ω) k k ω
  have hint : ∀ k : ℕ, Integrable (Φ k) P3 := fun _ ↦ Integrable.of_finite
  have hnu : modelNu = 513 / 514 := modelNu_def
  have hgam : run3.inp.gamma = 2 := by
    rw [run3_inp]; dsimp only [inp3]; exact mkModelInputWithShift_gamma ..
  have hrhs_neg :
      ((1 - modelNu) / 2) * (1 / run3.inp.gamma ^ 2 - 1) * (run3.delta 0 true) ^ 2 < 0 := by
    rw [hnu, hgam, run3_delta0]; norm_num
  have hΦ1_false : 92 ≤ Φ 1 false := by
    dsimp only [Φ]; rw [lyapunovPhi_def]
    have hs_pos := (run3.slack_pos_and_fraction_to_boundary 1 false).1.pos 0
    have hs_le : run3.s 1 false 0 ≤ 1 := (run3_invariant 1 false).2.2.2.1
    have hups : regularity3.upsilonS = Real.sqrt 2 := by
      rw [BarrierRegularity.upsilonS_def, Nat.cast_one, one_mul]; rfl
    have h1_lt : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have hups_pos : 0 < regularity3.upsilonS := by rw [hups]; positivity
    have hlog_np : Real.log (run3.s 1 false 0 / regularity3.upsilonS) ≤ 0 :=
      Real.log_nonpos (div_pos hs_pos hups_pos).le ((div_le_one hups_pos).mpr (by linarith))
    have hlog_term :
        0 ≤ -(run3.inp.theta 1 * Real.log (run3.s 1 false 0 / regularity3.upsilonS)) :=
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (run3.inp.htheta_pos 1).le hlog_np)
    have hf_ge : -1 ≤ run3.f (run3.x 1 false) :=
      regularity3.hf_lower _ (regularity3.hx_mem 1 false).1
    have hviol : 498 * (3 / 16 : ℝ) ≤ run3.barMu 0 false *
        ‖constraintResidual run3.c run3.h (run3.x 1 false) (run3.s 1 false)‖ := by
      rw [← TRIPSQPRun.vartheta_def]
      exact mul_le_mul run3_false_zero_bounds.2.1 run3_false_zero_bounds.2.2.1 (by norm_num)
        (run3.barMu_pos 0 false).le
    have hmer_ge : (92 + 3 / 8 : ℝ) ≤ rescaledMerit run3.f run3.c run3.h regularity3.upsilonS
        (run3.barMu 0 false) (run3.inp.theta 1) (run3.x 1 false) (run3.s 1 false) := by
      rw [rescaledMerit_def, Fin.sum_univ_one]; linarith
    have hδ_nn : 0 ≤ ((1 - modelNu) / 2) * (run3.delta 1 false) ^ 2 := by rw [hnu]; positivity
    have hε_nn : 0 ≤ ((1 - modelNu) / 2) * run3.barEps 1 false := by
      rw [hnu]; exact mul_nonneg (by norm_num) (run3.barEps_pos 1 false).le
    rw [hnu] at *; nlinarith
  have hΦ1_true : -1 ≤ Φ 1 true := by
    dsimp only [Φ]; rw [lyapunovPhi_def]
    have hfinf := regularity3.fInf_le_rescaledMerit (run3.barMu_pos 0 true).le
      (run3.inp.htheta_pos 1).le 1 true
    have hδ_nn : 0 ≤ ((1 - modelNu) / 2) * (run3.delta 1 true) ^ 2 := by rw [hnu]; positivity
    have hε_nn : 0 ≤ ((1 - modelNu) / 2) * run3.barEps 1 true := by
      rw [hnu]; exact mul_nonneg (by norm_num) (run3.barEps_pos 1 true).le
    change (-1 : ℝ) ≤ _ at hfinf; rw [hnu] at *; nlinarith
  have hΦ0_true : Φ 0 true ≤ 12 := by
    dsimp only [Φ]; rw [lyapunovPhi_def, rescaledMerit_def, Fin.sum_univ_one]
    have hf0 : run3.f (run3.x 0 true) = 0 := by rw [run3_f, run3_x0, modelF1b_apply]; simp
    have hθ0 : run3.inp.theta 0 = 1 / 4 := by
      rw [run3_inp]; dsimp only [inp3]; rw [mkModelInputWithShift_theta]; norm_num
    have hs0_eq : run3.s 0 true 0 = 1 / 2 := by rw [run3_s0]; simp
    have hups : regularity3.upsilonS = Real.sqrt 2 := by
      rw [BarrierRegularity.upsilonS_def, Nat.cast_one, one_mul]; rfl
    have hlog_bd : -Real.log (run3.s 0 true 0 / regularity3.upsilonS) ≤ 3 := by
      rw [hs0_eq, hups, ← Real.log_inv, inv_div]
      have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < Real.sqrt 2 / (1 / 2 : ℝ))]
    have hϑ0_norm : ‖constraintResidual run3.c run3.h (run3.x 0 true) (run3.s 0 true)‖ = 1 / 2 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
      rw [constraintResidual_def, run3_c, run3_h, run3_x0, run3_s0, norm_vcat_sq,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_one]
      simp [modelC_apply, modelH_apply]
    rw [hf0, hθ0, hmu_true0, hϑ0_norm, run3_delta0, run3_barEps0, hnu]; nlinarith
  have hce_gt : 0 < (P3[Φ 1 | run3.ℱ_prev 0] - Φ 0) true := by
    simp only [Pi.sub_apply]
    rw [show run3.ℱ_prev 0 = ⊥ from by rw [run3_ℱ_prev, botThenTopFiltration_zero],
      condExp_bot, integral_P3]; linarith
  have hnot_ae : ¬ (P3[Φ 1 | run3.ℱ_prev 0] - Φ 0 ≤ᵐ[P3]
      fun ω ↦ ((1 - modelNu) / 2) * (1 / run3.inp.gamma ^ 2 - 1) * (run3.delta 0 ω) ^ 2) := by
    intro hle
    have hzero : P3 {ω | ¬ ((P3[Φ 1 | run3.ℱ_prev 0] - Φ 0) ω ≤
        ((1 - modelNu) / 2) * (1 / run3.inp.gamma ^ 2 - 1) * (run3.delta 0 ω) ^ 2)} = 0 :=
      ae_iff.mp hle
    have hmem : true ∈ {ω | ¬ ((P3[Φ 1 | run3.ℱ_prev 0] - Φ 0) ω ≤
        ((1 - modelNu) / 2) * (1 / run3.inp.gamma ^ 2 - 1) * (run3.delta 0 ω) ^ 2)} :=
      not_le.mpr (hrhs_neg.trans hce_gt)
    have hP_pos : P3 {true} ≠ 0 := by simp [P3]
    exact hP_pos (le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hmem)).trans_eq hzero)
      zero_le)
  exact ⟨run3, P3, regularity3, fun _ ↦ 0, muHat, modelNu, hP, ⟨regularity3⟩, hterm, hStab,
    fun _ ↦ rfl, ⟨10000, hbgrad⟩, hfo, hzo, hlyap, hpf, hpgpf, hint, hrhs_neg, hce_gt, hnot_ae⟩

end Papers.arxiv_2603_10230

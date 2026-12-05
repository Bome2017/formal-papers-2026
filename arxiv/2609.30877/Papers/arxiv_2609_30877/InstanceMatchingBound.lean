module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qihao Zhou, "Tight Stochastic Condition-Number Dependence in Nonconvex-Strongly-Concave Minimax
Optimization", arXiv:2609.30877 (v1), https://arxiv.org/abs/2609.30877. Original paper copyright
(c) 2026 Qihao Zhou, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2609_30877.StochLowerBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Geometric

/-!
# Matching Instance-Pair Complexity Bound for the Hard Construction

Formalizes Appendix F of Qihao Zhou, "Tight Stochastic Condition-Number
Dependence in Nonconvex-Strongly-Concave Minimax Optimization" (`arXiv:2609.30877v1`), establishing
the matching two-sided oracle complexity bound for the explicit hard instance
`(hardProblem L μ Δ ε, hardOracle L μ Δ ε σ)`:

1. **Terminal approximate stationary point**:
   `terminalPoint`, proving `‖∇Φ(x_good)‖ ≤ ε / (10 * T) < ε / 2` and `‖∇Φ(0)‖ = 2 * √e * ε`
   (`norm_gradient_primalFun_terminalPoint_le`, `norm_gradient_primalFun_hardProblem_zero`).
2. **Zero-respecting coordinate-discovery algorithm**:
   `discoveryMeanCalls`, `discoveryBudget`, and the explicit deterministic zero-respecting
   procedure `discoveryAlg` alternating origin initialization, link-discovery queries `(x, 0)`,
   and primal-revelation queries `(x, (R / 2) e_{y_j^+})`.
3. **Geometric waiting-time analysis**:
   `discoveryAlg_expectedGradNorm_le`, coupling observed discovery wait steps with independent
   geometric random variables and applying Markov's inequality at budget `N = ⌈8 m⌉`.
4. **Matching pair complexity bounds**: `pairComplexity_hardProblem_bounds` and
   `pairComplexity_hardProblem_rate`.

## Main declarations

* `Papers.arxiv_2609_30877.terminalPoint`
* `Papers.arxiv_2609_30877.norm_gradient_primalFun_terminalPoint_le`
* `Papers.arxiv_2609_30877.norm_gradient_primalFun_hardProblem_zero`
* `Papers.arxiv_2609_30877.discoveryMeanCalls`, `Papers.arxiv_2609_30877.discoveryBudget`,
  `Papers.arxiv_2609_30877.discoveryAlg`
* `Papers.arxiv_2609_30877.discoveryAlg_expectedGradNorm_le`
* `Papers.arxiv_2609_30877.pairComplexity_hardProblem_bounds`,
  `Papers.arxiv_2609_30877.pairComplexity_hardProblem_rate`

## Source correspondence

* `\label{lem:terminal}`, `\label{eq:terminal}` (`main.tex`, lines 881–901):
  `terminalPoint`, `norm_gradient_primalFun_terminalPoint_le`,
  `norm_gradient_primalFun_hardProblem_zero`.
* `\label{alg:discovery}`, `\label{eq:waiting}` (`main.tex`, lines 833–877):
  `discoveryMeanCalls`, `discoveryBudget`, `discoveryAlg`, `discoveryAlg_expectedGradNorm_le`.
* `\label{thm:pair}`, `\label{eq:pair-rate}` (`main.tex`,
  lines 813–825 and 903–923): `pairComplexity_hardProblem_bounds`,
  `pairComplexity_hardProblem_rate`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace Gradient

namespace Papers.arxiv_2609_30877

/-! ### 1. Terminal Point Gradient Bounds -/

section TerminalPoint

/-- Terminal approximate stationary point `x_good = 10 λ √T 1_T ∈ ℝ^T`. -/
@[expose] def terminalPoint (L Δ ε : ℝ) : EuclideanSpace ℝ (Fin (T_inst L Δ ε)) :=
  (lam_inst L ε * (10 * Real.sqrt (T_inst L Δ ε))) •
    WithLp.toLp 2 (fun _ : Fin (T_inst L Δ ε) ↦ (1 : ℝ))

private lemma exp_neg_half_sq_le_inv_cube {M : ℝ} (hM : 10 ≤ M) :
    Real.exp (-M ^ 2 / 2) ≤ M⁻¹ ^ 3 := by
  have hM_pos : 0 < M := by linarith
  have h6 : (M ^ 2 / 2) ^ 6 / ((6 : ℕ).factorial : ℝ) ≤ Real.exp (M ^ 2 / 2) :=
    (Finset.single_le_sum (fun k _ ↦ by positivity) (Finset.mem_range.mpr (by decide))).trans
      (Real.sum_le_exp_of_nonneg (by positivity) 7)
  have hM9 : (46080 : ℝ) ≤ M ^ 9 :=
    (by norm_num : (46080 : ℝ) ≤ (10 : ℝ) ^ 9).trans (pow_le_pow_left₀ (by norm_num) hM 9)
  have hcube_le : M ^ 3 ≤ Real.exp (M ^ 2 / 2) := by
    have h1 : M ^ 3 * 46080 ≤ M ^ 3 * M ^ 9 := mul_le_mul_of_nonneg_left hM9 (by positivity)
    have h2 : (M ^ 2 / 2) ^ 6 / ((6 : ℕ).factorial : ℝ) = M ^ 3 * M ^ 9 / 46080 := by
      norm_num [Nat.factorial]; ring
    linarith
  rw [show -M ^ 2 / 2 = -(M ^ 2 / 2) by ring, Real.exp_neg, inv_pow]
  exact inv_anti₀ (by positivity) hcube_le

private lemma deriv_chainPsi_le_four_exp_mul_inv_cube {M : ℝ} (hM : 10 ≤ M) :
    deriv chainPsi M ≤ 4 * Real.exp 1 * M⁻¹ ^ 3 := by
  have hM_pos : 0 < M := by linarith
  rw [deriv_chainPsi_of_gt (by linarith)]
  have hdiv : 4 * chainPsi M / (2 * M - 1) ^ 3 ≤ 4 * Real.exp 1 / M ^ 3 :=
    div_le_div₀ (by positivity) (by linarith [chainPsi_lt_exp_one M]) (by positivity)
      (pow_le_pow_left₀ hM_pos.le (by linarith) 3)
  simpa [div_eq_mul_inv, inv_pow] using hdiv

private lemma terminal_const_lt_fifty :
    Real.exp 1 * √(Real.exp 1) + 4 * Real.exp 1 * √(2 * Real.pi * Real.exp 1) < 50 := by
  have he_lt : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hsq_e : √(Real.exp 1) < 1.65 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hsq_2pie : √(2 * Real.pi * Real.exp 1) < 4.14 := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith [Real.pi_pos, Real.exp_pos 1]
  nlinarith [Real.exp_pos 1, Real.sqrt_nonneg (Real.exp 1),
    Real.sqrt_nonneg (2 * Real.pi * Real.exp 1)]

private lemma norm_gradient_chainF_terminal_le {T : ℕ} (hT : 2 ≤ T) :
    ‖gradient (chainF T)
      (WithLp.toLp 2 (fun _ : Fin T ↦ 10 * Real.sqrt (T : ℝ)))‖ ≤
      1 / (20 * (T : ℝ)) := by
  set M : ℝ := 10 * Real.sqrt (T : ℝ)
  set u : EuclideanSpace ℝ (Fin T) := WithLp.toLp 2 (fun _ : Fin T ↦ M)
  have hT_ge2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (T : ℝ) := Real.one_le_sqrt.mpr (by linarith)
  have hM_ge10 : 10 ≤ M := by dsimp [M]; linarith
  have hM_pos : 0 < M := by linarith
  have hpsi_neg : chainPsi (-M) = 0 := chainPsi_of_le (by linarith)
  have hdpsi_neg : deriv chainPsi (-M) = 0 := deriv_chainPsi_of_le (by linarith)
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hcoord : ∀ k : Fin T, |chainFGrad T u k| ≤ 50 * M⁻¹ ^ 3 := fun k ↦ by
    rw [chainFGrad_apply]
    have hu_eq : ∀ j : Fin T, u j = M := fun _ ↦ rfl
    have hpart1 :
        |(if k.1 = 0 then -deriv chainPhi (u k)
          else -chainPsi (-u ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) *
              deriv chainPhi (-u k) -
            chainPsi (u ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) *
              deriv chainPhi (u k))| ≤
          Real.exp 1 * √(Real.exp 1) * M⁻¹ ^ 3 := by
      have hdphi_bound : deriv chainPhi M ≤ √(Real.exp 1) * M⁻¹ ^ 3 := by
        rw [deriv_chainPhi]
        exact mul_le_mul_of_nonneg_left (exp_neg_half_sq_le_inv_cube hM_ge10) (Real.sqrt_nonneg _)
      split_ifs with hk0
      · rw [hu_eq, abs_neg, abs_of_pos (deriv_chainPhi_pos M)]; nlinarith [deriv_chainPhi_pos M]
      · simp only [hu_eq, hpsi_neg, neg_zero, zero_mul, zero_sub, abs_neg, abs_mul,
          abs_of_nonneg (chainPsi_nonneg M), abs_of_pos (deriv_chainPhi_pos M)]
        exact (mul_le_mul (chainPsi_lt_exp_one M).le hdphi_bound
          (deriv_chainPhi_pos M).le (Real.exp_pos 1).le).trans_eq (by ring)
    have hpart2 :
        |(if hkT : k.1 + 1 < T then
            -deriv chainPsi (-u k) * chainPhi (-u ⟨k.1 + 1, hkT⟩) -
              deriv chainPsi (u k) * chainPhi (u ⟨k.1 + 1, hkT⟩)
          else 0)| ≤
          4 * Real.exp 1 * √(2 * Real.pi * Real.exp 1) * M⁻¹ ^ 3 := by
      split_ifs with hkT
      · simp only [hu_eq, hdpsi_neg, neg_zero, zero_mul, zero_sub, abs_neg, abs_mul,
          abs_of_nonneg (deriv_chainPsi_nonneg M), abs_of_pos (chainPhi_pos M)]
        exact (mul_le_mul (deriv_chainPsi_le_four_exp_mul_inv_cube hM_ge10)
          (chainPhi_lt M).le (chainPhi_pos M).le (by positivity)).trans_eq (by ring)
      · rw [abs_zero]; positivity
    change |(if k.1 = 0 then -deriv chainPhi (u k)
      else -chainPsi (-u ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) *
          deriv chainPhi (-u k) -
        chainPsi (u ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) *
          deriv chainPhi (u k)) +
      (if hkT : k.1 + 1 < T then
        -deriv chainPsi (-u k) * chainPhi (-u ⟨k.1 + 1, hkT⟩) -
          deriv chainPsi (u k) * chainPhi (u ⟨k.1 + 1, hkT⟩) else 0)| ≤ 50 * M⁻¹ ^ 3
    have hmul := mul_le_mul_of_nonneg_right terminal_const_lt_fifty.le (by positivity : 0 ≤ M⁻¹ ^ 3)
    exact (abs_add_le _ _).trans (by linarith)
  have hnorm_sq : ‖chainFGrad T u‖ ^ 2 ≤ (50 * Real.sqrt (T : ℝ) * M⁻¹ ^ 3) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsum : ∑ k : Fin T, (chainFGrad T u k) ^ 2 ≤ ∑ _k : Fin T, (50 * M⁻¹ ^ 3) ^ 2 :=
      Finset.sum_le_sum fun k _ ↦ by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord k) 2
    refine hsum.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (T : ℝ) * (50 * M⁻¹ ^ 3) ^ 2 = Real.sqrt (T : ℝ) ^ 2 * (50 * M⁻¹ ^ 3) ^ 2 := by
          rw [Real.sq_sqrt hT_pos.le]
      _ = (50 * Real.sqrt (T : ℝ) * M⁻¹ ^ 3) ^ 2 := by ring
  have hnorm_le : ‖chainFGrad T u‖ ≤ 50 * Real.sqrt (T : ℝ) * M⁻¹ ^ 3 :=
    le_of_sq_le_sq hnorm_sq (by positivity)
  have hval : 50 * Real.sqrt (T : ℝ) * M⁻¹ ^ 3 = 1 / (20 * (T : ℝ)) := by
    have hsq_T : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
    have hsqrt_ne : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
    dsimp [M]; field_simp; nlinarith [hsq_T]
  rw [gradient_chainF]; exact hnorm_le.trans_eq hval

private lemma gradient_primalFun_hardProblem_eq {L μ Δ ε : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε) (hκ : C_const ≤ L / μ)
    (x : EuclideanSpace ℝ (Fin (T_inst L Δ ε))) :
    gradient (primalFun (hardProblem L μ Δ ε).f (hardProblem L μ Δ ε).Y) x =
      (2 * ε) • gradient (chainF (T_inst L Δ ε)) ((lam_inst L ε)⁻¹ • x) := by
  let P := hardProblem L μ Δ ε; let T := T_inst L Δ ε
  have hL0_pos := L0_inst_pos hL; have hlam_pos := lam_inst_pos hL hε
  have hL0_lam : L0_inst L * lam_inst L ε = 2 * ε := by
    have hlam : lam_inst L ε = 2 * ε / L0_inst L := rfl
    rw [hlam]; field_simp [hL0_pos.ne']
  have hfun : primalFun P.f P.Y = fun w : EuclideanSpace ℝ (Fin T) ↦
      L0_inst L * lam_inst L ε ^ 2 * chainF T ((lam_inst L ε)⁻¹ • w) :=
    funext (primalFun_hardProblem hL hμ hε hκ)
  rw [hfun, ← hL0_lam]
  have hsc : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin T) ↦ (lam_inst L ε)⁻¹ • w)
      ((lam_inst L ε)⁻¹ • ContinuousLinearMap.id ℝ _) x :=
    (ContinuousLinearMap.id ℝ _).hasFDerivAt.const_smul (lam_inst L ε)⁻¹
  have hg : HasGradientAt (fun w : EuclideanSpace ℝ (Fin T) ↦
        L0_inst L * lam_inst L ε ^ 2 * chainF T ((lam_inst L ε)⁻¹ • w))
      ((L0_inst L * lam_inst L ε) • gradient (chainF T) ((lam_inst L ε)⁻¹ • x)) x := by
    rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
    have hc := ((Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_chainF T ((lam_inst L ε)⁻¹ • x))).comp x hsc).const_mul
      (L0_inst L * lam_inst L ε ^ 2)
    refine hc.congr_fderiv ?_; ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      smul_eq_mul, innerSL_apply_apply, (hasGradientAt_chainF T _).gradient]
    rw [real_inner_smul_right, real_inner_smul_left]; field_simp [hlam_pos.ne']; rfl
  exact hg.gradient

/-- Primal gradient norm bound at `terminalPoint L Δ ε`: `‖∇Φ(x_good)‖ ≤ ε / (10 * T) < ε / 2`. -/
theorem norm_gradient_primalFun_terminalPoint_le {L μ Δ ε : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε)
    (hκ : C_const ≤ L / μ) (hε_dom : ε ^ 2 ≤ L * Δ / (96 * C_const)) :
    ‖∇ (primalFun (hardProblem L μ Δ ε).f (hardProblem L μ Δ ε).Y) (terminalPoint L Δ ε)‖ ≤
        ε / (10 * (T_inst L Δ ε : ℝ)) ∧
      ε / (10 * (T_inst L Δ ε : ℝ)) < ε / 2 := by
  have hT2 := two_le_T_inst hε hε_dom
  have hT_ge2 : (2 : ℝ) ≤ (T_inst L Δ ε : ℝ) := by exact_mod_cast hT2
  have hlam_ne : lam_inst L ε ≠ 0 := (lam_inst_pos hL hε).ne'
  have hu : (lam_inst L ε)⁻¹ • terminalPoint L Δ ε =
      WithLp.toLp 2 (fun _ : Fin (T_inst L Δ ε) ↦ 10 * Real.sqrt (T_inst L Δ ε)) := by
    ext k; simp [terminalPoint, hlam_ne]
  rw [gradient_primalFun_hardProblem_eq hL hμ hε hκ, hu, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left (norm_gradient_chainF_terminal_le hT2)
    (by positivity : 0 ≤ 2 * ε)
  have h2 : 2 * ε * (1 / (20 * (T_inst L Δ ε : ℝ))) = ε / (10 * (T_inst L Δ ε : ℝ)) := by ring
  exact ⟨h1.trans_eq h2, div_lt_div_of_pos_left hε (by norm_num) (by linarith)⟩

/-- Exact primal gradient norm at the origin:
`‖∇Φ(0)‖ = 2 * √e * ε`. -/
theorem norm_gradient_primalFun_hardProblem_zero {L μ Δ ε : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε)
    (hκ : C_const ≤ L / μ) (hT : 1 ≤ T_inst L Δ ε) :
    ‖∇ (primalFun (hardProblem L μ Δ ε).f (hardProblem L μ Δ ε).Y) 0‖ =
      2 * Real.sqrt (Real.exp 1) * ε := by
  rw [gradient_primalFun_hardProblem_eq hL hμ hε hκ, smul_zero, norm_smul,
    Real.norm_of_nonneg (by positivity), norm_gradient_chainF_zero hT]
  ring
end TerminalPoint

/-! ### 2. Zero-Respecting Discovery Procedure -/
section DiscoveryAlgorithm
/-- Expected oracle calls `m = T + (T - 1) / p` of the discovery procedure.
-/
@[expose] def discoveryMeanCalls (L μ Δ ε σ : ℝ) : ℝ :=
  (T_inst L Δ ε : ℝ) + ((T_inst L Δ ε : ℝ) - 1) / revealProb L μ ε σ

/-- Deterministic call budget `N = ⌈8 (T + (T - 1) / p)⌉`. -/
@[expose] def discoveryBudget (L μ Δ ε σ : ℝ) : ℕ :=
  Nat.ceil (8 * discoveryMeanCalls L μ Δ ε σ)

private structure DiscoveryState where
  stage : ℕ
  revealedLink : Bool
deriving DecidableEq

private instance : MeasurableSpace DiscoveryState := ⊤
private instance : MeasurableSingletonClass DiscoveryState := ⟨fun _ ↦ trivial⟩
private instance : Countable DiscoveryState :=
  Function.Injective.countable (f := fun st : DiscoveryState ↦ (st.stage, st.revealedLink))
    fun a b h ↦ by cases a; cases b; simp at h; simp [h.1, h.2]

private def discoveryStepState (T : ℕ) (st : DiscoveryState)
    (g : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin (2 * (T - 1)))) : DiscoveryState := by
  classical
  exact if st.stage = 0 then ⟨1, false⟩
  else if h : 1 ≤ st.stage ∧ st.stage < T then
    if st.revealedLink = false then
      if g.2 (dualPlusIdx T ⟨st.stage - 1, by omega⟩) ≠ 0 then ⟨st.stage, true⟩ else st
    else ⟨st.stage + 1, false⟩
  else st

private def discoveryStateAt (T : ℕ) :
    (k : ℕ) →
      (Fin k → EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin (2 * (T - 1)))) →
      DiscoveryState
  | 0, _ => ⟨0, false⟩
  | k + 1, hist => discoveryStepState T (discoveryStateAt T k (Fin.init hist)) (hist (Fin.last k))

private def discoveryStageVec (L Δ ε : ℝ) (stage : ℕ) :
    EuclideanSpace ℝ (Fin (T_inst L Δ ε)) :=
  lam_inst L ε • WithLp.toLp 2 (fun i : Fin (T_inst L Δ ε) ↦ if i.1 < stage then (1 : ℝ) else 0)

private def discoveryDualRevealVec (L μ Δ ε : ℝ) (idx : Fin (T_inst L Δ ε - 1)) :
    EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1))) :=
  (R_inst L μ ε / 2) • EuclideanSpace.single (dualPlusIdx (T_inst L Δ ε) idx) 1

private def discoveryQueryX (L Δ ε : ℝ) (k : ℕ)
    (hist : Fin k →
      EuclideanSpace ℝ (Fin (T_inst L Δ ε)) ×
        EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1)))) :
    EuclideanSpace ℝ (Fin (T_inst L Δ ε)) := by
  classical
  let T := T_inst L Δ ε
  let st := discoveryStateAt T k hist
  exact if 1 ≤ st.stage ∧ st.stage < T ∧
      ∀ i : Fin T, i.1 < st.stage → i ∈ ⋃ s : Fin k, vecSupp (hist s).1 then
    discoveryStageVec L Δ ε st.stage
  else 0

private def discoveryQueryY (L μ Δ ε : ℝ) (k : ℕ)
    (hist : Fin k →
      EuclideanSpace ℝ (Fin (T_inst L Δ ε)) ×
        EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1)))) :
    EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1))) := by
  classical
  let T := T_inst L Δ ε
  let st := discoveryStateAt T k hist
  exact if h : 1 ≤ st.stage ∧ st.stage < T ∧ st.revealedLink = true then
    let idx : Fin (T - 1) := ⟨st.stage - 1, by omega⟩
    if dualPlusIdx T idx ∈ ⋃ s : Fin k, vecSupp (hist s).2 then
      discoveryDualRevealVec L μ Δ ε idx
    else 0
  else 0

private def discoveryOut (L Δ ε : ℝ) (N : ℕ)
    (hist : Fin N →
      EuclideanSpace ℝ (Fin (T_inst L Δ ε)) ×
        EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1)))) :
    EuclideanSpace ℝ (Fin (T_inst L Δ ε)) := by
  classical
  let T := T_inst L Δ ε
  let st := discoveryStateAt T N hist
  exact if T ≤ st.stage ∧ ∀ i : Fin T, i ∈ ⋃ s : Fin N, vecSupp (hist s).1 then
    terminalPoint L Δ ε
  else 0

private lemma measurable_discoveryStepState (T : ℕ) (st : DiscoveryState) :
    Measurable (discoveryStepState T st) := by
  unfold discoveryStepState
  split_ifs with h0 h1 h2
  · exact measurable_const
  · have hcoord : Measurable (fun g : EuclideanSpace ℝ (Fin T) ×
        EuclideanSpace ℝ (Fin (2 * (T - 1))) ↦
        g.2 (dualPlusIdx T ⟨st.stage - 1, by omega⟩)) :=
      (PiLp.continuous_apply (p := 2)
        (β := fun _ : Fin (2 * (T - 1)) ↦ ℝ) _).measurable.comp measurable_snd
    exact Measurable.ite (hcoord (measurableSet_singleton (0 : ℝ)).compl)
      measurable_const measurable_const
  · exact measurable_const
  · exact measurable_const

private lemma measurable_discoveryStateAt (T k : ℕ) :
    Measurable (discoveryStateAt T k) := by
  induction k with
  | zero => exact measurable_const
  | succ m ih =>
    have hinit : Measurable (fun hist : Fin (m + 1) →
        EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin (2 * (T - 1))) ↦
        discoveryStateAt T m (Fin.init hist)) :=
      ih.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Fin.castSucc i))
    have hlast : Measurable (fun hist : Fin (m + 1) →
        EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin (2 * (T - 1))) ↦
        hist (Fin.last m)) :=
      measurable_pi_apply (Fin.last m)
    have hunc : Measurable (Function.uncurry (discoveryStepState T)) :=
      measurable_from_prod_countable_right (fun st ↦ measurable_discoveryStepState T st)
    exact hunc.comp (hinit.prodMk hlast)

private lemma measurableSet_mem_iUnion_supp {d k : ℕ} (i : Fin d) :
    MeasurableSet
      {hist : Fin k → EuclideanSpace ℝ (Fin d) | i ∈ ⋃ s : Fin k, vecSupp (hist s)} := by
  have heq : {hist : Fin k → EuclideanSpace ℝ (Fin d) | i ∈ ⋃ s : Fin k, vecSupp (hist s)} =
      ⋃ s : Fin k, {hist | hist s i ≠ 0} := by ext hist; simp
  rw [heq]; refine MeasurableSet.iUnion fun s ↦ ?_
  have hm : Measurable (fun hist : Fin k → EuclideanSpace ℝ (Fin d) ↦ hist s i) :=
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin d ↦ ℝ) i).measurable.comp
      (measurable_pi_apply s)
  exact hm (measurableSet_singleton (0 : ℝ)).compl

private lemma measurableSet_mem_iUnion_suppX {dx dy k : ℕ} (i : Fin dx) :
    MeasurableSet {hist : Fin k → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) |
      i ∈ ⋃ s : Fin k, vecSupp (hist s).1} :=
  (measurableSet_mem_iUnion_supp i).preimage
    (measurable_pi_iff.mpr fun _ ↦ measurable_fst.comp (measurable_pi_apply _))

private lemma measurableSet_mem_iUnion_suppY {dx dy k : ℕ} (j : Fin dy) :
    MeasurableSet {hist : Fin k → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) |
      j ∈ ⋃ s : Fin k, vecSupp (hist s).2} :=
  (measurableSet_mem_iUnion_supp j).preimage
    (measurable_pi_iff.mpr fun _ ↦ measurable_snd.comp (measurable_pi_apply _))

private lemma measurable_discoveryQueryX (L Δ ε : ℝ) (k : ℕ) :
    Measurable (discoveryQueryX L Δ ε k) := by
  let T := T_inst L Δ ε
  have hst := measurable_discoveryStateAt T k
  have hsupp : MeasurableSet {hist : Fin k → EuclideanSpace ℝ (Fin T) ×
      EuclideanSpace ℝ (Fin (2 * (T - 1))) |
      ∀ i : Fin T, i.1 < (discoveryStateAt T k hist).stage →
        i ∈ ⋃ s : Fin k, vecSupp (hist s).1} := by
    have heq : {hist : Fin k → EuclideanSpace ℝ (Fin T) ×
        EuclideanSpace ℝ (Fin (2 * (T - 1))) |
        ∀ i : Fin T, i.1 < (discoveryStateAt T k hist).stage →
          i ∈ ⋃ s : Fin k, vecSupp (hist s).1} =
        ⋂ i : Fin T, {hist | (discoveryStateAt T k hist).stage ≤ i.1} ∪
          {hist | i ∈ ⋃ s : Fin k, vecSupp (hist s).1} := by
      ext hist; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union]; constructor
      · intro h i; by_cases hi : i.1 < (discoveryStateAt T k hist).stage
        · exact Or.inr (h i hi)
        · exact Or.inl (by omega)
      · intro h i hi; rcases h i with hle | hmem
        · omega
        · exact hmem
    rw [heq]; refine MeasurableSet.iInter fun i ↦ MeasurableSet.union ?_
      (measurableSet_mem_iUnion_suppX i)
    exact ((measurable_from_top (f := fun st : DiscoveryState ↦ st.stage)).comp hst)
      measurableSet_Iic
  have hcond : MeasurableSet {hist | 1 ≤ (discoveryStateAt T k hist).stage ∧
      (discoveryStateAt T k hist).stage < T ∧
      ∀ i : Fin T, i.1 < (discoveryStateAt T k hist).stage →
        i ∈ ⋃ s : Fin k, vecSupp (hist s).1} :=
    (((measurable_from_top (f := fun st : DiscoveryState ↦ st.stage)).comp hst)
        measurableSet_Ici).inter
      ((((measurable_from_top (f := fun st : DiscoveryState ↦ st.stage)).comp hst)
        measurableSet_Iio).inter hsupp)
  exact Measurable.ite hcond
    ((measurable_from_top (f := fun st : DiscoveryState ↦
      discoveryStageVec L Δ ε st.stage)).comp hst)
    measurable_const

private lemma measurable_discoveryQueryY (L μ Δ ε : ℝ) (k : ℕ) :
    Measurable (discoveryQueryY L μ Δ ε k) := by
  classical
  let T := T_inst L Δ ε
  let H := Fin k → EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin (2 * (T - 1)))
  have hst := measurable_discoveryStateAt T k
  let branch (m : ℕ) (hist : H) : EuclideanSpace ℝ (Fin (2 * (T - 1))) :=
    if hm : 1 ≤ m ∧ m < T then
      if dualPlusIdx T ⟨m - 1, by omega⟩ ∈ ⋃ s : Fin k, vecSupp (hist s).2 then
        discoveryDualRevealVec L μ Δ ε ⟨m - 1, by omega⟩
      else 0
    else 0
  have hbranch (m : ℕ) : Measurable (branch m) := by
    dsimp only [branch]; split_ifs
    · exact Measurable.ite (measurableSet_mem_iUnion_suppY _) measurable_const measurable_const
    · exact measurable_const
  have heq : discoveryQueryY L μ Δ ε k = fun hist ↦
      if (discoveryStateAt T k hist).revealedLink = true then
        branch (discoveryStateAt T k hist).stage hist
      else 0 := by
    ext hist
    by_cases hrev : (discoveryStateAt T k hist).revealedLink = true <;>
      by_cases hrng : 1 ≤ (discoveryStateAt T k hist).stage ∧
        (discoveryStateAt T k hist).stage < T <;>
      simp [discoveryQueryY, branch, hrev, hrng, T]
  rw [heq]
  have hrev : MeasurableSet {hist : H | (discoveryStateAt T k hist).revealedLink = true} :=
    ((measurable_from_top (f := fun st : DiscoveryState ↦ st.revealedLink)).comp hst)
      (measurableSet_singleton true)
  have hprod_meas : Measurable (fun p : DiscoveryState × H ↦ branch p.1.stage p.2) :=
    measurable_from_prod_countable_right (fun st : DiscoveryState ↦ hbranch st.stage)
  exact Measurable.ite hrev (hprod_meas.comp (hst.prodMk measurable_id)) measurable_const

private lemma measurable_discoveryOut (L Δ ε : ℝ) (N : ℕ) :
    Measurable (discoveryOut L Δ ε N) := by
  let T := T_inst L Δ ε
  let H := Fin N → EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin (2 * (T - 1)))
  have hst := measurable_discoveryStateAt T N
  have hsupp : MeasurableSet {hist : H |
      ∀ i : Fin T, i ∈ ⋃ s : Fin N, vecSupp (hist s).1} := by
    have heq : {hist : H | ∀ i : Fin T, i ∈ ⋃ s : Fin N, vecSupp (hist s).1} =
        ⋂ i : Fin T, {hist | i ∈ ⋃ s : Fin N, vecSupp (hist s).1} := by ext hist; simp
    rw [heq]; exact MeasurableSet.iInter fun i ↦ measurableSet_mem_iUnion_suppX i
  have hcond : MeasurableSet {hist : H | T ≤ (discoveryStateAt T N hist).stage ∧
      ∀ i : Fin T, i ∈ ⋃ s : Fin N, vecSupp (hist s).1} :=
    (((measurable_from_top (f := fun st : DiscoveryState ↦ st.stage)).comp hst)
      measurableSet_Ici).inter hsupp
  exact Measurable.ite hcond measurable_const measurable_const

/-- Explicit deterministic zero-respecting coordinate-discovery algorithm
with call budget `N`. -/
def discoveryAlg (L μ Δ ε : ℝ) (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε) (N : ℕ) :
    ZeroRespectingAlg (T_inst L Δ ε) (2 * (T_inst L Δ ε - 1)) N (hardProblem L μ Δ ε).Y :=
  ZeroRespectingAlg.ofDeterministic
    (fun t hist ↦ discoveryQueryX L Δ ε t.1 hist)
    (fun t hist ↦ discoveryQueryY L μ Δ ε t.1 hist)
    (discoveryOut L Δ ε N)
    (fun t ↦ measurable_discoveryQueryX L Δ ε t.1)
    (fun t ↦ measurable_discoveryQueryY L μ Δ ε t.1)
    (measurable_discoveryOut L Δ ε N)
    (fun t hist ↦ by
      have hR : 0 ≤ R_inst L μ ε := (R_inst_pos hL hμ hε).le
      rw [hardProblem_Y, mem_dualBox_iff]; dsimp only [discoveryQueryY]
      split_ifs with h1 h2
      · intro j; dsimp only [discoveryDualRevealVec]
        rw [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
        split_ifs <;> constructor <;> linarith
      · intro j; simp [hR]
      · intro j; simp [hR])
    (fun t hist i hi ↦ by
      dsimp only [discoveryQueryX] at hi
      split_ifs at hi with hcond
      · rcases hcond with ⟨_, _, hsupp⟩
        apply hsupp i
        simp only [discoveryStageVec, mem_vecSupp_iff, PiLp.smul_apply, smul_eq_mul] at hi
        by_contra hge; simp [hge] at hi
      · simp at hi)
    (fun t hist j hj ↦ by
      dsimp only [discoveryQueryY] at hj
      split_ifs at hj with h1 h2
      · have hj_eq : j = dualPlusIdx (T_inst L Δ ε)
            ⟨(discoveryStateAt (T_inst L Δ ε) t.1 hist).stage - 1, by omega⟩ := by
          simp only [discoveryDualRevealVec, mem_vecSupp_iff, PiLp.smul_apply, smul_eq_mul,
            PiLp.single_apply] at hj
          by_contra hne; simp [hne] at hj
        exact hj_eq ▸ h2
      · simp at hj
      · simp at hj)
    (fun hist i hi ↦ by
      dsimp only [discoveryOut] at hi
      split_ifs at hi with hcond
      · exact hcond.2 i
      · simp at hi)

end DiscoveryAlgorithm

/-! ### 3. Trajectory Execution and Geometric Waiting-Time Analysis -/

section WaitingTimeAnalysis

private def toOracleXi (L μ Δ ε σ : ℝ) (b : Bool) : (hardOracle L μ Δ ε σ).Ξ := b

private def runDiscoveryChain (T : ℕ) : (k : ℕ) → (Fin k → Bool) → DiscoveryState
  | 0, _ => ⟨0, false⟩
  | k + 1, ξ =>
    let st := runDiscoveryChain T k (Fin.init ξ)
    if st.stage = 0 then ⟨1, false⟩
    else if 1 ≤ st.stage ∧ st.stage < T then
      if st.revealedLink = false then
        if ξ (Fin.last k) = true then ⟨st.stage, true⟩ else st
      else ⟨st.stage + 1, false⟩
    else st

private lemma runDiscoveryChain_succ (T k : ℕ) (ξ : Fin (k + 1) → Bool) :
    runDiscoveryChain T (k + 1) ξ =
      let st := runDiscoveryChain T k (Fin.init ξ)
      if st.stage = 0 then ⟨1, false⟩
      else if 1 ≤ st.stage ∧ st.stage < T then
        if st.revealedLink = false then
          if ξ (Fin.last k) = true then ⟨st.stage, true⟩ else st
        else ⟨st.stage + 1, false⟩
      else st := rfl

private lemma dualPlus_hardOracle_wait_eval {L μ Δ ε σ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε)
    {m : ℕ} (hm1 : 1 ≤ m) (hmT : m < T_inst L Δ ε) (b : Bool) :
    dualPlus ((hardOracle L μ Δ ε σ).eval (discoveryStageVec L Δ ε m) 0
        (toOracleXi L μ Δ ε σ b)).2 ⟨m - 1, by omega⟩ ≠ 0 ↔ b = true := by
  let T := T_inst L Δ ε
  let idx : Fin (T - 1) := ⟨m - 1, by omega⟩
  have hlam_ne : lam_inst L ε ≠ 0 := (lam_inst_pos hL hε).ne'
  have hc_pos : 0 < c_inst L μ ε := c_inst_pos hL hμ hε
  have hp_pos : 0 < revealProb L μ ε σ := revealProb_pos hL hμ hε σ
  have hu_prev : ((lam_inst L ε)⁻¹ • discoveryStageVec L Δ ε m) ⟨idx.1, by omega⟩ = 1 := by
    simp [idx, discoveryStageVec, show m - 1 < m by omega, hlam_ne]
  have hu_curr : ((lam_inst L ε)⁻¹ • discoveryStageVec L Δ ε m) ⟨idx.1 + 1, by omega⟩ = 0 := by
    simp [idx, discoveryStageVec, show ¬ (m - 1 + 1 < m) by omega]
  have hlj : largestNonzeroPrimal (discoveryStageVec L Δ ε m) = m := by
    refine largestNonzeroPrimal_eq_of_ne_zero_of_forall hm1 (by omega) ?_ ?_
    · simp [discoveryStageVec, show m - 1 < m by omega, hlam_ne]
    · intro i hi; simp [discoveryStageVec, show ¬ (i.1 < m) by omega]
  rw [hardOracle_eval_snd, hardProblem_f, dualPlus_add, dualPlus_smul, dualPlus_gradY_hardObj,
    dualPlus_concealVec_of_eq L μ Δ ε (hlj.symm ▸ hm1) (hlj.symm ▸ Nat.le_pred_of_lt hmT)
      (by simp [hlj]), hu_prev, hu_curr, chainPsi_one, chainBarPhi_zero, dualPlus_zero]
  have hval : c_inst L μ ε * (1 - 0) - μ * 0 +
      (cond (toOracleXi L μ Δ ε σ b) (1 : ℝ) 0 / revealProb L μ ε σ - 1) * (c_inst L μ ε * 1) =
      (cond (toOracleXi L μ Δ ε σ b) (1 : ℝ) 0 / revealProb L μ ε σ) * c_inst L μ ε := by ring
  rw [hval]; cases b <;> simp [toOracleXi, hc_pos.ne', hp_pos.ne']

private lemma hardOracle_reveal_coord_ne_zero {L μ Δ ε σ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε)
    {m : ℕ} (hm1 : 1 ≤ m) (hmT : m < T_inst L Δ ε) (b : Bool) :
    ((hardOracle L μ Δ ε σ).eval (discoveryStageVec L Δ ε m)
        (discoveryDualRevealVec L μ Δ ε ⟨m - 1, by omega⟩)
        (toOracleXi L μ Δ ε σ b)).1 ⟨m, hmT⟩ ≠ 0 := by
  let T := T_inst L Δ ε
  let idx : Fin (T - 1) := ⟨m - 1, by omega⟩
  have hlam_ne : lam_inst L ε ≠ 0 := (lam_inst_pos hL hε).ne'
  have hc_pos : 0 < c_inst L μ ε := c_inst_pos hL hμ hε
  have hR_pos : 0 < R_inst L μ ε := R_inst_pos hL hμ hε
  have hu_k : ((lam_inst L ε)⁻¹ • discoveryStageVec L Δ ε m) ⟨m, hmT⟩ = 0 := by
    simp [discoveryStageVec]
  have hdp : ∀ v : EuclideanSpace ℝ (Fin (2 * (T - 1))), dualPlus v idx = v (dualPlusIdx T idx) :=
    fun _ ↦ rfl
  have hdm : ∀ v : EuclideanSpace ℝ (Fin (2 * (T - 1))), dualMinus v idx = v (dualMinusIdx T idx) :=
    fun _ ↦ rfl
  have hyp : dualPlus (discoveryDualRevealVec L μ Δ ε idx) idx = R_inst L μ ε / 2 := by
    rw [hdp]; dsimp only [T]; simp [discoveryDualRevealVec]
  have hym : dualMinus (discoveryDualRevealVec L μ Δ ε idx) idx = 0 := by
    rw [hdm]; simp only [discoveryDualRevealVec, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, mul_ite, mul_one, mul_zero, ite_eq_right_iff]
    intro h; cases (dualEquiv T).injective h
  have hm0 : m ≠ 0 := by omega
  have hidx_eq : (⟨m - 1, by omega⟩ : Fin (T - 1)) = idx := rfl
  have hsep0 : hSepDerivCoord T ⟨m, hmT⟩ 0 = 0 := by
    change (if m = 0 then _ else -2 * chainBarPhi 0 * deriv chainPhi 0) +
      (if m + 1 < T then -(chainPsi 0 * deriv chainPsi 0 - chainPsi (-0) * deriv chainPsi (-0) +
        chainPhi0 * (deriv chainPsi 0 + deriv chainPsi (-0))) else 0) = 0
    simp [hm0]
  have hq0 : qInnerDerivCoord T (discoveryDualRevealVec L μ Δ ε idx) ⟨m, hmT⟩ 0 =
      -dualPlus (discoveryDualRevealVec L μ Δ ε idx) idx * deriv chainPhi 0 -
        dualMinus (discoveryDualRevealVec L μ Δ ε idx) idx * deriv chainPhi (-0) := by
    change (if hm : m + 1 < T then _ else 0) + (if hm0' : m ≠ 0 then _ else 0) = _
    simp [hm0, hidx_eq]
  rw [hardOracle_eval_fst, hardProblem_f, gradX_hardObj hL hε, hardObjGradX_apply, hu_k,
    hsep0, hq0, hyp, hym]
  have hdphi0 : deriv chainPhi 0 ≠ 0 := (deriv_chainPhi_pos 0).ne'
  simp only [mul_zero, zero_mul, sub_zero, zero_add]
  exact mul_ne_zero (div_ne_zero hc_pos.ne' hlam_ne)
    (mul_ne_zero (neg_ne_zero.mpr (by positivity)) hdphi0)

private lemma discoveryAlg_traj_invariant {L μ Δ ε σ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε) (hT2 : 2 ≤ T_inst L Δ ε) {N : ℕ}
    (ξ : Fin N → Bool) :
    ∀ (k : ℕ) (hk : k ≤ N),
      let pref := runTrajPrefix (hardOracle L μ Δ ε σ) (discoveryAlg L μ Δ ε hL hμ hε N) k hk
        ((() : (discoveryAlg L μ Δ ε hL hμ hε N).Ω₀),
          fun s : Fin N ↦ toOracleXi L μ Δ ε σ (ξ s))
      let st := discoveryStateAt (T_inst L Δ ε) k pref
      st = runDiscoveryChain (T_inst L Δ ε) k (fun s : Fin k ↦ ξ ⟨s.1, s.2.trans_le hk⟩) ∧
        st.stage ≤ T_inst L Δ ε ∧
        (∀ i : Fin (T_inst L Δ ε), i.1 < st.stage → i ∈ ⋃ s : Fin k, vecSupp (pref s).1) ∧
        (st.revealedLink = true →
          ∃ hst : 1 ≤ st.stage ∧ st.stage < T_inst L Δ ε,
            dualPlusIdx (T_inst L Δ ε) ⟨st.stage - 1, by omega⟩ ∈
              ⋃ s : Fin k, vecSupp (pref s).2) := by
  let T := T_inst L Δ ε; let O := hardOracle L μ Δ ε σ
  let A := discoveryAlg L μ Δ ε hL hμ hε N; let ω₀ : A.Ω₀ := ()
  let ξ_O : Fin N → O.Ξ := fun s ↦ toOracleXi L μ Δ ε σ (ξ s)
  intro k hk
  induction k with
  | zero =>
    refine ⟨rfl, Nat.zero_le T, fun i hi ↦ absurd hi (Nat.not_lt_zero _), fun h ↦ by cases h⟩
  | succ m ih =>
    obtain ⟨hst_eq, hst_le, hsuppX, hsuppY⟩ := ih (Nat.le_of_succ_le hk)
    let pref_m := runTrajPrefix O A m (Nat.le_of_succ_le hk) (ω₀, ξ_O)
    let st_m := discoveryStateAt T m pref_m
    let pref_m1 := runTrajPrefix O A (m + 1) hk (ω₀, ξ_O)
    have hinit_pref : Fin.init pref_m1 = pref_m := Fin.init_snoc _ _
    have hlast_pref : pref_m1 (Fin.last m) =
        O.eval (discoveryQueryX L Δ ε m pref_m)
          (discoveryQueryY L μ Δ ε m pref_m) (ξ_O ⟨m, hk⟩) := by
      change Fin.snoc
          (α := fun _ ↦ EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin (2 * (T - 1))))
          pref_m (O.eval (discoveryQueryX L Δ ε m pref_m)
            (discoveryQueryY L μ Δ ε m pref_m) (ξ_O ⟨m, hk⟩)) (Fin.last m) = _
      exact Fin.snoc_last (α := fun _ ↦ _) _ _
    have hlift {i : Fin T} (hs : i ∈ ⋃ s : Fin m, vecSupp (pref_m s).1) :
        i ∈ ⋃ s : Fin (m + 1), vecSupp (pref_m1 s).1 := by
      rcases mem_iUnion.mp hs with ⟨s, hs⟩
      rw [mem_vecSupp_iff, ← hinit_pref] at hs
      exact mem_iUnion.mpr ⟨Fin.castSucc s, mem_vecSupp_iff.mpr hs⟩
    have hst_step : discoveryStateAt T (m + 1) pref_m1 =
        discoveryStepState T st_m (pref_m1 (Fin.last m)) := by
      simp [discoveryStateAt, hinit_pref, st_m]
    have hchain_step :=
      runDiscoveryChain_succ T m (fun s : Fin (m + 1) ↦ ξ ⟨s.1, s.2.trans_le hk⟩)
    dsimp only at hchain_step
    have hchain_eq_st :
        runDiscoveryChain T m (Fin.init fun s : Fin (m + 1) ↦ ξ ⟨s.1, s.2.trans_le hk⟩) =
          st_m := hst_eq.symm
    rw [hchain_eq_st] at hchain_step
    have hst_m_def : discoveryStateAt (T_inst L Δ ε) m
        (runTrajPrefix (hardOracle L μ Δ ε σ) (discoveryAlg L μ Δ ε hL hμ hε N) m
          (Nat.le_of_succ_le hk) ((), fun s ↦ toOracleXi L μ Δ ε σ (ξ s))) = st_m := rfl
    rw [hst_m_def] at hst_le hsuppX
    have hqy_of_false (h2' : st_m.revealedLink = false) :
        discoveryQueryY L μ Δ ε m pref_m = 0 :=
      dite_eq_right (fun h ↦ by
        change _ ∧ _ ∧ st_m.revealedLink = true at h; rw [h2'] at h; cases h.2.2)
    have hstep_inv :
        (discoveryStepState T st_m (pref_m1 (Fin.last m)) =
          runDiscoveryChain T (m + 1) (fun s : Fin (m + 1) ↦ ξ ⟨s.1, s.2.trans_le hk⟩)) ∧
        (discoveryStepState T st_m (pref_m1 (Fin.last m))).stage ≤ T ∧
        (∀ i : Fin T, i.1 < (discoveryStepState T st_m (pref_m1 (Fin.last m))).stage →
          i ∈ ⋃ s : Fin (m + 1), vecSupp (pref_m1 s).1) ∧
        ((discoveryStepState T st_m (pref_m1 (Fin.last m))).revealedLink = true →
          ∃ hst : 1 ≤ (discoveryStepState T st_m (pref_m1 (Fin.last m))).stage ∧
              (discoveryStepState T st_m (pref_m1 (Fin.last m))).stage < T,
            dualPlusIdx T ⟨(discoveryStepState T st_m (pref_m1 (Fin.last m))).stage - 1,
              by omega⟩ ∈ ⋃ s : Fin (m + 1), vecSupp (pref_m1 s).2) := by
      unfold discoveryStepState
      split_ifs with h0 h1 h2 h3
      · rw [ite_eq_left h0] at hchain_step
        have h0_disc : (⟨0, Nat.zero_lt_of_lt hT2⟩ : Fin T) ∈ vecSupp (pref_m1 (Fin.last m)).1 := by
          have hqx0 : discoveryQueryX L Δ ε m pref_m = 0 :=
            dite_eq_right (fun h ↦ by change 1 ≤ st_m.stage ∧ _ at h; omega)
          have hqy0 : discoveryQueryY L μ Δ ε m pref_m = 0 :=
            dite_eq_right (fun h ↦ by change 1 ≤ st_m.stage ∧ _ at h; omega)
          have hsep0 : hSepDerivCoord T ⟨0, Nat.zero_lt_of_lt hT2⟩ 0 = -deriv chainPhi 0 := by
            change (if (0 : ℕ) = 0 then -deriv chainPhi 0 else _) +
              (if 0 + 1 < T then
                -(chainPsi 0 * deriv chainPsi 0 - chainPsi (-0) * deriv chainPsi (-0) +
                  chainPhi0 * (deriv chainPsi 0 + deriv chainPsi (-0))) else 0) = _; simp
          have hq0 : qInnerDerivCoord T 0 ⟨0, Nat.zero_lt_of_lt hT2⟩ 0 = 0 := by
            change (if hm : 0 + 1 < T then _ else 0) +
              (if hm0' : (0 : ℕ) ≠ 0 then _ else 0) = _; simp
          rw [hlast_pref, hqx0, hqy0, hardOracle_eval_fst, hardProblem_f,
            gradX_hardObj hL hε, mem_vecSupp_iff, hardObjGradX_apply]
          simp only [smul_zero, PiLp.zero_apply]
          change L0_inst L * lam_inst L ε * hSepDerivCoord T ⟨0, Nat.zero_lt_of_lt hT2⟩ 0 +
            c_inst L μ ε / lam_inst L ε * qInnerDerivCoord T 0 ⟨0, Nat.zero_lt_of_lt hT2⟩ 0 ≠ 0
          rw [hsep0, hq0]; simp only [mul_zero, add_zero]
          exact mul_ne_zero (mul_ne_zero (L0_inst_pos hL).ne' (lam_inst_pos hL hε).ne')
            (neg_ne_zero.mpr (deriv_chainPhi_pos 0).ne')
        refine ⟨hchain_step.symm, by dsimp; omega, fun i hi ↦ ?_, fun h ↦ by cases h⟩
        rw [show i = ⟨0, Nat.zero_lt_of_lt hT2⟩ from
          Fin.ext (by change i.1 = 0; change i.1 < 1 at hi; omega)]
        exact mem_iUnion.mpr ⟨Fin.last m, h0_disc⟩
      · have hqx : discoveryQueryX L Δ ε m pref_m = discoveryStageVec L Δ ε st_m.stage :=
          dite_eq_left ⟨h1.1, h1.2, hsuppX⟩
        have hxi : ξ ⟨(Fin.last m).1, (Fin.last m).2.trans_le hk⟩ = true := by
          rw [hlast_pref, hqx, hqy_of_false h2] at h3
          exact (dualPlus_hardOracle_wait_eval hL hμ hε h1.1 h1.2 _).mp h3
        rw [ite_eq_right h0, ite_eq_left h1, ite_eq_left h2, ite_eq_left hxi] at hchain_step
        exact ⟨hchain_step.symm, hst_le, fun i hi ↦ hlift (hsuppX i hi),
          fun _ ↦ ⟨h1, mem_iUnion.mpr ⟨Fin.last m, h3⟩⟩⟩
      · have hqx : discoveryQueryX L Δ ε m pref_m = discoveryStageVec L Δ ε st_m.stage :=
          dite_eq_left ⟨h1.1, h1.2, hsuppX⟩
        have hxi : ¬ (ξ ⟨(Fin.last m).1, (Fin.last m).2.trans_le hk⟩ = true) := by
          rw [hlast_pref, hqx, hqy_of_false h2] at h3
          exact mt (dualPlus_hardOracle_wait_eval hL hμ hε h1.1 h1.2 _).mpr h3
        rw [ite_eq_right h0, ite_eq_left h1, ite_eq_left h2, ite_eq_right hxi] at hchain_step
        exact ⟨hchain_step.symm, hst_le, fun i hi ↦ hlift (hsuppX i hi),
          fun hrev ↦ by rw [h2] at hrev; cases hrev⟩
      · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right h2] at hchain_step
        have hrev_true : st_m.revealedLink = true := Bool.eq_true_of_not_eq_false h2
        have hqx : discoveryQueryX L Δ ε m pref_m = discoveryStageVec L Δ ε st_m.stage :=
          dite_eq_left ⟨h1.1, h1.2, hsuppX⟩
        have hqy : discoveryQueryY L μ Δ ε m pref_m =
            discoveryDualRevealVec L μ Δ ε ⟨st_m.stage - 1, by omega⟩ :=
          (dite_eq_left ⟨h1.1, h1.2, hrev_true⟩).trans (ite_eq_left (hsuppY hrev_true).2)
        have hdisc_next : (⟨st_m.stage, h1.2⟩ : Fin T) ∈ vecSupp (pref_m1 (Fin.last m)).1 := by
          rw [hlast_pref, hqx, hqy, mem_vecSupp_iff]
          exact hardOracle_reveal_coord_ne_zero hL hμ hε h1.1 h1.2 (ξ ⟨m, hk⟩)
        refine ⟨hchain_step.symm, by dsimp; omega, fun i hi ↦ ?_, fun h ↦ by cases h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact hlift (hsuppX i hlt)
        · rw [show i = ⟨st_m.stage, h1.2⟩ from Fin.ext heq]
          exact mem_iUnion.mpr ⟨Fin.last m, hdisc_next⟩
      · rw [ite_eq_right h0, ite_eq_right h1] at hchain_step
        exact ⟨hchain_step.symm, hst_le, fun i hi ↦ hlift (hsuppX i hi),
          fun hrev ↦ absurd (hsuppY hrev).1 h1⟩
    obtain ⟨hc1, hc2, hc3, hc4⟩ := hstep_inv
    refine ⟨hst_step.trans hc1, by rw [hst_step]; exact hc2,
      fun i hi ↦ hc3 i (by rwa [← hst_step]), fun hrev ↦ ?_⟩
    obtain ⟨hst', hmem'⟩ := hc4 (by rwa [← hst_step])
    refine ⟨by rwa [hst_step], ?_⟩
    have hst_val : (discoveryStateAt T (m + 1) pref_m1).stage =
        (discoveryStepState T st_m (pref_m1 (Fin.last m))).stage :=
      congrArg DiscoveryState.stage hst_step
    have hidx_eq :
        (⟨(discoveryStepState T st_m (pref_m1 (Fin.last m))).stage - 1, by omega⟩ : Fin (T - 1)) =
          ⟨(discoveryStateAt T (m + 1) pref_m1).stage - 1, by omega⟩ :=
      Fin.ext (by dsimp; rw [hst_val])
    exact congrArg (fun idx ↦ dualPlusIdx T idx ∈ ⋃ s : Fin (m + 1), vecSupp (pref_m1 s).2)
      hidx_eq ▸ hmem'

private def geomSumTail (p : unitInterval) (r b : ℕ) : ℝ :=
  (Measure.pi fun _ : Fin r ↦ ProbabilityTheory.geometricMeasure p).real
    {g : Fin r → ℕ | b < ∑ j : Fin r, g j + r}

private lemma geomSumTail_zero_right (p : unitInterval) (r : ℕ) :
    geomSumTail p (r + 1) 0 = 1 := by
  have huniv : {g : Fin (r + 1) → ℕ | 0 < ∑ j : Fin (r + 1), g j + (r + 1)} = Set.univ := by
    ext g; simp
  simp [geomSumTail, probReal_univ]

private lemma geomSumTail_succ_succ (p : unitInterval) (hp0 : p ≠ 0) (r b : ℕ) :
    geomSumTail p (r + 1) (b + 1) =
      (p : ℝ) * geomSumTail p r b + (1 - (p : ℝ)) * geomSumTail p (r + 1) b := by
  let γ := ProbabilityTheory.geometricMeasure p
  let μr := Measure.pi fun _ : Fin r ↦ γ
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℕ) 0).symm
  have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ γ) 0).symm
  have htail_formula (b' : ℕ) :
      geomSumTail p (r + 1) b' =
        ∑' n : ℕ, ((1 - (p : ℝ)) ^ n * (p : ℝ)) •
          μr.real {g : Fin r → ℕ | b' < (n + 1) + (∑ j : Fin r, g j + r)} := by
    let S : Set (Fin (r + 1) → ℕ) := {g | b' < ∑ j : Fin (r + 1), g j + (r + 1)}
    let S' : Set (ℕ × (Fin r → ℕ)) := {q | b' < (q.1 + 1) + (∑ j : Fin r, q.2 j + r)}
    have hpre : e ⁻¹' S = S' := by
      ext ⟨n, g⟩
      simp only [e, S, S', Set.mem_preimage, Set.mem_ofPred_eq,
        MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.sum_univ_succ,
        Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
      have htail_sum :
          (∑ i : Fin r, Fin.insertNth (α := fun _ : Fin (r + 1) ↦ ℕ) 0 n g i.succ) =
            ∑ i : Fin r, g i :=
        Finset.sum_congr rfl fun i _ ↦ by simp [Fin.insertNth]
      rw [htail_sum]; omega
    have hprod_eq : geomSumTail p (r + 1) b' = (γ.prod μr).real S' := by
      dsimp [geomSumTail, γ, μr]
      rw [← hmp.map_eq, measureReal_def, Measure.map_apply hmp.measurable MeasurableSet.of_discrete,
        hpre]; rfl
    have hprod_int : (γ.prod μr).real S' =
        ∫ n : ℕ, μr.real {g : Fin r → ℕ | (n, g) ∈ S'} ∂γ := by
      have h1' : (γ.prod μr).real S' =
          ∫ x, S'.indicator (fun _ ↦ (1 : ℝ)) x ∂(γ.prod μr) :=
        (integral_indicator_one MeasurableSet.of_discrete).symm
      rw [h1', integral_prod _ ((integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete)]
      refine integral_congr_ae (Eventually.of_forall fun n ↦ ?_)
      dsimp only; rw [← integral_indicator_one MeasurableSet.of_discrete]; rfl
    rw [hprod_eq, hprod_int, ProbabilityTheory.integral_geometricMeasure hp0]; rfl
  have hr_nn : 0 ≤ 1 - (p : ℝ) := by grind
  rw [htail_formula (b + 1)]
  have hsumm : Summable (fun n : ℕ ↦
      ((1 - (p : ℝ)) ^ n * (p : ℝ)) •
        μr.real {g : Fin r → ℕ | b + 1 < (n + 1) + (∑ j : Fin r, g j + r)}) := by
    simp only [smul_eq_mul]
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (ProbabilityTheory.geometricMeasure_nonneg p n) measureReal_nonneg)
      (fun n ↦ mul_le_of_le_one_right (ProbabilityTheory.geometricMeasure_nonneg p n)
        ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ))
      ((hasSum_geometric_of_lt_one (r := 1 - (p : ℝ)) hr_nn (by grind)).mul_right
        (p : ℝ)).summable
  rw [hsumm.tsum_eq_zero_add]
  have h0_set : {g : Fin r → ℕ | b + 1 < (0 + 1) + (∑ j : Fin r, g j + r)} =
      {g : Fin r → ℕ | b < ∑ j : Fin r, g j + r} := by ext g; simp; omega
  have h0_term : ((1 - (p : ℝ)) ^ 0 * (p : ℝ)) •
      μr.real {g : Fin r → ℕ | b + 1 < (0 + 1) + (∑ j : Fin r, g j + r)} =
      (p : ℝ) * geomSumTail p r b := by rw [h0_set]; simp [geomSumTail, μr, γ]
  rw [h0_term, htail_formula b]
  have hterm_eq : ∀ m : ℕ,
      ((1 - (p : ℝ)) ^ (m + 1) * (p : ℝ)) •
        μr.real {g : Fin r → ℕ | b + 1 < (m + 1 + 1) + (∑ j : Fin r, g j + r)} =
      (1 - (p : ℝ)) * (((1 - (p : ℝ)) ^ m * (p : ℝ)) •
        μr.real {g : Fin r → ℕ | b < (m + 1) + (∑ j : Fin r, g j + r)}) := fun m ↦ by
    have hset : {g : Fin r → ℕ | b + 1 < (m + 1 + 1) + (∑ j : Fin r, g j + r)} =
        {g : Fin r → ℕ | b < (m + 1) + (∑ j : Fin r, g j + r)} := by ext g; simp; omega
    rw [hset]; simp only [smul_eq_mul]; ring
  simp_rw [hterm_eq, tsum_mul_left]

private def runDiscoveryFrom (T : ℕ) (st₀ : DiscoveryState) :
    (k : ℕ) → (Fin k → Bool) → DiscoveryState
  | 0, _ => st₀
  | k + 1, ξ =>
    let st := runDiscoveryFrom T st₀ k (Fin.init ξ)
    if st.stage = 0 then ⟨1, false⟩
    else if 1 ≤ st.stage ∧ st.stage < T then
      if st.revealedLink = false then
        if ξ (Fin.last k) = true then ⟨st.stage, true⟩ else st
      else ⟨st.stage + 1, false⟩
    else st

private lemma runDiscoveryFrom_succ_head (T k : ℕ) (st₀ : DiscoveryState)
    (b : Bool) (ξ : Fin k → Bool) :
    runDiscoveryFrom T st₀ (k + 1) (Fin.cons (α := fun _ : Fin (k + 1) ↦ Bool) b ξ) =
      runDiscoveryFrom T
        (if st₀.stage = 0 then ⟨1, false⟩
         else if 1 ≤ st₀.stage ∧ st₀.stage < T then
           if st₀.revealedLink = false then
             if b = true then ⟨st₀.stage, true⟩ else st₀
           else ⟨st₀.stage + 1, false⟩
         else st₀) k ξ := by
  have hstep (st : DiscoveryState) (r : ℕ) (η : Fin (r + 1) → Bool) :
      runDiscoveryFrom T st (r + 1) η =
        let st' := runDiscoveryFrom T st r (Fin.init η)
        if st'.stage = 0 then ⟨1, false⟩
        else if 1 ≤ st'.stage ∧ st'.stage < T then
          if st'.revealedLink = false then
            if η (Fin.last r) = true then ⟨st'.stage, true⟩ else st'
          else ⟨st'.stage + 1, false⟩
        else st' := rfl
  induction k with
  | zero => rfl
  | succ m ih =>
    have hinit : Fin.init (Fin.cons (α := fun _ : Fin (m + 2) ↦ Bool) b ξ) =
        Fin.cons (α := fun _ : Fin (m + 1) ↦ Bool) b (Fin.init ξ) := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp [Fin.init]
    have hlast : (Fin.cons (α := fun _ : Fin (m + 2) ↦ Bool) b ξ) (Fin.last (m + 1)) =
        ξ (Fin.last m) := rfl
    rw [hstep st₀ (m + 1), hinit, ih (Fin.init ξ), hlast, ← hstep _ m]

private def remSuccesses (T : ℕ) (st : DiscoveryState) : ℕ :=
  if st.stage = 0 then T - 1
  else if st.revealedLink = true then T - (st.stage + 1)
  else T - st.stage

private def remOverhead (T : ℕ) (st : DiscoveryState) : ℕ :=
  if st.stage = 0 then T else T - st.stage

private lemma measureReal_le_one_of_prob {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

private lemma failProb_le_geomSumTail (T : ℕ) (p : unitInterval) (hp0 : p ≠ 0) :
    ∀ (k : ℕ) (st : DiscoveryState),
      st.stage ≤ T →
      (Measure.pi fun _ : Fin k ↦ ProbabilityTheory.bernoulliMeasure true false p).real
          {ξ : Fin k → Bool | (runDiscoveryFrom T st k ξ).stage < T} ≤
        if remOverhead T st ≤ k then
          geomSumTail p (remSuccesses T st) (k - remOverhead T st)
        else 1 := by
  let ν := ProbabilityTheory.bernoulliMeasure true false p
  intro k
  induction k with
  | zero =>
    intro st _
    by_cases hlt : st.stage < T
    · have hnot : ¬ (remOverhead T st ≤ 0) := by dsimp [remOverhead]; split_ifs <;> omega
      rw [ite_eq_right hnot]; exact measureReal_le_one_of_prob _ _
    · have hemp : {ξ : Fin 0 → Bool | (runDiscoveryFrom T st 0 ξ).stage < T} = ∅ := by
        ext ξ; simp [runDiscoveryFrom, hlt]
      rw [hemp, measureReal_empty]
      split_ifs <;> [exact measureReal_nonneg; exact zero_le_one]
  | succ m ih =>
    intro st hst
    let S : Set (Fin (m + 1) → Bool) := {ξ | (runDiscoveryFrom T st (m + 1) ξ).stage < T}
    let stT : DiscoveryState :=
      if st.stage = 0 then ⟨1, false⟩
      else if 1 ≤ st.stage ∧ st.stage < T then
        if st.revealedLink = false then ⟨st.stage, true⟩ else ⟨st.stage + 1, false⟩
      else st
    let stF : DiscoveryState :=
      if st.stage = 0 then ⟨1, false⟩
      else if 1 ≤ st.stage ∧ st.stage < T then
        if st.revealedLink = false then st else ⟨st.stage + 1, false⟩
      else st
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Bool) 0).symm
    have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν) 0).symm
    let S' : Set (Bool × (Fin m → Bool)) :=
      {q | (runDiscoveryFrom T st (m + 1) (e q)).stage < T}
    have hpre : e ⁻¹' S = S' := rfl
    have hstep_prob : (Measure.pi fun _ : Fin (m + 1) ↦ ν).real S =
        (p : ℝ) * (Measure.pi fun _ : Fin m ↦ ν).real {ξ | (runDiscoveryFrom T stT m ξ).stage < T} +
        (1 - (p : ℝ)) *
          (Measure.pi fun _ : Fin m ↦ ν).real {ξ | (runDiscoveryFrom T stF m ξ).stage < T} := by
      have hmeas_S : MeasurableSet S := (Set.toFinite S).measurableSet
      have hmeas_S' : MeasurableSet S' := (Set.toFinite S').measurableSet
      have h1 : (Measure.pi fun _ : Fin (m + 1) ↦ ν).real S =
          (ν.prod (Measure.pi fun _ : Fin m ↦ ν)).real S' := by
        rw [← hmp.map_eq, measureReal_def, Measure.map_apply hmp.measurable hmeas_S, hpre]; rfl
      have hprod_eval : (ν.prod (Measure.pi fun _ : Fin m ↦ ν)).real S' =
          (p : ℝ) * (Measure.pi fun _ : Fin m ↦ ν).real {ξ | (true, ξ) ∈ S'} +
          (1 - (p : ℝ)) * (Measure.pi fun _ : Fin m ↦ ν).real {ξ | (false, ξ) ∈ S'} := by
        have h1' : (ν.prod (Measure.pi fun _ : Fin m ↦ ν)).real S' =
            ∫ x, S'.indicator (fun _ ↦ (1 : ℝ)) x ∂(ν.prod (Measure.pi fun _ : Fin m ↦ ν)) :=
          (integral_indicator_one hmeas_S').symm
        have hslice (b : Bool) : (∫ x, S'.indicator (fun _ ↦ (1 : ℝ)) (b, x)
            ∂(Measure.pi fun _ : Fin m ↦ ν)) =
            (Measure.pi fun _ : Fin m ↦ ν).real {ξ | (b, ξ) ∈ S'} := by
          rw [← integral_indicator_one (Set.toFinite _).measurableSet]; rfl
        rw [h1', integral_prod _ ((integrable_const (1 : ℝ)).indicator hmeas_S'),
          ProbabilityTheory.integral_bernoulliMeasure, hslice true, hslice false]; rfl
      have hcons (b : Bool) (ξ : Fin m → Bool) :
          e (b, ξ) = Fin.cons (α := fun _ : Fin (m + 1) ↦ Bool) b ξ := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp [e]
      have hT_slice : {ξ : Fin m → Bool | (true, ξ) ∈ S'} =
          {ξ | (runDiscoveryFrom T stT m ξ).stage < T} := by
        ext ξ; simp [S', stT, hcons, runDiscoveryFrom_succ_head]
      have hF_slice : {ξ : Fin m → Bool | (false, ξ) ∈ S'} =
          {ξ | (runDiscoveryFrom T stF m ξ).stage < T} := by
        ext ξ; simp [S', stF, hcons, runDiscoveryFrom_succ_head]
      rw [h1, hprod_eval, hT_slice, hF_slice]
    have hconv_le_one (a b : ℝ) (ha : a ≤ 1) (hb : b ≤ 1) :
        (p : ℝ) * a + (1 - (p : ℝ)) * b ≤ 1 := by
      have hp_nn : 0 ≤ (p : ℝ) := p.2.1; have hp1 : 0 ≤ 1 - (p : ℝ) := by grind
      linarith [mul_le_mul_of_nonneg_left ha hp_nn, mul_le_mul_of_nonneg_left hb hp1]
    have hring (x : ℝ) : (p : ℝ) * x + (1 - (p : ℝ)) * x = x := by ring
    by_cases h0 : st.stage = 0
    · rw [hstep_prob, show stT = ⟨1, false⟩ by simp [stT, h0],
        show stF = ⟨1, false⟩ by simp [stF, h0], hring,
        show remOverhead T st = T by simp [remOverhead, h0],
        show remSuccesses T st = T - 1 by simp [remSuccesses, h0]]
      by_cases hmT : T ≤ m + 1
      · rcases eq_or_ne T 0 with rfl | hT0
        · rw [show {ξ : Fin m → Bool | (runDiscoveryFrom 0 ⟨1, false⟩ m ξ).stage < 0} = ∅ by
            ext ξ; simp, measureReal_empty, ite_eq_left (Nat.zero_le _)]
          exact measureReal_nonneg
        · have ih1 := ih ⟨1, false⟩ (by dsimp; omega)
          rw [show remOverhead T ⟨1, false⟩ = T - 1 by simp [remOverhead],
            show remSuccesses T ⟨1, false⟩ = T - 1 by simp [remSuccesses],
            ite_eq_left (by omega)] at ih1
          rw [ite_eq_left hmT, show m + 1 - T = m - (T - 1) by omega]; exact ih1
      · rw [ite_eq_right hmT]; exact measureReal_le_one_of_prob _ _
    · by_cases hlt : st.stage < T
      · by_cases hrev : st.revealedLink = false
        · have hov : remOverhead T st = T - st.stage := by simp [remOverhead, h0]
          have hovT : remOverhead T ⟨st.stage, true⟩ = T - st.stage := by simp [remOverhead, h0]
          have hsuc : remSuccesses T st = T - st.stage := by simp [remSuccesses, h0, hrev]
          have hsucT : remSuccesses T ⟨st.stage, true⟩ = T - (st.stage + 1) := by
            simp [remSuccesses, h0]
          rw [hstep_prob, show stT = ⟨st.stage, true⟩ by simp [stT, h0, hlt, hrev],
            show stF = st by simp [stF, h0, hlt, hrev], hov]
          by_cases hm_ov : T - st.stage ≤ m + 1
          · rw [ite_eq_left hm_ov, hsuc]
            rcases eq_or_lt_of_le hm_ov with heq | hstrict
            · rw [show m + 1 - (T - st.stage) = 0 by omega,
                show T - st.stage = (T - st.stage - 1) + 1 by omega, geomSumTail_zero_right]
              exact hconv_le_one _ _
                (measureReal_le_one_of_prob _ _) (measureReal_le_one_of_prob _ _)
            · have ihT := ih ⟨st.stage, true⟩ (by dsimp; omega)
              have ihF := ih st hst
              rw [hovT, hsucT, ite_eq_left (by omega)] at ihT
              rw [hov, hsuc, ite_eq_left (by omega)] at ihF
              have hsucc_eq : T - st.stage = (T - (st.stage + 1)) + 1 := by omega
              rw [show m + 1 - (T - st.stage) = (m - (T - st.stage)) + 1 by omega,
                hsucc_eq, geomSumTail_succ_succ p hp0]
              have hT' : (Measure.pi fun _ : Fin m ↦ ν).real
                  {ξ | (runDiscoveryFrom T ⟨st.stage, true⟩ m ξ).stage < T} ≤
                  geomSumTail p (T - (st.stage + 1)) (m - (T - (st.stage + 1) + 1)) := by
                simpa [hsucc_eq] using ihT
              have hF' : (Measure.pi fun _ : Fin m ↦ ν).real
                  {ξ | (runDiscoveryFrom T st m ξ).stage < T} ≤
                  geomSumTail p ((T - (st.stage + 1)) + 1) (m - (T - (st.stage + 1) + 1)) := by
                simpa [hsucc_eq] using ihF
              have hp_nn : 0 ≤ (p : ℝ) := p.2.1; have hp1 : 0 ≤ 1 - (p : ℝ) := by grind
              nlinarith
          · rw [ite_eq_right hm_ov]
            exact hconv_le_one _ _ (measureReal_le_one_of_prob _ _) (measureReal_le_one_of_prob _ _)
        · have hrev_true : st.revealedLink = true := Bool.eq_true_of_not_eq_false hrev
          rw [hstep_prob, show stT = ⟨st.stage + 1, false⟩ by simp [stT, h0, hlt, hrev],
            show stF = ⟨st.stage + 1, false⟩ by simp [stF, h0, hlt, hrev], hring,
            show remOverhead T st = T - st.stage by simp [remOverhead, h0],
            show remSuccesses T st = T - (st.stage + 1) by simp [remSuccesses, h0, hrev_true]]
          by_cases hm_ov : T - st.stage ≤ m + 1
          · have ih1 := ih ⟨st.stage + 1, false⟩ (by dsimp; omega)
            rw [show remOverhead T ⟨st.stage + 1, false⟩ = T - (st.stage + 1) by
                  simp [remOverhead, Nat.add_eq_zero_iff],
              show remSuccesses T ⟨st.stage + 1, false⟩ = T - (st.stage + 1) by
                  simp [remSuccesses, Nat.add_eq_zero_iff],
              ite_eq_left (by omega)] at ih1
            rw [ite_eq_left hm_ov, show m + 1 - (T - st.stage) = m - (T - (st.stage + 1)) by omega]
            exact ih1
          · rw [ite_eq_right hm_ov]; exact measureReal_le_one_of_prob _ _
      · rw [hstep_prob, show stT = st by simp [stT, h0, hlt], show stF = st by simp [stF, h0, hlt]]
        have hemp : ∀ r (ξ : Fin r → Bool), ¬ ((runDiscoveryFrom T st r ξ).stage < T) := by
          intro r; induction r with
          | zero => intro ξ; dsimp [runDiscoveryFrom]; omega
          | succ r ihr =>
            intro ξ; dsimp [runDiscoveryFrom]; have hge := ihr (Fin.init ξ); split_ifs <;> omega
        rw [show {ξ : Fin m → Bool | (runDiscoveryFrom T st m ξ).stage < T} = ∅ by
            ext ξ; simp [hemp m ξ],
          measureReal_empty, show remOverhead T st = 0 by simp [remOverhead, h0]; omega,
          ite_eq_left (Nat.zero_le _)]
        have htail_nn : 0 ≤ geomSumTail p (remSuccesses T st) (m + 1 - 0) := measureReal_nonneg
        linarith

private lemma integral_geometricMeasure_add_one (p : unitInterval) (hp0 : p ≠ 0) :
    (∫ n : ℕ, ((n : ℝ) + 1) ∂(ProbabilityTheory.geometricMeasure p)) = (p : ℝ)⁻¹ := by
  have hp_pos : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (Subtype.coe_ne_coe.mpr hp0).symm
  have hr_nn : 0 ≤ 1 - (p : ℝ) := by grind
  have hr_lt : 1 - (p : ℝ) < 1 := by grind
  have hnorm : ‖1 - (p : ℝ)‖ < 1 := by rw [Real.norm_of_nonneg hr_nn]; exact hr_lt
  rw [ProbabilityTheory.integral_geometricMeasure hp0]
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_right (p : ℝ)
  have h2 := (hasSum_geometric_of_lt_one hr_nn hr_lt).mul_right (p : ℝ)
  have hsum : HasSum (fun n : ℕ ↦ ((1 - (p : ℝ)) ^ n * (p : ℝ)) • ((n : ℝ) + 1))
      (((1 - (p : ℝ)) / (1 - (1 - (p : ℝ))) ^ 2) * (p : ℝ) +
        (1 - (1 - (p : ℝ)))⁻¹ * (p : ℝ)) := by
    convert h1.add h2 using 1; ext n; simp [smul_eq_mul]; ring
  rw [hsum.tsum_eq]
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hsub : 1 - (1 - (p : ℝ)) = (p : ℝ) := by ring
  rw [hsub]; field_simp; ring

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Expected primal gradient norm bound for `discoveryAlg` at budget `N = discoveryBudget L μ Δ
ε σ`: `𝔼[‖∇Φ(x̂^N)‖] ≤ ε`. -/
theorem discoveryAlg_expectedGradNorm_le {L μ Δ ε σ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hΔ : 0 < Δ) (hε : 0 < ε)
    (hκ : C_const ≤ L / μ) (hε_dom : ε ^ 2 ≤ L * Δ / (96 * C_const)) :
    expectedGradNorm (hardOracle L μ Δ ε σ)
        (discoveryAlg L μ Δ ε hL hμ hε (discoveryBudget L μ Δ ε σ)) ≤
      ENNReal.ofReal ε := by
  let T := T_inst L Δ ε; let p := revealProbUnit L μ ε σ
  let m := discoveryMeanCalls L μ Δ ε σ; let N := discoveryBudget L μ Δ ε σ
  let O := hardOracle L μ Δ ε σ; let A := discoveryAlg L μ Δ ε hL hμ hε N
  let μ_traj := trajMeasure O A
  have hT2 : 2 ≤ T := two_le_T_inst hε hε_dom
  have hT_ge2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
  have hp_pos : 0 < (p : ℝ) := by have := hΔ.le; exact revealProb_pos hL hμ hε σ
  have hp0 : p ≠ 0 := Subtype.coe_ne_coe.mp hp_pos.ne'
  have hT_le_m : (T : ℝ) ≤ m := by
    change (T : ℝ) ≤ (T : ℝ) + ((T : ℝ) - 1) / (p : ℝ)
    have : 0 ≤ ((T : ℝ) - 1) / (p : ℝ) := div_nonneg (by linarith) hp_pos.le; linarith
  have hm_pos : 0 < m := by linarith
  have hN_ge : 8 * m ≤ (N : ℝ) := Nat.le_ceil _
  have hN_pos : 0 < N := Nat.cast_pos.mp (by linarith : (0 : ℝ) < (N : ℝ))
  have hT_le_N : T ≤ N := by exact_mod_cast (by linarith : (T : ℝ) ≤ (N : ℝ))
  let E : Set (A.Ω₀ × (Fin N → O.Ξ)) := {ω | T ≤ (runDiscoveryChain T N ω.2).stage}
  have hE_meas : MeasurableSet E := measurable_snd
    (Set.toFinite (s := {ξ : Fin N → Bool | T ≤ (runDiscoveryChain T N ξ).stage})).measurableSet
  have htraj_eq (ω : A.Ω₀ × (Fin N → O.Ξ)) :
      runTrajPrefix (hardOracle L μ Δ ε σ) (discoveryAlg L μ Δ ε hL hμ hε N) N le_rfl
        ((() : (discoveryAlg L μ Δ ε hL hμ hε N).Ω₀), fun s ↦ toOracleXi L μ Δ ε σ (ω.2 s)) =
        runTraj O A ω := congrArg (runTrajPrefix O A N le_rfl) (by ext <;> rfl)
  have h_out_E : ∀ ω ∈ E, trajOutput O A ω = terminalPoint L Δ ε := by
    intro ω hω
    obtain ⟨hst_eq, _, hsuppX, _⟩ := discoveryAlg_traj_invariant (σ := σ) hL hμ hε hT2 ω.2 N le_rfl
    rw [htraj_eq ω] at hst_eq hsuppX
    have hst_ge : T ≤ (discoveryStateAt T N (runTraj O A ω)).stage := by rw [hst_eq]; exact hω
    have hsupp_all : ∀ i : Fin T, i ∈ ⋃ s : Fin N, vecSupp (runTraj O A ω s).1 :=
      fun i ↦ hsuppX i (lt_of_lt_of_le i.2 hst_ge)
    rw [trajOutput_def]; change discoveryOut L Δ ε N (runTraj O A ω) = terminalPoint L Δ ε
    rw [discoveryOut, ite_eq_left ⟨hst_ge, hsupp_all⟩]
  have h_out_Ec : ∀ ω ∈ Eᶜ, trajOutput O A ω = 0 := by
    intro ω hω
    obtain ⟨hst_eq, _, _, _⟩ := discoveryAlg_traj_invariant (σ := σ) hL hμ hε hT2 ω.2 N le_rfl
    rw [htraj_eq ω] at hst_eq
    have hst_lt : ¬ (T ≤ (discoveryStateAt T N (runTraj O A ω)).stage) := by rw [hst_eq]; exact hω
    rw [trajOutput_def]; change discoveryOut L Δ ε N (runTraj O A ω) = 0
    rw [discoveryOut, ite_eq_right (fun h ↦ hst_lt h.1)]
  have hchain_eq_from : ∀ (k : ℕ) (ξ : Fin k → Bool),
      runDiscoveryChain T k ξ = runDiscoveryFrom T ⟨0, false⟩ k ξ := by
    intro k; induction k with
    | zero => intro ξ; rfl
    | succ r ih => intro ξ; rw [runDiscoveryChain_succ]; dsimp only [runDiscoveryFrom]; rw [ih]
  have hEc_prob_le : μ_traj.real Eᶜ ≤ 1 / 8 := by
    let ν := ProbabilityTheory.bernoulliMeasure true false p
    have hproj : μ_traj.real Eᶜ =
        (Measure.pi fun _ : Fin N ↦ ν).real
          {ξ : Fin N → Bool | (runDiscoveryFrom T ⟨0, false⟩ N ξ).stage < T} := by
      let S_fail : Set (Fin N → Bool) := {ξ | (runDiscoveryFrom T ⟨0, false⟩ N ξ).stage < T}
      change ((A.μ₀.prod (Measure.pi fun _ : Fin N ↦ ν))
        {ω : A.Ω₀ × (Fin N → Bool) | ¬ (T ≤ (runDiscoveryChain T N ω.2).stage)}).toReal = _
      have hset : ({ω : A.Ω₀ × (Fin N → Bool) | ¬ (T ≤ (runDiscoveryChain T N ω.2).stage)}) =
          Prod.snd ⁻¹' S_fail := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, S_fail, hchain_eq_from, not_le]
      rw [hset, ← Measure.map_apply measurable_snd (Set.toFinite S_fail).measurableSet,
        Measure.map_snd_prod, show A.μ₀ Set.univ = 1 from measure_univ, one_smul]; rfl
    have htail := failProb_le_geomSumTail T p hp0 N ⟨0, false⟩ (Nat.zero_le T)
    rw [show remOverhead T ⟨0, false⟩ = T from rfl,
      show remSuccesses T ⟨0, false⟩ = T - 1 from rfl, ite_eq_left hT_le_N] at htail
    let γ := ProbabilityTheory.geometricMeasure p
    let μ_geom := Measure.pi fun _ : Fin (T - 1) ↦ γ
    let g : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    have hg : StronglyMeasurable g := (measurable_from_top (f := g)).stronglyMeasurable
    let S_geom : (Fin (T - 1) → ℕ) → ℝ := fun f ↦ (T : ℝ) + ∑ j : Fin (T - 1), g (f j)
    have hS_nn : ∀ f, 0 ≤ S_geom f := fun f ↦ by dsimp [S_geom, g]; positivity
    have hbase_int : Integrable g γ := by
      rw [ProbabilityTheory.integrable_geometricMeasure_iff hp0]
      have hr_nn : 0 ≤ 1 - (p : ℝ) := by grind
      have hr_lt : 1 - (p : ℝ) < 1 := by grind
      have hnorm : ‖1 - (p : ℝ)‖ < 1 := by rw [Real.norm_of_nonneg hr_nn]; exact hr_lt
      have hsum := (((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_right (p : ℝ)).add
        ((hasSum_geometric_of_lt_one hr_nn hr_lt).mul_right (p : ℝ))).summable
      refine hsum.congr fun n ↦ ?_; rw [Real.norm_of_nonneg (by positivity)]; ring
    have hterm_int (j : Fin (T - 1)) : Integrable (fun f : Fin (T - 1) → ℕ ↦ g (f j)) μ_geom := by
      have h2 := (MeasureTheory.measurePreserving_eval (fun _ : Fin (T - 1) ↦ γ) j).map_eq
      exact (integrable_map_measure (f := Function.eval j) hg.aestronglyMeasurable
        (measurable_pi_apply j).aemeasurable).mp (by rw [h2]; exact hbase_int)
    have hsum_int : Integrable (fun f : Fin (T - 1) → ℕ ↦ ∑ j, g (f j)) μ_geom :=
      integrable_finset_sum' Finset.univ fun j _ ↦ hterm_int j
    have hS_int : Integrable S_geom μ_geom := (integrable_const (T : ℝ)).add hsum_int
    have hS_integral : (∫ f, S_geom f ∂μ_geom) = m := by
      dsimp [S_geom]
      rw [integral_add (integrable_const (T : ℝ)) hsum_int, integral_const, probReal_univ,
        one_smul, integral_finset_sum' Finset.univ fun j _ ↦ hterm_int j]
      have hterm (j : Fin (T - 1)) : (∫ f : Fin (T - 1) → ℕ, g (f j) ∂μ_geom) = (p : ℝ)⁻¹ := by
        have h2 := (MeasureTheory.measurePreserving_eval (fun _ : Fin (T - 1) ↦ γ) j).map_eq
        rw [← integral_map_of_stronglyMeasurable (measurable_pi_apply j) hg, h2,
          integral_geometricMeasure_add_one p hp0]
      have hT1 : 1 ≤ T := by omega
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub hT1, Nat.cast_one]
      dsimp [m, discoveryMeanCalls]; rw [div_eq_mul_inv]; rfl
    have hsub_ge : {f : Fin (T - 1) → ℕ | N - T < ∑ j : Fin (T - 1), f j + (T - 1)} ⊆
        {f : Fin (T - 1) → ℕ | (N : ℝ) ≤ S_geom f} := by
      intro f hf; simp only [Set.mem_ofPred_eq, S_geom, g, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hf ⊢
      exact_mod_cast (by omega : N ≤ T + (∑ j : Fin (T - 1), f j + (T - 1)))
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hS_nn) hS_int (N : ℝ)
    rw [hS_integral] at hmarkov
    have htail_le : geomSumTail p (T - 1) (N - T) ≤ m / (N : ℝ) :=
      (measureReal_mono (μ := μ_geom) hsub_ge).trans
        ((le_div_iff₀' (Nat.cast_pos.mpr hN_pos)).mpr hmarkov)
    have hm_div : m / (N : ℝ) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hN_pos) (by norm_num)]; linarith
    linarith
  have hterm_E := norm_gradient_primalFun_terminalPoint_le hL hμ hε hκ hε_dom
  have hterm_0 := norm_gradient_primalFun_hardProblem_zero hL hμ hε hκ
    (Nat.le_of_succ_le (two_le_T_inst hε hε_dom))
  have hpartE :
      (∫⁻ ω in E, ENNReal.ofReal ‖∇ (primalFun (hardProblem L μ Δ ε).f
          (hardProblem L μ Δ ε).Y) (trajOutput O A ω)‖ ∂μ_traj) ≤ ENNReal.ofReal (ε / 2) :=
    calc _ ≤ ∫⁻ _ in E, ENNReal.ofReal (ε / 2) ∂μ_traj :=
          setLIntegral_mono' hE_meas fun ω hω ↦ ENNReal.ofReal_le_ofReal (by
            rw [h_out_E ω hω]; linarith [hterm_E.1, hterm_E.2])
      _ = ENNReal.ofReal (ε / 2) * μ_traj E := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (ε / 2) * 1 :=
          mul_le_mul_of_nonneg_left (prob_le_one (μ := μ_traj)) (bot_le : (0 : ℝ≥0∞) ≤ _)
      _ = ENNReal.ofReal (ε / 2) := mul_one _
  have hpartEc :
      (∫⁻ ω in Eᶜ, ENNReal.ofReal ‖∇ (primalFun (hardProblem L μ Δ ε).f
          (hardProblem L μ Δ ε).Y) (trajOutput O A ω)‖ ∂μ_traj) ≤
        ENNReal.ofReal (2 * Real.sqrt (Real.exp 1) * ε) * ENNReal.ofReal (1 / 8) := by
    rw [setLIntegral_congr_fun hE_meas.compl (fun ω hω ↦ by rw [h_out_Ec ω hω, hterm_0]),
      setLIntegral_const, ← ofReal_measureReal]
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hEc_prob_le) (bot_le : (0 : ℝ≥0∞) ≤ _)
  have hsqrt_e_lt : Real.sqrt (Real.exp 1) < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; exact Real.exp_one_lt_three.trans (by norm_num)
  change (∫⁻ ω, ENNReal.ofReal ‖∇ (primalFun (hardProblem L μ Δ ε).f
      (hardProblem L μ Δ ε).Y) (trajOutput O A ω)‖ ∂μ_traj) ≤ ENNReal.ofReal ε
  rw [← lintegral_add_compl _ hE_meas]
  refine (add_le_add hpartE hpartEc).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.sqrt_nonneg (Real.exp 1)])

end WaitingTimeAnalysis

/-! ### 4. Matching Complexity Bounds -/
section MatchingComplexity
/-- Explicit upper-bound prefactor `c_pair_upper = 1`. -/
@[expose] def c_pair_upper : ℝ := 1
private def setZeroFalse {L μ Δ ε σ : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (ξ : Fin N → (hardOracle L μ Δ ε σ).Ξ) : Fin N → (hardOracle L μ Δ ε σ).Ξ :=
  fun t ↦ if t = ⟨0, hN⟩ then false else ξ t

private lemma runTrajPrefix_update_zero_false {L μ Δ ε σ : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (A : ZeroRespectingAlg (T_inst L Δ ε) (2 * (T_inst L Δ ε - 1)) N (hardProblem L μ Δ ε).Y)
    (ω₀ : A.Ω₀) (ξ : Fin N → (hardOracle L μ Δ ε σ).Ξ) :
    ∀ (k : ℕ) (hk : k ≤ N),
      runTrajPrefix (hardOracle L μ Δ ε σ) A k hk (ω₀, setZeroFalse hN ξ) =
        runTrajPrefix (hardOracle L μ Δ ε σ) A k hk (ω₀, ξ) := by
  intro k hk
  induction k with
  | zero => funext i; exact Fin.elim0 i
  | succ m ih =>
    have ihm := ih (Nat.le_of_succ_le hk)
    let T := T_inst L Δ ε; let O := hardOracle L μ Δ ε σ; let hm := Nat.le_of_succ_le hk
    change Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin (2 * (T - 1))))
        (runTrajPrefix O A m hm (ω₀, setZeroFalse hN ξ))
        (O.eval (A.queryX ⟨m, hk⟩ ω₀ (runTrajPrefix O A m hm (ω₀, setZeroFalse hN ξ)))
          (A.queryY ⟨m, hk⟩ ω₀ (runTrajPrefix O A m hm (ω₀, setZeroFalse hN ξ)))
          (setZeroFalse hN ξ ⟨m, hk⟩)) =
      Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin (2 * (T - 1))))
        (runTrajPrefix O A m hm (ω₀, ξ))
        (O.eval (A.queryX ⟨m, hk⟩ ω₀ (runTrajPrefix O A m hm (ω₀, ξ)))
          (A.queryY ⟨m, hk⟩ ω₀ (runTrajPrefix O A m hm (ω₀, ξ))) (ξ ⟨m, hk⟩))
    rw [ihm]; congr 1
    rcases eq_or_ne m 0 with rfl | hm_pos
    · rw [A.queryX_zero hk ω₀ _]; dsimp only [O]
      ext <;> simp [hardOracle_eval_fst, hardOracle_eval_snd, concealVec_zero]
    · have hne : (⟨m, hk⟩ : Fin N) ≠ ⟨0, hN⟩ := fun h ↦ hm_pos (congrArg Fin.val h)
      rw [show setZeroFalse hN ξ ⟨m, hk⟩ = ξ ⟨m, hk⟩ from ite_eq_right hne]

private lemma integral_bernoulli_erase_zero_eq (L μ Δ ε σ : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (A : ZeroRespectingAlg (T_inst L Δ ε) (2 * (T_inst L Δ ε - 1)) N (hardProblem L μ Δ ε).Y) :
    (∫ ω : A.Ω₀ × (Fin N → (hardOracle L μ Δ ε σ).Ξ),
        (∑ t ∈ Finset.univ.erase ⟨0, hN⟩, cond (ω.2 t : Bool) (1 : ℝ) 0)
      ∂(trajMeasure (hardOracle L μ Δ ε σ) A)) =
      ((N : ℝ) - 1) * revealProb L μ ε σ := by
  let ν : Measure Bool := ProbabilityTheory.bernoulliMeasure true false (revealProbUnit L μ ε σ)
  have hmeas_term (t : Fin N) :
      Integrable (fun ω : A.Ω₀ × (Fin N → (hardOracle L μ Δ ε σ).Ξ) ↦
          cond (ω.2 t : Bool) (1 : ℝ) 0) (trajMeasure (hardOracle L μ Δ ε σ) A) :=
    Integrable.of_bound ((measurable_from_top (f := fun b : Bool ↦ cond b (1 : ℝ) 0)).comp
      ((measurable_pi_apply (a := t)).comp measurable_snd)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by cases (ω.2 t : Bool) <;> simp)
  have hterm (t : Fin N) :
      (∫ ω : A.Ω₀ × (Fin N → (hardOracle L μ Δ ε σ).Ξ), cond (ω.2 t : Bool) (1 : ℝ) 0
        ∂(trajMeasure (hardOracle L μ Δ ε σ) A)) = revealProb L μ ε σ := by
    let g : Bool → ℝ := fun b ↦ cond b (1 : ℝ) 0
    let g' : (Fin N → Bool) → ℝ := fun ξ ↦ g (ξ t)
    have hg : StronglyMeasurable g := (measurable_from_top (f := g)).stronglyMeasurable
    have hg' : StronglyMeasurable g' := hg.comp_measurable (measurable_pi_apply t)
    change (∫ ω : A.Ω₀ × (Fin N → Bool), g' ω.2 ∂(A.μ₀.prod (Measure.pi fun _ : Fin N ↦ ν))) = _
    rw [← integral_map_of_stronglyMeasurable measurable_snd hg',
      (MeasureTheory.measurePreserving_snd (μ := A.μ₀) (ν := Measure.pi fun _ : Fin N ↦ ν)).map_eq]
    dsimp only [g']
    rw [← integral_map_of_stronglyMeasurable (measurable_pi_apply t) hg,
      (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ ν) t).map_eq,
      ProbabilityTheory.integral_bernoulliMeasure]
    simp [g]; rfl
  rw [integral_finset_sum' _ fun t _ ↦ hmeas_term t]
  simp_rw [hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]

private lemma primal_grad_lower_bound_of_le_half_ratio {L μ Δ ε σ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε)
    (hκ : C_const ≤ L / μ) (hε_dom : ε ^ 2 ≤ L * Δ / (96 * C_const)) {N : ℕ}
    (hN : (N : ℝ) ≤ ((T_inst L Δ ε : ℝ) - 1) / (2 * revealProb L μ ε σ))
    (A : ZeroRespectingAlg (T_inst L Δ ε) (2 * (T_inst L Δ ε - 1)) N (hardProblem L μ Δ ε).Y) :
    ENNReal.ofReal ε < expectedGradNorm (hardOracle L μ Δ ε σ) A := by
  let P := hardProblem L μ Δ ε; let O := hardOracle L μ Δ ε σ; let T := T_inst L Δ ε
  have hT2 : 2 ≤ T := two_le_T_inst hε hε_dom; have hT1 : 1 ≤ T := by omega
  have hterm_0 := norm_gradient_primalFun_hardProblem_zero hL hμ hε hκ hT1
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.exp 1) :=
    Real.one_le_sqrt.mpr (Real.one_le_exp zero_le_one)
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have hmono : (∫⁻ _, ENNReal.ofReal (2 * ε) ∂(trajMeasure O A)) ≤ expectedGradNorm O A :=
      lintegral_mono fun _ ↦ ENNReal.ofReal_le_ofReal (by rw [trajOutput_zero, hterm_0]; nlinarith)
    have hlint_le : ENNReal.ofReal (2 * ε) ≤ expectedGradNorm O A := by simpa using hmono
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)) hlint_le
  · let μ_traj := trajMeasure O A; let t₀ : Fin N := ⟨0, hN_pos⟩
    let E : Set (A.Ω₀ × (Fin N → O.Ξ)) := {ω | T ≤ discoveredPrimalCount L μ Δ ε σ A ω N}
    have hE_meas : MeasurableSet E := by
      rw [show E = (⋂ (k : Fin T) (s : Fin N) (_ : s.1 < N) (_ : T - 1 ≤ k.1),
          {ω | (runTraj O A ω s).1 k = 0})ᶜ by
        ext ω; dsimp only [E]; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iInter]
        rw [← discoveredPrimalCount_le_iff]; omega]
      refine (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun s ↦
        MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ ?_).compl
      exact ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin T ↦ ℝ) k).measurable.comp
        (measurable_fst.comp ((measurable_pi_apply s).comp (measurable_runTraj O A))))
        (measurableSet_singleton 0)
    let S_bern : A.Ω₀ × (Fin N → O.Ξ) → ℝ :=
      fun ω ↦ ∑ t ∈ Finset.univ.erase t₀, cond (ω.2 t : Bool) (1 : ℝ) 0
    have hS_nonneg : ∀ ω, 0 ≤ S_bern ω := fun ω ↦
      Finset.sum_nonneg fun t _ ↦ by cases (ω.2 t : Bool) <;> norm_num
    have hS_int : Integrable S_bern μ_traj :=
      integrable_finset_sum' _ fun t _ ↦ Integrable.of_bound
        ((measurable_from_top (f := fun b : Bool ↦ cond b (1 : ℝ) 0)).comp
          ((measurable_pi_apply (a := t)).comp measurable_snd)).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by cases (ω.2 t : Bool) <;> simp)
    have hE_sub : E ⊆ {ω | (T : ℝ) - 1 ≤ S_bern ω} := by
      intro ω hω; let ξ' : Fin N → O.Ξ := setZeroFalse hN_pos ω.2
      have hrun_eq : runTraj O A (ω.1, ξ') = runTraj O A ω :=
        runTrajPrefix_update_zero_false hN_pos A ω.1 ω.2 N le_rfl
      have hcount_eq : discoveredPrimalCount L μ Δ ε σ A (ω.1, ξ') N =
          discoveredPrimalCount L μ Δ ε σ A ω N := Nat.le_antisymm
        (discoveredPrimalCount_le_iff.mpr fun k s hs hk ↦
          hrun_eq ▸ discoveredPrimalCount_le_iff.mp le_rfl k s hs hk)
        (discoveredPrimalCount_le_iff.mpr fun k s hs hk ↦
          hrun_eq.symm ▸ discoveredPrimalCount_le_iff.mp le_rfl k s hs hk)
      have hT_le : T ≤ 1 + ∑ t ∈ Finset.univ.erase t₀, cond (ω.2 t : Bool) (1 : ℕ) 0 := by
        have hfb := frontier_le_one_add_sum_bernoulli L μ Δ ε σ hN_pos A (ω.1, ξ')
        rw [hcount_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)] at hfb
        have h0_val : cond (ξ' t₀ : Bool) 1 0 = 0 := by
          rw [show ξ' t₀ = false from ite_eq_left rfl]; rfl
        have hrest : ∑ t ∈ Finset.univ.erase t₀, cond (ξ' t : Bool) 1 0 =
            ∑ t ∈ Finset.univ.erase t₀, cond (ω.2 t : Bool) (1 : ℕ) 0 :=
          Finset.sum_congr rfl fun t ht ↦
            congrArg (fun x : O.Ξ ↦ cond (x : Bool) 1 0) (ite_eq_right (Finset.ne_of_mem_erase ht))
        rw [h0_val, zero_add, hrest] at hfb; exact (hω : T ≤ _).trans hfb
      have hcast_sum : ((∑ t ∈ Finset.univ.erase t₀, cond (ω.2 t : Bool) (1 : ℕ) 0 : ℕ) : ℝ) =
          S_bern ω := by
        simp only [S_bern, Nat.cast_sum]
        exact Finset.sum_congr rfl fun t _ ↦ by cases (ω.2 t : Bool) <;> simp
      have h1 : (T : ℝ) ≤
          ((1 + ∑ t ∈ Finset.univ.erase t₀, cond (ω.2 t : Bool) (1 : ℕ) 0 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hT_le
      rw [Nat.cast_add, Nat.cast_one, hcast_sum] at h1; change (T : ℝ) - 1 ≤ S_bern ω; linarith
    have hT_sub_pos : (0 : ℝ) < (T : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr (by omega))
    have hmarkov : ((T : ℝ) - 1) * μ_traj.real E ≤ ((N : ℝ) - 1) * revealProb L μ ε σ := by
      have hmono := measureReal_mono (μ := μ_traj) hE_sub
      have hmk :=
        mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hS_nonneg) hS_int ((T : ℝ) - 1)
      rw [integral_bernoulli_erase_zero_eq] at hmk; nlinarith
    have hp_pos := revealProb_pos hL hμ hε σ
    have hNp_lt : ((N : ℝ) - 1) * revealProb L μ ε σ < ((T : ℝ) - 1) / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hN hp_pos.le
      have hcancel : (((T : ℝ) - 1) / (2 * revealProb L μ ε σ)) * revealProb L μ ε σ =
          ((T : ℝ) - 1) / 2 := by field_simp [hp_pos.ne']
      nlinarith
    have hE_real_lt : μ_traj.real E < 1 / 2 := lt_of_mul_lt_mul_left (by linarith) hT_sub_pos.le
    have hEc_meas : ENNReal.ofReal (1 / 2) < μ_traj Eᶜ := by
      rw [← ofReal_measureReal, probReal_compl_eq_one_sub hE_meas]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    have hgrad_Ec : ∀ ω ∈ Eᶜ, 2 * ε ≤ ‖∇ (primalFun P.f P.Y) (trajOutput O A ω)‖ := by
      intro ω hω; have hlt : discoveredPrimalCount L μ Δ ε σ A ω N < T := not_le.mp hω
      have hx0 : trajOutput O A ω ⟨T - 1, by omega⟩ = 0 :=
        trajOutput_apply_eq_zero_of_discoveredPrimalCount_le
          (k := ⟨T - 1, by omega⟩) (by dsimp; omega)
      have hu_last : |((lam_inst L ε)⁻¹ • trajOutput O A ω) ⟨T - 1, by omega⟩| < 1 := by simp [hx0]
      rw [gradient_primalFun_hardProblem_eq hL hμ hε hκ, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      nlinarith [one_lt_norm_gradient_chainF hT1 hu_last]
    calc ENNReal.ofReal ε = ENNReal.ofReal (2 * ε) * ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
      _ < ENNReal.ofReal (2 * ε) * μ_traj Eᶜ :=
          ENNReal.mul_lt_mul_right (by positivity) ENNReal.ofReal_ne_top hEc_meas
      _ = ∫⁻ _ in Eᶜ, ENNReal.ofReal (2 * ε) ∂μ_traj := by rw [setLIntegral_const]
      _ ≤ ∫⁻ ω in Eᶜ, ENNReal.ofReal ‖∇ (primalFun P.f P.Y) (trajOutput O A ω)‖ ∂μ_traj :=
          setLIntegral_mono' hE_meas.compl fun ω hω ↦ ENNReal.ofReal_le_ofReal (hgrad_Ec ω hω)
      _ ≤ expectedGradNorm O A := setLIntegral_le_lintegral _ _

/-- Finite two-sided instance-pair complexity bound:
`⌊(T - 1) / (2 p)⌋ < pairComplexity (hardProblem L μ Δ ε) (hardOracle L μ Δ ε σ) ε ≤
  discoveryBudget L μ Δ ε σ`. -/
theorem pairComplexity_hardProblem_bounds {L μ Δ ε σ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hΔ : 0 < Δ) (hε : 0 < ε) (hσ : 0 ≤ σ)
    (hκ : C_const ≤ L / μ) (hε_dom : ε ^ 2 ≤ L * Δ / (96 * C_const)) :
    (Nat.floor (((T_inst L Δ ε : ℝ) - 1) / (2 * revealProb L μ ε σ)) : ℕ∞) <
        pairComplexity (hardProblem L μ Δ ε) (hardOracle L μ Δ ε σ) ε ∧
      pairComplexity (hardProblem L μ Δ ε) (hardOracle L μ Δ ε σ) ε ≤
        (discoveryBudget L μ Δ ε σ : ℕ∞) := by
  have hT_ge2 : (2 : ℝ) ≤ (T_inst L Δ ε : ℝ) := by exact_mod_cast two_le_T_inst hε hε_dom
  have hp_pos := revealProb_pos hL hμ hε σ
  have hratio_nn : 0 ≤ ((T_inst L Δ ε : ℝ) - 1) / (2 * revealProb L μ ε σ) :=
    div_nonneg (by have := sq_nonneg σ; have := hσ; linarith) (by positivity)
  refine ⟨lt_pairComplexity_of_forall_le fun N hN A ↦ ?_,
    pairComplexity_le_of_achievable ⟨discoveryAlg L μ Δ ε hL hμ hε (discoveryBudget L μ Δ ε σ),
      discoveryAlg_expectedGradNorm_le hL hμ hΔ hε hκ hε_dom⟩⟩
  exact primal_grad_lower_bound_of_le_half_ratio hL hμ hε hκ hε_dom
    ((Nat.cast_le.mpr hN).trans (Nat.floor_le hratio_nn)) A

/-- Asymptotic two-sided rate bound `N_*(f, 𝒪; ε) = Θ(L Δ / ε^2 + κ L Δ σ^2 / ε^4)` for every `σ
≥ 0`. -/
theorem pairComplexity_hardProblem_rate {L μ Δ ε σ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hΔ : 0 < Δ) (hε : 0 < ε) (hσ : 0 ≤ σ)
    (hκ : C_const ≤ L / μ) (hε_dom : ε ^ 2 ≤ L * Δ / (96 * C_const)) :
    (Nat.floor (c_lower * (L * Δ / ε ^ 2 + (L / μ) * L * Δ * σ ^ 2 / ε ^ 4)) : ℕ∞) <
        pairComplexity (hardProblem L μ Δ ε) (hardOracle L μ Δ ε σ) ε ∧
      pairComplexity (hardProblem L μ Δ ε) (hardOracle L μ Δ ε σ) ε ≤
        (Nat.ceil (c_pair_upper *
          (L * Δ / ε ^ 2 + (L / μ) * L * Δ * σ ^ 2 / ε ^ 4)) : ℕ∞) := by
  obtain ⟨hlow, hup⟩ := pairComplexity_hardProblem_bounds hL hμ hΔ hε hσ hκ hε_dom
  have hL0_def : L0_inst L = L / C_const := rfl
  have hC_ge1 : (1 : ℝ) ≤ C_const := by change (1 : ℝ) ≤ 370; norm_num
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hT_ge2 : (2 : ℝ) ≤ (T_inst L Δ ε : ℝ) := by exact_mod_cast two_le_T_inst hε hε_dom
  have hfl : L0_inst L * Δ / (48 * ε ^ 2) < (T_inst L Δ ε : ℝ) + 1 := Nat.lt_floor_add_one _
  have hT_sub_one : L * Δ / (192 * C_const * ε ^ 2) < (T_inst L Δ ε : ℝ) - 1 := by
    have : L0_inst L * Δ / (48 * ε ^ 2) / 4 = L * Δ / (192 * C_const * ε ^ 2) := by
      rw [hL0_def]; field_simp; ring
    linarith
  have hlow_real : c_lower * (L * Δ / ε ^ 2 + (L / μ) * L * Δ * σ ^ 2 / ε ^ 4) <
      ((T_inst L Δ ε : ℝ) - 1) / (2 * revealProb L μ ε σ) := by
    rw [show ((T_inst L Δ ε : ℝ) - 1) / (2 * revealProb L μ ε σ) =
        (((T_inst L Δ ε : ℝ) - 1) / 2) * (revealProb L μ ε σ)⁻¹ by ring,
      inv_revealProb_eq hL hμ hε σ]
    have hhalf_eq : L * Δ / (384 * C_const * ε ^ 2) =
        (L * Δ / (192 * C_const * ε ^ 2)) / 2 := by ring
    have hhalf : L * Δ / (384 * C_const * ε ^ 2) < ((T_inst L Δ ε : ℝ) - 1) / 2 := by linarith
    have hprod := mul_lt_mul_of_pos_right hhalf
      (by positivity : 0 < 1 + (L / μ) * σ ^ 2 / (4 * Real.exp 2 * C_const * ε ^ 2))
    have hexpand : (L * Δ / (384 * C_const * ε ^ 2)) *
        (1 + (L / μ) * σ ^ 2 / (4 * Real.exp 2 * C_const * ε ^ 2)) =
        L * Δ / (384 * C_const * ε ^ 2) + c_lower * ((L / μ) * L * Δ * σ ^ 2 / ε ^ 4) := by
      rw [c_lower_def]; field_simp; ring
    have hfirst_le : c_lower * (L * Δ / ε ^ 2) ≤ L * Δ / (384 * C_const * ε ^ 2) := by
      rw [c_lower_def, show 1 / (1536 * Real.exp 2 * C_const ^ 2) * (L * Δ / ε ^ 2) =
        L * Δ / (1536 * Real.exp 2 * C_const ^ 2 * ε ^ 2) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg ε))
    linarith
  refine ⟨lt_of_le_of_lt (ENat.natCast_le_natCast.mpr (Nat.floor_mono hlow_real.le)) hlow, ?_⟩
  have hT_le : (T_inst L Δ ε : ℝ) ≤ L * Δ / (48 * C_const * ε ^ 2) :=
    (Nat.floor_le (by have := L0_inst_pos hL; positivity)).trans_eq (by rw [hL0_def]; field_simp)
  have hm_le : 8 * discoveryMeanCalls L μ Δ ε σ ≤
      c_pair_upper * (L * Δ / ε ^ 2 + (L / μ) * L * Δ * σ ^ 2 / ε ^ 4) := by
    dsimp [discoveryMeanCalls, c_pair_upper]; rw [div_eq_mul_inv, inv_revealProb_eq hL hμ hε σ]
    have hprod := mul_le_mul (by linarith : (T_inst L Δ ε : ℝ) - 1 ≤ L * Δ / (48 * C_const * ε ^ 2))
      (le_rfl : 1 + (L / μ) * σ ^ 2 / (4 * Real.exp 2 * C_const * ε ^ 2) ≤ _)
      (by positivity) (by positivity)
    have hexpand : (L * Δ / (48 * C_const * ε ^ 2)) *
        (1 + (L / μ) * σ ^ 2 / (4 * Real.exp 2 * C_const * ε ^ 2)) =
        L * Δ / (48 * C_const * ε ^ 2) +
          (L / μ) * L * Δ * σ ^ 2 / (192 * Real.exp 2 * C_const ^ 2 * ε ^ 4) := by field_simp; ring
    have hterm1 : 8 * (L * Δ / (48 * C_const * ε ^ 2) + L * Δ / (48 * C_const * ε ^ 2)) ≤
        L * Δ / ε ^ 2 :=
      (le_of_eq (by field_simp; ring : 8 * (L * Δ / (48 * C_const * ε ^ 2) +
        L * Δ / (48 * C_const * ε ^ 2)) = (L * Δ / ε ^ 2) / (3 * C_const))).trans
        (div_le_self (by positivity) (by linarith))
    have hterm2 : 8 * ((L / μ) * L * Δ * σ ^ 2 / (192 * Real.exp 2 * C_const ^ 2 * ε ^ 4)) ≤
        (L / μ) * L * Δ * σ ^ 2 / ε ^ 4 :=
      (le_of_eq (by field_simp; ring : 8 * ((L / μ) * L * Δ * σ ^ 2 /
        (192 * Real.exp 2 * C_const ^ 2 * ε ^ 4)) = ((L / μ) * L * Δ * σ ^ 2 / ε ^ 4) /
          (24 * Real.exp 2 * C_const ^ 2))).trans (div_le_self (by positivity) (by nlinarith))
    linarith
  exact hup.trans (ENat.natCast_le_natCast.mpr (Nat.ceil_mono hm_le))
end MatchingComplexity
end Papers.arxiv_2609_30877
end

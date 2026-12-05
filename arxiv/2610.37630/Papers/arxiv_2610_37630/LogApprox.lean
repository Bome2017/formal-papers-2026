module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wu, "Approximate Counting for Mixed
   $p$-Spin Glasses in Weak External Fields via Cluster Expansion", arXiv:2610.37630,
   https://arxiv.org/abs/2610.37630v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37630.GraphApprox
public import Papers.arxiv_2610_37630.LowerTail
public import Papers.arxiv_2610_37630.MomentConsequences

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Algorithmic Theorem (`alg:log-approx`, `thm:finite-size`) and Moment Consequences

Formalization under standard Lean axioms of Algorithm 1, Theorem 1.1
(`\label{thm:finite-size}`, `\eqref{eq:finite-size-cost}`–`\eqref{eq:finite-size-error}`), and
Remark 1.2 (`\label{rem:moment-consequences}`, `\eqref{eq:relative-counting-result}`) of Qiang Wu,
*"Approximate Counting for Mixed $p$-Spin Glasses in Weak External Fields via Cluster Expansion"*
(`arXiv:2610.37630v1`).

## Main declarations

- `Papers.arxiv_2610_37630.LogApproxReg`, `Papers.arxiv_2610_37630.logApproxEnv`,
  `Papers.arxiv_2610_37630.logApproxToGraphBase`.
- `Papers.arxiv_2610_37630.logApproxBaseAlg`, `Papers.arxiv_2610_37630.logApproxZ`,
  `Papers.arxiv_2610_37630.logApproxU`, `Papers.arxiv_2610_37630.logApproxZAlg`,
  `Papers.arxiv_2610_37630.logApproxUAlg`, `Papers.arxiv_2610_37630.logApproxAlg`.
- `Papers.arxiv_2610_37630.logApproxAlg_eval`,
  `Papers.arxiv_2610_37630.logApproxAlg_eval_seed_indep_of_isHigherOrder`,
  `Papers.arxiv_2610_37630.logApproxAlg_ops_le`.
- `Papers.arxiv_2610_37630.thm_finite_size`,
  `Papers.arxiv_2610_37630.thm_finite_size_witness`.
- `Papers.arxiv_2610_37630.rem_moment_consequences_relative_counting`,
  `Papers.arxiv_2610_37630.rem_moment_consequences_poly_confidence`,
  `Papers.arxiv_2610_37630.rem_moment_consequences_gaussian_witness`.

## Source correspondence

- `main.tex` (`arXiv:2610.37630v1`):
  - Section 1.3 (`\label{thm:finite-size}`, L133–170).
  - Section 1.4 (`\label{alg:log-approx}`, L173–216).
  - Section 5.3 (`\label{subsec:main-proofs}`, L1625–1644).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_37630

open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators

section RegistersAndAlgorithm

/-- Full register space for `logApproxAlg`, storing model parameters, $(\beta, h, \varepsilon,
\delta)$, and disorder couplings $(J_e)_{e \in \mathcal E_N}$. -/
abbrev LogApproxReg (M : MixedSpinOrders) (N : ℕ) : Type :=
  ModelParamReg M ⊕ Fin 4 ⊕ Interaction M N

/-- Canonical environment for `LogApproxReg M N` (`inl r ↦ modelParamEnv M β₀ ρ₀ r`,
`inr (inl 0) ↦ β`, `inr (inl 1) ↦ h`, `inr (inl 2) ↦ ε`, `inr (inl 3) ↦ δ`,
`inr (inr e) ↦ J e`). -/
noncomputable def logApproxEnv (M : MixedSpinOrders) (N : ℕ) (β₀ ρ₀ β h ε δ : ℝ)
    (J : Interaction M N → ℝ) : LogApproxReg M N → ℝ
  | Sum.inl r => modelParamEnv M β₀ ρ₀ r
  | Sum.inr (Sum.inl 0) => β
  | Sum.inr (Sum.inl 1) => h
  | Sum.inr (Sum.inl 2) => ε
  | Sum.inr (Sum.inl 3) => δ
  | Sum.inr (Sum.inr e) => J e

@[simp] lemma logApproxEnv_param (M : MixedSpinOrders) (N : ℕ) (β₀ ρ₀ β h ε δ : ℝ)
    (J : Interaction M N → ℝ) (r : ModelParamReg M) :
    logApproxEnv M N β₀ ρ₀ β h ε δ J (Sum.inl r) = modelParamEnv M β₀ ρ₀ r := by
  unfold logApproxEnv; rfl

@[simp] lemma logApproxEnv_beta (M : MixedSpinOrders) (N : ℕ) (β₀ ρ₀ β h ε δ : ℝ)
    (J : Interaction M N → ℝ) :
    logApproxEnv M N β₀ ρ₀ β h ε δ J (Sum.inr (Sum.inl 0)) = β := by
  unfold logApproxEnv; rfl

@[simp] lemma logApproxEnv_h (M : MixedSpinOrders) (N : ℕ) (β₀ ρ₀ β h ε δ : ℝ)
    (J : Interaction M N → ℝ) :
    logApproxEnv M N β₀ ρ₀ β h ε δ J (Sum.inr (Sum.inl 1)) = h := by
  unfold logApproxEnv; rfl

@[simp] lemma logApproxEnv_eps (M : MixedSpinOrders) (N : ℕ) (β₀ ρ₀ β h ε δ : ℝ)
    (J : Interaction M N → ℝ) :
    logApproxEnv M N β₀ ρ₀ β h ε δ J (Sum.inr (Sum.inl 2)) = ε := by
  unfold logApproxEnv; rfl

@[simp] lemma logApproxEnv_delta (M : MixedSpinOrders) (N : ℕ) (β₀ ρ₀ β h ε δ : ℝ)
    (J : Interaction M N → ℝ) :
    logApproxEnv M N β₀ ρ₀ β h ε δ J (Sum.inr (Sum.inl 3)) = δ := by
  unfold logApproxEnv; rfl

@[simp] lemma logApproxEnv_J (M : MixedSpinOrders) (N : ℕ) (β₀ ρ₀ β h ε δ : ℝ)
    (J : Interaction M N → ℝ) (e : Interaction M N) :
    logApproxEnv M N β₀ ρ₀ β h ε δ J (Sum.inr (Sum.inr e)) = J e := by
  unfold logApproxEnv; rfl

/-- Canonical embedding of `GraphApproxBaseReg M N` into `LogApproxReg M N`. -/
def logApproxToGraphBase (M : MixedSpinOrders) (N : ℕ) :
    GraphApproxBaseReg M N → LogApproxReg M N
  | Sum.inl r => Sum.inl r
  | Sum.inr (Sum.inl j) => Sum.inr (Sum.inl (j.castAdd 2))
  | Sum.inr (Sum.inr e) => Sum.inr (Sum.inr e)

@[simp] lemma logApproxToGraphBase_inl (M : MixedSpinOrders) (N : ℕ) (r : ModelParamReg M) :
    logApproxToGraphBase M N (Sum.inl r) = Sum.inl r := by
  unfold logApproxToGraphBase; rfl

@[simp] lemma logApproxToGraphBase_inr_inl (M : MixedSpinOrders) (N : ℕ) (j : Fin 2) :
    logApproxToGraphBase M N (Sum.inr (Sum.inl j)) = Sum.inr (Sum.inl (j.castAdd 2)) := by
  unfold logApproxToGraphBase; rfl

@[simp] lemma logApproxToGraphBase_inr_inr (M : MixedSpinOrders) (N : ℕ) (e : Interaction M N) :
    logApproxToGraphBase M N (Sum.inr (Sum.inr e)) = Sum.inr (Sum.inr e) := by
  unfold logApproxToGraphBase; rfl

@[simp] lemma logApproxEnv_comp_toGraphBase (M : MixedSpinOrders) (N : ℕ) (β₀ ρ₀ β h ε δ : ℝ)
    (J : Interaction M N → ℝ) :
    logApproxEnv M N β₀ ρ₀ β h ε δ J ∘ logApproxToGraphBase M N =
      graphApproxBaseEnv M N β₀ ρ₀ β h J := by
  funext x; rcases x with r | j | e
  · simp
  · fin_cases j <;> simp
  · simp

/-- Exact baseline log-normalization $L_{\mathrm{base}} = N \log(2 \cosh h) +
\sum_{e \in \mathcal E_N} \log \cosh x_e$ (Algorithm 1, line 1). -/
noncomputable def logApproxBaseAlg (M : MixedSpinOrders) (N : ℕ) :
    RealAlg (LogApproxReg M N) ℝ :=
  let vBeta := RealAlg.readInput (Sum.inr (Sum.inl 0))
  let vH := RealAlg.readInput (Sum.inr (Sum.inl 1))
  addAlg (mulAlg (RealAlg.ofNat N) (logAlg (mulAlg (RealAlg.ofNat 2) (coshAlg vH))))
    (sumFinsetAlg Finset.univ fun e : Interaction M N ↦
      logAlg (coshAlg (divAlg
        (mulAlg (mulAlg vBeta (RealAlg.readInput (Sum.inl (Sum.inr ⟨e.1.card, e.2⟩))))
          (RealAlg.readInput (Sum.inr (Sum.inr e))))
        (rpowAlg (RealAlg.ofNat N)
          (divAlg (subAlg (RealAlg.ofNat e.1.card) RealAlg.one) (RealAlg.ofNat 2))))))

/-- Target lower-tail threshold $z = (\delta / (2 C_+))^{1/s}$ (Algorithm 1, line 2). -/
noncomputable def logApproxZ (M : MixedSpinOrders) (β₀ ρ₀ δ : ℝ) : ℝ :=
  (δ / (2 * massBoundConst M β₀ ρ₀)) ^ (1 / lowerTailExp M β₀)

/-- Target mean-square error budget $u = \delta \varepsilon^2 z^2 / 8$ (Algorithm 1, line 2). -/
noncomputable def logApproxU (M : MixedSpinOrders) (β₀ ρ₀ ε δ : ℝ) : ℝ :=
  δ * ε ^ 2 * (logApproxZ M β₀ ρ₀ δ) ^ 2 / 8

/-- Step-counted computation of $z = (\delta / (2 C_+))^{1/s}$ (Algorithm 1, line 2). -/
noncomputable def logApproxZAlg (M : MixedSpinOrders) (N : ℕ) :
    RealAlg (LogApproxReg M N) ℝ :=
  let paramMap : ModelParamReg M → LogApproxReg M N := fun r ↦ Sum.inl r
  rpowAlg (divAlg (RealAlg.readInput (Sum.inr (Sum.inl 3)))
      (mulAlg (RealAlg.ofNat 2) (reindexAlg paramMap (massBoundConstAlg M))))
    (invAlg (reindexAlg paramMap (lowerTailExpAlg M)))

/-- Step-counted computation of $u = \delta \varepsilon^2 z^2 / 8$ (Algorithm 1, line 2). -/
noncomputable def logApproxUAlg (M : MixedSpinOrders) (N : ℕ) :
    RealAlg (LogApproxReg M N) ℝ :=
  (memoVal (logApproxZAlg M N)).seqBind fun vz ↦
    divAlg (mulAlg (mulAlg (RealAlg.readInput (Sum.inr (Sum.inl 3)))
      (mulAlg (RealAlg.readInput (Sum.inr (Sum.inl 2)))
        (RealAlg.readInput (Sum.inr (Sum.inl 2)))))
      (mulAlg (readVal vz) (readVal vz))) (RealAlg.ofNat 8)

/-- Algorithm 1: computes $L_{\mathrm{base}}$, selects $z$ and $u$,
runs `graphApproxWithUAlg` for $T$, and returns $L_{\mathrm{base}} + \log T$ if $T > 0$, else
returns $L_{\mathrm{base}}$. -/
noncomputable def logApproxAlg (M : MixedSpinOrders) (N : ℕ) (ξ : SKRandomSeed N) :
    RealAlg (LogApproxReg M N) ℝ :=
  (memoVal (logApproxBaseAlg M N)).seqBind fun vBase ↦
    (memoVal (graphApproxWithUAlg M N ξ (logApproxToGraphBase M N)
      (logApproxUAlg M N))).seqBind fun vT ↦
        branchPos (readVal vT)
          (addAlg (readVal vBase) (logAlg (readVal vT)))
          (readVal vBase)

@[simp] lemma logApproxBaseAlg_eval (M : MixedSpinOrders) (N : ℕ) (β₀ ρ₀ β h ε δ : ℝ)
    (J : Interaction M N → ℝ) :
    (logApproxBaseAlg M N).eval (logApproxEnv M N β₀ ρ₀ β h ε δ J) =
      (N : ℝ) * Real.log (2 * Real.cosh h) + Real.log (baseNormFactor M N β J) := by
  have hlog_prod : Real.log (baseNormFactor M N β J) =
      ∑ e : Interaction M N, Real.log (Real.cosh (scaledCoupling M N β J e)) := by
    rw [baseNormFactor_def, Real.log_prod fun e _ ↦ (Real.cosh_pos _).ne']
  rw [hlog_prod]
  simp only [logApproxBaseAlg, addAlg_eval, mulAlg_eval, RealAlg.ofNat_eval, logAlg_eval,
    coshAlg_eval, RealAlg.readInput_eval, logApproxEnv_h, sumFinsetAlg_eval, divAlg_eval,
    logApproxEnv_beta, logApproxEnv_param, modelParamEnv_coeff, logApproxEnv_J, rpowAlg_eval,
    subAlg_eval, RealAlg.one_eval, Nat.cast_ofNat, scaledCoupling_apply]

@[simp] lemma logApproxZAlg_eval (M : MixedSpinOrders) (N : ℕ) (β₀ ρ₀ β h ε δ : ℝ)
    (J : Interaction M N → ℝ) :
    (logApproxZAlg M N).eval (logApproxEnv M N β₀ ρ₀ β h ε δ J) =
      logApproxZ M β₀ ρ₀ δ := by
  have hcomp : logApproxEnv M N β₀ ρ₀ β h ε δ J ∘ (fun r : ModelParamReg M ↦ Sum.inl r) =
      modelParamEnv M β₀ ρ₀ := by
    funext r; rfl
  simp only [logApproxZAlg, rpowAlg_eval, divAlg_eval, RealAlg.readInput_eval, logApproxEnv_delta,
    mulAlg_eval, RealAlg.ofNat_eval, reindexAlg_eval, hcomp, massBoundConstAlg_eval, invAlg_eval,
    lowerTailExpAlg_eval, Nat.cast_ofNat, logApproxZ, one_div]

@[simp] lemma logApproxUAlg_eval (M : MixedSpinOrders) (N : ℕ) (β₀ ρ₀ β h ε δ : ℝ)
    (J : Interaction M N → ℝ) :
    (logApproxUAlg M N).eval (logApproxEnv M N β₀ ρ₀ β h ε δ J) =
      logApproxU M β₀ ρ₀ ε δ := by
  simp only [logApproxUAlg, RealAlg.seqBind_eval, divAlg_eval, mulAlg_eval, RealAlg.readInput_eval,
    logApproxEnv_delta, logApproxEnv_eps, readVal_eval, val_memoVal_eval, logApproxZAlg_eval,
    RealAlg.ofNat_eval, Nat.cast_ofNat, logApproxU]
  ring

@[simp] lemma logApproxAlg_eval (M : MixedSpinOrders) (N : ℕ) (ξ : SKRandomSeed N)
    (β₀ ρ₀ β h ε δ : ℝ) (J : Interaction M N → ℝ) :
    let L_base := (N : ℝ) * Real.log (2 * Real.cosh h) + Real.log (baseNormFactor M N β J)
    let T := (graphApproxWithUAlg M N ξ (logApproxToGraphBase M N)
      (logApproxUAlg M N)).eval (logApproxEnv M N β₀ ρ₀ β h ε δ J)
    (logApproxAlg M N ξ).eval (logApproxEnv M N β₀ ρ₀ β h ε δ J) =
      if 0 < T then L_base + Real.log T else L_base := by
  simp only [logApproxAlg, RealAlg.seqBind_eval, branchPos_eval, readVal_eval, val_memoVal_eval,
    addAlg_eval, logAlg_eval, logApproxBaseAlg_eval]

/-- Seed-independence of `logApproxAlg` for pure higher-order mixtures ($p_m \ge 3$). -/
theorem logApproxAlg_eval_seed_indep_of_isHigherOrder {M : MixedSpinOrders}
    (hM : M.IsHigherOrder) {N : ℕ} (β₀ ρ₀ β h ε δ : ℝ) (J : Interaction M N → ℝ)
    (ξ₁ ξ₂ : SKRandomSeed N) :
    (logApproxAlg M N ξ₁).eval (logApproxEnv M N β₀ ρ₀ β h ε δ J) =
      (logApproxAlg M N ξ₂).eval (logApproxEnv M N β₀ ρ₀ β h ε δ J) := by
  simp only [logApproxAlg_eval]
  rw [graphApproxWithUAlg_eval_seed_indep_of_isHigherOrder hM
    (logApproxToGraphBase M N) (logApproxUAlg M N) _ ξ₁ ξ₂]

private lemma logApproxZ_bounds {M : MixedSpinOrders} {β₀ ρ₀ δ : ℝ} (hβ₀ : 0 < β₀)
    (hsq : β₀ ^ 2 < secondMomentThresholdSq M) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < logApproxZ M β₀ ρ₀ δ ∧ logApproxZ M β₀ ρ₀ δ < 1 := by
  have hC3 := three_lt_massBoundConst (ρ₀ := ρ₀) hβ₀ hsq
  have hC_pos : 0 < massBoundConst M β₀ ρ₀ := by linarith
  have hs_pos := lowerTailExp_pos hβ₀ hsq
  have hq0 : 0 < δ / (2 * massBoundConst M β₀ ρ₀) := div_pos hδ0 (by positivity)
  have hq1 : δ / (2 * massBoundConst M β₀ ρ₀) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨Real.rpow_pos_of_pos hq0 _, Real.rpow_lt_one hq0.le hq1 (one_div_pos.mpr hs_pos)⟩

private lemma logApproxU_bounds {M : MixedSpinOrders} {β₀ ρ₀ ε δ : ℝ} (hβ₀ : 0 < β₀)
    (hsq : β₀ ^ 2 < secondMomentThresholdSq M) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < logApproxU M β₀ ρ₀ ε δ ∧ logApproxU M β₀ ρ₀ ε δ < 1 := by
  obtain ⟨hz0, hz1⟩ := logApproxZ_bounds (ρ₀ := ρ₀) hβ₀ hsq hδ0 hδ1
  have hε_sq : ε ^ 2 < 1 := by nlinarith
  have hz_sq : (logApproxZ M β₀ ρ₀ δ) ^ 2 < 1 := by nlinarith
  have hprod : δ * ε ^ 2 * (logApproxZ M β₀ ρ₀ δ) ^ 2 < 1 := by
    calc δ * ε ^ 2 * (logApproxZ M β₀ ρ₀ δ) ^ 2 < δ * ε ^ 2 * 1 :=
          mul_lt_mul_of_pos_left hz_sq (mul_pos hδ0 (sq_pos_of_pos hε0))
      _ = δ * ε ^ 2 := mul_one _
      _ < δ * 1 := mul_lt_mul_of_pos_left hε_sq hδ0
      _ < 1 := by linarith
  exact ⟨by dsimp [logApproxU]; positivity, by dsimp [logApproxU]; linarith⟩

private lemma massBoundConst_mul_z_rpow {M : MixedSpinOrders} {β₀ ρ₀ δ : ℝ} (hβ₀ : 0 < β₀)
    (hsq : β₀ ^ 2 < secondMomentThresholdSq M) (hδ0 : 0 < δ) :
    massBoundConst M β₀ ρ₀ * (logApproxZ M β₀ ρ₀ δ) ^ lowerTailExp M β₀ = δ / 2 := by
  have hC_pos : 0 < massBoundConst M β₀ ρ₀ :=
    by linarith [three_lt_massBoundConst (ρ₀ := ρ₀) hβ₀ hsq]
  have hs_pos := lowerTailExp_pos hβ₀ hsq
  have hq0 : 0 ≤ δ / (2 * massBoundConst M β₀ ρ₀) := div_nonneg hδ0.le (by positivity)
  rw [logApproxZ, ← Real.rpow_mul hq0, one_div_mul_cancel hs_pos.ne', Real.rpow_one]
  field_simp [hC_pos.ne']

private lemma card_interaction_real_le (M : MixedSpinOrders) {N : ℕ} (hN1 : 1 ≤ N) :
    (Fintype.card (Interaction M N) : ℝ) ≤ ((M.maxOrder : ℝ) + 1) * (N : ℝ) ^ M.maxOrder := by
  rw [card_interaction_univ]
  have hterm : ∀ p ∈ M.orders, (Nat.choose N p : ℝ) ≤ (N : ℝ) ^ M.maxOrder := fun p hp ↦ by
    have hch : Nat.choose N p ≤ N ^ p := Nat.choose_le_pow N p
    have hpow : N ^ p ≤ N ^ M.maxOrder := Nat.pow_le_pow_right hN1 (M.le_maxOrder hp)
    exact_mod_cast hch.trans hpow
  have hord : M.orders.card ≤ M.maxOrder + 1 :=
    (Finset.card_le_card (Finset.subset_iff.mpr fun _ hp ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (M.le_maxOrder hp)))).trans_eq (Finset.card_range _)
  have hsum : (∑ p ∈ M.orders, (Nat.choose N p : ℝ)) ≤
      (M.orders.card : ℝ) * (N : ℝ) ^ M.maxOrder := by
    simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hterm
  push_cast
  exact hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hord) (by positivity))

private lemma logApproxBaseAlg_ops_le (M : MixedSpinOrders) {N : ℕ} (hN1 : 1 ≤ N)
    (env : LogApproxReg M N → ℝ) :
    ((logApproxBaseAlg M N).ops env : ℝ) ≤
      (17 * ((M.maxOrder : ℝ) + 1) + 10) * (N : ℝ) ^ M.maxOrder := by
  have h1 : (logApproxBaseAlg M N).ops env ≤ 17 * Fintype.card (Interaction M N) + 10 := by
    unfold logApproxBaseAlg
    simp only [addAlg_ops, mulAlg_ops, RealAlg.ofNat_ops, logAlg_ops, coshAlg_ops,
      RealAlg.readInput_ops]
    have hs := sumFinsetAlg_ops_le (Finset.univ : Finset (Interaction M N)) (fun e ↦
      logAlg (coshAlg (divAlg (mulAlg (mulAlg (RealAlg.readInput (Sum.inr (Sum.inl 0)))
        (RealAlg.readInput (Sum.inl (Sum.inr ⟨e.1.card, e.2⟩))))
        (RealAlg.readInput (Sum.inr (Sum.inr e))))
        (rpowAlg (RealAlg.ofNat N)
          (divAlg (subAlg (RealAlg.ofNat e.1.card) RealAlg.one) (RealAlg.ofNat 2)))))) env
    simp only [Finset.card_univ, logAlg_ops, coshAlg_ops, divAlg_ops, mulAlg_ops,
      RealAlg.readInput_ops, rpowAlg_ops, RealAlg.ofNat_ops, subAlg_ops, RealAlg.one_ops,
      Finset.sum_const, smul_eq_mul] at hs
    omega
  have hr : ((logApproxBaseAlg M N).ops env : ℝ) ≤
      17 * (((M.maxOrder : ℝ) + 1) * (N : ℝ) ^ M.maxOrder) + 10 := by
    have hnat : ((logApproxBaseAlg M N).ops env : ℝ) ≤
        17 * (Fintype.card (Interaction M N) : ℝ) + 10 := by exact_mod_cast h1
    linarith [card_interaction_real_le M hN1]
  have hNP : (1 : ℝ) ≤ (N : ℝ) ^ M.maxOrder :=
    one_le_pow₀ (by exact_mod_cast hN1 : (1 : ℝ) ≤ N)
  nlinarith

private lemma logApproxUAlg_ops_le (M : MixedSpinOrders) (N : ℕ)
    (env : LogApproxReg M N → ℝ) :
    (logApproxUAlg M N).ops env ≤ 11 * M.orders.card + 115 := by
  unfold logApproxUAlg logApproxZAlg
  have hm := massBoundConstAlg_ops_le M (env ∘ fun r ↦ Sum.inl r)
  have hl := lowerTailExpAlg_ops_le M (env ∘ fun r ↦ Sum.inl r)
  simp only [RealAlg.seqBind_ops, memoVal_ops, rpowAlg_ops, divAlg_ops, RealAlg.readInput_ops,
    mulAlg_ops, RealAlg.ofNat_ops, reindexAlg_ops, invAlg_ops, readVal_ops]
  omega

/-- Model-only joint polynomial operation-count exponent for `logApproxAlg`. -/
noncomputable def logApproxCostExp (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) : ℝ :=
  max (2 * graphApproxCostExp M β₀ ρ₀)
    ((1 + 2 / lowerTailExp M β₀) * graphApproxCostExp M β₀ ρ₀)

/-- Model-only joint polynomial operation-count constant for `logApproxAlg`. -/
noncomputable def logApproxCostConst (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) : ℝ :=
  let E := graphApproxCostExp M β₀ ρ₀
  let s := lowerTailExp M β₀
  let C_graph := graphApproxCostConst M β₀ ρ₀
  let C_u := (8 * (2 * massBoundConst M β₀ ρ₀) ^ (2 / s)) ^ E
  17 * ((M.maxOrder : ℝ) + 1) + 11 * ((M.maxOrder : ℝ) + 1) + 135 + C_graph * C_u

lemma logApproxCostExp_pos {M : MixedSpinOrders} {β₀ ρ₀ : ℝ} (hβ₀ : 0 < β₀)
    (hsq : β₀ ^ 2 < secondMomentThresholdSq M) :
    0 < logApproxCostExp M β₀ ρ₀ := by
  have hE := graphApproxCostExp_pos M β₀ ρ₀
  have _ := lowerTailExp_pos hβ₀ hsq
  exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

lemma logApproxCostConst_pos {M : MixedSpinOrders} {β₀ ρ₀ : ℝ} (hβ₀ : 0 < β₀)
    (hsq : β₀ ^ 2 < secondMomentThresholdSq M) :
    0 < logApproxCostConst M β₀ ρ₀ := by
  have hC := (three_lt_massBoundConst (ρ₀ := ρ₀) hβ₀ hsq).le
  have hs := (lowerTailExp_pos hβ₀ hsq).le
  have hG := (graphApproxCostConst_pos M β₀ ρ₀).le
  unfold logApproxCostConst; positivity

/-- Joint polynomial operation-count bound $C N^C \varepsilon^{-C} \delta^{-C}$ for `logApproxAlg`
across all finite inputs $J$ and internal random seeds $\xi$. -/
theorem logApproxAlg_ops_le {M : MixedSpinOrders} (hM : M.IsSKOrHigherOrder) (N : ℕ)
    (ξ : SKRandomSeed N) {β₀ ρ₀ β h ε δ : ℝ} (hr : InWeakFieldRegime M β₀ ρ₀ N β h)
    (hN : M.maxOrder ≤ N) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (J : Interaction M N → ℝ) :
    let C := max (logApproxCostConst M β₀ ρ₀) (logApproxCostExp M β₀ ρ₀)
    ((logApproxAlg M N ξ).ops (logApproxEnv M N β₀ ρ₀ β h ε δ J) : ℝ) ≤
      C * (N : ℝ) ^ C * ε ^ (-C) * δ ^ (-C) := by
  intro C
  have hβ₀ := hr.beta0_pos; have hsq := hr.beta0_sq_lt
  have hC_pos : 0 < massBoundConst M β₀ ρ₀ :=
    by linarith [three_lt_massBoundConst (ρ₀ := ρ₀) hβ₀ hsq]
  have hs_pos := lowerTailExp_pos hβ₀ hsq
  have hE_pos := graphApproxCostExp_pos M β₀ ρ₀
  have hN1 : 1 ≤ N := by have := M.two_le_maxOrder; omega
  have hNr1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set E := graphApproxCostExp M β₀ ρ₀
  set s := lowerTailExp M β₀
  set env := logApproxEnv M N β₀ ρ₀ β h ε δ J
  obtain ⟨hu0, hu1⟩ := logApproxU_bounds (ρ₀ := ρ₀) hβ₀ hsq hε0 hε1 hδ0 hδ1
  have hu_eval : (logApproxUAlg M N).eval env = logApproxU M β₀ ρ₀ ε δ :=
    logApproxUAlg_eval M N β₀ ρ₀ β h ε δ J
  have hgraph := graphApproxWithUAlg_ops_le hM ξ hr hN J (logApproxToGraphBase M N)
    (logApproxUAlg M N) env (logApproxEnv_comp_toGraphBase M N β₀ ρ₀ β h ε δ J)
    (hu_eval ▸ hu0) (hu_eval ▸ hu1)
  rw [hu_eval] at hgraph
  have hbase := logApproxBaseAlg_ops_le M hN1 env
  have hu_ops : ((logApproxUAlg M N).ops env : ℝ) ≤ 11 * ((M.maxOrder : ℝ) + 1) + 115 := by
    have h1 : ((logApproxUAlg M N).ops env : ℝ) ≤ 11 * (M.orders.card : ℝ) + 115 :=
      by exact_mod_cast logApproxUAlg_ops_le M N env
    have hord : M.orders.card ≤ M.maxOrder + 1 :=
      (Finset.card_le_card (Finset.subset_iff.mpr fun _ hp ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (M.le_maxOrder hp)))).trans_eq
        (Finset.card_range _)
    have hord_r : (M.orders.card : ℝ) ≤ (M.maxOrder : ℝ) + 1 := by exact_mod_cast hord
    linarith
  have houter : (logApproxAlg M N ξ).ops env ≤ (logApproxBaseAlg M N).ops env +
      (graphApproxWithUAlg M N ξ (logApproxToGraphBase M N) (logApproxUAlg M N)).ops env + 10 := by
    unfold logApproxAlg
    simp only [RealAlg.seqBind_ops, memoVal_ops]
    have hb := branchPos_ops_le (ι := LogApproxReg M N)
      (readVal ((memoVal (graphApproxWithUAlg M N ξ (logApproxToGraphBase M N)
        (logApproxUAlg M N))).eval env))
      (addAlg (readVal ((memoVal (logApproxBaseAlg M N)).eval env))
        (logAlg (readVal ((memoVal (graphApproxWithUAlg M N ξ (logApproxToGraphBase M N)
          (logApproxUAlg M N))).eval env))))
      (readVal ((memoVal (logApproxBaseAlg M N)).eval env)) env
    simp only [readVal_ops, addAlg_ops, logAlg_ops] at hb
    omega
  have hPE : (M.maxOrder : ℝ) ≤ E := by
    rw [show E = graphApproxCostExp M β₀ ρ₀ from rfl, graphApproxCostExp_def]
    exact le_trans (by linarith) ((le_max_left _ (7 : ℝ)).trans (le_max_left _ _))
  have hEC : E ≤ C := le_trans (le_trans (le_mul_of_one_le_left hE_pos.le
    (by norm_num : (1 : ℝ) ≤ 2)) (le_max_left _ _)) (le_max_right _ _)
  have hNC : (N : ℝ) ^ E ≤ (N : ℝ) ^ C := Real.rpow_le_rpow_of_exponent_le hNr1 hEC
  have hNP_C : (N : ℝ) ^ M.maxOrder ≤ (N : ℝ) ^ C := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hNr1 (hPE.trans hEC)
  have hu_rpow : (logApproxU M β₀ ρ₀ ε δ) ^ (-E) =
      (8 * (2 * massBoundConst M β₀ ρ₀) ^ (2 / s)) ^ E *
        ε ^ (-2 * E) * δ ^ (-(1 + 2 / s) * E) := by
    have hz_sq : (logApproxZ M β₀ ρ₀ δ) ^ 2 =
        δ ^ (2 / s) / (2 * massBoundConst M β₀ ρ₀) ^ (2 / s) := by
      rw [logApproxZ, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hδ0.le (by positivity)),
        Real.div_rpow hδ0.le (by positivity), Nat.cast_ofNat, one_div_mul_eq_div]
    have hu_eq : logApproxU M β₀ ρ₀ ε δ =
        (δ ^ (1 + 2 / s) * ε ^ 2) / (8 * (2 * massBoundConst M β₀ ρ₀) ^ (2 / s)) := by
      rw [logApproxU, hz_sq, Real.rpow_add hδ0, Real.rpow_one]; ring
    have hu_inv : (logApproxU M β₀ ρ₀ ε δ)⁻¹ =
        (8 * (2 * massBoundConst M β₀ ρ₀) ^ (2 / s)) * ε ^ (-2 : ℝ) * δ ^ (-(1 + 2 / s)) := by
      rw [hu_eq, inv_div, Real.rpow_neg hε0.le, Real.rpow_neg hδ0.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [Real.rpow_neg hu0.le, ← Real.inv_rpow hu0.le, hu_inv,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hδ0.le _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hε0.le _),
      ← Real.rpow_mul hε0.le, ← Real.rpow_mul hδ0.le]
  have hε2_le : ε ^ (-2 * E) ≤ ε ^ (-C) := by
    have hle : -C ≤ -2 * E := by
      have h1 : 2 * E ≤ logApproxCostExp M β₀ ρ₀ := le_max_left _ _
      have h2 : logApproxCostExp M β₀ ρ₀ ≤ C := le_max_right _ _
      linarith
    exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le hle
  have hδs_le : δ ^ (-(1 + 2 / s) * E) ≤ δ ^ (-C) := by
    have hle : -C ≤ -(1 + 2 / s) * E := by
      have h1 : (1 + 2 / s) * E ≤ logApproxCostExp M β₀ ρ₀ := le_max_right _ _
      have h2 : logApproxCostExp M β₀ ρ₀ ≤ C := le_max_right _ _
      linarith
    exact Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1.le hle
  have h1_le_C : (1 : ℝ) ≤ (N : ℝ) ^ C * ε ^ (-C) * δ ^ (-C) := by
    have hC_nn : 0 ≤ C := (logApproxCostConst_pos (ρ₀ := ρ₀) hβ₀ hsq).le.trans (le_max_left _ _)
    have hN_one : 1 ≤ (N : ℝ) ^ C := Real.one_le_rpow hNr1 hC_nn
    have hε_one : 1 ≤ ε ^ (-C) := by
      rw [Real.rpow_neg hε0.le, ← Real.inv_rpow hε0.le]
      exact Real.one_le_rpow ((one_le_inv₀ hε0).mpr hε1.le) hC_nn
    have hδ_one : 1 ≤ δ ^ (-C) := by
      rw [Real.rpow_neg hδ0.le, ← Real.inv_rpow hδ0.le]
      exact Real.one_le_rpow ((one_le_inv₀ hδ0).mpr hδ1.le) hC_nn
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN_one hε_one) hδ_one
  have hmain_term : graphApproxCostConst M β₀ ρ₀ * (N : ℝ) ^ E * (logApproxU M β₀ ρ₀ ε δ) ^ (-E) ≤
      (graphApproxCostConst M β₀ ρ₀ * (8 * (2 * massBoundConst M β₀ ρ₀) ^ (2 / s)) ^ E) *
        ((N : ℝ) ^ C * ε ^ (-C) * δ ^ (-C)) := by
    rw [hu_rpow]
    have hNr0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hm1 := mul_le_mul hNC hε2_le (Real.rpow_nonneg hε0.le _) (Real.rpow_nonneg hNr0 _)
    have hm2 := mul_le_mul hm1 hδs_le (Real.rpow_nonneg hδ0.le _)
      (mul_nonneg (Real.rpow_nonneg hNr0 _) (Real.rpow_nonneg hε0.le _))
    have hc0 : 0 ≤ graphApproxCostConst M β₀ ρ₀ *
        (8 * (2 * massBoundConst M β₀ ρ₀) ^ (2 / s)) ^ E :=
      mul_nonneg (graphApproxCostConst_pos M β₀ ρ₀).le (Real.rpow_nonneg (by positivity) _)
    calc graphApproxCostConst M β₀ ρ₀ * (N : ℝ) ^ E *
          ((8 * (2 * massBoundConst M β₀ ρ₀) ^ (2 / s)) ^ E *
            ε ^ (-2 * E) * δ ^ (-(1 + 2 / s) * E))
        = (graphApproxCostConst M β₀ ρ₀ *
            (8 * (2 * massBoundConst M β₀ ρ₀) ^ (2 / s)) ^ E) *
            ((N : ℝ) ^ E * ε ^ (-2 * E) * δ ^ (-(1 + 2 / s) * E)) := by ring
      _ ≤ (graphApproxCostConst M β₀ ρ₀ *
            (8 * (2 * massBoundConst M β₀ ρ₀) ^ (2 / s)) ^ E) *
            ((N : ℝ) ^ C * ε ^ (-C) * δ ^ (-C)) := mul_le_mul_of_nonneg_left hm2 hc0
  have hbase_term : ((logApproxBaseAlg M N).ops env : ℝ) + ((logApproxUAlg M N).ops env : ℝ) + 10 ≤
      (17 * ((M.maxOrder : ℝ) + 1) + 11 * ((M.maxOrder : ℝ) + 1) + 135) *
        ((N : ℝ) ^ C * ε ^ (-C) * δ ^ (-C)) := by
    have h1 : 11 * ((M.maxOrder : ℝ) + 1) + 125 ≤
        (11 * ((M.maxOrder : ℝ) + 1) + 125) * ((N : ℝ) ^ C * ε ^ (-C) * δ ^ (-C)) :=
      le_mul_of_one_le_right (by positivity) h1_le_C
    have h2 : (17 * ((M.maxOrder : ℝ) + 1) + 10) * (N : ℝ) ^ M.maxOrder ≤
        (17 * ((M.maxOrder : ℝ) + 1) + 10) * ((N : ℝ) ^ C * ε ^ (-C) * δ ^ (-C)) := by
      have hε_one : 1 ≤ ε ^ (-C) := by
        have hC_nn : 0 ≤ C := (logApproxCostConst_pos (ρ₀ := ρ₀) hβ₀ hsq).le.trans (le_max_left _ _)
        rw [Real.rpow_neg hε0.le, ← Real.inv_rpow hε0.le]
        exact Real.one_le_rpow ((one_le_inv₀ hε0).mpr hε1.le) hC_nn
      have hδ_one : 1 ≤ δ ^ (-C) := by
        have hC_nn : 0 ≤ C := (logApproxCostConst_pos (ρ₀ := ρ₀) hβ₀ hsq).le.trans (le_max_left _ _)
        rw [Real.rpow_neg hδ0.le, ← Real.inv_rpow hδ0.le]
        exact Real.one_le_rpow ((one_le_inv₀ hδ0).mpr hδ1.le) hC_nn
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) ^ C := Real.rpow_nonneg (Nat.cast_nonneg N) C
      have hNp : (N : ℝ) ^ M.maxOrder ≤ (N : ℝ) ^ C * ε ^ (-C) * δ ^ (-C) :=
        hNP_C.trans ((le_mul_of_one_le_right hN_nn hε_one).trans
          (le_mul_of_one_le_right (mul_nonneg hN_nn (Real.rpow_nonneg hε0.le _)) hδ_one))
      exact mul_le_mul_of_nonneg_left hNp (by positivity)
    linarith
  have hC_ge : logApproxCostConst M β₀ ρ₀ ≤ C := le_max_left _ _
  have hC_sum : logApproxCostConst M β₀ ρ₀ * ((N : ℝ) ^ C * ε ^ (-C) * δ ^ (-C)) ≤
      C * (N : ℝ) ^ C * ε ^ (-C) * δ ^ (-C) :=
    (mul_le_mul_of_nonneg_right hC_ge (by positivity)).trans_eq (by ring)
  have houter_r : ((logApproxAlg M N ξ).ops env : ℝ) ≤ ((logApproxBaseAlg M N).ops env : ℝ) +
      ((graphApproxWithUAlg M N ξ (logApproxToGraphBase M N) (logApproxUAlg M N)).ops env : ℝ) +
      10 := by exact_mod_cast houter
  have hconst_split : logApproxCostConst M β₀ ρ₀ =
      (17 * ((M.maxOrder : ℝ) + 1) + 11 * ((M.maxOrder : ℝ) + 1) + 135) +
      (graphApproxCostConst M β₀ ρ₀ * (8 * (2 * massBoundConst M β₀ ρ₀) ^ (2 / s)) ^ E) := by
    unfold logApproxCostConst; ring
  change ((graphApproxWithUAlg M N ξ (logApproxToGraphBase M N)
      (logApproxUAlg M N)).ops env : ℝ) ≤
    ((logApproxUAlg M N).ops env : ℝ) +
      graphApproxCostConst M β₀ ρ₀ * (N : ℝ) ^ E * (logApproxU M β₀ ρ₀ ε δ) ^ (-E) at hgraph
  rw [hconst_split, add_mul] at hC_sum
  linarith [houter_r, hgraph, hbase_term, hmain_term, hC_sum]

end RegistersAndAlgorithm

section MainTheoremAndWitness

private lemma measurable_clusterWeight_edgeWeight (M : MixedSpinOrders) (N : ℕ) (β h : ℝ)
    (Γ : Finset (Interaction M N)) :
    Measurable (fun y : Interaction M N → ℝ ↦ clusterWeight h (edgeWeight M N β y) Γ) := by
  have htanh : Continuous Real.tanh := by
    rw [funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'
  simp only [clusterWeight_def, clusterEdgeProd_def, edgeWeight_apply, scaledCoupling_apply]
  refine measurable_const.mul (Finset.measurable_prod Γ fun e _ ↦ ?_)
  exact (htanh.comp
    ((continuous_const.mul continuous_id).div_const _)).measurable.comp (measurable_pi_apply e)

private lemma measurable_normPartitionFn_local (M : MixedSpinOrders) (N : ℕ) (β h : ℝ) :
    Measurable (normPartitionFn M N β h) := by
  rw [funext (normPartitionFn_eq_sum_clusterWeight M N β h)]
  exact Finset.measurable_sum _ fun Γ _ ↦ measurable_clusterWeight_edgeWeight M N β h Γ

private lemma abs_clusterWeight_edgeWeight_le_one (M : MixedSpinOrders) (N : ℕ) (β h : ℝ)
    (y : Interaction M N → ℝ) (Γ : Finset (Interaction M N)) :
    |clusterWeight h (edgeWeight M N β y) Γ| ≤ 1 := by
  rw [clusterWeight_def, clusterEdgeProd_def, abs_mul, abs_pow, Finset.abs_prod]
  exact (mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _)
    (Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun e _ ↦ by
      rw [edgeWeight_apply]; exact (abs_tanh_le_abs_and_lt_one _).2.le)).trans
    (pow_le_one₀ (abs_nonneg _) (abs_tanh_le_abs_and_lt_one h).2.le)

private lemma measurable_and_bounded_graphApproxWithU_ho {M : MixedSpinOrders}
    (hM : M.IsHigherOrder) {N : ℕ} (ξ : SKRandomSeed N) {Ω : Type*} [MeasurableSpace Ω]
    {J : Ω → Interaction M N → ℝ} (hJ : ∀ e, Measurable (fun ω ↦ J ω e))
    {β₀ ρ₀ β h ε δ : ℝ} (hr : InWeakFieldRegime M β₀ ρ₀ N β h) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let T : Ω → ℝ := fun ω ↦ (graphApproxWithUAlg M N ξ (logApproxToGraphBase M N)
      (logApproxUAlg M N)).eval (logApproxEnv M N β₀ ρ₀ β h ε δ (J ω))
    Measurable T ∧ ∃ B : ℝ, ∀ ω : Ω, |T ω| ≤ B := by
  have hM' : M.IsSKOrHigherOrder := (MixedSpinOrders.isSKOrHigherOrder_iff M).mpr (Or.inr hM)
  have hJ_meas : Measurable J := measurable_pi_iff.mpr hJ
  obtain ⟨hu0, hu1⟩ := logApproxU_bounds (ρ₀ := ρ₀) hr.beta0_pos hr.beta0_sq_lt hε0 hε1 hδ0 hδ1
  set u := logApproxU M β₀ ρ₀ ε δ
  have hu_eq : ∀ ω, (logApproxUAlg M N).eval (logApproxEnv M N β₀ ρ₀ β h ε δ (J ω)) = u :=
    fun ω ↦ logApproxUAlg_eval M N β₀ ρ₀ β h ε δ (J ω)
  by_cases hex : N < cutoffMinSize M β₀ ρ₀ ∨
      u ≤ cutoffLambdaConst M β₀ ρ₀ * Real.exp (-cutoffRemainderScale M β₀ ρ₀ * (N : ℝ))
  · have hT : ∀ ω : Ω, (graphApproxWithUAlg M N ξ (logApproxToGraphBase M N)
        (logApproxUAlg M N)).eval (logApproxEnv M N β₀ ρ₀ β h ε δ (J ω)) =
        normPartitionFn M N β h (J ω) := fun ω ↦
      graphApproxWithUAlg_eval_exact hM' ξ hr.beta0_pos hr.beta0_sq_lt (J ω)
        (logApproxToGraphBase M N) (logApproxUAlg M N) _
        (logApproxEnv_comp_toGraphBase _ _ _ _ _ _ _ _ _)
        (hu_eq ω ▸ hu0) (hu_eq ω ▸ hex)
    refine ⟨?_, (Fintype.card (Finset (Interaction M N)) : ℝ), fun ω ↦ ?_⟩
    · rw [show (fun ω ↦ (graphApproxWithUAlg M N ξ (logApproxToGraphBase M N)
          (logApproxUAlg M N)).eval (logApproxEnv M N β₀ ρ₀ β h ε δ (J ω))) =
          fun ω ↦ normPartitionFn M N β h (J ω) from funext hT]
      exact (measurable_normPartitionFn_local M N β h).comp hJ_meas
    · dsimp only; rw [hT ω, normPartitionFn_eq_sum_clusterWeight]
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun Γ _ ↦
        abs_clusterWeight_edgeWeight_le_one M N β h (J ω) Γ).trans_eq (by simp))
  · push Not at hex
    rcases hex with ⟨hN₀, hu_lo⟩
    set k := selectVertexCutoff M β₀ ρ₀ N h (Real.log (cutoffLambdaConst M β₀ ρ₀ / u))
    have hT : ∀ ω : Ω, (graphApproxWithUAlg M N ξ (logApproxToGraphBase M N)
        (logApproxUAlg M N)).eval (logApproxEnv M N β₀ ρ₀ β h ε δ (J ω)) =
        higherRetainedSum M N h (edgeWeight M N β (J ω)) k := fun ω ↦ by
      have hw := graphApproxWithUAlg_eval_higherOrder hM ξ hr.beta0_pos hr.beta0_sq_lt hr.rho0_pos
        hN₀ hr.abs_h_le (J ω) (logApproxToGraphBase M N) (logApproxUAlg M N) _
        (logApproxEnv_comp_toGraphBase _ _ _ _ _ _ _ _ _) (hu_eq ω ▸ hu_lo) (hu_eq ω ▸ hu1)
      simpa only [hu_eq ω] using hw
    have hmeas : Measurable fun y : Interaction M N → ℝ ↦
        higherRetainedSum M N h (edgeWeight M N β y) k := by
      simp only [higherRetainedSum_def]
      exact Finset.measurable_sum _ fun Γ _ ↦ measurable_clusterWeight_edgeWeight M N β h Γ
    refine ⟨?_, (Fintype.card (Finset (Interaction M N)) : ℝ), fun ω ↦ ?_⟩
    · rw [show (fun ω ↦ (graphApproxWithUAlg M N ξ (logApproxToGraphBase M N)
          (logApproxUAlg M N)).eval (logApproxEnv M N β₀ ρ₀ β h ε δ (J ω))) =
          fun ω ↦ higherRetainedSum M N h (edgeWeight M N β (J ω)) k from funext hT]
      exact hmeas.comp hJ_meas
    · dsimp only; rw [hT ω, higherRetainedSum_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun Γ _ ↦
        abs_clusterWeight_edgeWeight_le_one M N β h (J ω) Γ).trans ?_)
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (Finset.univ.filter (fun Γ : Finset (Interaction M N) ↦
        (usedVertices Γ).card ≤ k)).card_le_univ

private lemma measurable_skClusterCoeff_local {M : MixedSpinOrders} {N L : ℕ} (hL : 1 ≤ L) (R : ℕ)
    (Γ : Finset (Interaction M N)) :
    Measurable (fun ξ : SKRandomSeed N ↦ skClusterCoeff hL R ξ Γ) := by
  simp_rw [skClusterCoeff_def]
  refine measurable_const.mul (Finset.measurable_sum (Finset.range R) fun n _ ↦ ?_)
  exact (Measurable.of_discrete (f := fun χ : SKColoring N (branchingVertices Γ) L ↦
    if IsColorfulGraph (branchingVertices Γ) χ Γ then
      (colorInclusionProb L (outsideUsedVertices (branchingVertices Γ) Γ).card)⁻¹ else 0)).comp
    (measurable_skSeedColoring (branchingVertices Γ) hL n)

private lemma measurable_and_bounded_graphApproxWithU_sk {M : MixedSpinOrders}
    (hM : M.IsSK) {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {J : Ω → Interaction M N → ℝ}
    (hJ : ∀ e, Measurable (fun ω ↦ J ω e)) {β₀ ρ₀ β h ε δ : ℝ}
    (hr : InWeakFieldRegime M β₀ ρ₀ N β h) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let T : Ω × SKRandomSeed N → ℝ := fun z ↦
      (graphApproxWithUAlg M N z.2 (logApproxToGraphBase M N) (logApproxUAlg M N)).eval
        (logApproxEnv M N β₀ ρ₀ β h ε δ (J z.1))
    Measurable T ∧ ∃ B : ℝ, ∀ z : Ω × SKRandomSeed N, |T z| ≤ B := by
  have hM' : M.IsSKOrHigherOrder := (MixedSpinOrders.isSKOrHigherOrder_iff M).mpr (Or.inl hM)
  have hJ_meas : Measurable J := measurable_pi_iff.mpr hJ
  obtain ⟨hu0, hu1⟩ := logApproxU_bounds (ρ₀ := ρ₀) hr.beta0_pos hr.beta0_sq_lt hε0 hε1 hδ0 hδ1
  set u := logApproxU M β₀ ρ₀ ε δ
  have hu_eq : ∀ ω, (logApproxUAlg M N).eval (logApproxEnv M N β₀ ρ₀ β h ε δ (J ω)) = u :=
    fun ω ↦ logApproxUAlg_eval M N β₀ ρ₀ β h ε δ (J ω)
  by_cases hex : N < cutoffMinSize M β₀ ρ₀ ∨
      u ≤ cutoffLambdaConst M β₀ ρ₀ * Real.exp (-cutoffRemainderScale M β₀ ρ₀ * (N : ℝ))
  · have hT : ∀ z : Ω × SKRandomSeed N, (graphApproxWithUAlg M N z.2 (logApproxToGraphBase M N)
        (logApproxUAlg M N)).eval (logApproxEnv M N β₀ ρ₀ β h ε δ (J z.1)) =
        normPartitionFn M N β h (J z.1) := fun z ↦
      graphApproxWithUAlg_eval_exact hM' z.2 hr.beta0_pos hr.beta0_sq_lt (J z.1)
        (logApproxToGraphBase M N) (logApproxUAlg M N) _
        (logApproxEnv_comp_toGraphBase _ _ _ _ _ _ _ _ _)
        (hu_eq z.1 ▸ hu0) (hu_eq z.1 ▸ hex)
    refine ⟨?_, (Fintype.card (Finset (Interaction M N)) : ℝ), fun z ↦ ?_⟩
    · rw [show (fun z : Ω × SKRandomSeed N ↦ (graphApproxWithUAlg M N z.2
          (logApproxToGraphBase M N) (logApproxUAlg M N)).eval
          (logApproxEnv M N β₀ ρ₀ β h ε δ (J z.1))) =
          fun z ↦ normPartitionFn M N β h (J z.1) from funext hT]
      exact ((measurable_normPartitionFn_local M N β h).comp hJ_meas).comp measurable_fst
    · dsimp only; rw [hT z, normPartitionFn_eq_sum_clusterWeight]
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun Γ _ ↦
        abs_clusterWeight_edgeWeight_le_one M N β h (J z.1) Γ).trans_eq (by simp))
  · push Not at hex
    rcases hex with ⟨hN₀, hu_lo⟩
    set Λ := Real.log (cutoffLambdaConst M β₀ ρ₀ / u)
    set k := selectVertexCutoff M β₀ ρ₀ N h Λ
    set L := ⌈Λ / Real.log (1 / (tempRatio M β₀) ^ 2)⌉₊
    set R := ⌈Real.exp (2 * (L : ℝ) + Λ)⌉₊
    have hL1 : 1 ≤ L := by
      have hC1 := one_lt_cutoffLambdaConst hM' hr.beta0_pos hr.beta0_sq_lt ρ₀
      obtain ⟨hθ0, hθ1⟩ := tempRatio_mem_Ioo hr.beta0_pos hr.beta0_sq_lt
      exact Nat.ceil_pos.mpr (div_pos (Real.log_pos ((one_lt_div hu0).mpr (hu1.trans hC1)))
        (Real.log_pos ((one_lt_div (sq_pos_of_pos hθ0)).mpr (by nlinarith))))
    have hT : ∀ z : Ω × SKRandomSeed N, (graphApproxWithUAlg M N z.2 (logApproxToGraphBase M N)
        (logApproxUAlg M N)).eval (logApproxEnv M N β₀ ρ₀ β h ε δ (J z.1)) =
        skEstimator h (edgeWeight M N β (J z.1)) k L R hL1 z.2 := fun z ↦ by
      have hw := (graphApproxWithUAlg_eval_sk hM z.2 hr.beta0_pos hr.beta0_sq_lt hr.rho0_pos hN₀
        hr.abs_h_le (J z.1) (logApproxToGraphBase M N) (logApproxUAlg M N) _
        (logApproxEnv_comp_toGraphBase _ _ _ _ _ _ _ _ _) (hu_eq z.1 ▸ hu_lo)
        (hu_eq z.1 ▸ hu1)).2
      simp only [hu_eq z.1] at hw; exact hw hL1
    have hmeas : Measurable fun z : Ω × SKRandomSeed N ↦
        skEstimator h (edgeWeight M N β (J z.1)) k L R hL1 z.2 := by
      simp_rw [skEstimator_eq_sum_trialCoeff]
      refine Finset.measurable_sum _ fun Γ _ ↦ ?_
      exact ((measurable_skClusterCoeff_local hL1 R Γ).comp measurable_snd).mul
        (((measurable_clusterWeight_edgeWeight M N β h Γ).comp hJ_meas).comp measurable_fst)
    set cInv := (colorInclusionProb L (2 * L))⁻¹
    have hcInv_nn : 0 ≤ cInv := inv_nonneg.mpr (colorInclusionProb_nonneg _ _)
    refine ⟨?_, (Fintype.card (Finset (Interaction M N)) : ℝ) * cInv, fun z ↦ ?_⟩
    · rw [show (fun z : Ω × SKRandomSeed N ↦ (graphApproxWithUAlg M N z.2
          (logApproxToGraphBase M N) (logApproxUAlg M N)).eval
          (logApproxEnv M N β₀ ρ₀ β h ε δ (J z.1))) =
          fun z ↦ skEstimator h (edgeWeight M N β (J z.1)) k L R hL1 z.2 from funext hT]
      exact hmeas
    · dsimp only; rw [hT z, skEstimator_eq_sum_trialCoeff]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ ↦ cInv) fun Γ hΓ ↦ ?_).trans ?_
      · rw [abs_mul]
        have hΓL : Γ.card ≤ L := (Finset.mem_filter.mp hΓ).2.2
        have hm2L := card_outsideUsedVertices_le_two_mul hM (branchingVertices Γ) hΓL
        have hp_pos : 0 < colorInclusionProb L (outsideUsedVertices (branchingVertices Γ) Γ).card :=
          colorInclusionProb_pos hL1 hm2L
        have hp_le : (colorInclusionProb L (outsideUsedVertices (branchingVertices Γ) Γ).card)⁻¹ ≤
            cInv := inv_anti₀ (colorInclusionProb_pos hL1 le_rfl) (colorInclusionProb_anti L hm2L)
        have hR_pos : 0 < R := Nat.ceil_pos.mpr (Real.exp_pos _)
        have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR_pos.ne'
        have hcoeff : |skClusterCoeff hL1 R z.2 Γ| ≤ cInv := by
          rw [skClusterCoeff_def, abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg R)]
          have hsum_le : |∑ n ∈ Finset.range R,
              if IsColorfulGraph (branchingVertices Γ)
                (skSeedColoring z.2 (branchingVertices Γ) hL1 n) Γ then
                (colorInclusionProb L (outsideUsedVertices (branchingVertices Γ) Γ).card)⁻¹
              else 0| ≤ (R : ℝ) * cInv := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun n _ ↦ ?_).trans_eq
              (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
            split_ifs
            · rwa [abs_of_nonneg (inv_nonneg.mpr hp_pos.le)]
            · simpa using hcInv_nn
          exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
            (by field_simp [hR_ne])
        exact (mul_le_mul hcoeff (abs_clusterWeight_edgeWeight_le_one M N β h (J z.1) Γ)
          (abs_nonneg _) hcInv_nn).trans_eq (mul_one _)
      · rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hcInv_nn
        exact_mod_cast (Finset.univ.filter fun Γ : Finset (Interaction M N) ↦
          (branchingVertices Γ).card ≤ k ∧ Γ.card ≤ L).card_le_univ

private lemma logApprox_prob_error_le_of_mse (M : MixedSpinOrders) (N : ℕ)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (J' : Ω' → Interaction M N → ℝ) (T : Ω' → ℝ) {β₀ ρ₀ β h ε δ : ℝ}
    (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) {μ : Measure ℝ}
    (hT_meas : Measurable T) (hJ_meas : Measurable J')
    (hT_int : Integrable (fun ω' ↦ (T ω' - normPartitionFn M N β h (J' ω')) ^ 2) P')
    (hmse : ∫ ω', (T ω' - normPartitionFn M N β h (J' ω')) ^ 2 ∂P' ≤
      logApproxU M β₀ ρ₀ ε δ)
    (hlow : (P' { ω' | normPartitionFn M N β h (J' ω') < logApproxZ M β₀ ρ₀ δ }).toReal ≤
      massBoundConst M β₀ ρ₀ * (logApproxZ M β₀ ρ₀ δ) ^ lowerTailExp M β₀ +
        disorderTailProb M μ N (lowerTailCutoff M β₀)) :
    let L_hat : Ω' → ℝ := fun ω' ↦
      let L_base := (N : ℝ) * Real.log (2 * Real.cosh h) + Real.log (baseNormFactor M N β (J' ω'))
      if 0 < T ω' then L_base + Real.log (T ω') else L_base
    (P' { ω' | ε < |L_hat ω' - Real.log (partitionFn M N β h (J' ω'))| }).toReal ≤
      δ + disorderTailProb M μ N (lowerTailCutoff M β₀) := by
  intro L_hat
  set z := logApproxZ M β₀ ρ₀ δ
  have hC3 := three_lt_massBoundConst (ρ₀ := ρ₀) hβ₀ hsq
  have hC_pos : 0 < massBoundConst M β₀ ρ₀ := by linarith
  have hz_pos : 0 < z := Real.rpow_pos_of_pos (div_pos hδ0 (by positivity)) _
  set B_low : Set Ω' := { ω' | normPartitionFn M N β h (J' ω') < z }
  set B_err : Set Ω' := { ω' | ε * z / 2 < |T ω' - normPartitionFn M N β h (J' ω')| }
  set B_tot : Set Ω' := { ω' | ε < |L_hat ω' - Real.log (partitionFn M N β h (J' ω'))| }
  have hsub : B_tot ⊆ B_low ∪ B_err := by
    intro ω' hω'
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨hnot_low, hnot_err⟩
    have hz_le : z ≤ normPartitionFn M N β h (J' ω') := not_lt.mp hnot_low
    have herr_le : |T ω' - normPartitionFn M N β h (J' ω')| ≤ ε * z / 2 := not_lt.mp hnot_err
    have hT_pos : 0 < T ω' := by
      have := (abs_le.mp herr_le).1
      have : z * (1 - ε / 2) ≤ T ω' := by linarith
      have : 0 < z * (1 - ε / 2) := mul_pos hz_pos (by linarith)
      linarith
    have hL_eq : L_hat ω' = (N : ℝ) * Real.log (2 * Real.cosh h) +
        Real.log (baseNormFactor M N β (J' ω')) + Real.log (T ω') := by
      simp only [L_hat, hT_pos, ↓reduceIte]
    have hZhat_pos := normPartitionFn_pos M N β h (J' ω')
    have hch_pos : 0 < 2 * Real.cosh h := mul_pos two_pos (Real.cosh_pos h)
    have hBN_pos := baseNormFactor_pos M N β (J' ω')
    have hZ_eq : partitionFn M N β h (J' ω') =
        ((2 * Real.cosh h) ^ N * baseNormFactor M N β (J' ω')) *
          normPartitionFn M N β h (J' ω') := by
      rw [normPartitionFn_def, mul_div_cancel₀ _ (mul_pos (pow_pos hch_pos N) hBN_pos).ne']
    have hlogZ_eq : Real.log (partitionFn M N β h (J' ω')) =
        (N : ℝ) * Real.log (2 * Real.cosh h) + Real.log (baseNormFactor M N β (J' ω')) +
          Real.log (normPartitionFn M N β h (J' ω')) := by
      rw [hZ_eq, Real.log_mul (mul_pos (pow_pos hch_pos N) hBN_pos).ne' hZhat_pos.ne',
        Real.log_mul (pow_pos hch_pos N).ne' hBN_pos.ne', Real.log_pow]
    have hdiff_eq : L_hat ω' - Real.log (partitionFn M N β h (J' ω')) =
        Real.log (1 + (T ω' / normPartitionFn M N β h (J' ω') - 1)) := by
      rw [hL_eq, hlogZ_eq, add_sub_add_left_eq_sub, ← Real.log_div hT_pos.ne' hZhat_pos.ne']
      ring_nf
    have hrel_le : |T ω' / normPartitionFn M N β h (J' ω') - 1| ≤ ε / 2 := by
      rw [show T ω' / normPartitionFn M N β h (J' ω') - 1 =
        (T ω' - normPartitionFn M N β h (J' ω')) / normPartitionFn M N β h (J' ω') by
        field_simp [hZhat_pos.ne'], abs_div, abs_of_pos hZhat_pos]
      exact (div_le_div_of_nonneg_right herr_le hZhat_pos.le).trans (by
        rw [div_le_iff₀ hZhat_pos]; nlinarith)
    have hlog_le := abs_log_one_add_le_two_mul_abs (hrel_le.trans (by linarith))
    have hbad : ε < |L_hat ω' - Real.log (partitionFn M N β h (J' ω'))| := hω'
    linarith [hbad, hdiff_eq ▸ hlog_le]
  have hBerr_meas : MeasurableSet B_err := by
    have hZm := (measurable_normPartitionFn_local M N β h).comp hJ_meas
    exact (continuous_abs.measurable.comp (hT_meas.sub hZm)) measurableSet_Ioi
  have hmarkov : (P' B_err).toReal ≤ δ / 2 := by
    set t := ε * z / 2
    have ht_pos : 0 < t := by positivity
    have hconst_int : IntegrableOn (fun _ : Ω' ↦ t ^ 2) B_err P' :=
      integrableOn_const (measure_ne_top P' B_err)
    have hmono : ∫ _ in B_err, t ^ 2 ∂P' ≤
        ∫ ω' in B_err, (T ω' - normPartitionFn M N β h (J' ω')) ^ 2 ∂P' := by
      refine setIntegral_mono_on hconst_int hT_int.integrableOn hBerr_meas fun ω' hω' ↦ ?_
      rw [← sq_abs (T ω' - normPartitionFn M N β h (J' ω'))]
      exact pow_le_pow_left₀ ht_pos.le (le_of_lt hω') 2
    have hset_le : ∫ ω' in B_err, (T ω' - normPartitionFn M N β h (J' ω')) ^ 2 ∂P' ≤
        ∫ ω', (T ω' - normPartitionFn M N β h (J' ω')) ^ 2 ∂P' :=
      setIntegral_le_integral hT_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    rw [setIntegral_const, Measure.real_def, smul_eq_mul] at hmono
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    have hle_div : (P' B_err).toReal ≤ logApproxU M β₀ ρ₀ ε δ / t ^ 2 := by
      rw [le_div_iff₀ ht2_pos]; exact (hmono.trans hset_le).trans hmse
    have hrat : logApproxU M β₀ ρ₀ ε δ / t ^ 2 = δ / 2 := by
      have hzp : logApproxZ M β₀ ρ₀ δ ≠ 0 := hz_pos.ne'
      dsimp only [logApproxU, t, z]; field_simp [hε0.ne', hzp]; ring
    rwa [hrat] at hle_div
  have hprob_split : (P' B_tot).toReal ≤ (P' B_low).toReal + (P' B_err).toReal := by
    have henn : P' B_tot ≤ P' B_low + P' B_err :=
      (measure_mono hsub).trans (measure_union_le B_low B_err)
    have hfin : P' B_low + P' B_err ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top P' B_low, measure_ne_top P' B_err⟩
    exact (ENNReal.toReal_mono hfin henn).trans_eq
      (ENNReal.toReal_add (measure_ne_top P' B_low) (measure_ne_top P' B_err))
  linarith [hprob_split, hlow, massBoundConst_mul_z_rpow (ρ₀ := ρ₀) hβ₀ hsq hδ0, hmarkov]

/-- **Theorem 1.1 (`\label{thm:finite-size}`, `\eqref{eq:finite-size-cost}`–
`\eqref{eq:finite-size-error}`)**: for any mixed $p$-spin model $M$ (either SK or $p_m \ge 3$)
and fixed subcritical weak-field parameters $0 < \beta_0 < \beta_{\mathrm f}$ and $\rho_0 > 0$,
there exist constants $C, c > 0$ depending only on $M, \beta_0, \rho_0$ such that for every
$N \ge P$, $\beta \in [0, \beta_0]$, $|h| \le \rho_0 N^{-1/4}$, and
$\varepsilon, \delta \in (0, 1)$, `logApproxAlg` runs in at most
$C N^C \varepsilon^{-C} \delta^{-C}$ operations for every finite
disorder input $J_0$ and random seed $\xi$, is deterministic for $p_m \ge 3$, and under i.i.d.
symmetric unit-variance disorder achieves additive logarithmic error at most $\varepsilon$ with
failure probability at most $\delta + \tau_N$. -/
theorem thm_finite_size {M : MixedSpinOrders} (hM : M.IsSKOrHigherOrder)
    {β₀ ρ₀ : ℝ} (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M) (hρ₀ : 0 < ρ₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (N : ℕ) (β h ε δ : ℝ), M.maxOrder ≤ N → 0 ≤ β → β ≤ β₀ →
        |h| ≤ ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ)) → 0 < ε → ε < 1 → 0 < δ → δ < 1 →
        (∀ (ξ : SKRandomSeed N) (J₀ : Interaction M N → ℝ),
          ((logApproxAlg M N ξ).ops (logApproxEnv M N β₀ ρ₀ β h ε δ J₀) : ℝ) ≤
            C * (N : ℝ) ^ C * ε ^ (-C) * δ ^ (-C)) ∧
        (M.IsHigherOrder → ∀ (J₀ : Interaction M N → ℝ) (ξ₁ ξ₂ : SKRandomSeed N),
          (logApproxAlg M N ξ₁).eval (logApproxEnv M N β₀ ρ₀ β h ε δ J₀) =
            (logApproxAlg M N ξ₂).eval (logApproxEnv M N β₀ ρ₀ β h ε δ J₀)) ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
          {J : Ω → Interaction M N → ℝ}, IsIIDDisorder M N P μ J →
          (M.IsHigherOrder → ∀ ξ : SKRandomSeed N,
            (P { ω | ε < |(logApproxAlg M N ξ).eval
                (logApproxEnv M N β₀ ρ₀ β h ε δ (J ω)) -
                Real.log (partitionFn M N β h (J ω))| }).toReal ≤
              δ + disorderTailProb M μ N c) ∧
          (M.IsSK →
            ((P.prod (skRandomMeasure N)) { z | ε < |(logApproxAlg M N z.2).eval
                (logApproxEnv M N β₀ ρ₀ β h ε δ (J z.1)) -
                Real.log (partitionFn M N β h (J z.1))| }).toReal ≤
              δ + disorderTailProb M μ N c) := by
  let C : ℝ := max (logApproxCostConst M β₀ ρ₀) (logApproxCostExp M β₀ ρ₀)
  let c : ℝ := lowerTailCutoff M β₀
  have hC_pos : 0 < C := lt_of_lt_of_le (logApproxCostConst_pos (ρ₀ := ρ₀) hβ₀ hsq)
    (le_max_left _ _)
  refine ⟨C, c, hC_pos, lowerTailCutoff_pos hβ₀ hsq,
    fun N β h ε δ hN hβ0 hβ hh hε0 hε1 hδ0 hδ1 ↦ ⟨?_, ?_, fun {Ω} _ {P} {μ} {J} hJ ↦ ⟨?_, ?_⟩⟩⟩
  · exact fun ξ J₀ ↦ logApproxAlg_ops_le hM N ξ
      ((inWeakFieldRegime_iff _ _ _ _ _ _).mpr ⟨hβ₀, hsq, hρ₀, hβ0, hβ, hh⟩)
      hN hε0 hε1 hδ0 hδ1 J₀
  · exact fun hHO J₀ ξ₁ ξ₂ ↦
      logApproxAlg_eval_seed_indep_of_isHigherOrder hHO β₀ ρ₀ β h ε δ J₀ ξ₁ ξ₂
  · intro hHO ξ
    have _ := hJ.isProb
    have hr := (inWeakFieldRegime_iff _ _ _ _ _ _).mpr ⟨hβ₀, hsq, hρ₀, hβ0, hβ, hh⟩
    obtain ⟨hz0, _⟩ := logApproxZ_bounds (ρ₀ := ρ₀) hβ₀ hsq hδ0 hδ1
    obtain ⟨hu0, hu1⟩ := logApproxU_bounds (ρ₀ := ρ₀) hβ₀ hsq hε0 hε1 hδ0 hδ1
    obtain ⟨hT_meas, B, hTB⟩ := measurable_and_bounded_graphApproxWithU_ho hHO ξ hJ.measurable_entry
      hr hε0 hε1 hδ0 hδ1
    have hJ_meas : Measurable J := measurable_pi_iff.mpr hJ.measurable_entry
    have hZ_meas : Measurable (fun ω ↦ normPartitionFn M N β h (J ω)) :=
      (measurable_normPartitionFn_local M N β h).comp hJ_meas
    have hT_int : Integrable (fun ω ↦ ((graphApproxWithUAlg M N ξ (logApproxToGraphBase M N)
        (logApproxUAlg M N)).eval (logApproxEnv M N β₀ ρ₀ β h ε δ (J ω)) -
        normPartitionFn M N β h (J ω)) ^ 2) P := by
      set B_Z : ℝ := (Fintype.card (Finset (Interaction M N)) : ℝ)
      have hZB : ∀ ω, |normPartitionFn M N β h (J ω)| ≤ B_Z := fun ω ↦ by
        rw [normPartitionFn_eq_sum_clusterWeight]
        exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun Γ _ ↦
          abs_clusterWeight_edgeWeight_le_one M N β h (J ω) Γ).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]))
      exact (MemLp.of_bound (hT_meas.sub hZ_meas).aestronglyMeasurable (B + B_Z)
        (Filter.Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le
          ((abs_sub _ _).trans (add_le_add (hTB ω) (hZB ω))))).integrable_sq
    have hmse := graphApproxWithUAlg_mean_square_higherOrder hHO ξ hJ hr hN
      (logApproxToGraphBase M N) (logApproxUAlg M N)
      (fun ω ↦ logApproxEnv M N β₀ ρ₀ β h ε δ (J ω))
      (fun ω ↦ logApproxEnv_comp_toGraphBase _ _ _ _ _ _ _ _ _) hu0 hu1
      (fun ω ↦ logApproxUAlg_eval _ _ _ _ _ _ _ _ _)
    have hlow := prob_normPartitionFn_lt_le M hN hJ hr hz0
    simpa only [logApproxAlg_eval] using
      logApprox_prob_error_le_of_mse M N J _ hβ₀ hsq hε0 hε1 hδ0 hT_meas hJ_meas hT_int hmse hlow
  · intro hSK
    have _ := hJ.isProb
    have hr := (inWeakFieldRegime_iff _ _ _ _ _ _).mpr ⟨hβ₀, hsq, hρ₀, hβ0, hβ, hh⟩
    obtain ⟨hz0, _⟩ := logApproxZ_bounds (ρ₀ := ρ₀) hβ₀ hsq hδ0 hδ1
    obtain ⟨hu0, hu1⟩ := logApproxU_bounds (ρ₀ := ρ₀) hβ₀ hsq hε0 hε1 hδ0 hδ1
    obtain ⟨hT_meas, B, hTB⟩ := measurable_and_bounded_graphApproxWithU_sk hSK hJ.measurable_entry
      hr hε0 hε1 hδ0 hδ1
    have hJ_meas : Measurable J := measurable_pi_iff.mpr hJ.measurable_entry
    have hJ1_meas : Measurable (fun z : Ω × SKRandomSeed N ↦ J z.1) := hJ_meas.comp measurable_fst
    have hZ_meas : Measurable (fun z : Ω × SKRandomSeed N ↦ normPartitionFn M N β h (J z.1)) :=
      (measurable_normPartitionFn_local M N β h).comp hJ1_meas
    have hT_int : Integrable (fun z : Ω × SKRandomSeed N ↦
        ((graphApproxWithUAlg M N z.2 (logApproxToGraphBase M N) (logApproxUAlg M N)).eval
          (logApproxEnv M N β₀ ρ₀ β h ε δ (J z.1)) -
          normPartitionFn M N β h (J z.1)) ^ 2) (P.prod (skRandomMeasure N)) := by
      set B_Z : ℝ := (Fintype.card (Finset (Interaction M N)) : ℝ)
      have hZB : ∀ z : Ω × SKRandomSeed N, |normPartitionFn M N β h (J z.1)| ≤ B_Z := fun z ↦ by
        rw [normPartitionFn_eq_sum_clusterWeight]
        exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun Γ _ ↦
          abs_clusterWeight_edgeWeight_le_one M N β h (J z.1) Γ).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]))
      exact (MemLp.of_bound (hT_meas.sub hZ_meas).aestronglyMeasurable (B + B_Z)
        (Filter.Eventually.of_forall fun z ↦ (Real.norm_eq_abs _).trans_le
          ((abs_sub _ _).trans (add_le_add (hTB z) (hZB z))))).integrable_sq
    have hmse := graphApproxWithUAlg_mean_square_sk hSK hJ hr hN
      (logApproxToGraphBase M N) (logApproxUAlg M N)
      (fun ω ↦ logApproxEnv M N β₀ ρ₀ β h ε δ (J ω))
      (fun ω ↦ logApproxEnv_comp_toGraphBase _ _ _ _ _ _ _ _ _) hu0 hu1
      (fun ω ↦ logApproxUAlg_eval _ _ _ _ _ _ _ _ _)
    have hlow_P := prob_normPartitionFn_lt_le M hN hJ hr hz0
    have hprod_eq : (P.prod (skRandomMeasure N))
        { z : Ω × SKRandomSeed N | normPartitionFn M N β h (J z.1) < logApproxZ M β₀ ρ₀ δ } =
        P { ω | normPartitionFn M N β h (J ω) < logApproxZ M β₀ ρ₀ δ } := by
      have hset : { z : Ω × SKRandomSeed N | normPartitionFn M N β h (J z.1) <
          logApproxZ M β₀ ρ₀ δ } =
          { ω | normPartitionFn M N β h (J ω) < logApproxZ M β₀ ρ₀ δ } ×ˢ
            (Set.univ : Set (SKRandomSeed N)) := by ext ⟨ω, ξ⟩; simp
      rw [hset, Measure.prod_prod, measure_univ, mul_one]
    have hlow : ((P.prod (skRandomMeasure N)) { z : Ω × SKRandomSeed N |
        normPartitionFn M N β h (J z.1) < logApproxZ M β₀ ρ₀ δ }).toReal ≤
        massBoundConst M β₀ ρ₀ * (logApproxZ M β₀ ρ₀ δ) ^ lowerTailExp M β₀ +
          disorderTailProb M μ N c := by
      rwa [hprod_eq]
    simpa only [logApproxAlg_eval] using
      logApprox_prob_error_le_of_mse M N (fun z : Ω × SKRandomSeed N ↦ J z.1) _
        hβ₀ hsq hε0 hε1 hδ0 hT_meas hJ1_meas hT_int hmse hlow

/-- Concrete intended-domain non-vacuity witness for Theorem 1.1:
both Gaussian SK and Gaussian 3-spin models jointly realize all hypotheses of `thm_finite_size`
with strictly interior parameters ($\beta > 0$, $h > 0$, $\varepsilon = \delta = 1/2$, $N = 4$).
-/
theorem thm_finite_size_witness :
    (∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      let N : ℕ := 4
      let β : ℝ := 1 / 4
      let h : ℝ := (4 : ℝ) ^ (-(1 / 4 : ℝ)) / 2
      let P := Measure.pi (fun _ : Interaction skOrders N ↦ gaussianReal 0 1)
      (∀ (ξ : SKRandomSeed N) (J₀ : Interaction skOrders N → ℝ),
        ((logApproxAlg skOrders N ξ).ops
          (logApproxEnv skOrders N (1 / 2) 1 β h (1 / 2) (1 / 2) J₀) : ℝ) ≤
          C * (N : ℝ) ^ C * (1 / 2 : ℝ) ^ (-C) * (1 / 2 : ℝ) ^ (-C)) ∧
      ((P.prod (skRandomMeasure N)) { z | (1 / 2 : ℝ) <
          |(logApproxAlg skOrders N z.2).eval
            (logApproxEnv skOrders N (1 / 2) 1 β h (1 / 2) (1 / 2) z.1) -
            Real.log (partitionFn skOrders N β h z.1)| }).toReal ≤
        1 / 2 + disorderTailProb skOrders (gaussianReal 0 1) N c) ∧
    (∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      let N : ℕ := 4
      let β : ℝ := 1 / 2
      let h : ℝ := (4 : ℝ) ^ (-(1 / 4 : ℝ)) / 2
      let P := Measure.pi (fun _ : Interaction threeSpinOrders N ↦ gaussianReal 0 1)
      (∀ (ξ : SKRandomSeed N) (J₀ : Interaction threeSpinOrders N → ℝ),
        ((logApproxAlg threeSpinOrders N ξ).ops
          (logApproxEnv threeSpinOrders N 1 1 β h (1 / 2) (1 / 2) J₀) : ℝ) ≤
          C * (N : ℝ) ^ C * (1 / 2 : ℝ) ^ (-C) * (1 / 2 : ℝ) ^ (-C)) ∧
      ∀ ξ : SKRandomSeed N,
        (P { ω | (1 / 2 : ℝ) <
            |(logApproxAlg threeSpinOrders N ξ).eval
              (logApproxEnv threeSpinOrders N 1 1 β h (1 / 2) (1 / 2) ω) -
              Real.log (partitionFn threeSpinOrders N β h ω)| }).toReal ≤
          1 / 2 + disorderTailProb threeSpinOrders (gaussianReal 0 1) N c) := by
  have hsq₁ : ((1 / 2 : ℝ) ^ 2) < secondMomentThresholdSq skOrders := by
    rw [skOrders_secondMomentThresholdSq]; norm_num
  have hsq₂ : (1 : ℝ) ^ 2 < secondMomentThresholdSq threeSpinOrders := by
    linarith [threeSpinOrders_threshold_bounds.1]
  obtain ⟨C₁, c₁, hC₁, hc₁, hth₁⟩ := thm_finite_size skOrders_isSKOrHigherOrder
    (by norm_num : (0 : ℝ) < 1 / 2) hsq₁ zero_lt_one
  obtain ⟨C₂, c₂, hC₂, hc₂, hth₂⟩ := thm_finite_size threeSpinOrders_isSKOrHigherOrder
    zero_lt_one hsq₂ zero_lt_one
  have hh4 : |((4 : ℝ) ^ (-(1 / 4 : ℝ)) / 2)| ≤ 1 * (4 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hp : 0 < (4 : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    rw [abs_of_pos (by positivity), one_mul]; linarith
  have hmax1 : skOrders.maxOrder ≤ 4 := by
    rw [MixedSpinOrders.maxOrder_eq_two_of_isSK skOrders_isSK]; norm_num
  have hmax2 : threeSpinOrders.maxOrder ≤ 4 := by
    have : threeSpinOrders.maxOrder = 3 := by
      have hle := threeSpinOrders.le_maxOrder (by simp : 3 ∈ threeSpinOrders.orders)
      have hmem := threeSpinOrders.maxOrder_mem
      rw [threeSpinOrders_orders, Finset.mem_singleton] at hmem; omega
    omega
  have h1 := hth₁ 4 (1 / 4) ((4 : ℝ) ^ (-(1 / 4 : ℝ)) / 2) (1 / 2) (1 / 2) hmax1
    (by norm_num) (by norm_num) hh4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := hth₂ 4 (1 / 2) ((4 : ℝ) ^ (-(1 / 4 : ℝ)) / 2) (1 / 2) (1 / 2) hmax2
    (by norm_num) (by norm_num) hh4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨C₁, c₁, hC₁, hc₁, h1.1,
      (h1.2.2 (isIIDDisorder_pi skOrders 4 isSymmetricUnitVariance_gaussianReal)).2 skOrders_isSK⟩,
    ⟨C₂, c₂, hC₂, hc₂, h2.1,
      (h2.2.2 (isIIDDisorder_pi threeSpinOrders 4 isSymmetricUnitVariance_gaussianReal)).1
        threeSpinOrders_isHigherOrder⟩⟩

end MainTheoremAndWitness

section RemarkMomentConsequences

/-- **Remark 1.2 (i), relative counting under finite fourth moment
(`\label{rem:moment-consequences}`,
`\eqref{eq:relative-counting-result}`)**:
when $\mathbb E|J_0|^4 < \infty$, $\tau_N \to 0$ and $1 - \tau_N - \frac{1}{2N} \to 1$; applying
`logApproxAlg` with $\varepsilon = \log(1 + \eta)$ and $\delta = \frac{1}{2N}$ yields relative
approximation $\widetilde Z_N = \exp(\widehat L_N) \in [1 - \eta, 1 + \eta] Z_N$ with probability
at least $1 - \tau_N - \frac{1}{2N}$ at operation cost $C N^C \eta^{-C}$. -/
theorem rem_moment_consequences_relative_counting {M : MixedSpinOrders}
    (hM : M.IsSKOrHigherOrder) {β₀ ρ₀ : ℝ} (hβ₀ : 0 < β₀)
    (hsq : β₀ ^ 2 < secondMomentThresholdSq M) (hρ₀ : 0 < ρ₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {μ : Measure ℝ}, IsSymmetricUnitVariance μ →
        Integrable (fun x : ℝ ↦ x ^ 4) μ →
        Filter.Tendsto (fun N : ℕ ↦ disorderTailProb M μ N c) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun N : ℕ ↦ 1 - disorderTailProb M μ N c - 1 / (2 * (N : ℝ)))
          Filter.atTop (nhds 1) ∧
        ∀ (N : ℕ) (β h η : ℝ), M.maxOrder ≤ N → 0 ≤ β → β ≤ β₀ →
          |h| ≤ ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ)) → 0 < η → η < 1 →
          let ε := Real.log (1 + η)
          let δ := 1 / (2 * (N : ℝ))
          (∀ (ξ : SKRandomSeed N) (J₀ : Interaction M N → ℝ),
            ((logApproxAlg M N ξ).ops (logApproxEnv M N β₀ ρ₀ β h ε δ J₀) : ℝ) ≤
              C * (N : ℝ) ^ C * η ^ (-C)) ∧
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {J : Ω → Interaction M N → ℝ},
            IsIIDDisorder M N P μ J →
            (M.IsHigherOrder → ∀ ξ : SKRandomSeed N,
              1 - disorderTailProb M μ N c - 1 / (2 * (N : ℝ)) ≤
                (P { ω | Real.exp ((logApproxAlg M N ξ).eval
                    (logApproxEnv M N β₀ ρ₀ β h ε δ (J ω))) /
                    partitionFn M N β h (J ω) ∈ Set.Icc (1 - η) (1 + η) }).toReal) ∧
            (M.IsSK →
              1 - disorderTailProb M μ N c - 1 / (2 * (N : ℝ)) ≤
                ((P.prod (skRandomMeasure N)) { z | Real.exp ((logApproxAlg M N z.2).eval
                    (logApproxEnv M N β₀ ρ₀ β h ε δ (J z.1))) /
                    partitionFn M N β h (J z.1) ∈ Set.Icc (1 - η) (1 + η) }).toReal) := by
  obtain ⟨C₀, c, hC₀, hc, hth⟩ := thm_finite_size hM hβ₀ hsq hρ₀
  let C : ℝ := max (C₀ * 2 ^ (2 * C₀)) (2 * C₀)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, c, hC_pos, hc, ?_⟩
  intro μ hμ h4
  have _ := hμ.isProb
  refine ⟨?_, ?_, fun N β h η hN hβ0 hβ hh hη0 hη1 ↦ ?_⟩
  · exact tendsto_disorderTailProb_zero_of_pow_four M h4 hc
  · exact tendsto_one_sub_disorderTailProb_sub_inv_two_mul M
      (integrable_abs_rpow_four_iff.mpr h4) hc
  · intro ε δ
    have hN2 : 2 ≤ N := M.two_le_maxOrder.trans hN
    have hNr2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    obtain ⟨hε_lo, hε_hi⟩ := half_mul_le_log_one_add hη0 hη1
    have hε0 : 0 < ε := lt_of_lt_of_le (by linarith) hε_lo
    have hδ0 : 0 < δ := div_pos zero_lt_one (by positivity)
    have hδ1 : δ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hmain := hth N β h ε δ hN hβ0 hβ hh hε0 hε_hi hδ0 hδ1
    refine ⟨fun ξ J₀ ↦ ?_, fun {Ω} _ {P} {J} hJ ↦ ⟨fun hHO ξ ↦ ?_, fun hSK ↦ ?_⟩⟩
    · have hops := hmain.1 ξ J₀
      have hδ_inv : δ ^ (-C₀) = (2 * (N : ℝ)) ^ C₀ := by
        rw [Real.rpow_neg hδ0.le, ← Real.inv_rpow hδ0.le, show δ⁻¹ = 2 * (N : ℝ) by
          dsimp only [δ]; rw [one_div, inv_inv]]
      have hδ_le : δ ^ (-C₀) ≤ 2 ^ C₀ * (N : ℝ) ^ C₀ := by
        rw [hδ_inv, Real.mul_rpow (by norm_num) (by positivity)]
      have hε_le : ε ^ (-C₀) ≤ (2 / η) ^ C₀ := by
        rw [Real.rpow_neg hε0.le, ← Real.inv_rpow hε0.le]
        exact Real.rpow_le_rpow (inv_pos.mpr hε0).le
          ((inv_le_iff_one_le_mul₀ hε0).mpr (by
            have hdiv : 2 / η * (η / 2) = 1 := by field_simp [hη0.ne']
            linarith [mul_le_mul_of_nonneg_left hε_lo (div_pos two_pos hη0).le])) hC₀.le
      have hε_eq : (2 / η) ^ C₀ = 2 ^ C₀ * η ^ (-C₀) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (inv_pos.mpr hη0).le,
          Real.inv_rpow hη0.le, Real.rpow_neg hη0.le]
      have hNC : (N : ℝ) ^ (2 * C₀) ≤ (N : ℝ) ^ C :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _)
      have hηC : η ^ (-C₀) ≤ η ^ (-C) :=
        Real.rpow_le_rpow_of_exponent_ge hη0 hη1.le
          (neg_le_neg ((le_mul_of_one_le_left hC₀.le (by norm_num : (1 : ℝ) ≤ 2)).trans
            (le_max_right _ _)))
      have hprod : C₀ * (N : ℝ) ^ C₀ * ε ^ (-C₀) * δ ^ (-C₀) ≤
          (C₀ * 2 ^ (2 * C₀)) * (N : ℝ) ^ (2 * C₀) * η ^ (-C₀) := by
        have h2mul : (2 : ℝ) ^ C₀ * (2 : ℝ) ^ C₀ = 2 ^ (2 * C₀) := by
          rw [← Real.rpow_add two_pos, two_mul]
        have hNmul : (N : ℝ) ^ C₀ * (N : ℝ) ^ C₀ = (N : ℝ) ^ (2 * C₀) := by
          rw [← Real.rpow_add (by linarith), two_mul]
        have h1 : C₀ * (N : ℝ) ^ C₀ * ε ^ (-C₀) * δ ^ (-C₀) ≤
            C₀ * (N : ℝ) ^ C₀ * (2 ^ C₀ * η ^ (-C₀)) * (2 ^ C₀ * (N : ℝ) ^ C₀) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hε_le.trans_eq hε_eq) (by positivity))
            hδ_le (Real.rpow_nonneg hδ0.le _) (by positivity)
        calc C₀ * (N : ℝ) ^ C₀ * ε ^ (-C₀) * δ ^ (-C₀)
            ≤ C₀ * (N : ℝ) ^ C₀ * (2 ^ C₀ * η ^ (-C₀)) * (2 ^ C₀ * (N : ℝ) ^ C₀) := h1
          _ = (C₀ * (2 ^ C₀ * 2 ^ C₀)) * ((N : ℝ) ^ C₀ * (N : ℝ) ^ C₀) * η ^ (-C₀) := by ring
          _ = (C₀ * 2 ^ (2 * C₀)) * (N : ℝ) ^ (2 * C₀) * η ^ (-C₀) := by rw [h2mul, hNmul]
      have hfinal : (C₀ * 2 ^ (2 * C₀)) * (N : ℝ) ^ (2 * C₀) * η ^ (-C₀) ≤
          C * (N : ℝ) ^ C * η ^ (-C) :=
        mul_le_mul (mul_le_mul (le_max_left _ _) hNC (by positivity) hC_pos.le)
          hηC (Real.rpow_nonneg hη0.le _) (by positivity)
      exact hops.trans (hprod.trans hfinal)
    · have _ := hJ.isProb
      exact prob_partitionFn_rel_approx_ge M N β h J _ hη0
        ((hmain.2.2 hJ).1 hHO ξ)
    · have _ := hJ.isProb
      have _ := instIsProbabilityMeasureSKRandomMeasure N
      exact prob_partitionFn_rel_approx_ge M N β h (fun z : Ω × SKRandomSeed N ↦ J z.1) _ hη0
        ((hmain.2.2 hJ).2 hSK)

/-- **Remark 1.2 (ii), polynomial confidence under higher moments**:
for fixed $b > 0$ and $m \ge 2(p_m + b) / (p_m - 1)$ with $\mathbb E|J_0|^m < \infty$, one has
$m > 2$, $p - m(p - 1)/2 \le -b$ for all $p \in \mathcal P$, $N^b \tau_N \to 0$, and there exists
$C_b > 0$ depending only on $M, \beta_0, \rho_0, b$ such that for all sufficiently large $N$, taking
$\delta = N^{-b} / 2$ yields additive logarithmic error at most $\varepsilon$ with failure
probability at most $N^{-b}$ at operation cost $C_b N^{C_b} \varepsilon^{-C_b}$. -/
theorem rem_moment_consequences_poly_confidence {M : MixedSpinOrders}
    (hM : M.IsSKOrHigherOrder) {β₀ ρ₀ b : ℝ} (hβ₀ : 0 < β₀)
    (hsq : β₀ ^ 2 < secondMomentThresholdSq M) (hρ₀ : 0 < ρ₀) (hb : 0 < b) :
    ∃ C_b c : ℝ, 0 < C_b ∧ 0 < c ∧
      ∀ {μ : Measure ℝ} {m : ℝ}, IsSymmetricUnitVariance μ →
        2 * ((M.minOrder : ℝ) + b) / ((M.minOrder : ℝ) - 1) ≤ m →
        Integrable (fun x : ℝ ↦ |x| ^ m) μ →
        (2 < m ∧ ∀ p ∈ M.orders, (p : ℝ) - m * (((p : ℝ) - 1) / 2) ≤ -b) ∧
        Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ b * disorderTailProb M μ N c)
          Filter.atTop (nhds 0) ∧
        ∃ N₁ : ℕ, M.maxOrder ≤ N₁ ∧
          ∀ (N : ℕ), N₁ ≤ N → ∀ (β h ε : ℝ), 0 ≤ β → β ≤ β₀ →
            |h| ≤ ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ)) → 0 < ε → ε < 1 →
            let δ := (N : ℝ) ^ (-b) / 2
            (∀ (ξ : SKRandomSeed N) (J₀ : Interaction M N → ℝ),
              ((logApproxAlg M N ξ).ops (logApproxEnv M N β₀ ρ₀ β h ε δ J₀) : ℝ) ≤
                C_b * (N : ℝ) ^ C_b * ε ^ (-C_b)) ∧
            ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {J : Ω → Interaction M N → ℝ},
              IsIIDDisorder M N P μ J →
              (M.IsHigherOrder → ∀ ξ : SKRandomSeed N,
                (P { ω | ε < |(logApproxAlg M N ξ).eval
                    (logApproxEnv M N β₀ ρ₀ β h ε δ (J ω)) -
                    Real.log (partitionFn M N β h (J ω))| }).toReal ≤ (N : ℝ) ^ (-b)) ∧
              (M.IsSK →
                ((P.prod (skRandomMeasure N)) { z | ε < |(logApproxAlg M N z.2).eval
                    (logApproxEnv M N β₀ ρ₀ β h ε δ (J z.1)) -
                    Real.log (partitionFn M N β h (J z.1))| }).toReal ≤ (N : ℝ) ^ (-b)) := by
  obtain ⟨C₀, c, hC₀, hc, hth⟩ := thm_finite_size hM hβ₀ hsq hρ₀
  let C_b : ℝ := max (C₀ * 2 ^ C₀) (C₀ + b * C₀)
  have hCb_pos : 0 < C_b := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_b, c, hCb_pos, hc, ?_⟩
  intro μ m hμ hm_ge hint
  have _ := hμ.isProb
  refine ⟨?_, ?_, ?_⟩
  · exact two_lt_and_exponent_le_neg_of_minOrder_bound M hb hm_ge
  · exact tendsto_rpow_mul_disorderTailProb_zero M hb hm_ge hint hc
  · have hev := eventually_half_rpow_add_disorderTailProb_le M hb hm_ge hint hc
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N₀, hN₀⟩ := hev
    refine ⟨max M.maxOrder (max 2 N₀), le_max_left _ _, fun N hN β h ε hβ0 hβ hh hε0 hε1 ↦ ?_⟩
    intro δ
    have hN_max : M.maxOrder ≤ N := le_trans (le_max_left _ _) hN
    have hN2 : 2 ≤ N := le_trans (le_max_left _ _) ((le_max_right _ _).trans hN)
    have hNN₀ : N₀ ≤ N := le_trans (le_max_right _ _) ((le_max_right _ _).trans hN)
    have hNr1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hδ0 : 0 < δ := by dsimp only [δ]; positivity
    have hδ1 : δ < 1 := by
      have hle : (N : ℝ) ^ (-b) ≤ 1 := by
        rw [Real.rpow_neg (by linarith), inv_le_one_iff₀]
        exact Or.inr (Real.one_le_rpow hNr1 hb.le)
      dsimp only [δ]; linarith
    have hmain := hth N β h ε δ hN_max hβ0 hβ hh hε0 hε1 hδ0 hδ1
    have htau := hN₀ N hNN₀
    refine ⟨fun ξ J₀ ↦ ?_, fun {Ω} _ {P} {J} hJ ↦ ⟨fun hHO ξ ↦ ?_, fun hSK ↦ ?_⟩⟩
    · have hops := hmain.1 ξ J₀
      have hδ_eq : δ ^ (-C₀) = 2 ^ C₀ * (N : ℝ) ^ (b * C₀) := by
        dsimp only [δ]
        rw [Real.rpow_neg hδ0.le, ← Real.inv_rpow hδ0.le, inv_div, div_eq_mul_inv,
          Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_neg (by linarith),
          ← Real.rpow_mul (by linarith)]
        ring_nf
      have hNC : (N : ℝ) ^ (C₀ + b * C₀) ≤ (N : ℝ) ^ C_b :=
        Real.rpow_le_rpow_of_exponent_le hNr1 (le_max_right _ _)
      have hεC : ε ^ (-C₀) ≤ ε ^ (-C_b) :=
        Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le
          (neg_le_neg ((le_add_of_nonneg_right (by positivity : 0 ≤ b * C₀)).trans
            (le_max_right _ _)))
      have hprod : C₀ * (N : ℝ) ^ C₀ * ε ^ (-C₀) * δ ^ (-C₀) =
          (C₀ * 2 ^ C₀) * (N : ℝ) ^ (C₀ + b * C₀) * ε ^ (-C₀) := by
        rw [hδ_eq, Real.rpow_add (by linarith)]; ring
      exact hops.trans (hprod ▸ mul_le_mul (mul_le_mul (le_max_left _ _) hNC (by positivity)
        hCb_pos.le) hεC (Real.rpow_nonneg hε0.le _) (by positivity))
    · exact ((hmain.2.2 hJ).1 hHO ξ).trans htau
    · exact ((hmain.2.2 hJ).2 hSK).trans htau

/-- Concrete Gaussian witness for Remark 1.2 (i) & (ii) on `skOrders` and `threeSpinOrders`,
instantiating both parts with strictly interior parameters ($\beta > 0$, $h > 0$,
$\eta = \varepsilon = 1/2$) and asserting both operation-count and probability guarantees. -/
theorem rem_moment_consequences_gaussian_witness :
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      Filter.Tendsto (fun N : ℕ ↦ disorderTailProb skOrders (gaussianReal 0 1) N c)
        Filter.atTop (nhds 0) ∧
      let β : ℝ := 1 / 4
      let h : ℝ := (4 : ℝ) ^ (-(1 / 4 : ℝ)) / 2
      let P := Measure.pi (fun _ : Interaction skOrders 4 ↦ gaussianReal 0 1)
      (∀ (ξ : SKRandomSeed 4) (J₀ : Interaction skOrders 4 → ℝ),
        ((logApproxAlg skOrders 4 ξ).ops
          (logApproxEnv skOrders 4 (1 / 2) 1 β h
            (Real.log (1 + 1 / 2)) (1 / (2 * (4 : ℝ))) J₀) : ℝ) ≤
          C * (4 : ℝ) ^ C * (1 / 2 : ℝ) ^ (-C)) ∧
      1 - disorderTailProb skOrders (gaussianReal 0 1) 4 c - 1 / (2 * (4 : ℝ)) ≤
        ((P.prod (skRandomMeasure 4)) { z |
          Real.exp ((logApproxAlg skOrders 4 z.2).eval
            (logApproxEnv skOrders 4 (1 / 2) 1 β h
              (Real.log (1 + 1 / 2)) (1 / (2 * (4 : ℝ))) z.1)) /
            partitionFn skOrders 4 β h z.1 ∈ Set.Icc (1 - 1 / 2) (1 + 1 / 2) }).toReal) ∧
    (∃ C_b c : ℝ, 0 < C_b ∧ 0 < c ∧
      Filter.Tendsto (fun N : ℕ ↦
        (N : ℝ) ^ (2 : ℝ) * disorderTailProb threeSpinOrders (gaussianReal 0 1) N c)
        Filter.atTop (nhds 0) ∧
      ∃ N₁ : ℕ, 3 ≤ N₁ ∧ ∀ N ≥ N₁,
        let β : ℝ := 1 / 2
        let h : ℝ := (N : ℝ) ^ (-(1 / 4 : ℝ)) / 2
        let P := Measure.pi (fun _ : Interaction threeSpinOrders N ↦ gaussianReal 0 1)
        (∀ (ξ : SKRandomSeed N) (J₀ : Interaction threeSpinOrders N → ℝ),
          ((logApproxAlg threeSpinOrders N ξ).ops
            (logApproxEnv threeSpinOrders N 1 1 β h
              (1 / 2) ((N : ℝ) ^ (-(2 : ℝ)) / 2) J₀) : ℝ) ≤
            C_b * (N : ℝ) ^ C_b * (1 / 2 : ℝ) ^ (-C_b)) ∧
        ∀ ξ : SKRandomSeed N,
          (P { ω | (1 / 2 : ℝ) <
            |(logApproxAlg threeSpinOrders N ξ).eval
              (logApproxEnv threeSpinOrders N 1 1 β h
                (1 / 2) ((N : ℝ) ^ (-(2 : ℝ)) / 2) ω) -
              Real.log (partitionFn threeSpinOrders N β h ω)| }).toReal ≤
            (N : ℝ) ^ (-(2 : ℝ))) := by
  have hsq₁ : ((1 / 2 : ℝ) ^ 2) < secondMomentThresholdSq skOrders := by
    rw [skOrders_secondMomentThresholdSq]; norm_num
  have hsq₂ : (1 : ℝ) ^ 2 < secondMomentThresholdSq threeSpinOrders := by
    linarith [threeSpinOrders_threshold_bounds.1]
  obtain ⟨C₁, c₁, hC₁, hc₁, hrel⟩ := rem_moment_consequences_relative_counting.{0}
    skOrders_isSKOrHigherOrder (by norm_num : (0 : ℝ) < 1 / 2) hsq₁ zero_lt_one
  obtain ⟨htau₁, -, hstep₁⟩ := hrel isSymmetricUnitVariance_gaussianReal
    integrable_pow_four_gaussianReal
  have hmax1 : skOrders.maxOrder ≤ 4 := by
    rw [MixedSpinOrders.maxOrder_eq_two_of_isSK skOrders_isSK]; norm_num
  have hh4 : |((4 : ℝ) ^ (-(1 / 4 : ℝ)) / 2)| ≤ 1 * (4 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hp : 0 < (4 : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    rw [abs_of_pos (by positivity), one_mul]; linarith
  have h1 := hstep₁ 4 (1 / 4) ((4 : ℝ) ^ (-(1 / 4 : ℝ)) / 2) (1 / 2) hmax1
    (by norm_num) (by norm_num) hh4 (by norm_num) (by norm_num)
  obtain ⟨C₂, c₂, hC₂, hc₂, hpoly⟩ := rem_moment_consequences_poly_confidence.{0}
    threeSpinOrders_isSKOrHigherOrder zero_lt_one hsq₂ zero_lt_one (by norm_num : (0 : ℝ) < 2)
  have hm3 : 2 * ((threeSpinOrders.minOrder : ℝ) + 2) / ((threeSpinOrders.minOrder : ℝ) - 1) ≤
      (5 : ℝ) := by
    have hmin : threeSpinOrders.minOrder = 3 := by
      have h1 := threeSpinOrders.minOrder_mem
      rw [threeSpinOrders_orders, Finset.mem_singleton] at h1; exact h1
    rw [hmin]; norm_num
  have hmax3 : threeSpinOrders.maxOrder = 3 := by
    have h1 := threeSpinOrders.maxOrder_mem
    rw [threeSpinOrders_orders, Finset.mem_singleton] at h1; exact h1
  obtain ⟨-, htau₂, N₁, hN₁_max, hstep₂⟩ := hpoly isSymmetricUnitVariance_gaussianReal hm3
    (integrable_abs_rpow_gaussianReal (by norm_num : (0 : ℝ) ≤ 5))
  have hN₁ : 3 ≤ N₁ := hmax3 ▸ hN₁_max
  refine ⟨⟨C₁, c₁, hC₁, hc₁, htau₁, h1.1,
      (h1.2 (isIIDDisorder_pi skOrders 4 isSymmetricUnitVariance_gaussianReal)).2 skOrders_isSK⟩,
    ⟨C₂, c₂, hC₂, hc₂, htau₂, N₁, hN₁, fun N hN ↦ ?_⟩⟩
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hhN : |((N : ℝ) ^ (-(1 / 4 : ℝ)) / 2)| ≤ 1 * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hp : 0 < (N : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hN_pos _
    rw [abs_of_pos (by positivity), one_mul]; linarith
  have h2 := hstep₂ N hN (1 / 2) ((N : ℝ) ^ (-(1 / 4 : ℝ)) / 2) (1 / 2)
    (by norm_num) (by norm_num) hhN (by norm_num) (by norm_num)
  exact ⟨h2.1,
    (h2.2 (isIIDDisorder_pi threeSpinOrders N isSymmetricUnitVariance_gaussianReal)).1
      threeSpinOrders_isHigherOrder⟩

end RemarkMomentConsequences

end Papers.arxiv_2610_37630

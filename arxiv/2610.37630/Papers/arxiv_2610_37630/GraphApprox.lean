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

public import Papers.arxiv_2610_37630.CutoffSelection
public import Papers.arxiv_2610_37630.HigherEvaluation
public import Papers.arxiv_2610_37630.SKEstimator

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unified Cluster-Expansion Algorithm (`alg:graph-approx`) and Proposition 5.2

Formalization under standard Lean axioms of Algorithm 4 and
Proposition 5.2 (`\label{prop:mean-square}`, `\eqref{eq:mean-square-guarantee}`,
`\eqref{eq:exact-enumeration-cost}`) in Section 5.1 of Qiang Wu, *"Approximate Counting for Mixed
$p$-Spin Glasses in Weak External Fields via Cluster Expansion"* (`arXiv:2610.37630v1`).

## Main declarations

- `Papers.arxiv_2610_37630.GraphApproxBaseReg`,
  `Papers.arxiv_2610_37630.graphApproxBaseEnv`,
  `Papers.arxiv_2610_37630.GraphApproxReg`, `Papers.arxiv_2610_37630.graphApproxEnv`,
  `Papers.arxiv_2610_37630.graphApproxBaseToReg`.
- `Papers.arxiv_2610_37630.graphApproxWithUAlg`, `Papers.arxiv_2610_37630.graphApproxAlg`.
- `Papers.arxiv_2610_37630.graphApproxWithUAlg_eval`,
  `Papers.arxiv_2610_37630.graphApproxAlg_eval`.
- `Papers.arxiv_2610_37630.graphApproxCostConst`,
  `Papers.arxiv_2610_37630.graphApproxCostExp`,
  `Papers.arxiv_2610_37630.graphApproxWithUAlg_ops_le`,
  `Papers.arxiv_2610_37630.graphApproxAlg_ops_le`.
- `Papers.arxiv_2610_37630.graphApproxWithUAlg_mean_square_higherOrder`,
  `Papers.arxiv_2610_37630.graphApprox_mean_square_higherOrder`,
  `Papers.arxiv_2610_37630.graphApproxWithUAlg_mean_square_sk`,
  `Papers.arxiv_2610_37630.graphApprox_mean_square_sk`,
  `Papers.arxiv_2610_37630.prop_mean_square`,
  `Papers.arxiv_2610_37630.prop_mean_square_witness`.

## Source correspondence

- `main.tex` (`arXiv:2610.37630v1`), Section 5.1
  (`\label{alg:graph-approx}`, `\eqref{eq:mean-square-guarantee}`,
  `\eqref{eq:exact-enumeration-cost}`, L1393–1458).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_37630

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

section RegistersAndAlgorithm

/-- Base register space for `graphApproxWithUAlg`, storing model parameters, inverse temperature
$\beta$, external field $h$, and disorder couplings $(J_e)_{e \in \mathcal E_N}$. -/
abbrev GraphApproxBaseReg (M : MixedSpinOrders) (N : ℕ) : Type :=
  ModelParamReg M ⊕ Fin 2 ⊕ Interaction M N

/-- Canonical environment for `GraphApproxBaseReg M N` (`inl r ↦ modelParamEnv M β₀ ρ₀ r`,
`inr (inl 0) ↦ β`, `inr (inl 1) ↦ h`, `inr (inr e) ↦ J e`). -/
noncomputable def graphApproxBaseEnv (M : MixedSpinOrders) (N : ℕ) (β₀ ρ₀ β h : ℝ)
    (J : Interaction M N → ℝ) : GraphApproxBaseReg M N → ℝ
  | Sum.inl r => modelParamEnv M β₀ ρ₀ r
  | Sum.inr (Sum.inl 0) => β
  | Sum.inr (Sum.inl 1) => h
  | Sum.inr (Sum.inr e) => J e

@[simp] lemma graphApproxBaseEnv_param (M : MixedSpinOrders) (N : ℕ) (β₀ ρ₀ β h : ℝ)
    (J : Interaction M N → ℝ) (r : ModelParamReg M) : graphApproxBaseEnv M N β₀ ρ₀ β h J
    (Sum.inl r) = modelParamEnv M β₀ ρ₀ r := by unfold graphApproxBaseEnv; rfl
@[simp] lemma graphApproxBaseEnv_beta (M : MixedSpinOrders) (N : ℕ) (β₀ ρ₀ β h : ℝ)
    (J : Interaction M N → ℝ) : graphApproxBaseEnv M N β₀ ρ₀ β h J (Sum.inr (Sum.inl 0)) = β := by
  unfold graphApproxBaseEnv; rfl
@[simp] lemma graphApproxBaseEnv_h (M : MixedSpinOrders) (N : ℕ) (β₀ ρ₀ β h : ℝ)
    (J : Interaction M N → ℝ) : graphApproxBaseEnv M N β₀ ρ₀ β h J (Sum.inr (Sum.inl 1)) = h := by
  unfold graphApproxBaseEnv; rfl
@[simp] lemma graphApproxBaseEnv_J (M : MixedSpinOrders) (N : ℕ) (β₀ ρ₀ β h : ℝ)
    (J : Interaction M N → ℝ) (e : Interaction M N) : graphApproxBaseEnv M N β₀ ρ₀ β h J
    (Sum.inr (Sum.inr e)) = J e := by unfold graphApproxBaseEnv; rfl

/-- Full register space for `graphApproxAlg`, storing model parameters, $(\beta, h, u)$, and
disorder couplings $(J_e)_{e \in \mathcal E_N}$. -/
abbrev GraphApproxReg (M : MixedSpinOrders) (N : ℕ) : Type :=
  ModelParamReg M ⊕ Fin 3 ⊕ Interaction M N

/-- Canonical environment for `GraphApproxReg M N` (`inl r ↦ modelParamEnv M β₀ ρ₀ r`,
`inr (inl 0) ↦ β`, `inr (inl 1) ↦ h`, `inr (inl 2) ↦ u`, `inr (inr e) ↦ J e`). -/
noncomputable def graphApproxEnv (M : MixedSpinOrders) (N : ℕ) (β₀ ρ₀ β h u : ℝ)
    (J : Interaction M N → ℝ) : GraphApproxReg M N → ℝ
  | Sum.inl r => modelParamEnv M β₀ ρ₀ r
  | Sum.inr (Sum.inl 0) => β
  | Sum.inr (Sum.inl 1) => h
  | Sum.inr (Sum.inl 2) => u
  | Sum.inr (Sum.inr e) => J e

@[simp] lemma graphApproxEnv_param (M : MixedSpinOrders) (N : ℕ) (β₀ ρ₀ β h u : ℝ)
    (J : Interaction M N → ℝ) (r : ModelParamReg M) : graphApproxEnv M N β₀ ρ₀ β h u J
    (Sum.inl r) = modelParamEnv M β₀ ρ₀ r := by unfold graphApproxEnv; rfl
@[simp] lemma graphApproxEnv_beta (M : MixedSpinOrders) (N : ℕ) (β₀ ρ₀ β h u : ℝ)
    (J : Interaction M N → ℝ) : graphApproxEnv M N β₀ ρ₀ β h u J (Sum.inr (Sum.inl 0)) = β := by
  unfold graphApproxEnv; rfl
@[simp] lemma graphApproxEnv_h (M : MixedSpinOrders) (N : ℕ) (β₀ ρ₀ β h u : ℝ)
    (J : Interaction M N → ℝ) : graphApproxEnv M N β₀ ρ₀ β h u J (Sum.inr (Sum.inl 1)) = h := by
  unfold graphApproxEnv; rfl
@[simp] lemma graphApproxEnv_u (M : MixedSpinOrders) (N : ℕ) (β₀ ρ₀ β h u : ℝ)
    (J : Interaction M N → ℝ) : graphApproxEnv M N β₀ ρ₀ β h u J (Sum.inr (Sum.inl 2)) = u := by
  unfold graphApproxEnv; rfl
@[simp] lemma graphApproxEnv_J (M : MixedSpinOrders) (N : ℕ) (β₀ ρ₀ β h u : ℝ)
    (J : Interaction M N → ℝ) (e : Interaction M N) : graphApproxEnv M N β₀ ρ₀ β h u J
    (Sum.inr (Sum.inr e)) = J e := by unfold graphApproxEnv; rfl

/-- Canonical embedding of `GraphApproxBaseReg M N` into `GraphApproxReg M N`. -/
def graphApproxBaseToReg (M : MixedSpinOrders) (N : ℕ) :
    GraphApproxBaseReg M N → GraphApproxReg M N
  | Sum.inl r => Sum.inl r
  | Sum.inr (Sum.inl j) => Sum.inr (Sum.inl j.castSucc)
  | Sum.inr (Sum.inr e) => Sum.inr (Sum.inr e)

@[simp] lemma graphApproxBaseToReg_inl (M : MixedSpinOrders) (N : ℕ) (r : ModelParamReg M) :
    graphApproxBaseToReg M N (Sum.inl r) = Sum.inl r := by unfold graphApproxBaseToReg; rfl
@[simp] lemma graphApproxBaseToReg_inr_inl (M : MixedSpinOrders) (N : ℕ) (j : Fin 2) :
    graphApproxBaseToReg M N (Sum.inr (Sum.inl j)) = Sum.inr (Sum.inl j.castSucc) := by
  unfold graphApproxBaseToReg; rfl
@[simp] lemma graphApproxBaseToReg_inr_inr (M : MixedSpinOrders) (N : ℕ) (e : Interaction M N) :
    graphApproxBaseToReg M N (Sum.inr (Sum.inr e)) = Sum.inr (Sum.inr e) := by
  unfold graphApproxBaseToReg; rfl

@[simp] lemma graphApproxEnv_comp_baseToReg (M : MixedSpinOrders) (N : ℕ) (β₀ ρ₀ β h u : ℝ)
    (J : Interaction M N → ℝ) : graphApproxEnv M N β₀ ρ₀ β h u J ∘ graphApproxBaseToReg M N =
      graphApproxBaseEnv M N β₀ ρ₀ β h J := by
  funext x; rcases x with r | j | e
  · rfl
  · fin_cases j <;> rfl
  · rfl

private noncomputable def sqAlg {ι : Type*} (x : RealAlg ι ℝ) : RealAlg ι ℝ :=
  (memoVal x).seqBind fun v ↦ mulAlg (readVal v) (readVal v)
@[simp] private lemma sqAlg_eval {ι : Type*} (x : RealAlg ι ℝ) (env : ι → ℝ) :
    (sqAlg x).eval env = (x.eval env) ^ 2 := by simp [sqAlg, sq]
@[simp] private lemma sqAlg_ops {ι : Type*} (x : RealAlg ι ℝ) (env : ι → ℝ) :
    (sqAlg x).ops env = x.ops env + 4 := by simp [sqAlg]

private noncomputable def edgeWeightTableAlg {ι : Type*} (M : MixedSpinOrders) (N : ℕ)
    (regMap : GraphApproxBaseReg M N → ι) (vBeta : MemoVal) :
    RealAlg ι (MemoTable (Interaction M N)) :=
  buildTable fun e : Interaction M N ↦ tanhAlg (divAlg
    (mulAlg (mulAlg (readVal vBeta)
        (RealAlg.readInput (regMap (Sum.inl (Sum.inr ⟨e.1.card, e.2⟩)))))
      (RealAlg.readInput (regMap (Sum.inr (Sum.inr e)))))
    (rpowAlg (RealAlg.ofNat N)
      (divAlg (subAlg (RealAlg.ofNat e.1.card) RealAlg.one) (RealAlg.ofNat 2))))

private noncomputable def skBranchAlg {ι : Type*} {M : MixedSpinOrders} (hSK : M.IsSK)
    (N k : ℕ) (ξ : SKRandomSeed N) (paramMap : ModelParamReg M → ι) (vH vLam : MemoVal)
    (ωTable : MemoTable (Interaction M N)) : RealAlg ι ℝ :=
  let lArg := divAlg (readVal vLam)
    (logAlg (divAlg RealAlg.one (sqAlg (reindexAlg paramMap (tempRatioAlg M)))))
  (ceilNatAlg lArg).seqBind fun L_raw ↦
    let L := max 1 L_raw
    have hL1 : 1 ≤ L := le_max_left 1 L_raw
    let rArg := expAlg (addAlg (mulAlg (RealAlg.ofNat 2) (RealAlg.ofNat L)) (readVal vLam))
    (ceilNatAlg rArg).seqBind fun R_raw ↦
      (buildAugPairTableFromEdgeTableAlg hSK N (readVal vH) ωTable).seqBind fun W ↦
        skSumFromPairAlg N (min k N) L (max 1 R_raw) hL1 ξ W

/-- Polymorphic Algorithm 4 parameterized by a register embedding
`regMap : GraphApproxBaseReg M N → ι` and a real sub-computation `uAlg` for the target MSE
parameter $u$. -/
noncomputable def graphApproxWithUAlg {ι : Type*} (M : MixedSpinOrders) (N : ℕ)
    (ξ : SKRandomSeed N) (regMap : GraphApproxBaseReg M N → ι) (uAlg : RealAlg ι ℝ) :
    RealAlg ι ℝ :=
  (memoVal uAlg).seqBind fun vU ↦
    (memoVal (RealAlg.readInput (regMap (Sum.inr (Sum.inl 0))))).seqBind fun vBeta ↦
      (memoVal (RealAlg.readInput (regMap (Sum.inr (Sum.inl 1))))).seqBind fun vH ↦
        (edgeWeightTableAlg M N regMap vBeta).seqBind fun ωTable ↦
          let paramMap : ModelParamReg M → ι := fun r ↦ regMap (Sum.inl r)
          (memoVal (logAlg (divAlg (reindexAlg paramMap (cutoffLambdaConstAlg M))
            (readVal vU)))).seqBind fun vLam ↦
            (memoVal (reindexAlg paramMap (cutoffRemainderScaleAlg M))).seqBind fun vNu ↦
              (reindexAlg paramMap (cutoffMinSizeAlg M)).seqBind fun N₀ ↦
                let exactBranch :=
                  localSpinAvgFromEdgeTableAlg M N Finset.univ (readVal vH) ωTable
                if N < N₀ then exactBranch
                else
                  let truncatedBranch : RealAlg ι ℝ :=
                    (selectVertexCutoffAlg M N paramMap (readVal vH) (readVal vLam)).seqBind
                      fun k ↦
                        let _ := Classical.propDecidable
                        if _ : M.IsHigherOrder then
                          supportSumFromEdgeTableAlg M N (min k N) (readVal vH) ωTable
                        else if hSK : M.IsSK then
                          skBranchAlg hSK N k ξ paramMap vH vLam ωTable
                        else RealAlg.zero
                  branchLt (readVal vLam) (mulAlg (readVal vNu) (RealAlg.ofNat N))
                    truncatedBranch exactBranch

/-- Algorithm 4: unified step-counted cluster-expansion approximation
for $\widehat Z_N(\beta, h; J)$ with target mean-square error $u$. -/
noncomputable def graphApproxAlg (M : MixedSpinOrders) (N : ℕ) (ξ : SKRandomSeed N) :
    RealAlg (GraphApproxReg M N) ℝ :=
  graphApproxWithUAlg M N ξ (graphApproxBaseToReg M N)
    (RealAlg.readInput (Sum.inr (Sum.inl 2)))

private lemma comp_paramMap_eq {ι : Type*} {M : MixedSpinOrders} {N : ℕ} {β₀ ρ₀ β h : ℝ}
    {J : Interaction M N → ℝ} {regMap : GraphApproxBaseReg M N → ι} {env : ι → ℝ}
    (henv : env ∘ regMap = graphApproxBaseEnv M N β₀ ρ₀ β h J) :
    env ∘ (fun r ↦ regMap (Sum.inl r)) = modelParamEnv M β₀ ρ₀ := by
  funext r; simpa using congr_fun henv (Sum.inl r)

private lemma regMap_beta_eq {ι : Type*} {M : MixedSpinOrders} {N : ℕ} {β₀ ρ₀ β h : ℝ}
    {J : Interaction M N → ℝ} {regMap : GraphApproxBaseReg M N → ι} {env : ι → ℝ}
    (henv : env ∘ regMap = graphApproxBaseEnv M N β₀ ρ₀ β h J) :
    env (regMap (Sum.inr (Sum.inl 0))) = β := by simpa using congr_fun henv (Sum.inr (Sum.inl 0))

private lemma regMap_h_eq {ι : Type*} {M : MixedSpinOrders} {N : ℕ} {β₀ ρ₀ β h : ℝ}
    {J : Interaction M N → ℝ} {regMap : GraphApproxBaseReg M N → ι} {env : ι → ℝ}
    (henv : env ∘ regMap = graphApproxBaseEnv M N β₀ ρ₀ β h J) :
    env (regMap (Sum.inr (Sum.inl 1))) = h := by simpa using congr_fun henv (Sum.inr (Sum.inl 1))

private lemma edgeWeightTableAlg_get {ι : Type*} {M : MixedSpinOrders} {N : ℕ}
    {β₀ ρ₀ β h : ℝ} {J : Interaction M N → ℝ} {regMap : GraphApproxBaseReg M N → ι}
    {env : ι → ℝ} (henv : env ∘ regMap = graphApproxBaseEnv M N β₀ ρ₀ β h J)
    {vBeta : MemoVal} (hvBeta : vBeta.val = β) :
    ((edgeWeightTableAlg M N regMap vBeta).eval env).get = edgeWeight M N β J := by
  funext e
  have h1 : env (regMap (Sum.inl (Sum.inr ⟨e.1.card, e.2⟩))) = M.coeff e.1.card := by
    simpa using congr_fun henv (Sum.inl (Sum.inr ⟨e.1.card, e.2⟩))
  have h2 : env (regMap (Sum.inr (Sum.inr e))) = J e := by
    simpa using congr_fun henv (Sum.inr (Sum.inr e))
  simp [edgeWeightTableAlg, hvBeta, h1, h2, edgeWeight_apply, scaledCoupling_apply]

private lemma log_inv_tempRatio_sq_pos {M : MixedSpinOrders} {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hsq : β₀ ^ 2 < secondMomentThresholdSq M) : 0 < Real.log (1 / (tempRatio M β₀) ^ 2) := by
  obtain ⟨h0, h1⟩ := tempRatio_mem_Ioo hβ₀ hsq
  exact Real.log_pos ((one_lt_div (sq_pos_of_pos h0)).mpr (by nlinarith))

private lemma one_le_skEdgeCutoff {M : MixedSpinOrders} (hM : M.IsSKOrHigherOrder)
    {β₀ ρ₀ u : ℝ} (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M) (hu0 : 0 < u)
    (hu1 : u < 1) : 1 ≤ ⌈Real.log (cutoffLambdaConst M β₀ ρ₀ / u) /
      Real.log (1 / (tempRatio M β₀) ^ 2)⌉₊ :=
  Nat.ceil_pos.mpr (div_pos (Real.log_pos ((one_lt_div hu0).mpr
    (hu1.trans (one_lt_cutoffLambdaConst hM hβ₀ hsq ρ₀)))) (log_inv_tempRatio_sq_pos hβ₀ hsq))

private lemma one_le_skTrialCount (L : ℕ) (Λ : ℝ) : 1 ≤ ⌈Real.exp (2 * (L : ℝ) + Λ)⌉₊ :=
  Nat.ceil_pos.mpr (Real.exp_pos _)

private lemma skEstimator_congr_params {M : MixedSpinOrders} {N : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) {D D' L L' R R' : ℕ} (hD : D = D') (hL : L = L') (hR : R = R')
    (h1 : 1 ≤ L) (h1' : 1 ≤ L') (ξ : SKRandomSeed N) :
    skEstimator h ω D L R h1 ξ = skEstimator h ω D' L' R' h1' ξ := by subst hD hL hR; rfl

/-- Seed-independence of `graphApproxWithUAlg` for pure higher-order mixtures ($p_m \ge 3$). -/
theorem graphApproxWithUAlg_eval_seed_indep_of_isHigherOrder {ι : Type*} {M : MixedSpinOrders}
    (hM : M.IsHigherOrder) {N : ℕ} (regMap : GraphApproxBaseReg M N → ι)
    (uAlg : RealAlg ι ℝ) (env : ι → ℝ) (ξ₁ ξ₂ : SKRandomSeed N) :
    (graphApproxWithUAlg M N ξ₁ regMap uAlg).eval env =
      (graphApproxWithUAlg M N ξ₂ regMap uAlg).eval env := by
  unfold graphApproxWithUAlg
  simp only [RealAlg.seqBind_eval]
  split_ifs with hN
  · rfl
  · simp only [branchLt_eval, RealAlg.seqBind_eval]

/-- Exact-enumeration evaluation of `graphApproxWithUAlg` when $N < N_0$ or
$u \le C_\Lambda e^{-\nu N}$. -/
theorem graphApproxWithUAlg_eval_exact {ι : Type*} {M : MixedSpinOrders}
    (hM : M.IsSKOrHigherOrder) {N : ℕ} (ξ : SKRandomSeed N)
    {β₀ ρ₀ β h : ℝ} (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M)
    (J : Interaction M N → ℝ) (regMap : GraphApproxBaseReg M N → ι) (uAlg : RealAlg ι ℝ)
    (env : ι → ℝ) (henv : env ∘ regMap = graphApproxBaseEnv M N β₀ ρ₀ β h J)
    (hu0 : 0 < uAlg.eval env)
    (hex : N < cutoffMinSize M β₀ ρ₀ ∨
      uAlg.eval env ≤ cutoffLambdaConst M β₀ ρ₀ *
        Real.exp (-cutoffRemainderScale M β₀ ρ₀ * (N : ℝ))) :
    (graphApproxWithUAlg M N ξ regMap uAlg).eval env = normPartitionFn M N β h J := by
  have hpar := comp_paramMap_eq henv
  have hβ := regMap_beta_eq henv; have hh := regMap_h_eq henv
  have hω := edgeWeightTableAlg_get henv
    (vBeta := (memoVal (RealAlg.readInput (regMap (Sum.inr (Sum.inl 0))))).eval env)
    (by simp [hβ])
  unfold graphApproxWithUAlg
  simp only [RealAlg.seqBind_eval, reindexAlg_eval, hpar, cutoffMinSizeAlg_eval]
  by_cases hlt : N < cutoffMinSize M β₀ ρ₀
  · simp only [hlt, ↓reduceIte, localSpinAvgFromEdgeTableAlg_eval, readVal_eval, val_memoVal_eval,
      RealAlg.readInput_eval, hh, hω, localSpinAvg_univ_edgeWeight]
  · simp only [hlt, ↓reduceIte, branchLt_eval, readVal_eval, val_memoVal_eval, logAlg_eval,
      divAlg_eval, reindexAlg_eval, hpar, cutoffLambdaConstAlg_eval, mulAlg_eval,
      cutoffRemainderScaleAlg_eval, RealAlg.ofNat_eval]
    rcases hex with hNlt | hu_le
    · exact absurd hNlt hlt
    · have hnot : ¬ (Real.log (cutoffLambdaConst M β₀ ρ₀ / uAlg.eval env) <
          cutoffRemainderScale M β₀ ρ₀ * (N : ℝ)) := by
        rw [log_div_lt_remainder_iff hM hβ₀ hsq N hu0]; exact not_lt.mpr hu_le
      simp only [hnot, ↓reduceIte, localSpinAvgFromEdgeTableAlg_eval, readVal_eval,
        val_memoVal_eval, RealAlg.readInput_eval, hh, hω, localSpinAvg_univ_edgeWeight]

/-- Higher-order truncated evaluation of `graphApproxWithUAlg` when $N \ge N_0$ and
$C_\Lambda e^{-\nu N} < u < 1$. -/
theorem graphApproxWithUAlg_eval_higherOrder {ι : Type*} {M : MixedSpinOrders}
    (hM : M.IsHigherOrder) {N : ℕ} (ξ : SKRandomSeed N)
    {β₀ ρ₀ β h : ℝ} (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M) (hρ₀ : 0 < ρ₀)
    (hN : cutoffMinSize M β₀ ρ₀ ≤ N) (hh_bd : |h| ≤ ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ)))
    (J : Interaction M N → ℝ) (regMap : GraphApproxBaseReg M N → ι) (uAlg : RealAlg ι ℝ)
    (env : ι → ℝ) (henv : env ∘ regMap = graphApproxBaseEnv M N β₀ ρ₀ β h J)
    (hu_lo : cutoffLambdaConst M β₀ ρ₀ * Real.exp (-cutoffRemainderScale M β₀ ρ₀ * (N : ℝ)) <
      uAlg.eval env)
    (hu_hi : uAlg.eval env < 1) :
    (graphApproxWithUAlg M N ξ regMap uAlg).eval env =
      higherRetainedSum M N h (edgeWeight M N β J)
        (selectVertexCutoff M β₀ ρ₀ N h
          (Real.log (cutoffLambdaConst M β₀ ρ₀ / uAlg.eval env))) := by
  have hM' : M.IsSKOrHigherOrder := (MixedSpinOrders.isSKOrHigherOrder_iff M).mpr (Or.inr hM)
  have hpar := comp_paramMap_eq henv
  have hβ := regMap_beta_eq henv; have hh := regMap_h_eq henv
  have hspec := selectVertexCutoff_spec hM' hβ₀ hsq hρ₀ hN hh_bd hu_lo hu_hi
  have hnot_lt : ¬ (N < cutoffMinSize M β₀ ρ₀) := not_lt.mpr hN
  have hω := edgeWeightTableAlg_get henv
    (vBeta := (memoVal (RealAlg.readInput (regMap (Sum.inr (Sum.inl 0))))).eval env)
    (by simp [hβ])
  unfold graphApproxWithUAlg
  simp only [RealAlg.seqBind_eval, val_memoVal_eval, RealAlg.readInput_eval, reindexAlg_eval,
    hpar, cutoffLambdaConstAlg_eval, cutoffRemainderScaleAlg_eval, cutoffMinSizeAlg_eval, hh,
    hnot_lt, ↓reduceIte, branchLt_eval, readVal_eval, logAlg_eval, divAlg_eval, mulAlg_eval,
    RealAlg.ofNat_eval, hspec.1.2, selectVertexCutoffAlg_eval M β₀ ρ₀ N _ _ _ env hpar, hM,
    ↓reduceDIte]
  rw [min_eq_left hspec.2.2.1, supportSumFromEdgeTableAlg_eval M N hspec.2.2.1, readVal_eval,
    val_memoVal_eval, RealAlg.readInput_eval, hh, hω]

/-- SK truncated evaluation of `graphApproxWithUAlg` when $N \ge N_0$ and
$C_\Lambda e^{-\nu N} < u < 1$. -/
theorem graphApproxWithUAlg_eval_sk {ι : Type*} {M : MixedSpinOrders}
    (hM : M.IsSK) {N : ℕ} (ξ : SKRandomSeed N)
    {β₀ ρ₀ β h : ℝ} (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M) (hρ₀ : 0 < ρ₀)
    (hN : cutoffMinSize M β₀ ρ₀ ≤ N) (hh_bd : |h| ≤ ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ)))
    (J : Interaction M N → ℝ) (regMap : GraphApproxBaseReg M N → ι) (uAlg : RealAlg ι ℝ)
    (env : ι → ℝ) (henv : env ∘ regMap = graphApproxBaseEnv M N β₀ ρ₀ β h J)
    (hu_lo : cutoffLambdaConst M β₀ ρ₀ * Real.exp (-cutoffRemainderScale M β₀ ρ₀ * (N : ℝ)) <
      uAlg.eval env)
    (hu_hi : uAlg.eval env < 1) :
    let u := uAlg.eval env
    let Λ := Real.log (cutoffLambdaConst M β₀ ρ₀ / u)
    let k := selectVertexCutoff M β₀ ρ₀ N h Λ
    let L := ⌈Λ / Real.log (1 / (tempRatio M β₀) ^ 2)⌉₊
    let R := ⌈Real.exp (2 * (L : ℝ) + Λ)⌉₊
    1 ≤ L ∧ ∀ hL1 : 1 ≤ L,
      (graphApproxWithUAlg M N ξ regMap uAlg).eval env =
        skEstimator h (edgeWeight M N β J) k L R hL1 ξ := by
  intro u Λ k L R
  have hM' : M.IsSKOrHigherOrder := (MixedSpinOrders.isSKOrHigherOrder_iff M).mpr (Or.inl hM)
  have hu0 : 0 < u := lt_trans (mul_pos (zero_lt_one.trans
    (one_lt_cutoffLambdaConst hM' hβ₀ hsq ρ₀)) (Real.exp_pos _)) hu_lo
  have hL1 : 1 ≤ L := one_le_skEdgeCutoff hM' hβ₀ hsq hu0 hu_hi
  refine ⟨hL1, fun hL1' ↦ ?_⟩
  have hpar := comp_paramMap_eq henv; have hβ := regMap_beta_eq henv; have hh := regMap_h_eq henv
  have hspec := selectVertexCutoff_spec hM' hβ₀ hsq hρ₀ hN hh_bd hu_lo hu_hi
  have hnot_lt : ¬ (N < cutoffMinSize M β₀ ρ₀) := not_lt.mpr hN
  have hnot_HO : ¬ M.IsHigherOrder := M.not_isHigherOrder_of_isSK hM
  have hω := edgeWeightTableAlg_get henv
    (vBeta := (memoVal (RealAlg.readInput (regMap (Sum.inr (Sum.inl 0))))).eval env)
    (by simp [hβ])
  have hL_eq : max 1 L = L := max_eq_right hL1
  have hR_eq : max 1 ⌈Real.exp (2 * ((max 1 L : ℕ) : ℝ) + Λ)⌉₊ = R := by
    rw [hL_eq]; exact max_eq_right (one_le_skTrialCount L Λ)
  unfold graphApproxWithUAlg skBranchAlg
  simp only [RealAlg.seqBind_eval, val_memoVal_eval, RealAlg.readInput_eval, reindexAlg_eval,
    hpar, cutoffLambdaConstAlg_eval, cutoffRemainderScaleAlg_eval, cutoffMinSizeAlg_eval, hh,
    hnot_lt, ↓reduceIte, branchLt_eval, readVal_eval, logAlg_eval, divAlg_eval, mulAlg_eval,
    RealAlg.ofNat_eval, hspec.1.2, selectVertexCutoffAlg_eval M β₀ ρ₀ N _ _ _ env hpar, hnot_HO,
    ↓reduceDIte, hM, ceilNatAlg_eval, RealAlg.one_eval, sqAlg_eval, tempRatioAlg_eval,
    expAlg_eval, addAlg_eval, Nat.cast_ofNat]
  rw [skSumFromPairAlg_eval hM N _ _ _ _ ξ h (edgeWeight M N β J) _ env fun u₁ v₁ ↦ by
    simp [hω, hh]]
  exact skEstimator_congr_params h (edgeWeight M N β J) (min_eq_left hspec.2.2.1) hL_eq hR_eq _
    hL1' ξ

/-- Unified exact evaluation theorem for `graphApproxWithUAlg`. -/
theorem graphApproxWithUAlg_eval {ι : Type*} {M : MixedSpinOrders}
    (hM : M.IsSKOrHigherOrder) {N : ℕ} (ξ : SKRandomSeed N)
    {β₀ ρ₀ β h : ℝ} (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M) (hρ₀ : 0 < ρ₀)
    (hh_bd : |h| ≤ ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ)))
    (J : Interaction M N → ℝ) (regMap : GraphApproxBaseReg M N → ι) (uAlg : RealAlg ι ℝ)
    (env : ι → ℝ) (henv : env ∘ regMap = graphApproxBaseEnv M N β₀ ρ₀ β h J)
    (hu0 : 0 < uAlg.eval env) (hu1 : uAlg.eval env < 1) :
    let u := uAlg.eval env
    let Λ := Real.log (cutoffLambdaConst M β₀ ρ₀ / u)
    let k := selectVertexCutoff M β₀ ρ₀ N h Λ
    let L := ⌈Λ / Real.log (1 / (tempRatio M β₀) ^ 2)⌉₊
    let R := ⌈Real.exp (2 * (L : ℝ) + Λ)⌉₊
    ((N < cutoffMinSize M β₀ ρ₀ ∨
        cutoffLambdaConst M β₀ ρ₀ * Real.exp (-cutoffRemainderScale M β₀ ρ₀ * (N : ℝ)) ≥ u) →
      (graphApproxWithUAlg M N ξ regMap uAlg).eval env = normPartitionFn M N β h J) ∧
    ((cutoffMinSize M β₀ ρ₀ ≤ N ∧
        cutoffLambdaConst M β₀ ρ₀ * Real.exp (-cutoffRemainderScale M β₀ ρ₀ * (N : ℝ)) < u) →
      M.IsHigherOrder →
      (graphApproxWithUAlg M N ξ regMap uAlg).eval env =
        higherRetainedSum M N h (edgeWeight M N β J) k) ∧
    ((cutoffMinSize M β₀ ρ₀ ≤ N ∧
        cutoffLambdaConst M β₀ ρ₀ * Real.exp (-cutoffRemainderScale M β₀ ρ₀ * (N : ℝ)) < u) →
      M.IsSK →
      1 ≤ L ∧ ∀ hL1 : 1 ≤ L,
        (graphApproxWithUAlg M N ξ regMap uAlg).eval env =
          skEstimator h (edgeWeight M N β J) k L R hL1 ξ) :=
  ⟨fun hex ↦ graphApproxWithUAlg_eval_exact hM ξ hβ₀ hsq J regMap uAlg env henv hu0 hex,
   fun htr hHO ↦ graphApproxWithUAlg_eval_higherOrder hHO ξ hβ₀ hsq hρ₀ htr.1 hh_bd J regMap uAlg
     env henv htr.2 hu1,
   fun htr hSK ↦ graphApproxWithUAlg_eval_sk hSK ξ hβ₀ hsq hρ₀ htr.1 hh_bd J regMap uAlg env
     henv htr.2 hu1⟩

/-- Exact-enumeration evaluation of `graphApproxAlg`. -/
theorem graphApproxAlg_eval_exact {M : MixedSpinOrders} (hM : M.IsSKOrHigherOrder) {N : ℕ}
    (ξ : SKRandomSeed N) {β₀ ρ₀ β h u : ℝ} (hβ₀ : 0 < β₀)
    (hsq : β₀ ^ 2 < secondMomentThresholdSq M) (J : Interaction M N → ℝ) (hu0 : 0 < u)
    (hex : N < cutoffMinSize M β₀ ρ₀ ∨
      cutoffLambdaConst M β₀ ρ₀ * Real.exp (-cutoffRemainderScale M β₀ ρ₀ * (N : ℝ)) ≥ u) :
    (graphApproxAlg M N ξ).eval (graphApproxEnv M N β₀ ρ₀ β h u J) =
      normPartitionFn M N β h J :=
  graphApproxWithUAlg_eval_exact hM ξ hβ₀ hsq J (graphApproxBaseToReg M N)
    (RealAlg.readInput (Sum.inr (Sum.inl 2))) (graphApproxEnv M N β₀ ρ₀ β h u J)
    (graphApproxEnv_comp_baseToReg M N β₀ ρ₀ β h u J) (by simpa using hu0) (by simpa using hex)

/-- Higher-order truncated evaluation of `graphApproxAlg`. -/
theorem graphApproxAlg_eval_higherOrder {M : MixedSpinOrders} (hM : M.IsHigherOrder) {N : ℕ}
    (ξ : SKRandomSeed N) {β₀ ρ₀ β h u : ℝ} (hβ₀ : 0 < β₀)
    (hsq : β₀ ^ 2 < secondMomentThresholdSq M) (hρ₀ : 0 < ρ₀)
    (hN : cutoffMinSize M β₀ ρ₀ ≤ N) (hh_bd : |h| ≤ ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ)))
    (J : Interaction M N → ℝ)
    (hu_lo : cutoffLambdaConst M β₀ ρ₀ * Real.exp (-cutoffRemainderScale M β₀ ρ₀ * (N : ℝ)) < u)
    (hu_hi : u < 1) :
    (graphApproxAlg M N ξ).eval (graphApproxEnv M N β₀ ρ₀ β h u J) =
      higherRetainedSum M N h (edgeWeight M N β J)
        (selectVertexCutoff M β₀ ρ₀ N h (Real.log (cutoffLambdaConst M β₀ ρ₀ / u))) := by
  simpa only [graphApproxAlg, RealAlg.readInput_eval, graphApproxEnv_u] using
    graphApproxWithUAlg_eval_higherOrder hM ξ hβ₀ hsq hρ₀ hN hh_bd J (graphApproxBaseToReg M N)
      (RealAlg.readInput (Sum.inr (Sum.inl 2))) (graphApproxEnv M N β₀ ρ₀ β h u J)
      (graphApproxEnv_comp_baseToReg M N β₀ ρ₀ β h u J)
      (by simpa using hu_lo) (by simpa using hu_hi)

/-- SK truncated evaluation of `graphApproxAlg`. -/
theorem graphApproxAlg_eval_sk {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (ξ : SKRandomSeed N) {β₀ ρ₀ β h u : ℝ} (hβ₀ : 0 < β₀)
    (hsq : β₀ ^ 2 < secondMomentThresholdSq M) (hρ₀ : 0 < ρ₀)
    (hN : cutoffMinSize M β₀ ρ₀ ≤ N) (hh_bd : |h| ≤ ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ)))
    (J : Interaction M N → ℝ)
    (hu_lo : cutoffLambdaConst M β₀ ρ₀ * Real.exp (-cutoffRemainderScale M β₀ ρ₀ * (N : ℝ)) < u)
    (hu_hi : u < 1) :
    let Λ := Real.log (cutoffLambdaConst M β₀ ρ₀ / u)
    let k := selectVertexCutoff M β₀ ρ₀ N h Λ
    let L := ⌈Λ / Real.log (1 / (tempRatio M β₀) ^ 2)⌉₊
    let R := ⌈Real.exp (2 * (L : ℝ) + Λ)⌉₊
    1 ≤ L ∧ ∀ hL1 : 1 ≤ L,
      (graphApproxAlg M N ξ).eval (graphApproxEnv M N β₀ ρ₀ β h u J) =
        skEstimator h (edgeWeight M N β J) k L R hL1 ξ := by
  simpa only [graphApproxAlg, RealAlg.readInput_eval, graphApproxEnv_u] using
    graphApproxWithUAlg_eval_sk hM ξ hβ₀ hsq hρ₀ hN hh_bd J (graphApproxBaseToReg M N)
      (RealAlg.readInput (Sum.inr (Sum.inl 2))) (graphApproxEnv M N β₀ ρ₀ β h u J)
      (graphApproxEnv_comp_baseToReg M N β₀ ρ₀ β h u J)
      (by simpa using hu_lo) (by simpa using hu_hi)

/-- Unified exact evaluation theorem for `graphApproxAlg`. -/
theorem graphApproxAlg_eval {M : MixedSpinOrders} (hM : M.IsSKOrHigherOrder) {N : ℕ}
    (ξ : SKRandomSeed N) {β₀ ρ₀ β h u : ℝ} (hβ₀ : 0 < β₀)
    (hsq : β₀ ^ 2 < secondMomentThresholdSq M) (hρ₀ : 0 < ρ₀)
    (hh_bd : |h| ≤ ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ))) (J : Interaction M N → ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) :
    let Λ := Real.log (cutoffLambdaConst M β₀ ρ₀ / u)
    let k := selectVertexCutoff M β₀ ρ₀ N h Λ
    let L := ⌈Λ / Real.log (1 / (tempRatio M β₀) ^ 2)⌉₊
    let R := ⌈Real.exp (2 * (L : ℝ) + Λ)⌉₊
    ((N < cutoffMinSize M β₀ ρ₀ ∨
        cutoffLambdaConst M β₀ ρ₀ * Real.exp (-cutoffRemainderScale M β₀ ρ₀ * (N : ℝ)) ≥ u) →
      (graphApproxAlg M N ξ).eval (graphApproxEnv M N β₀ ρ₀ β h u J) =
        normPartitionFn M N β h J) ∧
    ((cutoffMinSize M β₀ ρ₀ ≤ N ∧
        cutoffLambdaConst M β₀ ρ₀ * Real.exp (-cutoffRemainderScale M β₀ ρ₀ * (N : ℝ)) < u) →
      M.IsHigherOrder →
      (graphApproxAlg M N ξ).eval (graphApproxEnv M N β₀ ρ₀ β h u J) =
        higherRetainedSum M N h (edgeWeight M N β J) k) ∧
    ((cutoffMinSize M β₀ ρ₀ ≤ N ∧
        cutoffLambdaConst M β₀ ρ₀ * Real.exp (-cutoffRemainderScale M β₀ ρ₀ * (N : ℝ)) < u) →
      M.IsSK →
      1 ≤ L ∧ ∀ hL1 : 1 ≤ L,
        (graphApproxAlg M N ξ).eval (graphApproxEnv M N β₀ ρ₀ β h u J) =
          skEstimator h (edgeWeight M N β J) k L R hL1 ξ) := by
  simpa only [graphApproxAlg, RealAlg.readInput_eval, graphApproxEnv_u] using
    graphApproxWithUAlg_eval hM ξ hβ₀ hsq hρ₀ hh_bd J (graphApproxBaseToReg M N)
      (RealAlg.readInput (Sum.inr (Sum.inl 2))) (graphApproxEnv M N β₀ ρ₀ β h u J)
      (graphApproxEnv_comp_baseToReg M N β₀ ρ₀ β h u J) (by simpa using hu0) (by simpa using hu1)

end RegistersAndAlgorithm

section OperationCountBounds

/-- Model-only polynomial operation-count exponent for `graphApproxAlg` and `graphApproxWithUAlg`.
-/
noncomputable def graphApproxCostExp (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) : ℝ :=
  max (max ((M.maxOrder : ℝ) + 3) 7)
    (max (Real.log 2 / cutoffRemainderScale M β₀ ρ₀)
      (max (cutoffEnumExp M β₀ ρ₀ 2)
        (1 + (2 + Real.log 16) / Real.log (1 / (tempRatio M β₀) ^ 2) +
          cutoffEnumExp M β₀ ρ₀ 36)))

lemma graphApproxCostExp_def (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) :
    graphApproxCostExp M β₀ ρ₀ =
      max (max ((M.maxOrder : ℝ) + 3) 7)
        (max (Real.log 2 / cutoffRemainderScale M β₀ ρ₀)
          (max (cutoffEnumExp M β₀ ρ₀ 2)
            (1 + (2 + Real.log 16) / Real.log (1 / (tempRatio M β₀) ^ 2) +
              cutoffEnumExp M β₀ ρ₀ 36))) := by
  unfold graphApproxCostExp; rfl

lemma one_le_graphApproxCostExp (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) :
    1 ≤ graphApproxCostExp M β₀ ρ₀ := by
  rw [graphApproxCostExp_def]
  exact le_trans (by norm_num) ((le_max_right _ (7 : ℝ)).trans (le_max_left _ _))

lemma graphApproxCostExp_pos (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) :
    0 < graphApproxCostExp M β₀ ρ₀ :=
  zero_lt_one.trans_le (one_le_graphApproxCostExp M β₀ ρ₀)

/-- Model-only polynomial operation-count constant for `graphApproxAlg` and `graphApproxWithUAlg`.
-/
noncomputable def graphApproxCostConst (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) : ℝ :=
  let P := M.maxOrder
  let E := graphApproxCostExp M β₀ ρ₀
  let CΛ := max 1 (cutoffLambdaConst M β₀ ρ₀)
  let ν := max 0 (cutoffRemainderScale M β₀ ρ₀)
  let logInvθ := |Real.log (1 / (tempRatio M β₀) ^ 2)|
  let Kpre := 15 * ((P : ℝ) + 1) * 2 ^ P + 47 * ((P : ℝ) + 1) +
    3 * (cutoffMinSize M β₀ ρ₀ : ℝ) + 531
  let Kexact := 1 + localSpinEvalConst P * 2 ^ (P + 1) * (2 : ℝ) ^ cutoffMinSize M β₀ ρ₀
  let Kho := 18 * ((P : ℝ) + 1) + 246 + pureEvalCostConst P * 2 ^ (P + 3)
  let Ksk := 18 * ((P : ℝ) + 1) + 303 + 3 * ν / logInvθ + 6 * Real.exp 2 +
    64 * Real.exp 2 * skSumFromPairCostConst * (4 + 2 * ν / logInvθ) ^ 6
  (Kpre + max Kexact (max Kho Ksk)) * CΛ ^ E + 1

lemma graphApproxCostConst_def (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) :
    graphApproxCostConst M β₀ ρ₀ =
      (let P := M.maxOrder
       let E := graphApproxCostExp M β₀ ρ₀
       let CΛ := max 1 (cutoffLambdaConst M β₀ ρ₀)
       let ν := max 0 (cutoffRemainderScale M β₀ ρ₀)
       let logInvθ := |Real.log (1 / (tempRatio M β₀) ^ 2)|
       let Kpre := 15 * ((P : ℝ) + 1) * 2 ^ P + 47 * ((P : ℝ) + 1) +
         3 * (cutoffMinSize M β₀ ρ₀ : ℝ) + 531
       let Kexact := 1 + localSpinEvalConst P * 2 ^ (P + 1) * (2 : ℝ) ^ cutoffMinSize M β₀ ρ₀
       let Kho := 18 * ((P : ℝ) + 1) + 246 + pureEvalCostConst P * 2 ^ (P + 3)
       let Ksk := 18 * ((P : ℝ) + 1) + 303 + 3 * ν / logInvθ + 6 * Real.exp 2 +
         64 * Real.exp 2 * skSumFromPairCostConst * (4 + 2 * ν / logInvθ) ^ 6
       (Kpre + max Kexact (max Kho Ksk)) * CΛ ^ E + 1) := by
  unfold graphApproxCostConst; rfl

lemma graphApproxCostConst_pos (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) :
    0 < graphApproxCostConst M β₀ ρ₀ := by
  rw [graphApproxCostConst_def]
  have _ := (localSpinEvalConst_pos M.maxOrder).le
  have hKexact : 0 ≤ 1 + localSpinEvalConst M.maxOrder * 2 ^ (M.maxOrder + 1) *
      (2 : ℝ) ^ cutoffMinSize M β₀ ρ₀ := by positivity
  have hpow : 0 ≤ (max 1 (cutoffLambdaConst M β₀ ρ₀)) ^ graphApproxCostExp M β₀ ρ₀ := by
    positivity
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (add_nonneg (by positivity) (hKexact.trans (le_max_left _ _))) hpow) zero_lt_one

private lemma card_orders_le_maxOrder_add_one (M : MixedSpinOrders) :
    M.orders.card ≤ M.maxOrder + 1 :=
  (Finset.card_le_card (Finset.subset_iff.mpr fun _ hp ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (M.le_maxOrder hp)))).trans_eq (Finset.card_range _)

private lemma card_interaction_le (M : MixedSpinOrders) (N : ℕ) :
    Fintype.card (Interaction M N) ≤ (M.maxOrder + 1) * (N + 1) ^ M.maxOrder := by
  rw [card_interaction_univ]
  have hterm : ∀ p ∈ M.orders, Nat.choose N p ≤ (N + 1) ^ M.maxOrder := fun p hp ↦ by
    have hch : Nat.choose N p ≤ N ^ p := by
      have h1 := Nat.descFactorial_le_pow N p
      rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
      exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos p)).trans h1
    exact hch.trans ((Nat.pow_le_pow_left (Nat.le_succ N) p).trans
      (Nat.pow_le_pow_right (Nat.succ_pos N) (M.le_maxOrder hp)))
  calc ∑ p ∈ M.orders, Nat.choose N p
      ≤ M.orders.card * (N + 1) ^ M.maxOrder := by
        simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hterm
    _ ≤ (M.maxOrder + 1) * (N + 1) ^ M.maxOrder :=
        Nat.mul_le_mul_right _ (card_orders_le_maxOrder_add_one M)

private lemma nat_add_one_pow_le {N : ℕ} (hN1 : 1 ≤ N) (k : ℕ) :
    ((N : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ k * (N : ℝ) ^ k := by
  rw [← mul_pow]
  have hN : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  exact pow_le_pow_left₀ (by positivity) (by linarith) k

private lemma nr_dom {M : MixedSpinOrders} (hM : M.IsSKOrHigherOrder) {N : ℕ} (hN1 : 1 ≤ N)
    {β₀ ρ₀ u a b : ℝ} (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M)
    (hu0 : 0 < u) (hu1 : u < 1) (ha : a ≤ graphApproxCostExp M β₀ ρ₀)
    (hb : b ≤ graphApproxCostExp M β₀ ρ₀) :
    (N : ℝ) ^ a * (cutoffLambdaConst M β₀ ρ₀ / u) ^ b ≤
      (N : ℝ) ^ graphApproxCostExp M β₀ ρ₀ *
        (cutoffLambdaConst M β₀ ρ₀ / u) ^ graphApproxCostExp M β₀ ρ₀ := by
  have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hr : 1 ≤ cutoffLambdaConst M β₀ ρ₀ / u :=
    ((one_lt_div hu0).mpr (hu1.trans (one_lt_cutoffLambdaConst hM hβ₀ hsq ρ₀))).le
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hN_ge ha)
    (Real.rpow_le_rpow_of_exponent_le hr hb)
    (Real.rpow_nonneg (zero_le_one.trans hr) _) (Real.rpow_nonneg (zero_le_one.trans hN_ge) _)

private lemma exp_mul_log_ratio {M : MixedSpinOrders} (hM : M.IsSKOrHigherOrder)
    {β₀ ρ₀ u : ℝ} (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M)
    (hu0 : 0 < u) (c : ℝ) :
    Real.exp (c * Real.log (cutoffLambdaConst M β₀ ρ₀ / u)) =
      (cutoffLambdaConst M β₀ ρ₀ / u) ^ c := by
  have hC : 0 < cutoffLambdaConst M β₀ ρ₀ :=
    zero_lt_one.trans (one_lt_cutoffLambdaConst hM hβ₀ hsq ρ₀)
  rw [Real.rpow_def_of_pos (div_pos hC hu0), mul_comm]

private lemma edgeWeightTableAlg_ops_le {ι : Type*} (M : MixedSpinOrders) (N : ℕ)
    (regMap : GraphApproxBaseReg M N → ι) (vBeta : MemoVal) (env : ι → ℝ) :
    (edgeWeightTableAlg M N regMap vBeta).ops env ≤ 1 + 15 * Fintype.card (Interaction M N) := by
  unfold edgeWeightTableAlg
  refine (ops_buildTable_le _ env).trans ?_
  have hsum : ∑ e : Interaction M N, (tanhAlg (divAlg
      (mulAlg (mulAlg (readVal vBeta)
        (RealAlg.readInput (regMap (Sum.inl (Sum.inr ⟨e.1.card, e.2⟩)))))
        (RealAlg.readInput (regMap (Sum.inr (Sum.inr e)))))
      (rpowAlg (RealAlg.ofNat N)
        (divAlg (subAlg (RealAlg.ofNat e.1.card) RealAlg.one) (RealAlg.ofNat 2))))).ops env =
      14 * Fintype.card (Interaction M N) := by
    simp [tanhAlg_ops, divAlg_ops, mulAlg_ops, readVal_ops, RealAlg.readInput_ops,
      rpowAlg_ops, RealAlg.ofNat_ops, subAlg_ops, RealAlg.one_ops, mul_comm]
  omega

private lemma graphApprox_exact_ops_le {ι : Type*} {M : MixedSpinOrders}
    (hM : M.IsSKOrHigherOrder) {N : ℕ} (hN1 : 1 ≤ N)
    {β₀ ρ₀ : ℝ} (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hcond : N < cutoffMinSize M β₀ ρ₀ ∨
      cutoffRemainderScale M β₀ ρ₀ * (N : ℝ) ≤ Real.log (cutoffLambdaConst M β₀ ρ₀ / u))
    (vH : MemoVal) (ωTable : MemoTable (Interaction M N)) (env : ι → ℝ) :
    ((localSpinAvgFromEdgeTableAlg M N Finset.univ (readVal vH) ωTable).ops env : ℝ) ≤
      (1 + localSpinEvalConst M.maxOrder * 2 ^ (M.maxOrder + 1) *
          (2 : ℝ) ^ cutoffMinSize M β₀ ρ₀) *
        (N : ℝ) ^ graphApproxCostExp M β₀ ρ₀ *
        (cutoffLambdaConst M β₀ ρ₀ / u) ^ graphApproxCostExp M β₀ ρ₀ := by
  have hloc := localSpinAvgFromEdgeTableAlg_ops_le M N Finset.univ (readVal vH) ωTable env
  simp only [Finset.card_univ, Fintype.card_fin, readVal_ops, Nat.cast_one] at hloc
  have h1_le := nr_dom hM hN1 hβ₀ hsq hu0 hu1 (a := 0) (b := 0)
    (graphApproxCostExp_pos M β₀ ρ₀).le (graphApproxCostExp_pos M β₀ ρ₀).le
  simp only [Real.rpow_zero, mul_one] at h1_le
  have hNpow : ((N : ℝ) + 1) ^ (M.maxOrder + 1) ≤
      2 ^ (M.maxOrder + 1) * (N : ℝ) ^ ((M.maxOrder : ℝ) + 1) := by
    rw [show (M.maxOrder : ℝ) + 1 = ((M.maxOrder + 1 : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_natCast]
    exact nat_add_one_pow_le hN1 (M.maxOrder + 1)
  have hC_pos : 0 < cutoffLambdaConst M β₀ ρ₀ :=
    zero_lt_one.trans (one_lt_cutoffLambdaConst hM hβ₀ hsq ρ₀)
  have h2N : (2 : ℝ) ^ N ≤
      (2 : ℝ) ^ cutoffMinSize M β₀ ρ₀ *
        (cutoffLambdaConst M β₀ ρ₀ / u) ^ (Real.log 2 / cutoffRemainderScale M β₀ ρ₀) := by
    have hν := cutoffRemainderScale_pos hM hβ₀ hsq ρ₀
    rcases hcond with hNlt | hΛ
    · have hge1 : 1 ≤
          (cutoffLambdaConst M β₀ ρ₀ / u) ^ (Real.log 2 / cutoffRemainderScale M β₀ ρ₀) :=
        Real.one_le_rpow ((one_lt_div hu0).mpr
          (hu1.trans (one_lt_cutoffLambdaConst hM hβ₀ hsq ρ₀))).le
          (div_nonneg (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le hν.le)
      exact (pow_le_pow_right₀ (by norm_num) hNlt.le).trans
        (le_mul_of_one_le_right (by positivity) hge1)
    · have hN_le :
          (N : ℝ) ≤ Real.log (cutoffLambdaConst M β₀ ρ₀ / u) / cutoffRemainderScale M β₀ ρ₀ :=
        (le_div_iff₀ hν).mpr (by linarith)
      have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have hexp : (N : ℝ) * Real.log 2 ≤ (Real.log 2 / cutoffRemainderScale M β₀ ρ₀) *
          Real.log (cutoffLambdaConst M β₀ ρ₀ / u) :=
        (mul_le_mul_of_nonneg_right hN_le hlog2.le).trans_eq (by ring)
      have hpow2 : (2 : ℝ) ^ N ≤
          (cutoffLambdaConst M β₀ ρ₀ / u) ^ (Real.log 2 / cutoffRemainderScale M β₀ ρ₀) := by
        rw [show (2 : ℝ) ^ N = Real.exp ((N : ℝ) * Real.log 2) by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]]
        exact (Real.exp_le_exp.mpr hexp).trans_eq (exp_mul_log_ratio hM hβ₀ hsq (ρ₀ := ρ₀) hu0
          (Real.log 2 / cutoffRemainderScale M β₀ ρ₀))
      exact hpow2.trans (le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
  have hdom := nr_dom hM hN1 hβ₀ hsq hu0 hu1 (ρ₀ := ρ₀)
    (a := (M.maxOrder : ℝ) + 1) (b := Real.log 2 / cutoffRemainderScale M β₀ ρ₀)
    (by rw [graphApproxCostExp_def]; exact le_trans (by linarith) ((le_max_left _ 7).trans
      (le_max_left _ _)))
    (by rw [graphApproxCostExp_def]; exact (le_max_left _ _).trans (le_max_right _ _))
  have hmul : ((N : ℝ) + 1) ^ (M.maxOrder + 1) * (2 : ℝ) ^ N ≤
      (2 ^ (M.maxOrder + 1) * (2 : ℝ) ^ cutoffMinSize M β₀ ρ₀) *
        ((N : ℝ) ^ graphApproxCostExp M β₀ ρ₀ *
          (cutoffLambdaConst M β₀ ρ₀ / u) ^ graphApproxCostExp M β₀ ρ₀) :=
    (mul_le_mul hNpow h2N (by positivity) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left hdom (by positivity)).trans_eq' (by ring))
  have hprod := mul_le_mul_of_nonneg_left hmul (localSpinEvalConst_pos M.maxOrder).le
  linarith [hprod, hloc, h1_le]

private lemma graphApprox_hoBranch_ops_le {ι : Type*} {M : MixedSpinOrders}
    (hM : M.IsHigherOrder) {β₀ ρ₀ β h : ℝ} {N : ℕ} (hN : cutoffMinSize M β₀ ρ₀ ≤ N)
    (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M) (hρ₀ : 0 < ρ₀)
    (hh_bd : |h| ≤ ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ))) {J : Interaction M N → ℝ}
    (regMap : GraphApproxBaseReg M N → ι) (env : ι → ℝ)
    (henv : env ∘ regMap = graphApproxBaseEnv M N β₀ ρ₀ β h J)
    {u : ℝ} (hu_lo : cutoffLambdaConst M β₀ ρ₀ *
      Real.exp (-cutoffRemainderScale M β₀ ρ₀ * (N : ℝ)) < u) (hu_hi : u < 1)
    (vH vLam : MemoVal) (hvH : vH.val = h)
    (hvLam : vLam.val = Real.log (cutoffLambdaConst M β₀ ρ₀ / u))
    (ωTable : MemoTable (Interaction M N)) :
    let paramMap : ModelParamReg M → ι := fun r ↦ regMap (Sum.inl r)
    let k := (selectVertexCutoffAlg M N paramMap (readVal vH) (readVal vLam)).eval env
    ((selectVertexCutoffAlg M N paramMap (readVal vH) (readVal vLam)).ops env : ℝ) +
        ((supportSumFromEdgeTableAlg M N (min k N) (readVal vH) ωTable).ops env : ℝ) ≤
      (18 * ((M.maxOrder : ℝ) + 1) + 246 +
          pureEvalCostConst M.maxOrder * 2 ^ (M.maxOrder + 3)) *
        (N : ℝ) ^ graphApproxCostExp M β₀ ρ₀ *
        (cutoffLambdaConst M β₀ ρ₀ / u) ^ graphApproxCostExp M β₀ ρ₀ := by
  intro paramMap k
  have hM' : M.IsSKOrHigherOrder := (MixedSpinOrders.isSKOrHigherOrder_iff M).mpr (Or.inr hM)
  have hpar := comp_paramMap_eq henv
  have hC_pos : 0 < cutoffLambdaConst M β₀ ρ₀ :=
    zero_lt_one.trans (one_lt_cutoffLambdaConst hM' hβ₀ hsq ρ₀)
  have hu0 : 0 < u := lt_trans (mul_pos hC_pos (Real.exp_pos _)) hu_lo
  have hspec := selectVertexCutoff_spec hM' hβ₀ hsq hρ₀ hN hh_bd hu_lo hu_hi
  have hN1 : 1 ≤ N := (by have := (cutoffMinSize_bounds M β₀ ρ₀).2.1; omega : 1 ≤ N)
  have hk_ops : ((selectVertexCutoffAlg M N paramMap (readVal vH) (readVal vLam)).ops env : ℝ) ≤
      18 * ((M.maxOrder : ℝ) + 1) + 24 * (N : ℝ) + 222 := by
    have h1 := selectVertexCutoffAlg_ops_le M β₀ ρ₀ N paramMap (readVal vH) (readVal vLam) env hpar
    simp only [readVal_ops] at h1
    have hord := card_orders_le_maxOrder_add_one M
    exact_mod_cast (by omega : _ ≤ 18 * (M.maxOrder + 1) + 24 * N + 222)
  have hk_eq : k = selectVertexCutoff M β₀ ρ₀ N h (Real.log (cutoffLambdaConst M β₀ ρ₀ / u)) := by
    dsimp [k]; rw [selectVertexCutoffAlg_eval M β₀ ρ₀ N _ _ _ env hpar]; simp [hvH, hvLam]
  have hpec : 0 < pureEvalCostConst M.maxOrder := pureEvalCostConst_pos M.maxOrder
  have h0 := supportSumFromEdgeTableAlg_ops_le M N (min_le_right k N) (readVal vH) ωTable env
    (by simp)
  rw [min_eq_left (hk_eq ▸ hspec.2.2.1), hk_eq] at h0
  have h0' : ((supportSumFromEdgeTableAlg M N (selectVertexCutoff M β₀ ρ₀ N h
      (Real.log (cutoffLambdaConst M β₀ ρ₀ / u))) (readVal vH) ωTable).ops env : ℝ) ≤
      pureEvalCostConst M.maxOrder * ((N : ℝ) + 1) ^ (M.maxOrder + 3) *
        (cutoffLambdaConst M β₀ ρ₀ / u) ^ cutoffEnumExp M β₀ ρ₀ 2 :=
    (h0.trans (mul_le_mul_of_nonneg_left (hspec.2.2.2.2.2.2.2 2 (by norm_num))
      (by positivity))).trans_eq (by rw [pow_succ]; ring)
  have hpow3 : ((N : ℝ) + 1) ^ (M.maxOrder + 3) ≤
      2 ^ (M.maxOrder + 3) * (N : ℝ) ^ ((M.maxOrder : ℝ) + 3) := by
    rw [show (M.maxOrder : ℝ) + 3 = ((M.maxOrder + 3 : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_natCast]
    exact nat_add_one_pow_le hN1 (M.maxOrder + 3)
  have hdom_sup := nr_dom hM' hN1 hβ₀ hsq hu0 hu_hi (ρ₀ := ρ₀)
    (a := (M.maxOrder : ℝ) + 3) (b := cutoffEnumExp M β₀ ρ₀ 2)
    (by rw [graphApproxCostExp_def]; exact (le_max_left _ 7).trans (le_max_left _ _))
    (by rw [graphApproxCostExp_def]; exact
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hsup : ((supportSumFromEdgeTableAlg M N (min k N) (readVal vH) ωTable).ops env : ℝ) ≤
      pureEvalCostConst M.maxOrder * 2 ^ (M.maxOrder + 3) * (N : ℝ) ^ graphApproxCostExp M β₀ ρ₀ *
        (cutoffLambdaConst M β₀ ρ₀ / u) ^ graphApproxCostExp M β₀ ρ₀ := by
    rw [min_eq_left (hk_eq ▸ hspec.2.2.1), hk_eq]
    exact ((h0'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow3 hpec.le)
      (by positivity))).trans_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hdom_sup
        (by positivity : 0 ≤ pureEvalCostConst M.maxOrder * 2 ^ (M.maxOrder + 3))).trans_eq
        (by ring))
  have h1_le := nr_dom hM' hN1 hβ₀ hsq hu0 hu_hi (a := 0) (b := 0)
    (graphApproxCostExp_pos M β₀ ρ₀).le (graphApproxCostExp_pos M β₀ ρ₀).le
  have hN_le := nr_dom hM' hN1 hβ₀ hsq hu0 hu_hi (a := 1) (b := 0)
    (one_le_graphApproxCostExp M β₀ ρ₀) (graphApproxCostExp_pos M β₀ ρ₀).le
  simp only [Real.rpow_zero, Real.rpow_one, mul_one] at h1_le hN_le
  have hc1 := le_mul_of_one_le_right (by positivity : 0 ≤ 18 * ((M.maxOrder : ℝ) + 1) + 222) h1_le
  have hc2 := mul_le_mul_of_nonneg_left hN_le (by positivity : (0 : ℝ) ≤ 24)
  linarith

private lemma graphApprox_skBranch_ops_le {ι : Type*} {M : MixedSpinOrders} (hM : M.IsSK)
    {β₀ ρ₀ β h : ℝ} {N : ℕ} (hN : cutoffMinSize M β₀ ρ₀ ≤ N)
    (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M) (hρ₀ : 0 < ρ₀)
    (hh_bd : |h| ≤ ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ))) {J : Interaction M N → ℝ}
    (regMap : GraphApproxBaseReg M N → ι) (env : ι → ℝ)
    (henv : env ∘ regMap = graphApproxBaseEnv M N β₀ ρ₀ β h J)
    {u : ℝ} (hu_lo : cutoffLambdaConst M β₀ ρ₀ *
      Real.exp (-cutoffRemainderScale M β₀ ρ₀ * (N : ℝ)) < u) (hu_hi : u < 1)
    (vH vLam : MemoVal) (hvH : vH.val = h)
    (hvLam : vLam.val = Real.log (cutoffLambdaConst M β₀ ρ₀ / u))
    (ωTable : MemoTable (Interaction M N)) (ξ : SKRandomSeed N) :
    let paramMap : ModelParamReg M → ι := fun r ↦ regMap (Sum.inl r)
    let k := (selectVertexCutoffAlg M N paramMap (readVal vH) (readVal vLam)).eval env
    ((selectVertexCutoffAlg M N paramMap (readVal vH) (readVal vLam)).ops env : ℝ) +
        ((skBranchAlg hM N k ξ paramMap vH vLam ωTable).ops env : ℝ) ≤
      (18 * ((M.maxOrder : ℝ) + 1) + 303 +
        3 * (max 0 (cutoffRemainderScale M β₀ ρ₀)) / |Real.log (1 / (tempRatio M β₀) ^ 2)| +
        6 * Real.exp 2 +
        64 * Real.exp 2 * skSumFromPairCostConst *
          (4 + 2 * (max 0 (cutoffRemainderScale M β₀ ρ₀)) /
            |Real.log (1 / (tempRatio M β₀) ^ 2)|) ^ 6) *
        (N : ℝ) ^ graphApproxCostExp M β₀ ρ₀ *
        (cutoffLambdaConst M β₀ ρ₀ / u) ^ graphApproxCostExp M β₀ ρ₀ := by
  intro paramMap k
  have hM' : M.IsSKOrHigherOrder := (MixedSpinOrders.isSKOrHigherOrder_iff M).mpr (Or.inl hM)
  have hpar := comp_paramMap_eq henv
  have hC_pos := zero_lt_one.trans (one_lt_cutoffLambdaConst hM' hβ₀ hsq ρ₀)
  have hu0 : 0 < u := lt_trans (mul_pos hC_pos (Real.exp_pos _)) hu_lo
  have hspec := selectVertexCutoff_spec hM' hβ₀ hsq hρ₀ hN hh_bd hu_lo hu_hi
  have hN4 : 4 ≤ N := (cutoffMinSize_bounds M β₀ ρ₀).2.1.trans hN
  have hN1 : 1 ≤ N := by omega
  have hν_pos := cutoffRemainderScale_pos hM' hβ₀ hsq ρ₀
  have hlogθ_pos := log_inv_tempRatio_sq_pos hβ₀ hsq
  set Λ : ℝ := Real.log (cutoffLambdaConst M β₀ ρ₀ / u)
  set logInvθ : ℝ := Real.log (1 / (tempRatio M β₀) ^ 2)
  set ν : ℝ := cutoffRemainderScale M β₀ ρ₀
  set L_raw : ℕ := ⌈Λ / logInvθ⌉₊
  have hL1 : 1 ≤ L_raw := one_le_skEdgeCutoff hM' hβ₀ hsq hu0 hu_hi
  set L : ℕ := max 1 L_raw
  have hL_lt : (L : ℝ) < Λ / logInvθ + 1 := by
    dsimp [L]; rw [max_eq_right hL1]
    exact Nat.ceil_lt_add_one (div_nonneg hspec.1.1.le hlogθ_pos.le)
  have hL_N : (L : ℝ) ≤ (ν / logInvθ) * (N : ℝ) + 1 := by
    have hdiv : Λ / logInvθ ≤ (ν / logInvθ) * (N : ℝ) :=
      (div_le_div_of_nonneg_right hspec.1.2.le hlogθ_pos.le).trans_eq (by ring)
    linarith [hL_lt]
  set R_raw : ℕ := ⌈Real.exp (2 * (L : ℝ) + Λ)⌉₊
  set R : ℕ := max 1 R_raw
  have hR1 : 1 ≤ R := le_max_left 1 R_raw
  have hR_lt : (R : ℝ) ≤ 2 * Real.exp (2 * (L : ℝ) + Λ) := by
    dsimp [R]; rw [max_eq_right (one_le_skTrialCount L Λ)]
    have hc := Nat.ceil_lt_add_one (Real.exp_pos (2 * (L : ℝ) + Λ)).le
    have hΛ0 : 0 ≤ Λ := hspec.1.1.le
    have h1e : 1 ≤ Real.exp (2 * (L : ℝ) + Λ) := Real.one_le_exp (by positivity)
    linarith
  have hexp_2LΛ : Real.exp (2 * (L : ℝ) + Λ) ≤
      Real.exp 2 * (cutoffLambdaConst M β₀ ρ₀ / u) ^ (1 + 2 / logInvθ) := by
    have hmul_eq : 2 * (Λ / logInvθ) = (2 / logInvθ) * Λ := by ring
    calc Real.exp (2 * (L : ℝ) + Λ) ≤ Real.exp (2 + (1 + 2 / logInvθ) * Λ) :=
          Real.exp_le_exp.mpr (by linarith [hL_lt, hmul_eq])
      _ = Real.exp 2 * Real.exp ((1 + 2 / logInvθ) * Λ) := Real.exp_add _ _
      _ = _ := by rw [exp_mul_log_ratio hM' hβ₀ hsq hu0]
  have h16L : (16 : ℝ) ^ L ≤ 16 * (cutoffLambdaConst M β₀ ρ₀ / u) ^ (Real.log 16 / logInvθ) := by
    have hlog16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 16), ← Real.exp_nat_mul]
    have hle : (L : ℝ) * Real.log 16 ≤ Real.log 16 + (Real.log 16 / logInvθ) * Λ := by
      have hm := mul_le_mul_of_nonneg_right hL_lt.le hlog16.le
      linarith [show (Λ / logInvθ + 1) * Real.log 16 =
        Real.log 16 + (Real.log 16 / logInvθ) * Λ by ring]
    calc Real.exp ((L : ℝ) * Real.log 16)
        ≤ Real.exp (Real.log 16 + (Real.log 16 / logInvθ) * Λ) := Real.exp_le_exp.mpr hle
      _ = Real.exp (Real.log 16) * Real.exp ((Real.log 16 / logInvθ) * Λ) := Real.exp_add _ _
      _ = _ := by rw [Real.exp_log (by norm_num), exp_mul_log_ratio hM' hβ₀ hsq hu0]
  have hk_ops : (selectVertexCutoffAlg M N paramMap (readVal vH) (readVal vLam)).ops env ≤
      18 * M.orders.card + 24 * N + 222 := by
    have h := selectVertexCutoffAlg_ops_le M β₀ ρ₀ N paramMap (readVal vH) (readVal vLam) env hpar
    simp only [readVal_ops] at h; omega
  set lArg := divAlg (readVal (ι := ι) vLam)
    (logAlg (divAlg RealAlg.one (sqAlg (reindexAlg paramMap (tempRatioAlg M)))))
  have hl_eval : lArg.eval env = Λ / logInvθ := by
    dsimp [lArg, paramMap]; simp [hvLam, hpar, Λ, logInvθ]
  have hl_ops : (ceilNatAlg lArg).ops env ≤ 3 * L + 20 := by
    have hc := ceilNatAlg_ops_le lArg env
    have ht := tempRatioAlg_ops_le M (modelParamEnv M β₀ ρ₀)
    have hlArg_ops : lArg.ops env ≤ 17 := by
      dsimp [lArg, paramMap]
      simp only [divAlg_ops, readVal_ops, logAlg_ops, RealAlg.one_ops, sqAlg_ops,
        reindexAlg_ops, hpar]; omega
    rw [hl_eval] at hc; have : L_raw ≤ L := le_max_right 1 L_raw; omega
  have hr_ops : (ceilNatAlg (expAlg (addAlg (mulAlg (RealAlg.ofNat 2) (RealAlg.ofNat L))
      (readVal vLam)))).ops env ≤ 3 * R + 9 := by
    have hc := ceilNatAlg_ops_le
      (expAlg (addAlg (mulAlg (RealAlg.ofNat 2) (RealAlg.ofNat L)) (readVal vLam))) env
    simp only [expAlg_ops, addAlg_ops, mulAlg_ops, RealAlg.ofNat_ops, readVal_ops, expAlg_eval,
      addAlg_eval, mulAlg_eval, RealAlg.ofNat_eval, readVal_eval, hvLam, Nat.cast_ofNat] at hc
    have : R_raw ≤ R := le_max_right 1 R_raw; omega
  have haug_ops : (buildAugPairTableFromEdgeTableAlg hM N (readVal vH) ωTable).ops env ≤
      1 + 6 * (N + 1) ^ 2 := by
    simpa [readVal_ops] using buildAugPairTableFromEdgeTableAlg_ops_le hM N (readVal vH) ωTable env
  have hk_eq : k = selectVertexCutoff M β₀ ρ₀ N h Λ := by
    dsimp [k]; rw [selectVertexCutoffAlg_eval M β₀ ρ₀ N paramMap _ _ env hpar]; simp [hvH, hvLam]
  have hmin_k : min k N = k := min_eq_left (hk_eq ▸ hspec.2.2.1)
  have hE_ge7 : (7 : ℝ) ≤ graphApproxCostExp M β₀ ρ₀ := by
    rw [graphApproxCostExp_def]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hE_geSK : (1 + 2 / logInvθ) + Real.log 16 / logInvθ + cutoffEnumExp M β₀ ρ₀ 36 ≤
      graphApproxCostExp M β₀ ρ₀ := by
    rw [graphApproxCostExp_def]
    exact (show (1 + 2 / logInvθ) + Real.log 16 / logInvθ + cutoffEnumExp M β₀ ρ₀ 36 =
      1 + (2 + Real.log 16) / logInvθ + cutoffEnumExp M β₀ ρ₀ 36 by ring) ▸
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hE_geR : 1 + 2 / logInvθ ≤ graphApproxCostExp M β₀ ρ₀ := by
    have hlog16 : 0 ≤ Real.log 16 / logInvθ :=
      div_nonneg (Real.log_pos (by norm_num : (1 : ℝ) < 16)).le hlogθ_pos.le
    have hc36 := (cutoffEnumExp_pos hM' β₀ ρ₀ (by norm_num : (1 : ℝ) ≤ 36)).le
    linarith
  have hsk_ops : ((skSumFromPairAlg N (min k N) L R (le_max_left 1 L_raw) ξ
      ((buildAugPairTableFromEdgeTableAlg hM N (readVal vH) ωTable).eval env)).ops env : ℝ) ≤
      64 * Real.exp 2 * skSumFromPairCostConst * (4 + 2 * ν / logInvθ) ^ 6 *
        (N : ℝ) ^ graphApproxCostExp M β₀ ρ₀ *
        (cutoffLambdaConst M β₀ ρ₀ / u) ^ graphApproxCostExp M β₀ ρ₀ := by
    have hskc : 0 ≤ skSumFromPairCostConst := skSumFromPairCostConst_pos.le
    have h0 := skSumFromPairAlg_ops_le N (min k N) L R (le_max_left 1 L_raw) hR1 ξ
      ((buildAugPairTableFromEdgeTableAlg hM N (readVal vH) ωTable).eval env) env
    have hsum36 := hspec.2.2.2.2.2.2.2 36 (by norm_num)
    rw [← hk_eq, ← hmin_k] at hsum36
    have hNr1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hratio_pos : 0 < cutoffLambdaConst M β₀ ρ₀ / u := div_pos hC_pos hu0
    have hN2L : (N : ℝ) + 2 * (L : ℝ) + 1 ≤ (4 + 2 * ν / logInvθ) * (N : ℝ) := by
      have : 2 * (ν / logInvθ * (N : ℝ)) = (2 * ν / logInvθ) * (N : ℝ) := by ring
      nlinarith [hL_N, hNr1]
    have hN2L6 : ((N : ℝ) + 2 * (L : ℝ) + 1) ^ 6 ≤ (4 + 2 * ν / logInvθ) ^ 6 * (N : ℝ) ^ 6 :=
      (pow_le_pow_left₀ (by positivity) hN2L 6).trans_eq (mul_pow _ _ 6)
    have hR_bd : (R : ℝ) ≤ 2 * Real.exp 2 * (cutoffLambdaConst M β₀ ρ₀ / u) ^ (1 + 2 / logInvθ) :=
      by linarith [hR_lt, hexp_2LΛ]
    have hsum36_bd : ∑ j ∈ range (min k N + 1), (Nat.choose N j : ℝ) * (36 : ℝ) ^ j ≤
        2 * (N : ℝ) * (cutoffLambdaConst M β₀ ρ₀ / u) ^ cutoffEnumExp M β₀ ρ₀ 36 :=
      hsum36.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hratio_pos.le _))
    have hdom := nr_dom hM' hN1 hβ₀ hsq hu0 hu_hi hE_ge7 hE_geSK
    have hprod_nr : (N : ℝ) ^ 6 * (N : ℝ) *
        ((cutoffLambdaConst M β₀ ρ₀ / u) ^ (1 + 2 / logInvθ) *
          (cutoffLambdaConst M β₀ ρ₀ / u) ^ (Real.log 16 / logInvθ) *
          (cutoffLambdaConst M β₀ ρ₀ / u) ^ cutoffEnumExp M β₀ ρ₀ 36) ≤
        (N : ℝ) ^ graphApproxCostExp M β₀ ρ₀ *
          (cutoffLambdaConst M β₀ ρ₀ / u) ^ graphApproxCostExp M β₀ ρ₀ := by
      rw [← pow_succ, ← Real.rpow_natCast, ← Real.rpow_add hratio_pos, ← Real.rpow_add hratio_pos]
      simpa using hdom
    have h4 : skSumFromPairCostConst * (R : ℝ) * ((N : ℝ) + 2 * (L : ℝ) + 1) ^ 6 * (16 : ℝ) ^ L *
          ∑ j ∈ range (min k N + 1), (Nat.choose N j : ℝ) * (36 : ℝ) ^ j ≤
        (64 * Real.exp 2 * skSumFromPairCostConst * (4 + 2 * ν / logInvθ) ^ 6) *
          ((N : ℝ) ^ 6 * (N : ℝ) * ((cutoffLambdaConst M β₀ ρ₀ / u) ^ (1 + 2 / logInvθ) *
            (cutoffLambdaConst M β₀ ρ₀ / u) ^ (Real.log 16 / logInvθ) *
            (cutoffLambdaConst M β₀ ρ₀ / u) ^ cutoffEnumExp M β₀ ρ₀ 36)) := by
      refine (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hR_bd hskc)
        hN2L6 (by positivity) (by positivity)) h16L (by positivity) (by positivity))
        hsum36_bd (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).trans_eq (by ring)
    exact (h0.trans h4).trans
      ((mul_le_mul_of_nonneg_left hprod_nr (by positivity)).trans_eq (by ring))
  have htot_nat : (selectVertexCutoffAlg M N paramMap (readVal vH) (readVal vLam)).ops env +
        (skBranchAlg hM N k ξ paramMap vH vLam ωTable).ops env ≤
      (18 * M.orders.card + 24 * N + 222) + (3 * L + 20) + (3 * R + 9) + (1 + 6 * (N + 1) ^ 2) +
        (skSumFromPairAlg N (min k N) L R (le_max_left 1 L_raw) ξ
          ((buildAugPairTableFromEdgeTableAlg hM N (readVal vH) ωTable).eval env)).ops env := by
    unfold skBranchAlg; simp only [RealAlg.seqBind_ops]
    have hL_eval : max 1 ((ceilNatAlg lArg).eval env) = L := by
      dsimp [L, L_raw]; rw [ceilNatAlg_eval, hl_eval]
    have hr_ops' : (ceilNatAlg (expAlg (addAlg (mulAlg (RealAlg.ofNat 2)
        (RealAlg.ofNat (max 1 ((ceilNatAlg lArg).eval env)))) (readVal vLam)))).ops env ≤
        3 * R + 9 := by rw [hL_eval]; exact hr_ops
    have hr_eval' : (ceilNatAlg (expAlg (addAlg (mulAlg (RealAlg.ofNat 2)
        (RealAlg.ofNat (max 1 ((ceilNatAlg lArg).eval env)))) (readVal vLam)))).eval env =
        R_raw := by rw [hL_eval]; simp [ceilNatAlg_eval, hvLam, Λ, R_raw]
    have hsk_eq : ∀ {L₁ R₁} (h1 : 1 ≤ L₁), L₁ = L → R₁ = R → (skSumFromPairAlg N (min k N) L₁ R₁
        h1 ξ ((buildAugPairTableFromEdgeTableAlg hM N (readVal vH) ωTable).eval env) :
          RealAlg ι ℝ).ops env = (skSumFromPairAlg N (min k N) L R (le_max_left 1 L_raw) ξ
        ((buildAugPairTableFromEdgeTableAlg hM N (readVal vH) ωTable).eval env) :
          RealAlg ι ℝ).ops env := fun _ hLe hRe ↦ by subst hLe; subst hRe; rfl
    dsimp only [lArg] at hl_ops hL_eval hr_ops' hr_eval'
    rw [hsk_eq (le_max_left 1 _) hL_eval (by simpa [R] using congrArg (max 1) hr_eval')]
    omega
  have htot_r : ((selectVertexCutoffAlg M N paramMap (readVal vH) (readVal vLam)).ops env : ℝ) +
        ((skBranchAlg hM N k ξ paramMap vH vLam ωTable).ops env : ℝ) ≤
      (18 * ((M.maxOrder : ℝ) + 1) + 24 * (N : ℝ) + 222) + (3 * (L : ℝ) + 20) +
        (3 * (R : ℝ) + 9) + (1 + 6 * ((N : ℝ) + 1) ^ 2) + ((skSumFromPairAlg N (min k N) L R
          (le_max_left 1 L_raw) ξ ((buildAugPairTableFromEdgeTableAlg hM N
            (readVal vH) ωTable).eval env)).ops env : ℝ) := by
    have hord : (M.orders.card : ℝ) ≤ (M.maxOrder : ℝ) + 1 :=
      by exact_mod_cast card_orders_le_maxOrder_add_one M
    have htr : _ ≤ _ := Nat.cast_le (α := ℝ) |>.mpr htot_nat; push_cast at htr; linarith
  have h1_le := nr_dom hM' hN1 hβ₀ hsq hu0 hu_hi (a := 0) (b := 0)
    (graphApproxCostExp_pos M β₀ ρ₀).le (graphApproxCostExp_pos M β₀ ρ₀).le
  have hN_le := nr_dom hM' hN1 hβ₀ hsq hu0 hu_hi (a := 1) (b := 0)
    (one_le_graphApproxCostExp M β₀ ρ₀) (graphApproxCostExp_pos M β₀ ρ₀).le
  have hN2_le := nr_dom hM' hN1 hβ₀ hsq hu0 hu_hi (a := 2) (b := 0)
    (by linarith) (graphApproxCostExp_pos M β₀ ρ₀).le
  have hR_le := nr_dom hM' hN1 hβ₀ hsq hu0 hu_hi (a := 0) (b := 1 + 2 / logInvθ)
    (graphApproxCostExp_pos M β₀ ρ₀).le hE_geR
  simp only [Real.rpow_zero, Real.rpow_one, one_mul, mul_one,
    show (N : ℝ) ^ (2 : ℝ) = (N : ℝ) ^ 2 by norm_cast] at h1_le hN_le hN2_le hR_le
  have haug_r : 1 + 6 * ((N : ℝ) + 1) ^ 2 ≤ 1 + 24 * (N : ℝ) ^ 2 := by
    linarith [nat_add_one_pow_le hN1 2]
  have hR_r : 3 * (R : ℝ) ≤ 6 * Real.exp 2 *
      (cutoffLambdaConst M β₀ ρ₀ / u) ^ (1 + 2 / logInvθ) := by linarith [hR_lt, hexp_2LΛ]
  have hpre1 := le_mul_of_one_le_right (by positivity : 0 ≤ 18 * ((M.maxOrder : ℝ) + 1) + 255) h1_le
  have hpre2 := mul_le_mul_of_nonneg_left hN_le (by positivity : (0 : ℝ) ≤ 24)
  have hpre3 := mul_le_mul_of_nonneg_left hN2_le (by positivity : (0 : ℝ) ≤ 24)
  have hpre4 : (3 * (ν / logInvθ)) * (N : ℝ) ≤ (3 * ν / logInvθ) *
      ((N : ℝ) ^ graphApproxCostExp M β₀ ρ₀ *
        (cutoffLambdaConst M β₀ ρ₀ / u) ^ graphApproxCostExp M β₀ ρ₀) :=
    (mul_le_mul_of_nonneg_left hN_le (by positivity : 0 ≤ 3 * ν / logInvθ)).trans_eq' (by ring)
  have hpre5 := mul_le_mul_of_nonneg_left hR_le (by positivity : 0 ≤ 6 * Real.exp 2)
  rw [max_eq_right hν_pos.le, abs_of_pos hlogθ_pos]; linarith [hL_N]

private lemma graphApproxWithUAlg_ops_body_le {ι : Type*} {M : MixedSpinOrders}
    (hM : M.IsSKOrHigherOrder) {N : ℕ} (ξ : SKRandomSeed N) {β₀ ρ₀ β h : ℝ}
    (hr : InWeakFieldRegime M β₀ ρ₀ N β h) (hN : M.maxOrder ≤ N) (J : Interaction M N → ℝ)
    (regMap : GraphApproxBaseReg M N → ι) (uAlg : RealAlg ι ℝ) (env : ι → ℝ)
    (henv : env ∘ regMap = graphApproxBaseEnv M N β₀ ρ₀ β h J)
    (hu0 : 0 < uAlg.eval env) (hu1 : uAlg.eval env < 1) :
    ((graphApproxWithUAlg M N ξ regMap uAlg).ops env : ℝ) ≤ (uAlg.ops env : ℝ) +
      (graphApproxCostConst M β₀ ρ₀ - 1) * (N : ℝ) ^ graphApproxCostExp M β₀ ρ₀ *
        (uAlg.eval env) ^ (-graphApproxCostExp M β₀ ρ₀) := by
  have hβ₀ := hr.beta0_pos; have hsq := hr.beta0_sq_lt
  have hρ₀ := hr.rho0_pos; have hh_bd := hr.abs_h_le
  have hpar := comp_paramMap_eq henv; have hh := regMap_h_eq henv
  have hN1 : 1 ≤ N := (by have := M.two_le_maxOrder; omega : 1 ≤ N)
  have hC1 := one_lt_cutoffLambdaConst hM hβ₀ hsq ρ₀; have hC_pos := zero_lt_one.trans hC1
  set u := uAlg.eval env; set Λ := Real.log (cutoffLambdaConst M β₀ ρ₀ / u)
  set ν := cutoffRemainderScale M β₀ ρ₀; set E := graphApproxCostExp M β₀ ρ₀; set P := M.maxOrder
  set CΛ := max 1 (cutoffLambdaConst M β₀ ρ₀)
  have hCΛ_eq : CΛ = cutoffLambdaConst M β₀ ρ₀ := max_eq_right hC1.le
  set logInvθ := |Real.log (1 / (tempRatio M β₀) ^ 2)|
  set Kpre : ℝ := 15 * ((P : ℝ) + 1) * 2 ^ P + 47 * ((P : ℝ) + 1) +
    3 * (cutoffMinSize M β₀ ρ₀ : ℝ) + 531
  set Kexact : ℝ := 1 + localSpinEvalConst P * 2 ^ (P + 1) * (2 : ℝ) ^ cutoffMinSize M β₀ ρ₀
  set Kho : ℝ := 18 * ((P : ℝ) + 1) + 246 + pureEvalCostConst P * 2 ^ (P + 3)
  set Ksk : ℝ := 18 * ((P : ℝ) + 1) + 303 + 3 * (max 0 ν) / logInvθ + 6 * Real.exp 2 +
    64 * Real.exp 2 * skSumFromPairCostConst * (4 + 2 * (max 0 ν) / logInvθ) ^ 6
  set Kbranch := max Kexact (max Kho Ksk)
  have h1_le := nr_dom hM hN1 hβ₀ hsq hu0 hu1 (ρ₀ := ρ₀) (a := 0) (b := 0)
    (graphApproxCostExp_pos M β₀ ρ₀).le (graphApproxCostExp_pos M β₀ ρ₀).le
  have hP_le := nr_dom hM hN1 hβ₀ hsq hu0 hu1 (ρ₀ := ρ₀) (a := P) (b := 0)
    (by rw [graphApproxCostExp_def]; exact le_trans (by linarith) ((le_max_left _ 7).trans
      (le_max_left _ _))) (graphApproxCostExp_pos M β₀ ρ₀).le
  simp only [Real.rpow_zero, mul_one, Real.rpow_natCast] at h1_le hP_le
  have hpre_le : (15 * (Fintype.card (Interaction M N) : ℝ) + 47 * (M.orders.card : ℝ) +
      3 * (cutoffMinSize M β₀ ρ₀ : ℝ) + 531) ≤
      Kpre * (N : ℝ) ^ E * (cutoffLambdaConst M β₀ ρ₀ / u) ^ E := by
    have hcard : (Fintype.card (Interaction M N) : ℝ) ≤
        ((P : ℝ) + 1) * 2 ^ P * (N : ℝ) ^ E * (cutoffLambdaConst M β₀ ρ₀ / u) ^ E :=
      ((Nat.cast_le.mpr (card_interaction_le M N) |>.trans_eq (by push_cast; rfl)).trans
        (mul_le_mul_of_nonneg_left (nat_add_one_pow_le hN1 P) (by positivity))).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP_le (by positivity))
          (by positivity)).trans_eq (by ring))
    have hord : (M.orders.card : ℝ) ≤ (P : ℝ) + 1 :=
      by exact_mod_cast card_orders_le_maxOrder_add_one M
    have hrem : 47 * (M.orders.card : ℝ) + 3 * (cutoffMinSize M β₀ ρ₀ : ℝ) + 531 ≤
        (47 * ((P : ℝ) + 1) + 3 * (cutoffMinSize M β₀ ρ₀ : ℝ) + 531) *
          (N : ℝ) ^ E * (cutoffLambdaConst M β₀ ρ₀ / u) ^ E :=
      (le_mul_of_one_le_right (by positivity : 0 ≤ 47 * ((P : ℝ) + 1) +
        3 * (cutoffMinSize M β₀ ρ₀ : ℝ) + 531) h1_le).trans' (by linarith) |>.trans_eq (by ring)
    dsimp [Kpre]; linarith
  have hlam := cutoffLambdaConstAlg_ops_le M (modelParamEnv M β₀ ρ₀)
  have hnu := cutoffRemainderScaleAlg_ops_le M (modelParamEnv M β₀ ρ₀)
  have hn0 := cutoffMinSizeAlg_ops_le M β₀ ρ₀
  have hbody : ((graphApproxWithUAlg M N ξ regMap uAlg).ops env : ℝ) ≤ (uAlg.ops env : ℝ) +
      (Kpre + Kbranch) * (N : ℝ) ^ E * (cutoffLambdaConst M β₀ ρ₀ / u) ^ E := by
    let vU := (memoVal uAlg).eval env
    let vBeta := (memoVal (RealAlg.readInput (regMap (Sum.inr (Sum.inl 0))))).eval env
    let vH := (memoVal (RealAlg.readInput (regMap (Sum.inr (Sum.inl 1))))).eval env
    let ωTable := (edgeWeightTableAlg M N regMap vBeta).eval env
    let paramMap : ModelParamReg M → ι := fun r ↦ regMap (Sum.inl r)
    let vLam := (memoVal (logAlg (divAlg (reindexAlg paramMap (cutoffLambdaConstAlg M))
      (readVal vU)))).eval env
    have hvH_eq : vH.val = h := by simp [vH, hh]
    have hvLam_eq : vLam.val = Λ := by simp [vLam, paramMap, vU, hpar, Λ, u]
    unfold graphApproxWithUAlg
    simp only [RealAlg.seqBind_ops, memoVal_ops, RealAlg.readInput_ops, logAlg_ops, divAlg_ops,
      reindexAlg_ops, readVal_ops, reindexAlg_eval, hpar, cutoffMinSizeAlg_eval]
    have hwrap_r : ∀ (k B : ℕ), k ≤ 5 → ((uAlg.ops env + 1 + (1 + 1 + (1 + 1 +
        ((edgeWeightTableAlg M N regMap vBeta).ops env +
          ((cutoffLambdaConstAlg M).ops (modelParamEnv M β₀ ρ₀) + 1 + 1 + 1 + 1 +
            ((cutoffRemainderScaleAlg M).ops (modelParamEnv M β₀ ρ₀) + 1 +
              ((cutoffMinSizeAlg M).ops (modelParamEnv M β₀ ρ₀) + (k + B))))))) : ℕ) : ℝ) ≤
        (uAlg.ops env : ℝ) + (15 * (Fintype.card (Interaction M N) : ℝ) +
          47 * (M.orders.card : ℝ) + 3 * (cutoffMinSize M β₀ ρ₀ : ℝ) + 531) + (B : ℝ) := by
      intro k B hk
      have htab := edgeWeightTableAlg_ops_le M N regMap vBeta env
      exact_mod_cast (by omega : _ ≤ uAlg.ops env + (15 * Fintype.card (Interaction M N) +
        47 * M.orders.card + 3 * cutoffMinSize M β₀ ρ₀ + 531) + B)
    have hNE_nn : 0 ≤ (N : ℝ) ^ E * (cutoffLambdaConst M β₀ ρ₀ / u) ^ E := by positivity
    by_cases hNlt : N < cutoffMinSize M β₀ ρ₀
    · simp only [hNlt, ↓reduceIte]
      have hex := graphApprox_exact_ops_le hM hN1 hβ₀ hsq hu0 hu1 (Or.inl hNlt) vH ωTable env
      have hex2 := mul_le_mul_of_nonneg_right (le_max_left Kexact (max Kho Ksk)) hNE_nn
      have hcast := hwrap_r 0
        ((localSpinAvgFromEdgeTableAlg M N Finset.univ (readVal vH) ωTable).ops env) (by omega)
      rw [zero_add] at hcast; linarith
    · simp only [hNlt, ↓reduceIte, branchLt_ops, readVal_ops, mulAlg_ops, RealAlg.ofNat_ops,
        readVal_eval, mulAlg_eval, RealAlg.ofNat_eval]
      have hN₀ : cutoffMinSize M β₀ ρ₀ ≤ N := not_lt.mp hNlt
      have hcond_eq : vLam.val < ((memoVal (reindexAlg paramMap (cutoffRemainderScaleAlg M))).eval
          env).val * (N : ℝ) ↔ Λ < ν * (N : ℝ) := by
        dsimp only [paramMap]
        rw [hvLam_eq, val_memoVal_eval, reindexAlg_eval, hpar, cutoffRemainderScaleAlg_eval]
      dsimp only [vU, vLam, paramMap] at hcond_eq
      by_cases hΛlt : Λ < ν * (N : ℝ)
      · have hc := hcond_eq.mpr hΛlt
        simp only [hc, ↓reduceIte]
        have hu_lo : cutoffLambdaConst M β₀ ρ₀ * Real.exp (-ν * (N : ℝ)) < u :=
          (log_div_lt_remainder_iff hM hβ₀ hsq N hu0).mp hΛlt
        rcases (MixedSpinOrders.isSKOrHigherOrder_iff M).mp hM with hSK | hHO
        · have hnot_HO : ¬ M.IsHigherOrder := M.not_isHigherOrder_of_isSK hSK
          rw [RealAlg.seqBind_ops]; simp only [hnot_HO, ↓reduceDIte, hSK]
          have hsk := graphApprox_skBranch_ops_le hSK hN₀ hβ₀ hsq hρ₀ hh_bd regMap env henv
            hu_lo hu1 vH vLam hvH_eq hvLam_eq ωTable ξ
          have hsk2 := mul_le_mul_of_nonneg_right
            ((le_max_right Kho Ksk).trans (le_max_right Kexact _)) hNE_nn
          have hcast := hwrap_r 5 ((selectVertexCutoffAlg M N paramMap (readVal vH)
              (readVal vLam)).ops env + (skBranchAlg hSK N ((selectVertexCutoffAlg M N paramMap
                (readVal vH) (readVal vLam)).eval env) ξ paramMap vH vLam ωTable).ops env) le_rfl
          push_cast at hcast ⊢; linarith
        · rw [RealAlg.seqBind_ops]; simp only [hHO, ↓reduceDIte]
          have hho := graphApprox_hoBranch_ops_le hHO hN₀ hβ₀ hsq hρ₀ hh_bd regMap env henv
            hu_lo hu1 vH vLam hvH_eq hvLam_eq ωTable
          have hho2 := mul_le_mul_of_nonneg_right
            ((le_max_left Kho Ksk).trans (le_max_right Kexact _)) hNE_nn
          have hcast := hwrap_r 5 ((selectVertexCutoffAlg M N paramMap (readVal vH)
              (readVal vLam)).ops env + (supportSumFromEdgeTableAlg M N (min
                ((selectVertexCutoffAlg M N paramMap (readVal vH) (readVal vLam)).eval env) N)
                (readVal vH) ωTable).ops env) le_rfl
          push_cast at hcast ⊢; linarith
      · have hc : ¬ _ := fun hlt' ↦ hΛlt (hcond_eq.mp hlt')
        simp only [hc, ↓reduceIte]
        have hex := graphApprox_exact_ops_le hM hN1 hβ₀ hsq hu0 hu1 (Or.inr (not_lt.mp hΛlt))
          vH ωTable env
        have hex2 := mul_le_mul_of_nonneg_right (le_max_left Kexact (max Kho Ksk)) hNE_nn
        have hcast := hwrap_r 5
          ((localSpinAvgFromEdgeTableAlg M N Finset.univ (readVal vH) ωTable).ops env) le_rfl
        push_cast at hcast ⊢; linarith
  have hrpow_split : (cutoffLambdaConst M β₀ ρ₀ / u) ^ E = CΛ ^ E * u ^ (-E) := by
    rw [hCΛ_eq, div_eq_mul_inv, Real.mul_rpow hC_pos.le (inv_pos.mpr hu0).le,
      Real.inv_rpow hu0.le, Real.rpow_neg hu0.le]
  have hconst_eq : (Kpre + Kbranch) * CΛ ^ E = graphApproxCostConst M β₀ ρ₀ - 1 := by
    rw [graphApproxCostConst_def]
    dsimp [Kpre, Kbranch, Kexact, Kho, Ksk, CΛ, ν, logInvθ, E, P]; ring
  calc ((graphApproxWithUAlg M N ξ regMap uAlg).ops env : ℝ)
      ≤ (uAlg.ops env : ℝ) + (Kpre + Kbranch) * (N : ℝ) ^ E * (cutoffLambdaConst M β₀ ρ₀ / u) ^ E :=
        hbody
    _ = (uAlg.ops env : ℝ) + ((Kpre + Kbranch) * CΛ ^ E) * (N : ℝ) ^ E * u ^ (-E) := by
        rw [hrpow_split]; ring
    _ = _ := by rw [hconst_eq]

/-- Polynomial operation-count bound for `graphApproxWithUAlg` across all weak-field inputs
$(N, \beta, h, J)$ with $N \ge P$, all seeds $\xi$, and all $u \in (0, 1)$. -/
theorem graphApproxWithUAlg_ops_le {ι : Type*} {M : MixedSpinOrders} (hM : M.IsSKOrHigherOrder)
    {N : ℕ} (ξ : SKRandomSeed N) {β₀ ρ₀ β h : ℝ} (hr : InWeakFieldRegime M β₀ ρ₀ N β h)
    (hN : M.maxOrder ≤ N) (J : Interaction M N → ℝ) (regMap : GraphApproxBaseReg M N → ι)
    (uAlg : RealAlg ι ℝ) (env : ι → ℝ)
    (henv : env ∘ regMap = graphApproxBaseEnv M N β₀ ρ₀ β h J)
    (hu0 : 0 < uAlg.eval env) (hu1 : uAlg.eval env < 1) :
    ((graphApproxWithUAlg M N ξ regMap uAlg).ops env : ℝ) ≤
      (uAlg.ops env : ℝ) +
        graphApproxCostConst M β₀ ρ₀ * (N : ℝ) ^ graphApproxCostExp M β₀ ρ₀ *
          (uAlg.eval env) ^ (-graphApproxCostExp M β₀ ρ₀) := by
  have hbody := graphApproxWithUAlg_ops_body_le hM ξ hr hN J regMap uAlg env henv hu0 hu1
  have hnn : 0 ≤ (N : ℝ) ^ graphApproxCostExp M β₀ ρ₀ *
      (uAlg.eval env) ^ (-graphApproxCostExp M β₀ ρ₀) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (Real.rpow_nonneg hu0.le _)
  nlinarith

/-- Polynomial operation-count bound for `graphApproxAlg` across all weak-field inputs
$(N, \beta, h, J)$ with $N \ge P$, all seeds $\xi$, and all $u \in (0, 1)$. -/
theorem graphApproxAlg_ops_le {M : MixedSpinOrders} (hM : M.IsSKOrHigherOrder)
    {N : ℕ} (ξ : SKRandomSeed N) {β₀ ρ₀ β h u : ℝ} (hr : InWeakFieldRegime M β₀ ρ₀ N β h)
    (hN : M.maxOrder ≤ N) (J : Interaction M N → ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    ((graphApproxAlg M N ξ).ops (graphApproxEnv M N β₀ ρ₀ β h u J) : ℝ) ≤
      graphApproxCostConst M β₀ ρ₀ * (N : ℝ) ^ graphApproxCostExp M β₀ ρ₀ *
        u ^ (-graphApproxCostExp M β₀ ρ₀) := by
  have hN1 : 1 ≤ N := (by have := M.two_le_maxOrder; omega : 1 ≤ N)
  set E := graphApproxCostExp M β₀ ρ₀
  have hNE : 1 ≤ (N : ℝ) ^ E := Real.one_le_rpow (by exact_mod_cast hN1)
    (graphApproxCostExp_pos M β₀ ρ₀).le
  have huE : 1 ≤ u ^ (-E) := by
    rw [Real.rpow_neg hu0.le, ← Real.inv_rpow hu0.le]
    exact Real.one_le_rpow ((one_le_inv₀ hu0).mpr hu1.le) (graphApproxCostExp_pos M β₀ ρ₀).le
  have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ E * u ^ (-E) := one_le_mul_of_one_le_of_one_le hNE huE
  have hbody := graphApproxWithUAlg_ops_body_le hM ξ hr hN J (graphApproxBaseToReg M N)
    (RealAlg.readInput (Sum.inr (Sum.inl 2))) (graphApproxEnv M N β₀ ρ₀ β h u J)
    (graphApproxEnv_comp_baseToReg M N β₀ ρ₀ β h u J) (by simpa using hu0) (by simpa using hu1)
  simp only [RealAlg.readInput_ops, RealAlg.readInput_eval, graphApproxEnv_u, Nat.cast_one]
    at hbody
  unfold graphApproxAlg
  linarith

end OperationCountBounds

section PropositionMeanSquare

/-- Higher-order mean-square guarantee (`\eqref{eq:mean-square-guarantee}`) for
`graphApproxWithUAlg` when $u$ is deterministic across disorder samples $\omega$. -/
theorem graphApproxWithUAlg_mean_square_higherOrder {ι : Type*} {M : MixedSpinOrders}
    (hM : M.IsHigherOrder) {N : ℕ} (ξ : SKRandomSeed N) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} {J : Ω → Interaction M N → ℝ}
    (hJ : IsIIDDisorder M N P μ J) {β₀ ρ₀ β h : ℝ}
    (hr : InWeakFieldRegime M β₀ ρ₀ N β h) (hN : M.maxOrder ≤ N)
    (regMap : GraphApproxBaseReg M N → ι) (uAlg : RealAlg ι ℝ)
    (env : Ω → ι → ℝ)
    (henv : ∀ ω, env ω ∘ regMap = graphApproxBaseEnv M N β₀ ρ₀ β h (J ω))
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hu_eq : ∀ ω, uAlg.eval (env ω) = u) :
    ∫ ω : Ω,
        ((graphApproxWithUAlg M N ξ regMap uAlg).eval (env ω) -
          normPartitionFn M N β h (J ω)) ^ 2 ∂P ≤ u := by
  have hM' : M.IsSKOrHigherOrder := (MixedSpinOrders.isSKOrHigherOrder_iff M).mpr (Or.inr hM)
  have hβ₀ := hr.beta0_pos; have hsq := hr.beta0_sq_lt
  have hρ₀ := hr.rho0_pos; have hh_bd := hr.abs_h_le
  by_cases hex : N < cutoffMinSize M β₀ ρ₀ ∨
      u ≤ cutoffLambdaConst M β₀ ρ₀ * Real.exp (-cutoffRemainderScale M β₀ ρ₀ * (N : ℝ))
  · have hzero : ∀ ω : Ω, ((graphApproxWithUAlg M N ξ regMap uAlg).eval (env ω) -
        normPartitionFn M N β h (J ω)) ^ 2 = 0 := fun ω ↦ by
      rw [graphApproxWithUAlg_eval_exact hM' ξ hβ₀ hsq (J ω) regMap uAlg (env ω) (henv ω)
        (by simpa [hu_eq ω] using hu0) (by simpa [hu_eq ω] using hex),
        sub_self, zero_pow two_ne_zero]
    simp_rw [hzero, integral_zero]; exact hu0.le
  · push Not at hex; rcases hex with ⟨hN₀, hu_lo⟩
    set Λ : ℝ := Real.log (cutoffLambdaConst M β₀ ρ₀ / u)
    set k : ℕ := selectVertexCutoff M β₀ ρ₀ N h Λ
    have hspec := selectVertexCutoff_spec hM' hβ₀ hsq hρ₀ hN₀ hh_bd hu_lo hu1
    have hγ := cutoffGamma_mem_Ioo hM' β₀ ρ₀
    have hγ_deriv : 2 ≤ higherKappaMin M *
        (Real.log (1 / (higherScaleConst M β₀ ρ₀ * cutoffGamma M β₀ ρ₀)) - 1) := by
      simpa [cutoffKappaMin_of_isHigherOrder hM, cutoffScaleConst_of_isHigherOrder hM] using
        two_le_cutoffKappaMin_mul_log_sub_one hM' β₀ ρ₀
    have heval : ∀ ω : Ω, ((graphApproxWithUAlg M N ξ regMap uAlg).eval (env ω) -
          normPartitionFn M N β h (J ω)) ^ 2 =
        (normPartitionFn M N β h (J ω) - higherRetainedSum M N h (edgeWeight M N β (J ω)) k) ^ 2 :=
      fun ω ↦ by rw [graphApproxWithUAlg_eval_higherOrder hM ξ hβ₀ hsq hρ₀ hN₀ hh_bd (J ω) regMap
        uAlg (env ω) (henv ω) (by simpa [hu_eq ω] using hu_lo) (by simpa [hu_eq ω] using hu1),
        hu_eq ω, sub_sq_comm]
    simp_rw [heval]
    have hbd := integral_normPartitionFn_sub_higherRetainedSum_sq_le hM hJ hr hN hγ.1 hγ.2
      hγ_deriv hspec.2.1
    have hterm1 : Real.exp (-supportScale (higherKappa M ρ₀ N h)
        (higherScaleConst M β₀ ρ₀) N (k + 1)) ≤ u / cutoffLambdaConst M β₀ ρ₀ := by
      rw [← cutoffSupportScale_of_isHigherOrder hM β₀ ρ₀ N h ((k : ℝ) + 1)]; exact hspec.2.2.2.2.1
    have hterm2 : (tempRatio M β₀) ^ (2 * cutoffGamma M β₀ ρ₀ * (N : ℝ) / (M.maxOrder : ℝ)) ≤
        u / cutoffLambdaConst M β₀ ρ₀ := by
      rw [← exp_neg_cutoffDecayRate_of_isHigherOrder hM hβ₀ hsq ρ₀ N]; exact hspec.2.2.2.2.2.2.1
    have hCpos := three_lt_massBoundConst (ρ₀ := ρ₀) hβ₀ hsq
    have hterm2_mul := mul_le_mul_of_nonneg_left hterm2 (by linarith : 0 ≤ massBoundConst M β₀ ρ₀)
    linarith [hbd, hterm1, hterm2_mul, higher_error_budget_eq hM hβ₀ hsq ρ₀ u, hu0]

/-- Higher-order mean-square guarantee (`\eqref{eq:mean-square-guarantee}`) for `graphApproxAlg`.
-/
theorem graphApprox_mean_square_higherOrder {M : MixedSpinOrders} (hM : M.IsHigherOrder)
    {N : ℕ} (ξ : SKRandomSeed N) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {J : Ω → Interaction M N → ℝ} (hJ : IsIIDDisorder M N P μ J)
    {β₀ ρ₀ β h u : ℝ} (hr : InWeakFieldRegime M β₀ ρ₀ N β h) (hN : M.maxOrder ≤ N)
    (hu0 : 0 < u) (hu1 : u < 1) :
    ∫ ω : Ω, ((graphApproxAlg M N ξ).eval (graphApproxEnv M N β₀ ρ₀ β h u (J ω)) -
        normPartitionFn M N β h (J ω)) ^ 2 ∂P ≤ u :=
  graphApproxWithUAlg_mean_square_higherOrder hM ξ hJ hr hN (graphApproxBaseToReg M N)
    (RealAlg.readInput (Sum.inr (Sum.inl 2)))
    (fun ω ↦ graphApproxEnv M N β₀ ρ₀ β h u (J ω))
    (fun ω ↦ graphApproxEnv_comp_baseToReg M N β₀ ρ₀ β h u (J ω)) hu0 hu1 (fun _ ↦ by simp)

/-- SK mean-square guarantee (`\eqref{eq:mean-square-guarantee}`) for `graphApproxWithUAlg` when
$u$ is deterministic across disorder samples $\omega$. -/
theorem graphApproxWithUAlg_mean_square_sk {ι : Type*} {M : MixedSpinOrders}
    (hM : M.IsSK) {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} {J : Ω → Interaction M N → ℝ}
    (hJ : IsIIDDisorder M N P μ J) {β₀ ρ₀ β h : ℝ}
    (hr : InWeakFieldRegime M β₀ ρ₀ N β h) (hN : M.maxOrder ≤ N)
    (regMap : GraphApproxBaseReg M N → ι) (uAlg : RealAlg ι ℝ)
    (env : Ω → ι → ℝ)
    (henv : ∀ ω, env ω ∘ regMap = graphApproxBaseEnv M N β₀ ρ₀ β h (J ω))
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hu_eq : ∀ ω, uAlg.eval (env ω) = u) :
    ∫ z : Ω × SKRandomSeed N, ((graphApproxWithUAlg M N z.2 regMap uAlg).eval (env z.1) -
        normPartitionFn M N β h (J z.1)) ^ 2 ∂(P.prod (skRandomMeasure N)) ≤ u := by
  have hM' : M.IsSKOrHigherOrder := (MixedSpinOrders.isSKOrHigherOrder_iff M).mpr (Or.inl hM)
  have hβ₀ := hr.beta0_pos; have hsq := hr.beta0_sq_lt
  have hρ₀ := hr.rho0_pos; have hh_bd := hr.abs_h_le
  by_cases hex : N < cutoffMinSize M β₀ ρ₀ ∨
      u ≤ cutoffLambdaConst M β₀ ρ₀ * Real.exp (-cutoffRemainderScale M β₀ ρ₀ * (N : ℝ))
  · have hzero : ∀ z : Ω × SKRandomSeed N, ((graphApproxWithUAlg M N z.2 regMap uAlg).eval
        (env z.1) - normPartitionFn M N β h (J z.1)) ^ 2 = 0 := fun z ↦ by
      rw [graphApproxWithUAlg_eval_exact hM' z.2 hβ₀ hsq (J z.1) regMap uAlg (env z.1) (henv z.1)
        (by simpa [hu_eq z.1] using hu0) (by simpa [hu_eq z.1] using hex),
        sub_self, zero_pow two_ne_zero]
    simp_rw [hzero, integral_zero]; exact hu0.le
  · push Not at hex; rcases hex with ⟨hN₀, hu_lo⟩
    set Λ : ℝ := Real.log (cutoffLambdaConst M β₀ ρ₀ / u)
    set k : ℕ := selectVertexCutoff M β₀ ρ₀ N h Λ
    set L : ℕ := ⌈Λ / Real.log (1 / (tempRatio M β₀) ^ 2)⌉₊
    set R : ℕ := ⌈Real.exp (2 * (L : ℝ) + Λ)⌉₊
    have hL1 : 1 ≤ L := one_le_skEdgeCutoff hM' hβ₀ hsq hu0 hu1
    have hR1 : 1 ≤ R := one_le_skTrialCount L Λ
    have hN2 : 2 ≤ N := M.two_le_maxOrder.trans hN
    have hspec := selectVertexCutoff_spec hM' hβ₀ hsq hρ₀ hN₀ hh_bd hu_lo hu1
    have hγ := cutoffGamma_mem_Ioo hM' β₀ ρ₀
    have hγ_deriv : 2 ≤ Real.log (1 / (skScaleConst β₀ ρ₀ * cutoffGamma M β₀ ρ₀)) - 1 := by
      simpa [cutoffKappaMin_of_isSK hM, cutoffScaleConst_of_isSK hM] using
        two_le_cutoffKappaMin_mul_log_sub_one hM' β₀ ρ₀
    have heval : ∀ z : Ω × SKRandomSeed N, ((graphApproxWithUAlg M N z.2 regMap uAlg).eval
          (env z.1) - normPartitionFn M N β h (J z.1)) ^ 2 =
        (skEstimator h (edgeWeight M N β (J z.1)) k L R hL1 z.2 -
          normPartitionFn M N β h (J z.1)) ^ 2 := fun z ↦ by
      have hev := (graphApproxWithUAlg_eval_sk hM z.2 hβ₀ hsq hρ₀ hN₀ hh_bd (J z.1) regMap
        uAlg (env z.1) (henv z.1) (by simpa [hu_eq z.1] using hu_lo)
        (by simpa [hu_eq z.1] using hu1)).2
      simp only [hu_eq z.1] at hev; rw [hev hL1]
    simp_rw [heval]
    have hbd := skEstimator_complete_error hM hJ hr hN2 hγ.1 hγ.2 hγ_deriv hspec.2.1 hL1 hR1
    have hC_pos := zero_lt_one.trans (one_lt_cutoffLambdaConst hM' hβ₀ hsq ρ₀)
    have hexp_neg_Λ : Real.exp (-Λ) = u / cutoffLambdaConst M β₀ ρ₀ := by
      dsimp [Λ]; rw [Real.exp_neg, Real.exp_log (div_pos hC_pos hu0), inv_div]
    obtain ⟨hθ0, _⟩ := tempRatio_mem_Ioo hβ₀ hsq
    have hlogθ := log_inv_tempRatio_sq_pos hβ₀ hsq
    have hterm1 : (tempRatio M β₀) ^ (2 * (L + 1)) ≤ u / cutoffLambdaConst M β₀ ρ₀ := by
      have hL_le : Λ ≤ (L : ℝ) * Real.log (1 / (tempRatio M β₀) ^ 2) :=
        (div_le_iff₀ hlogθ).mp (Nat.le_ceil (Λ / Real.log (1 / (tempRatio M β₀) ^ 2)))
      have h1 : Λ ≤ ((L : ℝ) + 1) * Real.log (1 / (tempRatio M β₀) ^ 2) :=
        hL_le.trans (mul_le_mul_of_nonneg_right (by linarith) hlogθ.le)
      rw [one_div, Real.log_inv, Real.log_pow] at h1
      rw [← Real.exp_log hθ0, ← Real.exp_nat_mul]
      exact (Real.exp_le_exp.mpr (by push_cast at h1 ⊢; linarith)).trans_eq hexp_neg_Λ
    have hterm2 : Real.exp (-skSupportScale β₀ ρ₀ N (k + 1)) ≤ u / cutoffLambdaConst M β₀ ρ₀ := by
      rw [← cutoffSupportScale_of_isSK hM β₀ ρ₀ N h ((k : ℝ) + 1)]; exact hspec.2.2.2.2.1
    have hterm3 : (tempRatio M β₀) ^ (3 * cutoffGamma M β₀ ρ₀ * (N : ℝ)) ≤
        u / cutoffLambdaConst M β₀ ρ₀ := by
      rw [← exp_neg_cutoffDecayRate_of_isSK hM hβ₀ hsq ρ₀ N]; exact hspec.2.2.2.2.2.2.1
    have hterm4 : Real.exp (2 * (L : ℝ)) / (R : ℝ) ≤ u / cutoffLambdaConst M β₀ ρ₀ := by
      have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
      rw [div_le_iff₀ hR_pos, ← hexp_neg_Λ, show Real.exp (2 * (L : ℝ)) =
        Real.exp (-Λ) * Real.exp (2 * (L : ℝ) + Λ) from by rw [← Real.exp_add]; ring_nf]
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil (Real.exp (2 * (L : ℝ) + Λ)))
        (Real.exp_pos _).le
    have hC_nn : 0 ≤ massBoundConst M β₀ ρ₀ :=
      (zero_lt_one.trans (by linarith [three_lt_massBoundConst (ρ₀ := ρ₀) hβ₀ hsq])).le
    have hSKpos := skMassConst_pos (ρ₀ := ρ₀)
      (by simpa [secondMomentThresholdSq_eq_one_of_isSK hM] using hsq)
    have hm4 : massBoundConst M β₀ ρ₀ * Real.exp (2 * (L : ℝ)) / (R : ℝ) ≤
        massBoundConst M β₀ ρ₀ * (u / cutoffLambdaConst M β₀ ρ₀) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hterm4 hC_nn
    dsimp only [k, Λ] at hterm2 ⊢
    linarith [hbd, mul_le_mul_of_nonneg_left hterm1 hC_nn,
      mul_le_mul_of_nonneg_left hterm2 (mul_pos two_pos hSKpos).le,
      mul_le_mul_of_nonneg_left hterm3 hC_nn, hm4, sk_error_budget_eq hM hβ₀ hsq ρ₀ u, hu0]

/-- SK mean-square guarantee (`\eqref{eq:mean-square-guarantee}`) for `graphApproxAlg`. -/
theorem graphApprox_mean_square_sk {M : MixedSpinOrders} (hM : M.IsSK)
    {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
    {J : Ω → Interaction M N → ℝ} (hJ : IsIIDDisorder M N P μ J)
    {β₀ ρ₀ β h u : ℝ} (hr : InWeakFieldRegime M β₀ ρ₀ N β h) (hN : M.maxOrder ≤ N)
    (hu0 : 0 < u) (hu1 : u < 1) :
    ∫ z : Ω × SKRandomSeed N, ((graphApproxAlg M N z.2).eval
        (graphApproxEnv M N β₀ ρ₀ β h u (J z.1)) - normPartitionFn M N β h (J z.1)) ^ 2
      ∂(P.prod (skRandomMeasure N)) ≤ u :=
  graphApproxWithUAlg_mean_square_sk hM hJ hr hN (graphApproxBaseToReg M N)
    (RealAlg.readInput (Sum.inr (Sum.inl 2)))
    (fun ω ↦ graphApproxEnv M N β₀ ρ₀ β h u (J ω))
    (fun ω ↦ graphApproxEnv_comp_baseToReg M N β₀ ρ₀ β h u (J ω)) hu0 hu1 (fun _ ↦ by simp)

/-- **Proposition 5.2**: unified guarantee combining the universal
polynomial operation-count bound $C N^C u^{-C}$ for all finite inputs and random seeds,
seed-independence and deterministic mean-square error $\le u$ for higher-order mixtures, and
randomized mean-square error $\le u$ for SK. -/
theorem prop_mean_square {M : MixedSpinOrders} (hM : M.IsSKOrHigherOrder)
    {β₀ ρ₀ : ℝ} (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M) (hρ₀ : 0 < ρ₀) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (N : ℕ) (ξ : SKRandomSeed N) (β h u : ℝ), M.maxOrder ≤ N → 0 ≤ β → β ≤ β₀ →
        |h| ≤ ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ)) → 0 < u → u < 1 → ∀ J : Interaction M N → ℝ,
        ((graphApproxAlg M N ξ).ops (graphApproxEnv M N β₀ ρ₀ β h u J) : ℝ) ≤
          C * (N : ℝ) ^ C * u ^ (-C)) ∧
      (∀ (N : ℕ) (β h u : ℝ), M.maxOrder ≤ N → 0 ≤ β → β ≤ β₀ →
        |h| ≤ ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ)) → 0 < u → u < 1 →
        (M.IsHigherOrder → ∀ (J₀ : Interaction M N → ℝ) (ξ₁ ξ₂ : SKRandomSeed N),
          (graphApproxAlg M N ξ₁).eval (graphApproxEnv M N β₀ ρ₀ β h u J₀) =
            (graphApproxAlg M N ξ₂).eval (graphApproxEnv M N β₀ ρ₀ β h u J₀)) ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
          {J : Ω → Interaction M N → ℝ}, IsIIDDisorder M N P μ J →
          (M.IsHigherOrder → ∀ ξ : SKRandomSeed N, ∫ ω : Ω, ((graphApproxAlg M N ξ).eval
              (graphApproxEnv M N β₀ ρ₀ β h u (J ω)) - normPartitionFn M N β h (J ω)) ^ 2
            ∂P ≤ u) ∧
          (M.IsSK → ∫ z : Ω × SKRandomSeed N, ((graphApproxAlg M N z.2).eval
              (graphApproxEnv M N β₀ ρ₀ β h u (J z.1)) - normPartitionFn M N β h (J z.1)) ^ 2
            ∂(P.prod (skRandomMeasure N)) ≤ u)) := by
  let C : ℝ := max (graphApproxCostConst M β₀ ρ₀) (graphApproxCostExp M β₀ ρ₀)
  have hC1 : graphApproxCostConst M β₀ ρ₀ ≤ C := le_max_left _ _
  have hC2 : graphApproxCostExp M β₀ ρ₀ ≤ C := le_max_right _ _
  have hC_pos : 0 < C := lt_of_lt_of_le (graphApproxCostConst_pos M β₀ ρ₀) hC1
  refine ⟨C, hC_pos, fun N ξ β h u hN hβ0 hβ hh hu0 hu1 J ↦ ?_,
      fun N β h u hN hβ0 hβ hh hu0 hu1 ↦ ⟨?_, fun hJ ↦ ⟨?_, ?_⟩⟩⟩
  · have hops := graphApproxAlg_ops_le hM ξ
      ((inWeakFieldRegime_iff _ _ _ _ _ _).mpr ⟨hβ₀, hsq, hρ₀, hβ0, hβ, hh⟩) hN J hu0 hu1
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := M.two_le_maxOrder; omega)
    exact hops.trans (mul_le_mul (mul_le_mul hC1 (Real.rpow_le_rpow_of_exponent_le hN1 hC2)
      (Real.rpow_nonneg (Nat.cast_nonneg N) _) hC_pos.le) (Real.rpow_le_rpow_of_exponent_ge hu0
        hu1.le (neg_le_neg hC2)) (Real.rpow_nonneg hu0.le _) (mul_nonneg hC_pos.le
        (Real.rpow_nonneg (Nat.cast_nonneg N) _)))
  · exact fun hHO J₀ ξ₁ ξ₂ ↦
      graphApproxWithUAlg_eval_seed_indep_of_isHigherOrder hHO _ _ _ ξ₁ ξ₂
  · exact fun hHO ξ ↦ graphApprox_mean_square_higherOrder hHO ξ hJ
      ((inWeakFieldRegime_iff _ _ _ _ _ _).mpr ⟨hβ₀, hsq, hρ₀, hβ0, hβ, hh⟩) hN hu0 hu1
  · exact fun hSK ↦ graphApprox_mean_square_sk hSK hJ
      ((inWeakFieldRegime_iff _ _ _ _ _ _).mpr ⟨hβ₀, hsq, hρ₀, hβ0, hβ, hh⟩) hN hu0 hu1

private lemma prop_mean_square_regime_witness {M : MixedSpinOrders} (hM : M.IsSKOrHigherOrder)
    {β₀ : ℝ} (hβ₀ : 0 < β₀) (hsq : β₀ ^ 2 < secondMomentThresholdSq M) :
    ∃ (N : ℕ) (β h : ℝ), cutoffMinSize M β₀ 1 ≤ N ∧ 0 < β ∧ 0 < h ∧
      InWeakFieldRegime M β₀ 1 N β h ∧
      cutoffLambdaConst M β₀ 1 * Real.exp (-cutoffRemainderScale M β₀ 1 * (N : ℝ)) < 3 / 4 := by
  have hC1 := one_lt_cutoffLambdaConst hM hβ₀ hsq 1
  have hν := cutoffRemainderScale_pos hM hβ₀ hsq 1
  let K : ℕ := ⌈Real.log (2 * cutoffLambdaConst M β₀ 1) / cutoffRemainderScale M β₀ 1⌉₊
  let N : ℕ := max (cutoffMinSize M β₀ 1) (K + 1)
  have hN1 : (cutoffMinSize M β₀ 1 : ℝ) ≤ N := by exact_mod_cast le_max_left _ _
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le (by exact_mod_cast (show 0 < cutoffMinSize M β₀ 1 by
    have := (cutoffMinSize_bounds M β₀ 1).2.1; omega)) hN1
  have hK_lt : (K : ℝ) < (N : ℝ) := by
    exact_mod_cast (Nat.lt_succ_self K).trans_le (le_max_right (cutoffMinSize M β₀ 1) _)
  have hlog_lt : Real.log (2 * cutoffLambdaConst M β₀ 1) <
      cutoffRemainderScale M β₀ 1 * (N : ℝ) := by
    have hK_ge : Real.log (2 * cutoffLambdaConst M β₀ 1) / cutoffRemainderScale M β₀ 1 ≤ K :=
      Nat.le_ceil (Real.log (2 * cutoffLambdaConst M β₀ 1) / cutoffRemainderScale M β₀ 1)
    simpa [mul_div_cancel₀ _ hν.ne'] using mul_lt_mul_of_pos_left (hK_ge.trans_lt hK_lt) hν
  have hu_lt : cutoffLambdaConst M β₀ 1 * Real.exp (-cutoffRemainderScale M β₀ 1 * (N : ℝ)) <
      3 / 4 := by
    have := (Real.log_lt_iff_lt_exp (by linarith)).mp hlog_lt
    rw [neg_mul, Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)]; linarith
  have hrp_pos : 0 < (N : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hN_pos _
  have hr : InWeakFieldRegime M β₀ 1 N (β₀ / 2) ((N : ℝ) ^ (-(1 / 4 : ℝ)) / 2) := by
    rw [inWeakFieldRegime_iff, abs_of_pos (by positivity)]
    exact ⟨hβ₀, hsq, zero_lt_one, by positivity, by linarith, by linarith⟩
  exact ⟨N, β₀ / 2, (N : ℝ) ^ (-(1 / 4 : ℝ)) / 2, le_max_left _ _, by positivity, by positivity,
    hr, hu_lt⟩

/-- Concrete intended-domain non-vacuity witness for Proposition 5.2:
both Gaussian SK and Gaussian 3-spin models realize the truncated regime with $\beta > 0$,
$h > 0$, $N \ge N_0$, $u = 3 / 4$, and finite polynomial cost. -/
theorem prop_mean_square_witness :
    (∃ (C β₀ ρ₀ : ℝ) (N : ℕ) (β h : ℝ),
      let P := Measure.pi (fun _ : Interaction skOrders N ↦ ProbabilityTheory.gaussianReal 0 1)
      0 < C ∧ cutoffMinSize skOrders β₀ ρ₀ ≤ N ∧ 0 < β ∧ 0 < h ∧
      InWeakFieldRegime skOrders β₀ ρ₀ N β h ∧ cutoffLambdaConst skOrders β₀ ρ₀ *
        Real.exp (-cutoffRemainderScale skOrders β₀ ρ₀ * (N : ℝ)) < 3 / 4 ∧
      (∀ (ξ : SKRandomSeed N) (J₀ : Interaction skOrders N → ℝ),
        ((graphApproxAlg skOrders N ξ).ops (graphApproxEnv skOrders N β₀ ρ₀ β h (3 / 4) J₀) : ℝ) ≤
          C * (N : ℝ) ^ C * (3 / 4 : ℝ) ^ (-C)) ∧
      ∫ z : (Interaction skOrders N → ℝ) × SKRandomSeed N, ((graphApproxAlg skOrders N z.2).eval
          (graphApproxEnv skOrders N β₀ ρ₀ β h (3 / 4) z.1) -
          normPartitionFn skOrders N β h z.1) ^ 2
        ∂(P.prod (skRandomMeasure N)) ≤ 3 / 4) ∧
    (∃ (C β₀ ρ₀ : ℝ) (N : ℕ) (β h : ℝ),
      let P := Measure.pi
        (fun _ : Interaction threeSpinOrders N ↦ ProbabilityTheory.gaussianReal 0 1)
      0 < C ∧ cutoffMinSize threeSpinOrders β₀ ρ₀ ≤ N ∧ 0 < β ∧ 0 < h ∧
      InWeakFieldRegime threeSpinOrders β₀ ρ₀ N β h ∧ cutoffLambdaConst threeSpinOrders β₀ ρ₀ *
        Real.exp (-cutoffRemainderScale threeSpinOrders β₀ ρ₀ * (N : ℝ)) < 3 / 4 ∧
      (∀ (ξ : SKRandomSeed N) (J₀ : Interaction threeSpinOrders N → ℝ),
        ((graphApproxAlg threeSpinOrders N ξ).ops
          (graphApproxEnv threeSpinOrders N β₀ ρ₀ β h (3 / 4) J₀) : ℝ) ≤
          C * (N : ℝ) ^ C * (3 / 4 : ℝ) ^ (-C)) ∧
      (∀ ξ : SKRandomSeed N, ∫ ω : Interaction threeSpinOrders N → ℝ,
        ((graphApproxAlg threeSpinOrders N ξ).eval
          (graphApproxEnv threeSpinOrders N β₀ ρ₀ β h (3 / 4) ω) -
          normPartitionFn threeSpinOrders N β h ω) ^ 2 ∂P ≤ 3 / 4)) := by
  have hsq₁ : ((1 / 2 : ℝ) ^ 2) < secondMomentThresholdSq skOrders := by
    rw [skOrders_secondMomentThresholdSq]; norm_num
  have hsq₂ : (1 : ℝ) ^ 2 < secondMomentThresholdSq threeSpinOrders := by
    linarith [threeSpinOrders_threshold_bounds.1]
  obtain ⟨N₁, β₁, h₁, hN₁, hβ₁, hh₁, hr₁, hu₁⟩ :=
    prop_mean_square_regime_witness skOrders_isSKOrHigherOrder (by norm_num) hsq₁
  obtain ⟨N₂, β₂, h₂, hN₂, hβ₂, hh₂, hr₂, hu₂⟩ :=
    prop_mean_square_regime_witness threeSpinOrders_isSKOrHigherOrder zero_lt_one hsq₂
  obtain ⟨C₁, hC₁, hops₁, hmse₁⟩ :=
    prop_mean_square skOrders_isSKOrHigherOrder (by norm_num) hsq₁ zero_lt_one
  obtain ⟨C₂, hC₂, hops₂, hmse₂⟩ :=
    prop_mean_square threeSpinOrders_isSKOrHigherOrder zero_lt_one hsq₂ zero_lt_one
  have hP₁ : skOrders.maxOrder ≤ N₁ := (cutoffMinSize_bounds skOrders _ _).1.trans hN₁
  have hP₂ : threeSpinOrders.maxOrder ≤ N₂ :=
    (cutoffMinSize_bounds threeSpinOrders _ _).1.trans hN₂
  have hm₁ := hmse₁ N₁ β₁ h₁ (3 / 4) hP₁ hr₁.beta_nonneg hr₁.beta_le hr₁.abs_h_le
    (by norm_num) (by norm_num)
  have hm₂ := hmse₂ N₂ β₂ h₂ (3 / 4) hP₂ hr₂.beta_nonneg hr₂.beta_le hr₂.abs_h_le
    (by norm_num) (by norm_num)
  exact ⟨⟨C₁, 1 / 2, 1, N₁, β₁, h₁, hC₁, hN₁, hβ₁, hh₁, hr₁, hu₁,
      fun ξ J₀ ↦ hops₁ N₁ ξ β₁ h₁ (3 / 4) hP₁ hr₁.beta_nonneg hr₁.beta_le hr₁.abs_h_le
        (by norm_num) (by norm_num) J₀,
      (hm₁.2 (isIIDDisorder_pi skOrders N₁ isSymmetricUnitVariance_gaussianReal)).2 skOrders_isSK⟩,
    ⟨C₂, 1, 1, N₂, β₂, h₂, hC₂, hN₂, hβ₂, hh₂, hr₂, hu₂,
      fun ξ J₀ ↦ hops₂ N₂ ξ β₂ h₂ (3 / 4) hP₂ hr₂.beta_nonneg hr₂.beta_le hr₂.abs_h_le
        (by norm_num) (by norm_num) J₀,
      (hm₂.2 (isIIDDisorder_pi threeSpinOrders N₂ isSymmetricUnitVariance_gaussianReal)).1
        threeSpinOrders_isHigherOrder⟩⟩

end PropositionMeanSquare

end Papers.arxiv_2610_37630
